import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s2466228 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3424531) (lf 548869) (lf 548869)) (node (lf 55528894308389) (lf 1785873) (lf 55528894308389) (lf 55528894308389)) (lf 5570601027) (lf 1585320401457348688)) (node (node (lf 647215) (lf 3408193) (lf 647215) (lf 647215)) (node (lf 102815948431523) (lf 125357748158536) (lf 102815948431523) (lf 102815948431523)) (lf 128107132035269) (lf 1117024664621449416)) (node (node (lf 2080579607) (lf 3424615) (lf 2080579607) (lf 2080579607)) (lf 91882494582086001678942224) (lf 8781650092566125297862) (lf 8523735119)) (node (node (lf 10537361557) (lf 13422862408) (lf 10537361557) (lf 10537361557)) (lf 103916399583387) (lf 123709622509769) (lf 141303956185305))) (node (node (node (lf 1089541) (lf 3195163) (lf 1089541) (lf 1089541)) (node (lf 8412490009117514285188) (lf 102264782405656) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 55531042054213) (lf 1153045214162190496)) (node (node (lf 663569) (lf 3408201) (lf 663569) (lf 663569)) (node (lf 7315234859) (lf 128657222615126) (lf 7315234859) (lf 7315234859)) (lf 113813212455107) (lf 131407411765419)) (node (node (lf 18143619768341) (lf 3375473) (lf 18143619768341) (lf 18143619768341)) (lf 3959840803) (lf 123709085556937) (lf 62129856946257)) (node (node (lf 6375858207) (lf 16644087928) (lf 6375858207) (lf 6375858207)) (lf 4094074925) (lf 9150562459341049888920) (lf 1720444884026638398))) (node (node (node (lf 1368199) (lf 3408169) (lf 1368199) (lf 1368199)) (node (lf 95668720124038) (lf 14631108648) (lf 95668720124038) (lf 95668720124038)) (lf 8412634141899923931268) (lf 1603340847750594596)) (node (node (lf 10403094675) (lf 3375445) (lf 10403094675) (lf 10403094675)) (node (lf 15906349229) (lf 131956697071716) (lf 15906349229) (lf 15906349229)) (lf 6241787981) (lf 62129722662989)) (node (node (lf 101715631349897) (lf 3424633) (lf 101715631349897) (lf 101715631349897)) (lf 103366442524820) (lf 51132995624981) (lf 141303419347153)) (node (node (lf 6509830175) (lf 14227767303) (lf 6509830175) (lf 6509830175)) (lf 4228341791) (lf 12839366271999003951132) (lf 141304291786976))) (node (node (node (lf 9887797121271134814212) (lf 3424565) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128105521160357) (lf 136351522422836) (lf 128105521160357) (lf 128105521160357)) (lf 927851487757353094) (lf 7449665575)) (node (node (lf 99516071190675) (lf 3277151) (lf 99516071190675) (lf 99516071190675)) (lf 16040468655) (lf 7449747535) (lf 1080994218401956012)) (node (node (lf 120407194820755) (lf 1105925) (lf 120407194820755) (lf 120407194820755)) (lf 136901614280857) (lf 52232641470535) (lf 2089209)) (node (node (lf 2886000675) (lf 17046683655) (lf 2886000675) (lf 2886000675)) (lf 105015844126878) (lf 123710025195679) (lf 3383707)))) (node (node (node (node (lf 548899) (lf 3277077) (lf 548899) (lf 548899)) (node (lf 88255274414894044026257412) (lf 15301640209) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 97322144410151951708749891) (lf 1585320401323032608)) (node (node (lf 1695889) (lf 3547567) (lf 1695889) (lf 1695889)) (node (lf 129204361715875) (lf 139651399532616) (lf 129204361715875) (lf 129204361715875)) (lf 128106595131529) (lf 1117024664621220008)) (node (node (lf 5838659603) (lf 3359083) (lf 5838659603) (lf 5838659603)) (lf 132503030833321) (lf 62128917192783) (lf 132507192090831)) (node (node (lf 12684861589) (lf 14362386518) (lf 12684861589) (lf 12684861589)) (lf 855787295844155546) (lf 119311441666201) (lf 884828))) (node (node (node (lf 565253) (lf 3490079) (lf 565253) (lf 565253)) (node (lf 1368103) (lf 14630977560) (lf 1368103) (lf 1368103)) (lf 97926681115943859833552900) (lf 6778806307)) (node (node (lf 1712273) (lf 3539273) (lf 1712273) (lf 1712273)) (node (lf 4094009381) (lf 15034171488) (lf 4094009381) (lf 4094009381)) (lf 129207314784459) (lf 129758144315562)) (node (node (lf 1261025489527685140) (lf 3482023) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 33538661834773) (lf 8265082710607389065360) (lf 1657386792662171696)) (node (node (lf 12819112095) (lf 1105937) (lf 12819112095) (lf 12819112095)) (lf 499741) (lf 14899962058) (lf 141304358756543))) (node (node (node (lf 79790579942186610048679940) (lf 3162411) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786647049) (lf 131952670539816) (lf 26940786647049) (lf 26940786647049)) (lf 1630279) (lf 130307766132933)) (node (node (lf 29138736029715) (lf 3490133) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719399) (lf 136355146301546) (lf 3288719399) (lf 3288719399)) (lf 7315628109) (lf 7315693645)) (node (node (lf 7969822186296669536392) (lf 3539321) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4228276263) (lf 1531274456545771540) (lf 132506789224625)) (node (node (lf 87046200935750735069642768) (lf 1785863) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1040447) (lf 53332690001951) (lf 3195139))) (node (node (node (lf 1286277) (lf 3359031) (lf 1286277) (lf 1286277)) (node (lf 6789194545579406164104) (lf 117660227125306) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1646665) (lf 196819963920422)) (node (node (lf 117110136283283) (lf 3408225) (lf 117110136283283) (lf 117110136283283)) (lf 12819226791) (lf 6375989319) (lf 7584211051)) (node (node (lf 981871590655615122) (lf 1187845) (lf 981871590655615122) (lf 981871590655615122)) (lf 136351858458776) (lf 1540282755446358086) (lf 2039929)) (node (node (lf 11208532131) (lf 11274616849) (lf 11208532131) (lf 11208532131)) (lf 4228358193) (lf 122610245099727) (lf 3178765)))) (node (node (node (node (lf 1597573) (lf 3277079) (lf 1597573) (lf 1597573)) (node (lf 99517413499043) (lf 16107044881) (lf 99517413499043) (lf 99517413499043)) (lf 111063963566275) (lf 123710025113761)) (node (node (lf 1433759) (lf 3178821) (lf 1433759) (lf 1433759)) (node (lf 1053937981860438178) (lf 125358553464916) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8560226109437932765320) (lf 59930565173291)) (node (node (lf 118207768879251) (lf 3506539) (lf 118207768879251) (lf 118207768879251)) (lf 1080961228892078224) (lf 62128917192777) (lf 140203773485263)) (node (node (lf 2214846487) (lf 15033475168) (lf 2214846487) (lf 2214846487)) (lf 4094124085) (lf 136903762026697) (lf 7248511036))) (node (node (node (lf 1613957) (lf 3244321) (lf 1613957) (lf 1613957)) (node (lf 3154452519) (lf 131951596797976) (lf 3154452519) (lf 3154452519)) (lf 117111747289283) (lf 7181459523)) (node (node (lf 3422724115) (lf 3293515) (lf 3422724115) (lf 3422724115)) (node (lf 11611234469) (lf 16644784248) (lf 11611234469) (lf 11611234469)) (lf 981897982156300482) (lf 7584194667)) (node (node (lf 88520954929301) (lf 3391859) (lf 88520954929301) (lf 88520954929301)) (lf 1387141674136125460) (lf 5839167571) (lf 132507192107241)) (node (node (lf 14966579355) (lf 11274616839) (lf 14966579355) (lf 14966579355)) (lf 103916399665309) (lf 122060489179290) (lf 140203773386943))) (node (node (node (lf 6198790635083801870468) (lf 3309867) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1333091880732491784) (lf 109963242962996) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 5302198343) (lf 129757943210180)) (node (node (lf 29139004497941) (lf 3473751) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243499) (lf 139654620758136) (lf 4228243499) (lf 4228243499)) (lf 14027432133) (lf 132507057873101)) (node (node (lf 1270031589472165906) (lf 3359103) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 1396149972701069334) (lf 119311307415701) (lf 8892402629997261095088)) (node (node (lf 725166411895472272) (lf 15301640199) (lf 725166411895472272) (lf 725166411895472272)) (lf 4228341791) (lf 69825364418591) (lf 3285391))) (node (node (node (lf 1679533) (lf 3506487) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123400) (lf 128655343566906) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1477224663142154308) (lf 132506789388457)) (node (node (lf 117110136348821) (lf 3375461) (lf 117110136348821) (lf 117110136348821)) (lf 1450033) (lf 14966989007) (lf 7584210991)) (node (node (lf 6241361947) (lf 10201636888) (lf 6241361947) (lf 6241361947)) (lf 34638710399019) (lf 12617996332616565440534) (lf 3080313)) (node (node (lf 1351717) (lf 12482723857) (lf 1351717) (lf 1351717)) (lf 175926021685296) (lf 140202699612319) (lf 3293453)))) (node (node (node (node (lf 1335443) (lf 3473689) (lf 1335443) (lf 1335443)) (node (lf 125905692598437) (lf 17046683665) (lf 125905692598437) (lf 125905692598437)) (lf 46734412128323) (lf 1013431976446263456)) (node (node (lf 1187857) (lf 3162439) (lf 1187857) (lf 1187857)) (node (lf 1417261) (lf 139652204838996) (lf 1417261) (lf 1417261)) (lf 1663051) (lf 13355929156955920744490)) (node (node (lf 963853893275631750) (lf 3162479) (lf 963853893275631750) (lf 963853893275631750)) (lf 3557187603) (lf 132505178595533) (lf 1080995317913600174)) (node (node (lf 4228112411) (lf 15704563818) (lf 4228112411) (lf 4228112411)) (lf 33539064504349) (lf 123709622395033) (lf 210015244632126))) (node (node (node (lf 319495) (lf 3227941) (lf 319495) (lf 319495)) (node (lf 385063) (lf 102265856147496) (lf 385063) (lf 385063)) (lf 125907840344261) (lf 59930162520101)) (node (node (lf 5570224147) (lf 3342673) (lf 5570224147) (lf 5570224147)) (node (lf 12685025453) (lf 131956428636256) (lf 12685025453) (lf 12685025453)) (lf 5167996997) (lf 59930565189677)) (node (node (lf 101715631349909) (lf 3539315) (lf 101715631349909) (lf 101715631349909)) (lf 103916265447573) (lf 5839151123) (lf 141303419363537)) (node (node (lf 8191210140627843104918) (lf 12482723847) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103915929829532) (lf 6510321741) (lf 141304358904033))) (node (node (node (lf 368657) (lf 3244337) (lf 368657) (lf 368657)) (node (lf 101716168335497) (lf 123157382692916) (lf 101716168335497) (lf 101716168335497)) (lf 5839118407) (lf 1062977070777794724)) (node (node (lf 83417800140907063963435012) (lf 3342685) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7449600047) (lf 1695823) (lf 132507057823949)) (node (node (lf 120407194837147) (lf 3473791) (lf 120407194837147) (lf 120407194837147)) (lf 170428463366166) (lf 118761551593620) (lf 811091)) (node (node (lf 2617548835) (lf 16107044871) (lf 2617548835) (lf 2617548835)) (lf 8523341871) (lf 12913288357382309134366) (lf 3449251))) (node (node (node (lf 647185) (lf 3440955) (lf 647185) (lf 647185)) (node (lf 10994520702001000833058) (lf 116561655005256) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1477224663142137864) (lf 136905372803273)) (node (node (lf 7822230220957885309060) (lf 3506533) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3288703017) (lf 16040714443) (lf 7449960527)) (node (node (lf 4093878293) (lf 12080685108) (lf 4093878293) (lf 4093878293)) (lf 11584834534455803985946) (lf 123709622509781) (lf 17249018041)) (node (node (lf 55528357404707) (lf 14227767313) (lf 55528357404707) (lf 55528357404707)) (lf 175925887369248) (lf 1843297) (lf 3244303))))) (node (node (node (node (node (lf 155655) (lf 3178773) (lf 155655) (lf 155655)) (node (lf 55528894341157) (lf 1786001) (lf 55528894341157) (lf 55528894341157)) (lf 6644342851) (lf 1585320401457348640)) (node (node (lf 9961593105864873607174) (lf 3440961) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204227498147) (lf 128656283091016) (lf 129204227498147) (lf 129204227498147)) (lf 114912455598217) (lf 1117024664621449384)) (node (node (lf 47830836387863) (lf 3457383) (lf 47830836387863) (lf 47830836387863)) (lf 97318524526761) (lf 1712209) (lf 8523735087)) (node (node (lf 12684861595) (lf 14227767301) (lf 12684861595) (lf 12684861595)) (lf 105015911211163) (lf 136904298930391) (lf 136904835801273))) (node (node (node (lf 73733) (lf 3244315) (lf 73733) (lf 73733)) (node (lf 8412526037914533249156) (lf 109961363914776) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 55531042086981) (lf 827491)) (node (node (lf 1187977) (lf 3424585) (lf 1187977) (lf 1187977)) (node (lf 3288703013) (lf 131955757547606) (lf 3288703013) (lf 3288703013)) (lf 120410416455883) (lf 130857723322570)) (node (node (lf 13745439023113) (lf 3408241) (lf 13745439023113) (lf 13745439023113)) (lf 3959840787) (lf 132505178579145) (lf 62129856946225)) (node (node (lf 86441664369572614550798358) (lf 17046683653) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4094074909) (lf 9150593986187843141784) (lf 17249067247))) (node (node (node (lf 1630343) (lf 3424553) (lf 1630343) (lf 1630343)) (node (lf 1384489) (lf 123156577386536) (lf 1384489) (lf 1384489)) (lf 8412670170696942895236) (lf 1603336999258325028)) (node (node (lf 10403111059) (lf 3391829) (lf 10403111059) (lf 10403111059)) (node (lf 8707709976289488486564) (lf 136354743648356) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7315529805) (lf 62129722662957)) (node (node (lf 6789122479188201341064) (lf 3449251) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101167217803412) (lf 46734814781461) (lf 141303419347121)) (node (node (lf 2214830105) (lf 14228185172) (lf 2214830105) (lf 2214830105)) (lf 8523341883) (lf 1826911) (lf 141303889133792))) (node (node (node (lf 1286289) (lf 3473717) (lf 1286289) (lf 1286289)) (node (lf 101716705222793) (lf 139650057355316) (lf 101716705222793) (lf 101716705222793)) (lf 963880284776317062) (lf 196819964149830)) (node (node (lf 117108257235091) (lf 3318163) (lf 117108257235091) (lf 117108257235091)) (lf 11745452199) (lf 5302214727) (lf 1067481769849749676)) (node (node (lf 120409073901723) (lf 1089543) (lf 120409073901723) (lf 120409073901723)) (lf 136901614182553) (lf 52232641470487) (lf 2040023)) (node (node (lf 3422871587) (lf 17046757502) (lf 3422871587) (lf 3422871587)) (lf 139650796044462) (lf 140202833862871) (lf 3178761)))) (node (node (node (node (lf 9518817198302440767492) (lf 3162391) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 95119098552483) (lf 15302008932) (lf 95119098552483) (lf 95119098552483)) (lf 13356277955) (lf 123710025179345)) (node (node (lf 1302663) (lf 3359043) (lf 1302663) (lf 1302663)) (node (lf 129205167055019) (lf 117661971955796) (lf 129205167055019) (lf 129205167055019)) (lf 128107668971721) (lf 1925227)) (node (node (lf 5838725143) (lf 3391851) (lf 5838725143) (lf 5838725143)) (lf 797232803100295312) (lf 53331750395977) (lf 132507192090799)) (node (node (lf 846764701413228692) (lf 1785861) (lf 846764701413228692) (lf 846764701413228692)) (lf 103366643761306) (lf 123709622493385) (lf 884796))) (node (node (node (lf 1122437) (lf 3522847) (lf 1122437) (lf 1122437)) (node (lf 2751782947) (lf 123155503644696) (lf 2751782947) (lf 2751782947)) (lf 112713432342723) (lf 876643)) (node (node (lf 1204243) (lf 3162443) (lf 1204243) (lf 1204243)) (node (lf 7315234853) (lf 15302606948) (lf 7315234853) (lf 7315234853)) (lf 120410416439491) (lf 130857655943338)) (node (node (lf 1261021641035644936) (lf 3506545) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 29140480991253) (lf 8855378520966094717072) (lf 13577312605488510795824)) (node (node (lf 14966595743) (lf 1187975) (lf 14966595743) (lf 14966595743)) (lf 4094074925) (lf 14899962010) (lf 17114718431))) (node (node (node (lf 79791760533807327459983364) (lf 3195179) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1333091880732508196) (lf 136350717116456) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 47833655337027) (lf 130307766132901)) (node (node (lf 46730922074131) (lf 3359063) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228259887) (lf 139653681234026) (lf 4228259887) (lf 4228259887)) (lf 14027432139) (lf 7315693613)) (node (node (lf 7969822190145161576584) (lf 3187075) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4228276247) (lf 1531270608053633044) (lf 141303419117745)) (node (node (lf 123705863954589) (lf 1785991) (lf 123705863954589) (lf 123705863954589)) (lf 8523341871) (lf 69825498701903) (lf 3219847))) (node (node (node (lf 1417349) (lf 3408183) (lf 1417349) (lf 1417349)) (node (lf 8560118009301034123428) (lf 14631256122) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 44535120453701) (lf 1612349146315407398)) (node (node (lf 99516339658901) (lf 3440993) (lf 99516339658901) (lf 99516339658901)) (lf 16040452263) (lf 7449731143) (lf 69826572574827)) (node (node (lf 1286173) (lf 1089553) (lf 1286173) (lf 1286173)) (lf 136351858360472) (lf 1540282755446358038) (lf 3080313)) (node (node (lf 11476967587) (lf 11275477032) (lf 11476967587) (lf 11476967587)) (lf 4228358177) (lf 140202699612375) (lf 3195149)))) (node (node (node (node (lf 1204359) (lf 3375385) (lf 1204359) (lf 1204359)) (node (lf 125905692565667) (lf 16107315312) (lf 125905692565667) (lf 125905692565667)) (lf 1613893) (lf 141302345490593)) (node (node (lf 1695903) (lf 3195205) (lf 1695903) (lf 1695903)) (node (lf 1053944579064430763) (lf 128657088397396) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 8560262138234951729288) (lf 61030076801067)) (node (node (lf 118208171548823) (lf 3195245) (lf 118208171548823) (lf 118208171548823)) (lf 434227) (lf 101553310987325458780586000) (lf 140203773485231)) (node (node (lf 4228128799) (lf 15301640197) (lf 4228128799) (lf 4228128799)) (lf 4094124077) (lf 119311307448473) (lf 2089087))) (node (node (node (lf 1105927) (lf 3277089) (lf 1105927) (lf 1105927)) (node (lf 335911) (lf 136349643374616) (lf 335911) (lf 335911)) (lf 125907840311491) (lf 7181459491)) (node (node (lf 5570207763) (lf 3342667) (lf 5570207763) (lf 5570207763)) (node (lf 12684992683) (lf 17047437438) (lf 12684992683) (lf 12684992683)) (lf 1053955576194228418) (lf 62129722712141)) (node (node (lf 119307280507017) (lf 3424627) (lf 119307280507017) (lf 119307280507017)) (lf 1387137825643986964) (lf 5704933443) (lf 141303419363561)) (node (node (lf 12819095703) (lf 11275395112) (lf 12819095703) (lf 12819095703)) (lf 103916332548268) (lf 53332555767885) (lf 1153061708313116862))) (node (node (node (lf 7379382255801213173892) (lf 3326251) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447402149) (lf 116560312827956) (lf 128104447402149) (lf 128104447402149)) (lf 5839069255) (lf 129757943210148)) (node (node (lf 46731190542357) (lf 3490135) (lf 46731190542357) (lf 46731190542357)) (lf 7449468971) (lf 15906513101) (lf 132507057873069)) (node (node (lf 1270046982769180699) (lf 3383707) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 170428463464486) (lf 14497259716) (lf 9445818464107209818288)) (node (node (lf 1008894837821505680) (lf 15301927012) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 8523341883) (lf 12913153249393488019486) (lf 3326211))) (node (node (node (lf 918828892453732484) (lf 3522871) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034107016) (lf 131953878499386) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12101424440460528091144) (lf 136904835899593)) (node (node (lf 6641530511650192507012) (lf 3391845) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 62125695688749) (lf 16040730831) (lf 69826572574799)) (node (node (lf 2214830101) (lf 11274616837) (lf 2214830101) (lf 2214830101)) (lf 94902964506261946789871642) (lf 14967054551) (lf 3080313)) (node (node (lf 29139809902627) (lf 12483436602) (lf 29139809902627) (lf 29139809902627)) (lf 175926021685280) (lf 8265145767599913156766) (lf 3326221)))) (node (node (node (node (lf 1597587) (lf 3490073) (lf 1597587) (lf 1597587)) (node (lf 125906229469349) (lf 17046839422) (lf 125906229469349) (lf 125906229469349)) (lf 55531042021443) (lf 1153045214564909216)) (node (node (lf 139273) (lf 3211591) (lf 139273) (lf 139273)) (node (lf 3288703019) (lf 14631485526) (lf 3288703019) (lf 3288703019)) (lf 58829174300739) (lf 13355938164155175485482)) (node (node (lf 963857191877664902) (lf 3211631) (lf 963857191877664902) (lf 963857191877664902)) (lf 483379) (lf 123709085573321) (lf 1144046262788145326)) (node (node (lf 6375596059) (lf 16107044869) (lf 6375596059) (lf 6375596059)) (lf 4094124085) (lf 136904298930329) (lf 210015244501054))) (node (node (node (lf 581639) (lf 3309861) (lf 581639) (lf 581639)) (node (lf 96218610196643) (lf 109962437656616) (lf 96218610196643) (lf 96218610196643)) (lf 125908377215173) (lf 55531981545509)) (node (node (lf 5570256915) (lf 3162451) (lf 5570256915) (lf 5570256915)) (node (lf 15906250925) (lf 136354475212896) (lf 15906250925) (lf 15906250925)) (lf 6241755211) (lf 7315742797)) (node (node (lf 101715094446217) (lf 3252619) (lf 101715094446217) (lf 101715094446217)) (lf 101716973625493) (lf 12470386349580669698066) (lf 141303419347177)) (node (node (lf 1318945) (lf 12483354682) (lf 1318945) (lf 1318945)) (lf 1564735) (lf 6510321693) (lf 141303956250849))) (node (node (node (lf 630801) (lf 3309873) (lf 630801) (lf 630801)) (node (lf 128105521160359) (lf 125356405981236) (lf 128105521160359) (lf 128105521160359)) (lf 98530627489893313900199942) (lf 7449894983)) (node (node (lf 83418980732527781374738436) (lf 3162463) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11879702699) (lf 5436465227) (lf 132507057823917)) (node (node (lf 102814874558611) (lf 3506559) (lf 102814874558611) (lf 102814874558611)) (lf 1396149972701069334) (lf 14295793812) (lf 811059)) (node (node (lf 2885984291) (lf 16107233392) (lf 2885984291) (lf 2885984291)) (lf 8523341855) (lf 123710025195735) (lf 3482023))) (node (node (node (lf 647175) (lf 3522875) (lf 647175) (lf 647175)) (node (lf 10994736874783114616866) (lf 117661166649416) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 128106595147973) (lf 136905372803241)) (node (node (lf 1237015) (lf 3539301) (lf 1237015) (lf 1237015)) (lf 62125695672361) (lf 14966972615) (lf 7449960495)) (node (node (lf 6241361941) (lf 12482723845) (lf 6241361941) (lf 6241361941)) (lf 11584825526706189451290) (lf 119311441764553) (lf 16712016089)) (node (node (lf 55528894275619) (lf 14228267092) (lf 55528894275619) (lf 55528894275619)) (lf 1597507) (lf 53332690051153) (lf 3260687))))) (node (node (node (node (node (lf 286727) (lf 3195157) (lf 286727) (lf 286727)) (node (lf 88253503491431971867082756) (lf 15033171985) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 5033746499) (lf 12986944728738600452128)) (node (node (lf 1302673) (lf 3473729) (lf 1302673) (lf 1302673)) (node (lf 129205167038635) (lf 131954818023496) (lf 129205167038635) (lf 129205167038635)) (lf 128107668906181) (lf 1080992018976014504)) (node (node (lf 5838675991) (lf 3506535) (lf 5838675991) (lf 5838675991)) (lf 132503030849709) (lf 53331750412361) (lf 110621361578709332567638062)) (node (node (lf 10805813397) (lf 14228168788) (lf 10805813397) (lf 10805813397)) (lf 104466222637226) (lf 123709622509721) (lf 1153058409375531192))) (node (node (node (lf 172037) (lf 3277083) (lf 172037) (lf 172037)) (node (lf 8412526040113556504708) (lf 116558433779736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 97926090784102505085681668) (lf 7181475939)) (node (node (lf 1319057) (lf 3457353) (lf 1319057) (lf 1319057)) (node (lf 4094042157) (lf 136353804124246) (lf 4094042157) (lf 4094042157)) (lf 120410282221763) (lf 130857723322538)) (node (node (lf 18143619768329) (lf 3441009) (lf 18143619768329) (lf 18143619768329)) (lf 1482805) (lf 132506252353741) (lf 62129722499121)) (node (node (lf 10805829787) (lf 17046741118) (lf 10805829787) (lf 10805829787)) (lf 499765) (lf 9150593986187708924056) (lf 17249067231))) (node (node (node (lf 1122313) (lf 3457321) (lf 1122313) (lf 1122313)) (node (lf 26940786663461) (lf 125355600674856) (lf 26940786663461) (lf 26940786663461)) (lf 8412670172895966150788) (lf 13134568224772871192612)) (node (node (lf 84672462880915) (lf 3424597) (lf 84672462880915) (lf 84672462880915)) (node (lf 1433647) (lf 139653278580836) (lf 1433647) (lf 1433647)) (lf 6241755205) (lf 7584194637)) (node (node (lf 7969714099905612644488) (lf 3473785) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103366241058964) (lf 51132995510293) (lf 141303419314385)) (node (node (lf 6509830173) (lf 14362001415) (lf 6509830173) (lf 6509830173)) (lf 516143) (lf 53332690001999) (lf 3162371))) (node (node (node (lf 1417361) (lf 3506485) (lf 1417361) (lf 1417361)) (node (lf 128105521225897) (lf 109963645616186) (lf 128105521225897) (lf 128105521225897)) (lf 963883583378350214) (lf 196819964149798)) (node (node (lf 99516339626131) (lf 3342687) (lf 99516339626131) (lf 99516339626131)) (lf 12819226795) (lf 6375989323) (lf 1080994217999302828)) (node (node (lf 120409073868947) (lf 1106053) (lf 120409073868947) (lf 120409073868947)) (lf 101716906541208) (lf 47834326425623) (lf 2089175)) (node (node (lf 3422904355) (lf 10200743953) (lf 3422904355) (lf 3422904355)) (lf 139650796044446) (lf 140202833862863) (lf 3211529)))) (node (node (node (node (lf 1204357) (lf 3211543) (lf 1204357) (lf 1204357)) (node (lf 99517145063587) (lf 15704342545) (lf 99517145063587) (lf 99517145063587)) (lf 13624713411) (lf 141302345490649)) (node (node (lf 1433735) (lf 3391811) (lf 1433735) (lf 1433735)) (node (lf 129205167022243) (lf 14631469140) (lf 129205167022243) (lf 129205167022243)) (lf 8560262142083443769540) (lf 61030211084387)) (node (node (lf 84023517438318590189256710) (lf 3441003) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1080961229026328720) (lf 62127843418185) (lf 140203907735759)) (node (node (lf 1302559) (lf 1785989) (lf 1302559) (lf 1302559)) (lf 104466155389082) (lf 136904298930389) (lf 753724))) (node (node (node (lf 1220741) (lf 3178785) (lf 1220741) (lf 1220741)) (node (lf 2751782947) (lf 125354526933016) (lf 2751782947) (lf 2751782947)) (lf 117111478853827) (lf 811075)) (node (node (lf 1543675923) (lf 3195211) (lf 1543675923) (lf 1543675923)) (node (lf 7315365933) (lf 15705260138) (lf 7315365933) (lf 7315365933)) (lf 129207314800843) (lf 1941613)) (node (node (lf 1261025489527685128) (lf 3539313) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 33538661720085) (lf 8855446076609906966672) (lf 1657386792661942320)) (node (node (lf 10671579287) (lf 10200743943) (lf 10671579287) (lf 10671579287)) (lf 4094074909) (lf 122060489179290) (lf 17114718399))) (node (node (node (lf 79791760605864921497911300) (lf 3244331) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1333088032240467976) (lf 139649252048936) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 4899528771) (lf 128108474179749)) (node (node (lf 46731190509587) (lf 3408215) (lf 46731190509587) (lf 46731190509587)) (node (lf 7449485359) (lf 136355548954736) (lf 7449485359) (lf 7449485359)) (lf 13758980293) (lf 110016382146554406048989228)) (node (node (lf 7969822190145161560200) (lf 3219847) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3422871575) (lf 12544200348022960848916) (lf 9445818464107210014928)) (node (node (lf 123705863954585) (lf 15033171975) (lf 123705863954585) (lf 123705863954585)) (lf 8523341855) (lf 69825498701855) (lf 3227907))) (node (node (node (lf 1417373) (lf 3424567) (lf 1417373) (lf 1417373)) (node (lf 8560081976655523119240) (lf 123157785346106) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 40136939708425) (lf 136905372803301)) (node (node (lf 117108525703317) (lf 3490145) (lf 117108525703317) (lf 117108525703317)) (lf 16040583343) (lf 7449862223) (lf 8523751535)) (node (node (lf 2214830107) (lf 1187973) (lf 2214830107) (lf 2214830107)) (lf 1531963) (lf 1540278906820018198) (lf 3080313)) (node (node (lf 11476983971) (lf 12080021521) (lf 11476983971) (lf 11476983971)) (lf 4228259873) (lf 122610245099679) (lf 3244301)))) (node (node (node (node (lf 1335431) (lf 3408153) (lf 1335431) (lf 1335431)) (node (lf 125906229436579) (lf 16643981329) (lf 125906229436579) (lf 125906229436579)) (lf 46734143692867) (lf 141302345375905)) (node (node (lf 1695919) (lf 3227973) (lf 1695919) (lf 1695919)) (node (lf 1053944578930204834) (lf 131955623329876) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 8560262142083443769480) (lf 13355938164705535475786)) (node (node (lf 118208171532435) (lf 3309933) (lf 118208171532435) (lf 118208171532435)) (lf 3959857203) (lf 101553901283135817486237712) (lf 1144046262788374734)) (node (node (lf 6375612447) (lf 15301910628) (lf 6375612447) (lf 6375612447)) (lf 499771) (lf 136903762026649) (lf 69826438225983))) (node (node (node (lf 73735) (lf 3178789) (lf 73735) (lf 73735)) (node (lf 3154436131) (lf 139648178307096) (lf 3154436131) (lf 3154436131)) (lf 125908377182403) (lf 1876069)) (node (node (lf 1812127763) (lf 3178833) (lf 1812127763) (lf 1812127763)) (node (lf 15906218155) (lf 125359358771296) (lf 15906218155) (lf 15906218155)) (lf 1679437) (lf 7315742821)) (node (node (lf 119309428007063) (lf 3473779) (lf 119309428007063) (lf 119309428007063)) (lf 11363464594523139899412) (lf 5704933395) (lf 132507192074449)) (node (node (lf 14966579351) (lf 12080021511) (lf 14966579351) (lf 14966579351)) (lf 103916332548252) (lf 6510321749) (lf 141304358969585))) (node (node (node (lf 7379454313395251101828) (lf 3178801) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716705222823) (lf 117659824472116) (lf 101716705222823) (lf 101716705222823)) (lf 5302181955) (lf 127558718357668)) (node (node (lf 46732801155093) (lf 3539287) (lf 46732801155093) (lf 46732801155093)) (lf 4228243495) (lf 15906480325) (lf 130307900350669)) (node (node (lf 1270046982634954770) (lf 3408255) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 170428463464470) (lf 118761551593620) (lf 9445818464106941382832)) (node (node (lf 1008894837821472912) (lf 15704342535) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 69823216705583) (lf 12913288357932668928030) (lf 3350935))) (node (node (node (lf 253969) (lf 3359035) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 136351925076026) (lf 1400875) (lf 1400875)) (lf 1477220814650114056) (lf 136904835899561)) (node (node (lf 7822122132367603810436) (lf 3424613) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3288719401) (lf 13893198023) (lf 69826572574767)) (node (node (lf 4093911069) (lf 11275378728) (lf 4093911069) (lf 4093911069)) (lf 11584834534455804051498) (lf 14967038103) (lf 17249018089)) (node (node (lf 55528088969251) (lf 13422362641) (lf 55528088969251) (lf 55528088969251)) (lf 1441185969645944864) (lf 9371954918370892693662) (lf 3162383)))) (node (node (node (node (lf 1597603) (lf 3522841) (lf 1597603) (lf 1597603)) (node (lf 125906229502117) (lf 92369177608216) (lf 125906229502117) (lf 125906229502117)) (lf 46734412161093) (lf 1153045214564843680)) (node (node (lf 270353) (lf 3227975) (lf 270353) (lf 270353)) (node (lf 3020251173) (lf 123159664394326) (lf 3020251173) (lf 3020251173)) (lf 1486230763086635074) (lf 131407546245323)) (node (node (lf 963857191810515078) (lf 3244399) (lf 963857191810515078) (lf 963857191810515078)) (lf 417827) (lf 132505178595529) (lf 1144045712696787118)) (node (node (lf 4228112407) (lf 16107217008) (lf 4228112407) (lf 4228112407)) (lf 4094124077) (lf 136903761928345) (lf 1720444884026638398))) (node (node (node (lf 1122439) (lf 3326245) (lf 1122439) (lf 1122439)) (node (lf 92370185240710) (lf 116559507521576) (lf 92370185240710) (lf 92370185240710)) (lf 125908377247941) (lf 59930162274341)) (node (node (lf 82814444134824463330082835) (lf 3227987) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12684992677) (lf 139653010145376) (lf 12684992677) (lf 12684992677)) (lf 7315497035) (lf 7315742765)) (node (node (lf 119307280490633) (lf 3375481) (lf 119307280490633) (lf 119307280490633)) (lf 103915996881045) (lf 1744981) (lf 132507057856721)) (node (node (lf 2214846489) (lf 13422362631) (lf 2214846489) (lf 2214846489)) (lf 516155) (lf 6241820749) (lf 141304291852528))) (node (node (node (lf 368669) (lf 3375413) (lf 368669) (lf 368669)) (node (lf 128104447402121) (lf 128654940913716) (lf 128104447402121) (lf 128104447402121)) (lf 113812943986883) (lf 7449894951)) (node (node (lf 83418980840616371454885892) (lf 3211615) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11879702695) (lf 5436465223) (lf 1080994218402152652)) (node (node (lf 120407060603027) (lf 3539327) (lf 120407060603027) (lf 120407060603027)) (lf 101716973658265) (lf 118761551593620) (lf 679987)) (node (node (lf 3422855203) (lf 16643981319) (lf 3422855203) (lf 3422855203)) (lf 140200551866543) (lf 123710025195727) (lf 3514795))) (node (node (node (lf 385055) (lf 3350935) (lf 385055) (lf 385055)) (node (lf 102816082665643) (lf 14631370824) (lf 102816082665643) (lf 102816082665643)) (lf 128107132035271) (lf 132506789159081)) (node (node (lf 1677910035) (lf 3359079) (lf 1677910035) (lf 1677910035)) (lf 7583703085) (lf 16040714439) (lf 69826438324303)) (node (node (lf 6241624093) (lf 12483338298) (lf 6241624093) (lf 6241624093)) (lf 11584834533905444192282) (lf 136903762043093) (lf 16712016057)) (node (node (lf 29140078370853) (lf 14362001425) (lf 29140078370853) (lf 29140078370853)) (lf 4765294659) (lf 53332690051105) (lf 3293455))))) (node (node (node (node (node (lf 286739) (lf 3227925) (lf 286739) (lf 286739)) (node (lf 88255274378863047984037892) (lf 15033573472) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 5570617411) (lf 1585320401457250336)) (node (node (lf 1433745) (lf 3522881) (lf 1433745) (lf 1433745)) (node (lf 102816082649251) (lf 136352864600136) (lf 102816082649251) (lf 102816082649251)) (lf 119310502109321) (lf 1117020815994978472)) (node (node (lf 47830836371475) (lf 3539303) (lf 47830836371475) (lf 47830836371475)) (lf 132503030849705) (lf 62127843434569) (lf 140203907735787)) (node (node (lf 12684894365) (lf 14362001413) (lf 12684894365) (lf 12684894365)) (lf 104466222637210) (lf 136903762043081) (lf 7315628093))) (node (node (node (lf 303109) (lf 3408159) (lf 303109) (lf 303109)) (node (lf 8412526040113757855876) (lf 117657945423896) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 97926681079912863791333380) (lf 6778806339)) (node (node (lf 1450129) (lf 3490121) (lf 1450129) (lf 1450129)) (node (lf 7315267629) (lf 139652339056726) (lf 7315267629) (lf 7315267629)) (lf 129206375243971) (lf 1071986469458493610)) (node (node (lf 10330320810210796666888) (lf 3457393) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 33538661834789) (lf 132506252353737) (lf 1657386792662171728)) (node (node (lf 10805829783) (lf 1187847) (lf 10805829783) (lf 10805829783)) (lf 499757) (lf 122610245001371) (lf 17249067199))) (node (node (node (lf 40134926082057) (lf 3522857) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663433) (lf 128654135607336) (lf 26940786663433) (lf 26940786663433)) (lf 8412670172896167501956) (lf 1603340847750348836)) (node (node (lf 1220629) (lf 3473749) (lf 1220629) (lf 1220629)) (node (lf 3288719403) (lf 131957099724906) (lf 3288719403) (lf 3288719403)) (lf 7315497029) (lf 7584194605)) (node (node (lf 7969822190145161576596) (lf 3506553) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 846777897163456660) (lf 1531274456545771588) (lf 141303419314353)) (node (node (lf 6509830169) (lf 14362402902) (lf 6509830169) (lf 6509830169)) (lf 516127) (lf 69825498701911) (lf 3187075))) (node (node (node (lf 1679505) (lf 3522869) (lf 1679505) (lf 1679505)) (node (lf 128105521160329) (lf 116560715481146) (lf 128105521160329) (lf 128105521160329)) (lf 963883583311200390) (lf 196819158614054)) (node (node (lf 117108525670547) (lf 3375457) (lf 117108525670547) (lf 117108525670547)) (lf 16040452267) (lf 7449731147) (lf 1957999)) (node (node (lf 837756402579759250) (lf 139269) (lf 837756402579759250) (lf 837756402579759250)) (lf 136351858458792) (lf 52232641372183) (lf 17047683286)) (node (node (lf 6644129827) (lf 10201735192) (lf 6644129827) (lf 6644129827)) (lf 139650795946142) (lf 140202833862815) (lf 3227913)))) (node (node (node (node (lf 1335429) (lf 3227927) (lf 1335429) (lf 1335429)) (node (lf 125905424130211) (lf 15704662122) (lf 125905424130211) (lf 125905424130211)) (lf 13624729795) (lf 141302345490641)) (node (node (lf 1695879) (lf 3490115) (lf 1695879) (lf 1695879)) (node (lf 837765199746654370) (lf 123159530176596) (lf 837765199746654370) (lf 837765199746654370)) (lf 7969930299079227113608) (lf 61030211084331)) (node (node (lf 87421443301523) (lf 3457387) (lf 87421443301523) (lf 87421443301523)) (lf 1080961229026295952) (lf 62128917192781) (lf 140203907735727)) (node (node (lf 2214846491) (lf 15033171973) (lf 2214846491) (lf 2214846491)) (lf 1548349) (lf 123709622493337) (lf 7248511036))) (node (node (node (lf 1351813) (lf 3211553) (lf 1351813) (lf 1351813)) (node (lf 3154452519) (lf 128653061865496) (lf 3154452519) (lf 3154452519)) (lf 125907571876035) (lf 811043)) (node (node (lf 1812111379) (lf 3244363) (lf 1812111379) (lf 1812111379)) (node (lf 11879686315) (lf 16107913328) (lf 11879686315) (lf 11879686315)) (lf 129207314768067) (lf 62129722712165)) (node (node (lf 1261025489527668744) (lf 3359091) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1387141674136125476) (lf 8855446076609906933904) (lf 1657386792527724592)) (node (node (lf 12819095707) (lf 10201653272) (lf 12819095707) (lf 12819095707)) (lf 103916399665325) (lf 14698496154) (lf 17114587327))) (node (node (node (lf 110512261243017) (lf 3260715) (lf 110512261243017) (lf 110512261243017)) (node (lf 1333091880732508168) (lf 102266661453876) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 47834058006599) (lf 130307497435301)) (node (node (lf 46732801122323) (lf 3424599) (lf 46732801122323) (lf 46732801122323)) (node (lf 3154468903) (lf 139654083887216) (lf 3154468903) (lf 3154468903)) (lf 15906480331) (lf 132507057873125)) (node (node (lf 1269787) (lf 3416479) (lf 1269787) (lf 1269787)) (lf 4228177943) (lf 1531274456545656852) (lf 9445818464107210014896)) (node (node (lf 123705863938201) (lf 15033491552) (lf 123705863938201) (lf 123705863938201)) (lf 4228341807) (lf 69825364418639) (lf 3260675))) (node (node (node (lf 1679517) (lf 3473719) (lf 1679517) (lf 1679517)) (node (lf 8560118005452542083208) (lf 125356808634426) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 44535120453641) (lf 132506789388489)) (node (node (lf 117110136316053) (lf 3514795) (lf 117110136316053) (lf 117110136316053)) (lf 8781505959783715651750) (lf 14027448523) (lf 7584211023)) (node (node (lf 4093878299) (lf 10200743941) (lf 4093878299) (lf 4093878299)) (lf 34638710399027) (lf 1540282755446259734) (lf 3080313)) (node (node (lf 93469629776035) (lf 12080783412) (lf 93469629776035) (lf 93469629776035)) (lf 4094042145) (lf 140202699612367) (lf 3260685)))) (node (node (node (node (lf 1597575) (lf 3424537) (lf 1597575) (lf 1597575)) (node (lf 99517413531813) (lf 16644186232) (lf 99517413531813) (lf 99517413531813)) (lf 55530236715075) (lf 1153045214564909264)) (node (node (lf 927837191354318982) (lf 3342661) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944579064422562) (lf 136353669906516) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8560262142083443753096) (lf 13355938164705535475754)) (node (node (lf 711652314142883974) (lf 3342701) (lf 711652314142883974) (lf 711652314142883974)) (lf 3557187619) (lf 101553901350691461298487312) (lf 1144046262788374702)) (node (node (lf 2080595991) (lf 15704342533) (lf 2080595991) (lf 2080595991)) (lf 33539064504365) (lf 136904298930377) (lf 210015244632158))) (node (node (node (lf 188423) (lf 3195173) (lf 188423) (lf 188423)) (node (lf 319523) (lf 98967321215016) (lf 319523) (lf 319523)) (lf 117111747322053) (lf 59930162520133)) (node (node (lf 3422740499) (lf 3211601) (lf 3422740499) (lf 3422740499)) (node (lf 11879686309) (lf 128657893703776) (lf 11879686309) (lf 11879686309)) (lf 5436448843) (lf 59930565189709)) (node (node (lf 88520954912905) (lf 3506547) (lf 88520954912905) (lf 88520954912905)) (lf 1387141674136010772) (lf 5839151171) (lf 132507192074417)) (node (node (lf 14966841503) (lf 12080701492) (lf 14966841503) (lf 14966841503)) (lf 103916332482716) (lf 53332555767837) (lf 141304358969569))) (node (node (node (lf 237585) (lf 3211569) (lf 237585) (lf 237585)) (node (lf 128104984289447) (lf 14631206964) (lf 128104984289447) (lf 128104984289447)) (lf 5839052867) (lf 129757741613220)) (node (node (lf 46732801187861) (lf 3277149) (lf 46732801187861) (lf 46732801187861)) (lf 7449468967) (lf 1062963875027697860) (lf 130307900350637)) (node (node (lf 102815008792731) (lf 3441023) (lf 102815008792731) (lf 102815008792731)) (lf 170427658059798) (lf 14497259668) (lf 9445818463007429755056)) (node (node (lf 1335331) (lf 15704580202) (lf 1335331) (lf 1335331)) (lf 69823216705567) (lf 105785658228184424395685918) (lf 3416479))) (node (node (node (lf 385041) (lf 3391803) (lf 385041) (lf 385041)) (node (lf 58827831861283) (lf 139650460008506) (lf 58827831861283) (lf 58827831861283)) (lf 1477224663142154248) (lf 128108474212521)) (node (node (lf 7822230220957683957892) (lf 3457381) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 7583703087) (lf 14966972619) (lf 8523735147)) (node (node (lf 6241394717) (lf 12080021509) (lf 6241394717) (lf 6241394717)) (lf 11584834534455804051482) (lf 999917878962077846) (lf 17249018073)) (node (node (lf 29140078338083) (lf 13422960712) (lf 29140078338083) (lf 29140078338083)) (lf 175926021586976) (lf 9371950412022486253726) (lf 3211535)))) (node (node (node (node (lf 873787397950718084) (lf 3162395) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6641602578041397330052) (lf 98966247473176) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 55530505183301) (lf 9445746397715736690848)) (node (node (lf 401425) (lf 3375433) (lf 401425) (lf 401425)) (node (lf 4094009387) (lf 125358687682646) (lf 4094009387) (lf 4094009387)) (lf 1486246156383649867) (lf 130307900137643)) (node (node (lf 1253401) (lf 3285391) (lf 1253401) (lf 1253401)) (lf 417811) (lf 132506252353743) (lf 1974385)) (node (node (lf 6375596055) (lf 16643981317) (lf 6375596055) (lf 6375596055)) (lf 4094124061) (lf 9150593986187843240136) (lf 1720444884026638398))) (node (node (node (lf 1237127) (lf 3375401) (lf 1237127) (lf 1237127)) (node (lf 95668787273862) (lf 117659019165736) (lf 95668787273862) (lf 95668787273862)) (lf 7822338331541218279556) (lf 1603340847750594628)) (node (node (lf 10134659219) (lf 3277139) (lf 10134659219) (lf 10134659219)) (node (lf 15906218149) (lf 128658162139236) (lf 15906218149) (lf 15906218149)) (lf 5436448837) (lf 7584194661)) (node (node (lf 119309428007061) (lf 3408249) (lf 119309428007061) (lf 119309428007061)) (lf 103366442524836) (lf 51132995625029) (lf 132507057856689)) (node (node (lf 53328528793625) (lf 13422878792) (lf 53328528793625) (lf 53328528793625)) (lf 4228341807) (lf 6241820701) (lf 141304291852512))) (node (node (node (lf 630829) (lf 3391797) (lf 630829) (lf 630829)) (node (lf 101716705222821) (lf 131953475846196) (lf 101716705222821) (lf 101716705222821)) (lf 118210990497987) (lf 6644359207)) (node (node (lf 86321931657363) (lf 3244383) (lf 86321931657363) (lf 86321931657363)) (lf 12819243183) (lf 6376005711) (lf 1080994218402152620)) (node (node (lf 120409073885339) (lf 57349) (lf 120409073885339) (lf 120409073885339)) (lf 136901614280873) (lf 1761367) (lf 203416228479026)) (node (node (lf 6644080675) (lf 16644104312) (lf 6644080675) (lf 6644080675)) (lf 140200551866527) (lf 140202833862875) (lf 3547567))) (node (node (node (lf 647199) (lf 3375425) (lf 647199) (lf 647199)) (node (lf 129204361732267) (lf 123158724870216) (lf 129204361732267) (lf 129204361732267)) (lf 119311039013061) (lf 136904835670185)) (node (node (lf 47830433718291) (lf 3408231) (lf 47830433718291) (lf 47830433718291)) (lf 7583703081) (lf 16040845519) (lf 69826438324271)) (node (node (lf 10805813403) (lf 13422362629) (lf 10805813403) (lf 10805813403)) (lf 105016045559963) (lf 119311441764505) (lf 16711884985)) (node (node (lf 55528357437477) (lf 14362484822) (lf 55528357437477) (lf 55528357437477)) (lf 5033730115) (lf 53332555735073) (lf 3326223))))))
set_option maxRecDepth 524288 in
private def p2466228 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xeec1c247c78f8e2bfa625c5db140531262298568988f251c5c48548988b0e943c64c4381aa0cc2620c6b10f1130fe210863f170a151a3cec3c30f3922ae4a588aa876b1034266844487670ed403683b2987b1f844a88ae497e714945f94c3b89a613443284c39956a160c54f45878b0e29fc2c18a7a8b0f161c2cb8a9c986f019403380a90dc61d5a61ac047025d30ce553857d153130c62e18c28984f1d5c603c2e10e992e5e5cb898297d7230c2a548a5925222925d6c6ad0ca12e664cb86b513252e5e3b78baf17232dfc49f48f7871e1e32463c3c90f31217e21d85588fbb1f8446585688fb71bb45c847d7933e2eb446389770fa225bc01380250ec6261c5cb83130666217c43188650fae1f6c3ee884111ee23245f5878517ee264c33a8b9912e52e5e1b189730ec2268c11983c9172d2fae2ca8bea975b267c4638977180e309c4c787bb0f6e266c4d183c9175930be3eb885f168d309e4638977004e0094189833310ba1f844a88c2b184d30b61d283f09857171c6144c07980e267a614c3c90f352e6601380231731304e2e38be717372d3c2b448cf9286233a5ccc23304992c2e4a988ca918f301c5cd8c270fa225bc1b08c2907922c2c4c7859b184a260c5d788c1118e1f843ed895111ee30845cc4b0b97ce2c2c4a887e1184a304a614c7850ec2268c1e48b0a9737301c5cd8c278ec2268a5cdc7d112de0f245858c2513062ebc46087e112a22e6a585c5950b36260c4c78baf16162f9a612c0ef0aad308e5a188f0984319b460747d1820a1f4260fc21b0ce2194a60ec62b1833114c3314b8b804e00941898b8a97b3086c33886cf0ca5257e1ca83769037137c5ec47d19832267c08089870eca268c1e4802500461dbc4af893d128e1fec3f087dd0fa2254440d88e10f321e6c0978701038e174a46dc94b11b53016014802318092e7e0148025173d1ffe04187d50ffd306e3fd87d111c2174a60cc105180d305e1cd8376982b14443034c1391822faa608c8fd12a6227a607cbf7132530363ae854a981717fc23c4c0988161182603c763130d30162888478980705941c64c018db201ca423c7df108d2ffe38087969087250c4214bfd96e623c25fdc9510fc223c43214b87970e2d025fcc5cb0f3d2fde014802716c92fd621d865097e71b643ab4bf18dda2fbe311866297db188c3334b9b8f362e6c2e3898e97d72ebc4c14be98c461bb43324be78b8e1e6a5f2c8f310812f8e174809697c31f644754b0b961625425efcbd711012f7640d87dd128e1dba5edc5cb0c0e2f66270879697af253c42f4bd58b862f4e5b0879691e7253c4794bd1928e2f3e477881a969b2d343cc4bcd8dee19aa5e5c4370aa52f26434895310fd2f1e3ec8940903f252c40f4bc59282250c4414bc391062f063ec89410ed92efe0db83e6977b1e6c2768798904325344104bbb8d7e2cfa5dcc5c7176f1dbc5ba879a976b15a4275879697671bcc3cb4bb18fc225443cd4bad804e00941d2833710ba2eb442f4baf805200945d34bad8fc21f5c4a888810f320fc4391878a9757086c33b865297532c843324ba78a62152a5d2c3950f1921163ed8844974717a45d0c4ad0b612e7e2da854e973b170c3cb4b9b8f762e663cc86ed133520fe43487e1107d2e5e013802506260ccc1a98b8f95ea21725abc7d711fd259e5ab824c907f20fc126495f92ce257c3b7893d0fc225443cd879909da2e3a5cacaf110d12e4e595832e971f1c0c04148678fbe219a461cb8f11852e463f089510f312e3e3eb8b8d927e1dba5c5c771127e253c42f833297131f744644b878a962e1647b8929118d2e0e4778864970322845bfc94f11852df63218b7b962a218a5bcc6ed16ef1dcc3cc8b75927a2dce4a9895096db188c5b64b718ee6198c5b7cb4312792db6014802716d7190c5b4cb2d0ee12d9e228866296cb188c3214b63914a24a44a24b6195e225425afc37510eb1f8443a4b5796ae21125aec31516b7009c012833296b310ec24b48a78fba229a5abc7db16ab25143b94b538f8e207c0a84b5188b215a42768662969f233c5a6c94312ad2d2e3fc889d92762272595c7711656217a5a4c825109f247c4274b47862a0e6c1974b45862608cc199866710ba2d0e4a988fc968310843214b3f8c461902090c31312a2255c3f087d910ba21fc436833107e604841aa4b3d858e09e259dc6550ca6135436d80729673195432984d5087d2cde14686aa966b189435786969667189435a86949213254c4844b31899e0ad40394b2f899e16ba596c8f31657253c49f4b298eda2aea593c10b02122c7a592c3530cca2c8e4378b219252240a58fc23704722b7656e800a963b031c2a44b1b83e2195a58cc387036e16aa58bc1650b552c563ed88f6962704141aa4b1184660d4a587cb0b11952c363eb885f06612c2e3f088c09613195c3288675043d2c1e35286ab0582133c0394b0585d207ba581c7f70f9701843e587ea96031ba43324aff8f8a002a57ec4af0d512bee06b8af9801601843e2894b0fd12bde3b88353127a2bd64a9886895d72bac3fa4af391962bc63f08aef927a1daa576c8ab15d7252c45a4ae9895a2b9e2f785a895cb0f4c3cc4ae38d7e2b861d2878a95bf1174255841095bb020c3e4894d0fed2b6e3fb808295b324bc4a9893c95af10343514ad581de1562569c21b0ca9) (ReplayFast.packedGroup 6 0x3876060818101ed386e0f582249c33013c0a14e1783da0e1270ac9510e51384e027859d029538465a78cd49c1f013c24b4e0d85620e12705c5c717a5382611b862f0cc9381e37b879695d72bac0414e05851a0e12701c42f0ca137fe6ff86629c031afc3c54d358e4e23f669a88fc920724a437389030cd137fe3ac856c9bfb255c3cb4dfb88721942600c38d070a060c58346df8db6300236ec6dd00e21b7a44cc94b113124064a189010cc935ae18d83d306ed0f966b5885287c70f9404883e29bf3114c6fbc76b19d615ba6fac8eb0b7636966d2878c9be70f6c2e8879a9be334dc5724def8eb6366c3cc4ded8cd22d365a689009bd70b9c1484de989ba15a26f3c5110dd21ac43934de58eda2dbc3334de386860cfc0c480f49bc30e545384b39967200c432a4ddf89a614a261fc623187d377618d8ddb877a0d4a498c9310ebd376623586009baf08cc592c62b16493756107865297c701045f14dd3860e1c3c3aa4dd1805a00c42ac4dcf9396025a6e6c57d0aad2dee1008b7b1a35372e4ef809699fb1d843b28aa49917322c67e8cd496af114c3af8b570cc51fd64a587f496f72dec1974dc9881a12ca611c663184618fa6e3c75f19fa15a26e2c02d0062156a48cc94b1231370e18a832e9b83151c5c286429b7f071c1f94dbd9a7e284a6ddc6b50f1136e617f872e9ab302a4051844908a635626dbc6231aa536d611986689b6724846d8c2ff0e5936be3b08a1a9197254c465856c96b316445ac48c5928623126d6cb850c7d23d64a188f4902f250c40b4d9b9b3625626d5c763142d228e4a188a29b531d4c6d3c6e7118d36960ba86029b4718ac37b8cba9b430d144f74d9f972a0d626cec86d06a921ce44488729b372c843314d9996c611c26cbc3a50661365631186bf189d364e37386a49b2310842a74d8f8dda36363b589419282250c6c5c957118d36262888d87838e18226c2c5690cc6360e59088d09b0302a405189ab0112125424b842d08cd35fe5ba87969a0b1b9c6824d7d9a161e5a6bdc6e70f312d6633980a901462d626bcc9590e5a249e49489269aef114c2888470970719b43ab48c991922e0c1984d758842230e46185469ae7114c5f74d718dda114c6b7cb9b0f2d35b60828cd5079235ae67f8354869f0d3c3344d698eb60d4a6b3c355164e0d4a3fcc7f9010535963738d431831358e229856c9ac319c44f54d5f8dce1d4a6aec60911db23bc4764d5b810a26ac07780e9022d331e00d8165198d356624789f69aaf104c31f4d5586820d1410d836a9aa71afc31f4d31814a028c1b085951a6135463b08a169a9f1ab43294d4d87361e326a5c7ab0d45352647b83869a8f1ab43c44d45941e1c1c3a94d438e0e18ac5074d418b86340a69fc6ed0f2d34f635f87889a77188c64e4d398eb6199269bc72712a3254469ac953124134ce38d86a29a6303bc0a64d2f8dda2f4a696c6e90c56198a695c313065d338e2248ce29a53031c68e4d2781d20d12692c36b0685348e10d86889a430fac3014d1f86ce03bc1b54d1d8826156268dc201167d3466356863e9697116c5a5808297c3344c5f0876a9a2f1db450b4d1581aa0cca689c5110c013446119875f0cca2d5e5ab89309a1f0d4c686c95710db250c4364d0b92ae34264a189009a0f08041978b7b1681311e62387709a0b1bac3518a0e9a071dbc3f0c93d0fc225446144d0188a614442b488cb0fc2239c3004cff91a623bc4384ad995b2322a09ac13f026a0312497c7e1125e1d7a67ec8cd129e24c267dc53108a61084587c569161e151a67cccd712792e463b78b9119a133de0e3876f0c062f865f0894099eb08045b24cf385fe093a678c105038e15ac46587e111ce180a677c1c70c0533b62988af30ad533ae585893c99bf337c1984ce985fe1ca2673c5df0c393396298854699c71b9c3314ce1971e0d5266fcb0b10b93376375879699b71b9c3cb4cd98d6a190266bc7e111963356082856a99a72da45a04cd18a6215223f4c061093a22ac3f44ccf8a6233363af8ad995b21dc2665c6250c81332625985a8998f12cc2d84cc596560cda661cb690c81221e4ae83f30fbf1f7c4434cc18dee198a65fc5c70f2d32f62da878e997708cc3324cb9848a1ca265bc5110e4d32d6288872e9967114c3334cb18dee1992657c6e70cc932b607783449957107c31f4ca98a6e1f1a653c5c30b5132960828ca3877a0d52650c5b50f11327e209855a993b08cc3334c9b8a6614d457c47d98ee625043ec83bd11060fca35bc6250d6e108c31f4c999896187264bc12d10d321a44a98812992b1894649c6b50c7d324635a878a991f269c4b480990196034c57c4c8d871e1e2a645c31b0ebd32261e48c8786a62d344364c8587920d62641c62519031abc31f4c7f8ada11b409540d18386034409447c9929a1f2263ec1c707f131ee0e28b039606020a63cc2a918ef0a8c1f84c758eba0d5a429c1050ad91f56429849d0faa22ca639c2a905460fe2638c10506ad3046608847098df0f1c0858c6d86260d52635c69b0d2e12f424e4c698d6a2b82633c6f7118d31960e083c707ed318e50d8c618eca27fa62fc35f04e52e9e06a8ba698bb1994578caf111f9316e0e3860698b30e441f94c578fd2018262aca1b0dd6284a629cc4f13ed314629880d50a91313e210863e989b10845b4863e95ff)) (q (ReplayFast.packedGroup 6 0xa346004ebd8a1e14245814ebb94e23ae61de83769d6f11fc24287509d6b244c64889349d6704142b74eb1836205a2757c04704a13ab636f8073087a195a755c2e705d607ba754c28d1c9e1a92753ce4f0d453a9604a84f70d5626641474ea389f613dc2084ea19462379c5114e9f836a046a74ec4f10a5d3a6e27d8466996318ac6584e919d223a6656586b515893a5e5658acf1d2b1ba434a4e938362059a748cacb1d122b12747c089010a17d2746c39519213a2e49a89131d13189431f4e799cf22b1c35a8ac09d0f0f4c3cd4d3b958a34ec5264e8589fe1c6c741c0910be93a06047808b0be939fe399873b0d4539f60da811c9cf71ba455b40558146015273cc6b10d7e2afa73bc1670b5d39d60828a289ce729ac3c5839b14ad39be15786a49cdb103421889ce937f00644df4e1b9a9a1e2435f8a5a93c70e6c70049df80de059a4edc62313af08cc4e9c8890cce15962b28356939f1a8c4cc86e493971a944e3c657131b07ac4c649c384022d1a4dfc0e913770d0c1a082bd044126de0c887f4936712bc25484410aa526be1de83f0935710d44d4c4af0821266635182b50d552636158821e92fb0c6c1de823306a625b65e483f092cb2b5c21e84b10d4525860ff8b3e92a70c4c737401f933a007a4a5c9891295250e4c289429277264449d4939934224e249bc9a5126d24d64cc893492672604499493192f224c248fc971123d244e4ca891291df25d447748e392fa238a469c98d11a5025e4b68096917f25b445f48bd92d622f201ec02b007900ce4b1803290fb008443e494f805e386a4a6c2db1cd90156015805480a300ac02840538056014a025c09b0095012604d8048809b026c026404b806a012a024c0350091013601a804c812f259404b4017802e025a00ac015012d004e0098096803f276c00f494b938e007a4a1c9c3003d24ee4e7801e9273277c00f493793c6007a49ac9d7003d24ce4df801e926326dc00f491f935e007a489c9d3003d23be4d9801e91c726ec00f48d39396007a45fc9ab003d22f64d4801e811b023400f408b8116007a021c043003d0106020801e807b00f400f40338066007a43ec961003d023e047801e807f00fc00f406190fa0182005c87d001520f643e883c8107238c04148b191c622c23f7c91f0fdd1f4e48f87d28f9f247c3e748279276209a3e6c93b0f9920e649d8838901f24ec40748079276201a3f3c93b0fcd22ee4a68912915b2534456484b929a212a41bc94d106d20164a688049053252c414484992962122405c94b1015222e4a1888a817b250c05e4889929e24c2204c94f081121de4a788768ffb254c3fe41a39112068a43dc88910f52076444881c900323bc40047fb91de1fea447c8ef11a51d7e49c875e911b24dc3af488b92661d7a415c9350ebd14ee45f853a905322ec29d4827917a14ea204c88d0811200644784088ffb222c20441a39056068a3fdc82903451fce41381a2817b200405e40838ffa020a3f7c7fb010501863f980608fdb1fb403047d38fde0182005c7d300151f3e3e7800a8f9b1f340054c238c46308a593c037164d2c7e01c8b1e8f8b009c3e24de58c46379261bc0a7186d39c63748c1c979b18ac5e64e2186c63882709c3631c25043601b810c8603027c18041c9813a072206dc02501b5037601280dc8413009c1044205804e0812103c027040d116e01d845a884f00a4213442580521092289c0a10a25012e011804a8093008c02445178142145a28ac0a10a290136011804c81b3009406c4e1b8562386a736c0a71cd9377e0548dde9813010c604452f815214ba233c04308cd118e021846288cb010c232446180861182221c0310885015601e80548a5302a4294452d815214b2295c0a90a5503ce01680f281eb00b407a40f7805a03da185c0a706150c3e053830e8623029c18841d1814a07420eac0a503a9014601e805080a700f40294b3d85362cf208bc03f022d046e01f811a823300fc08c423f808208fa08ec03f023910fe018843e81f300b407c430d814e0c32113c02f044d074e05281d2847b010411e424180820902222c031088911060188440888f00c42234225805e0892110c02f0441088e0178222843f00bc10f4e1d805a38726e4c4cd1b910ed601883b48f8b188c316862f0016081c3e2894b106939be3ad831d040a1902736c2af061939ae03883b89cd312b42d44e6787762dda732c5e90b51398e4a887989cc312b43514e5f8e9e13cc3ab4e5d88d61c9a72dc04f092924a62568500921f24a44874e5987b21e6272bc04f0299391634f85ae92170cbc430c94310c11fde4a7890a8fd7391c37e80830fee25343f58e450d7a1aec0304e5584fa0bba729c6d50d4613343284e5183620e1a727c6d10da601ca726c17b0f191fd63fa80829c970ad41484e4988a637fa214c47708f20ff42144e478b760eb43c64e458f161e241d683ab0b720182721c2d905ae0d4a720c3db1c7f17343cd4e3d82f60cc263acc7519a9306e60d80828fe3018447187f09c772f044924e39952638de358878a89a71d3c26987549c6b104c2384e33862604141ab8cff0add38c62dc87889c5f188c54847c98f92002a716c061084a1fb444ac93b112938ae16582c906a538a61c783849c4f1bb465f4e25818e0cc2711c75d19a9224e4a688929c4319fc70fc59d0f09) (ReplayFast.packedGroup 6 0x3f447eb4fdb802a23ba7ebc97313d20c541cd8e471fae1e6c4ab895510c221dc6e183311a9a0ddc1ba829d03b602bc2dc87ed0fe21f4c41c8851104a081c0a88c911fb301f413d4fd78b8e28fc2e585cd1c8e26c44b989e9073635343c585b91ece1dbc3b18a4a9ecf0c5449f893d17ae21dc5b98dc306ea1e641558f669fab005449c4fd19c8e3ee4001ce47062a0e6c6a6878b0b722d7c001879b12ae25544ad881710c221dc4768b5b1b860cc41bb837503e602bc6e787cb0fda1fc47ea40038ed20c542e38ce100061d8c4fe4ce18fae33845ad40038b9a0e6c3c58b5f1a9a16e472383151fa21f4c0018037104a0d540a8886b1f9721dc1bb4fb9862a0e6c6a6878b0b722d7c7dc8fcb1fad3f567d488b7100e21447ea4fcb9f962e2c4cf4fd78f36255c4aa895b102e218443b88ed16b6370c198837706ea1f2c62b87d303e602bc7d488b7109220247eac07d00fe065c0c780db04f61ac4303812d008e14527e5cfcb1fa21dbc4ee4fd39c8e27e44c1831507363f4c3cd895712aa2184436887706aa35341bb81970b723ea27e9c5c70ec62a2a7e8c5cb0b9a0c541cd8d4d0f1616e45af87cb0fe22b6c48a8fd10f32255c4aa886110ee3ea41bb4fd1862a0e6c37f82d30dea0dd4366887910c2270a5afc31516bd3f3e76f80da9f9b27e44c18a970eda3f2e18a839b127e24f45eb887716e6353472383770f3616e42e68fa89e1f16e47874fc9815a14e42b54fc7800e036a7e2c0c70aad3f0e28286069f831a4413d47d1804a008c3e8812a9f7f12a42944fbd887619627ddc557152d3ee618a839b142a27e479f8a09013602843b7893f128a2f5c4528331018e156c209843b1f6f11e44fa4fb590ca2f3c0954fb38876154a7d8cdc3072e3ebe0f98af89f5b14e405a856a9f5710d42a94fa9862a0e5c19887d3015e3e9e41281509f4b38942ab4fa3800e002429d4fa196560e5a7a4cf491f1a2af27cfc1930c053d261e98f8d1f323d2418a839b1f421e6c4ab895510c2233c43b83311a9a0ddc2a081970ad63e7a7d0c5d11f3f1d8c54e4f4994863e7c502898f062a0e6c3818f490f313e7e52189cd131e28147cb4f9d819e0cd27cbc31507363e6c5de8f4992ae255443088771e920e5c6a683770b7a3e5c40f8c569f370c541cd87f51a9a1e2c2de85bf18ae2d7e1cb82a116be21727ccc31507362ca449f893d10ee2dcc3c583750f321ab434782750dce1a9455b46938d2609ea7cbc3151e920cc406781509f2b14d406785489f272c844154f918c46341a5dac5cf17693e3e27585689737173c5cd8bfe9f1b16d46a64f8b862a0e6c49f893d17ae21dc6a6878b072e370c7a48331099207cc067854118ae1fb43e6892f103e2124318815104f60dea7b0c5cb1ec13e063fa8f8115b53e263768a5e9f0f1fd456d8f331eea311c2a384230836315c06687c89f0b3dd44614f83815a0d527c0cc5708321f227bfc6290c4e1f227bec5c71e9d3dee2e18ee69ef31bdc55b4f7787220f0c18a885d10ca2f5c43a8b73171222041bb83750f321e6c1f983f103360b4c276816d05f21fd456d87ff105a315c41088e5039205442e980d50a723344262854a9eeb14cc29a87c89ee7104c32a4efd9dfa1e627b8c7f515b61fe43e68c571e6610620f6c1ed051d3dbe420824a9edb14c45534f6b8842151c3ac8b409ed30b3416b824a9ecf0b4c58144198a6610642a34f65978e21e2769c3551c863b4c0864f638826195a7b0c81b0c013d7e067854a9ebb3d3c4ff4f5b86ee3d660a785aa969305445a4827a9eaf04341aa4f558a6618c44454f5397be0cc27a8c2830d493d3e298856a9e9b0e440e083f29b4b16dc6d24f4b8a62222a7a4c31507323d1e06b83309e8b005c00980409e87011c12744bd8d2e12f434d4f418dae195a795c04708f11b06360850f0e4d346e10086231a361c0c7954f3f84022cac6e14f3d8402191a411c95d0fbe255443b895710c20c541e1839110453cee27b8dc89e6f3cdc1bb4f398c5e2b7279bc87b12b93cd633686ed15713cce2db85b30f950e5e18a83968a870ccc3ac85430c853cc63768ae4993707cc0fe8c9a9e5f14446d84f2d8a6614d43e34f2b8c862b6c26387ca9e532bd41aa4f278a221bac3934f25840234a64798bd70c8634a41994f238dee3c863b68c3d987a24f278fc231045a2b7278ec39106613c6e28186009e3306fc78bc7f511213c5637b8bd29e27255c5e38f118ed62ac2787c50b0c013c3632a8651057e087a61dcc3b0a510e5e1cb8f0b83fa0cba784c2ff18f93c1e590895915c93c16563851115053c0e4558c568fbb1f7449e4f018fbe257277fce8707a608cc77ecd0d1d8d3bee17a8b029df318ac77bc4531b093bd633686529de70bfc1f8482386620ddc6df83f302da02bc0c7815101b6201c4114ef187a60d52777c45314f93bb631586f7111225543cb4eeb95120bfc65a4ee9886a1042773c76f127a2dcc7434ee587ae0f545814ee39656270a3e7c0db0f9e2022770c31b1da13b7e40387ec9dbb132462b4edb8a2211da6e7c0a1013a181a501ca031b9d3b6617f897c9daf109c00588969dab0c544444ed3901e1fe2768c88912a93b3e4aa8e869d9b16cc765c4230a8d2ea64a2823317513b265598aa90b8e2a6a763c31b06a53b1613f86a69d8713c427d84949d830ef41ca83f09d7f))) (q (q (ReplayFast.packedGroup 6 0x3f8a7c5c39b062a17e44ec899b14220f4c3cd895712aa21dc6a6878b202a0ddc0b884c90fe224543f6886107360c544e18b4706621b340f980af0f9a3d547f1482396563f641e98f8b104628544ee899f07360c542fc8d4d0f163f9436285bf1f3621747d08d9d8336067c1bb8d9d10f13e861cd83151f2e3ea479b90a29f370e6c18a887516e60ddc8518bbd1f35208e1cd83150eda24fc4a2893d17ae21dc4938b731a9a1e2c83a9045065e428c1cc86ad0d8a1ac40f9882306ea40fc3cc482387320c541cd90450f2a41044114f8b87360c542fc8acd13b2266c5088f3f0eda3e8449f893d17ae21dc5b98d4d0f160e6426487f1122a1b347c58fd786ea1a3c3cc4f8b927e35341cd878b17ae0e641eb83d51f163f5a7ecc39b062a421c1e9879b12ae25544308bc710ee35343c5907506ea0ddc36286b102e20c541cd9045168e1db40f98a151fb11f763b685310fb942ce2988a3ca16334244679080a15f14c466a50ad88a629e2855c0c70a9542a61b88798a14f2c54415504181424102852c0a501521872851c3d521431bd43cc509f8842320a84ec1850c41426e20e8470a13302940548620a12f00ec01b856ca12b1bac3cc50938fea42463f1804aa11f18ac444508d8a26422e03088b89de70f0c77990899e021e6a843cee7159942164e18aaaa107162c7d9508188a641fe33187590ad141f683a907918ae41ee2dc86c50f1141e62dd8fe1873e1e32689c5111a263c3c30385bb1fc141de4758df51e1e315a83ac39d20e71b1c3c54cb997d21afc65c8b3ea0e30aac3c5506f873a1e2a836c6bd0f1535e66bc8798a0d7071c1fb50698c5e08b433250678aa641962069063899a1102830c5ab20bf40742ad505d878636fa82dc27b06e941662298470a0af1d8c55350558fce1fb281ed03d08e1414e30081950c11414628784c70e4d3d8e0f88f62a09f112c824504d838a05ec301504b88763f9a81ac0c70ab53f9e2bd85529eef02b40864b298afe155a001cb290006290c81a8fe71eee2a3a810d02103913dde4c78a05073627343c586ad1eee270c5a38ab503e23bd27f3c3c31fcd40d60018b2914862ae41e98fe720961e643758ab70dce0e6c3c586ad0d7e2ad43528f3520693e6e0cd8f9aa0972a3c1cd8a05131e0c544ab895510c221dc6a6878b06ee0dd480a85bd0b7e1ab435886bf04ea2aa43e987f1156e2ad47e0c82510a22bf435484a9207607c419a80cf0a820544445807d03cf079c7e04fe78a7a3f9a7f4c86106613f4e43b8d4d0f1640541bb86c51f3b05c47f14f7f84023e747bf48238fe221441cd83151fd1000e00188231f1a28f2411c00316520f4c4118be70ec628fa001cb2900060f4c7c68fd2a077194c32b8673087d3f663f88fa910a23f627f4cb471fd240ea001cb290a7a0f4c0014d9b8e0211446cd8bfea09314dc2b4504785f61b1c3945045804a009c19a50438d8a1c9a820c09f0e5940fe13a86e70dea09ec42887f10d4a283275ec0a11d7940f6585889ea0770dec0f9827a904714f441150398a6215a2811c5110e593bce1c88ef29fc306fc5814f67a04616a2594cb291ecd3f3636786509f73201c06d4f9985661a927b3cabb1ece3e3454b4f6795763ee45254b299ece27344c78a0514863f345478b291f320f5c1ea8f8a9f9b14f47f04f6796c23f344d8897313d20f4c3cd8bbd0b9a1db4723839b1a9a1e2c2dc8f669f9b3e347dc83d31f993ee6723853d07a63ee281bc98d0d5140d64c68652a0673fac1bb503183220d52817c84904f540b65648625158540ae1e19029872236fa813c5111a2605dc30346b38a1a1acc3935025808e11d2811c1b10b5d40863f78832a03f181c2608602a03b060406080f2a03721dc4404edb807600d476d89bc87330c541cc8e3ca03313243e550179ff20dd2809c04908ed3fe613a86a496572cac5318a591ff2255c4aa886d10ee2e9418d83d3202640561ce878b05420dd2809c3d30b7616e44f6897718ae207c18d83551fd6257a803c3d707aa2b6a7fccb2b14c63fe480350118d962582778c31b1de1403e1e18ffe9ff33fe474350079656401c531500d81ce062a805c37506f20c8c0a850098b263eca803ca61146e40161e9876f127a2bd4801c2331d8d2bde1198af6a003132c2944fff872a36fa7fec41d08f13fee4f78013002e00544984ff994b2171c7fbc76314a93f462da8ba49e9316d45464b2b9e923f445268a1913462af418a839b077a391c595885d15ea21d41bb83751a9a1e2c15085b91feb1f4c41283551fd7065c05a815096572a645958ad107360c5419880c71c8e28644f089a31a9a1e2c2dc8dcd0aae156c55385950b22104c51a8a890192011c7d8853708963fac1cb87f110a2370c0f9831506ee0dd47d4807d03363f046e34b2b965635341cd83150662031c1cb8a991e7e2b147238a19134616e45e0855b0fda21e421d880706ee1dbc5448fa9015e251c0cb818f01b62f3c023812c9fe70b2c1274ff18a0a113c23b4fef833a064c0964fed8342171456d4feb90f2228c46784730bf615a27f4c1991f513f467a48fd114860f4c7f3ca05131e3f9618a839b1a9a1e2c2648b5f1fc605c40bd83770662218443c4fe38b821f4c46b4fe1873628144c783151a9a1e2c7eb8fdf82f63f7659583309faf13242e088d91f4201827e8cf4907a6) (ReplayFast.packedGroup 6 0x222431b8546a24f351c32b5125845e2b6a891c76b127144861008cc2812f179c04b4bc397860fca88fcf2d106a08126afc62304663b1c435886f11e621144528b210c7e093c23c86650d5a0bc42818d5ea23b189c31487c6a2370bfc1198fd30cc9446617f824aa22f1d642a55115911a223c4294cdf8a62035466f8cd49a0314c46805113874a1e42888c66702063c7a887c6bf003d4436211841b15f1442e35686bf2213195c4ca51078c563612882c4f70b5d440e0d581d2a2031b2c1d38790a1ff15e42ab4ccb8406332a87ec6d70daa01ca87dc2330c5a0d5c08487cca1f30d8487bc0ef068143d6037806d0dc543ce1c78344a1e315b46c1866691a308cc0828453008e214c46888d5108a2074439824f025a0fb41ac50ef8cf2125a874c45708b22b72867c8730ebd21668678763154e1df43bf8859158a2b84356865321d228d42098313064a286c4d28365074a083c10c9093153210f421a8073126e039c2ab50e990b22b143be8ae10d5a194c0f88313064a0d8c526898d04660e94197885d15ea0d4c1dd83bd14ee43961c6838521bf0af486f50d382be16ba849c53101aa23242a54859a19e104c1898763154e1dfc311909306c628d41d290e90662218c58a88590c7d3ed6293849490b32b8c3b18aa7219e104c8498363146a041418983a50efe434c874833110ba2bd47d48bd7110221945e78b0b040607ec1218a1913c2268c36488591f6a2a24229885301a214e48724fb58ec62a9c86784132126090c234804d1f6943b620584669f6b1d8c55390cf0826424c1b18a35020a0c4c1d28fb5066143ae2938620a1d3031c06a85571531439e2e28eb2a1cb223c31186b50d9201843f688b30f9a14dc22b857110024386272849ea1a70e94311841316fb0c4c5be832e90b30e943f287e70f9621640e1830107f1424e3118635062628644f08a4d046608045b288f111f62d0c57a88471a7619941ab824d08a61164721810b020a424a867c313064a1df43bc90cf06c6293411990d3074a0cbc431885d108a2c8457a835307760ef453b90e1158a188c5bd86ad0d7e092c3328acf05e2438e373874ea1c319547868213131a0e141c690df83060ee286ec1051469436e47f8664a1a707c410090d2961b2c3443550d38caa2b12867c77f146a433c3b18aa7020a1df486a90d30aa62a6286cc3bd14ed435e1c3838d05660ee286ac3131b2d434e298885d10ca2c2c5e7856d02561124229804509262a22868c38705660e32867c0c701aa156454c50cd86260e945bd50cb949a43261ca8ed89c7738ec39342cf859e078413c50c7870e0e2c1728e4aa18b086c32950c391e6248a860c3a903860fe285fc3551f520f1c3fa50bd89823f8a846c78b0f120ea41d384c1211942ee3ad832ea173155c80e89b30b5d42de30b862103560742853c4b90849421e853863e9fcb281c00a8013127539763148317111532e61d586cb0f15226e31483171111158635f86230dda32e43cc85610cc63424492878b07d21ca22b0c6ed19721e643cb86230d7e00ec72e84e91fca249447a8d09167e18fc5fb8be90f120ff485b889b08b6158484350b7898a076444987c9084a14d4843c349111540fe01d90869fcb1bb465c879709d2397401d87991fca068435f90410e4e1fd445a8789098217ec2894cb98dda188c35f895712b223d46848927167e18fc5fb8be919721e243c5904105520764262817d0fe220ec57082049cbb1bb431186bf207e1e5c4ab895911ea249c72e863ea07f114c376903f208227f44928bc70ed642d63b18a14a07f1bb435f90b50e5240fc5fb88f116e61e641f4878aa16b00ec37686230d7e249449088f516e62cfc31f8bf70f121e2c3cc82a9083e05f47f290878f963f0281fc03b0dda188c35f87270e521434235863f11e22dcc3cc87890f163f947e0817d054a1f2a7f2c6ed0d7e0b541658be91fa723f43944117835a045a7e0c4e91f6f068456d4fa986aa0b541ab4fa18a6e112c2b640c981920c641984f9b8cee3e5e02784929eff2b2c580c62b16013d56325864d09ad3bce00a8017007d398e20985529b3b028404d8fb69adf031c7ee407b9656001452483d300f635bc5258b5f0a7a25cc4f4839b062a255c4aa886110ee35343c5907506ea0ddc2de85bf0d5a1afc358827514821f4c3f88a451f82291a6b7c07b176e26c44b989e907360c546a690750b7a16fc3e58bc110f2255c1bb90a3177a066c56d4ce181aa3f7203dc97313d217e403d895516bf1bb43cc429d83b60a7413d48238de6113c6b741df83be081a002cb2b10463bcc5af83d3000923867bf8ada80f70e6c18a8fd2800b398c7aa8ce1000a217403d40059a9a16fc83a85bd0fe221441cd878b0d620c5443a8b731f360dd4851800504f501ee7aa8d4d0b7e41d467085bd0fa623841cd807b062a17e419885411b3a3ea47d085d306ee00ec01b8879119e15b203dc07f00f602047cb4f5599c2398c7aa4ce18ed20c546704d4f83e2353a731c6ed1cc641027aac5f91fc92d7e77983d31422266c4ec903f07360c546a6878b0b7a16fc5af87f10f9624547aa86cd1386217443a8b7306ea0ddc3cc8bbd033641161698ada9eab0c547eb88611eaa0cc40678fb09faf21e44ab8fd6a07f17e4508899b1fc93e2e01280230fae2d6c7da896e9de73bcc7c54fd98bf2)) (q (ReplayFast.packedGroup 6 0xd62884c011001a003c18d88e300d2186c0e88dd182c616aa657cdd1130a16f42df8349134a0f244b5896300421db449e894916e61f7c3c58799177a1e6c1f983f1059a06541538b0286930034007801108961d6c8a78dd1130a16d44c888d30bbe460c1c7876112721db44a2894916421f7c88483bb069244c44ce87b9195e1eca884c78b0d5a177c018802f230244228c1c06b12f200b40178344a3031e2c1f986bf037626743dc861aa2ff247c8bcc10506b1453e0358979005a00bc8a751338836151a225c06b12f200b4017844b10630d141c78eb08897112c1e489a5001a004400788310f72007c898d10b224701ac4bc802d005e38ae646834490630044007800d089620c449c83c9134a0eec018802d0eca26242ac89850ee214c449f91310f661b9c84789350e0e007c8858e3b1b8b140c30b4831879220c204bc5e5012d112e0358979005a0044007800d005e3714435886f10da21cc4798b7f1642220c4a4876d13420d0c1a2835f06c20e3c477891f07e60fc417a82ff05f206f40e1899d089638ac4ca8623226625ac4b180210cce19942758adb0f96108c5b2863f03ea13247ba85469c5700c4017866d0ca93716008800f001a37144418bc72246112c1a94dc586aa0d4c8bc80fb00d625e4016802b0022003c006802f068a0e3c1f983f1037606447158145123e04140e3800d0022003c4a587651b8a26928bcc011001e00344ab8bc72246112e0358979005a0044007800d005e0d0c1af844a9e17255c61543a187423c2a8b7c3dd070931de1d08c77065d44ce6e889429f5f15fc2ac406b80d645e2758d1330f1931fe82a804898b320e4103498189d2198a035c981134a0034008800f00d61d944a54981801a003c00883a518fe25c4035894b0b0a0c4c4b58963005a00ac1e4898106aa03ec0a281bb07e6220c43f886116e60cc43cc8bbd22d602b47694981874a25ac4b1802110d621b45eb888312ae2b84622832f185a0fcc3cd8799177a0aac2648177059a065458148e185da0f9a0fbc28b07ba0e32035c06b03ee20c63b089a48d1b177c75841f783ee0044007800d18fe25c4035855f0b3645fc1b188ef230226142988313079209143cc8bbd1be61a3441883528d1b25ac4b18adb11760e94010886b10da2f5c444888315c21e34197868d11c230b439182ab0b7a1b32418c011001e003463f89710abe45fc1b1844b846623ba122c3a507920c4c4ab895d10c221b43ef832f06a6091461641f78022003c0068c7f12e201ac2af859b22fe0d8c4778313078a0bd4117835310da220c616406ba30226142fc8c7f12e20c4c008800f001a24e4035859913021dc449f893d12922f5c57a87df18b231bc0fb83c51c560fdc0e4882f10621f9c22541f7862646044c28011001e003449c8c7f12e201ac2cc8771127e2f5c62c893d1616251445289810a6225ac4b181f70fca2b6c22785690ada137c084847108ee107420a80491f5e0e941974faf92d6258c0108f4783fa3eba0fbc31323022614008800f001a24e463f897100d616643b8893f17ae316449e8b0b128a22944c0853112d6258c010844b0fc61f9c3fa844f0ad215b426f810908e2107420a87ed0f920e840fb832e98b30e8c7a3444b8ee224fc5bf83a50ee224fc4a28bd7114a0cc419780cf12d6258c010844b0f9207cc0fb804918b1112e4b58021082a112c672847108ea13048b780489ffb173c227856898b31f2c8a48ffc80d70c9463f89710abe45fc1b38011001e003449c824300d51e461de8c5880d746044c2876f12921f7c49e8b0b15ea2514590893f17ae14c463f897106260c944b5896300d601a4016802b00420ee41d28331065e035c0679183028a06ec1f983f918e60f141e387c516a22b6c3fa87cb10aa16f418086c50f21460e2af83130022003c00680fb023a06b41aa81b3077a0e1c471518198fe25c42c78dd0a2ff00b4015800d029205340d3c1a7023945f620d87cc9b8b25ac4b1912e98ff00340078011062631fc49c8dc5130a0e94670517b8b6a311263fcc7f22f344cc62251778b8a3f0a63fc7631312041418983a522ee16342cb8985130203542989093066221744328b0b179e31fa464c0d5119231428bbc3a50ec626240828313006200b42ae898501aa337c19885c310ba219457a8bcf06aa04a41e481bb134a1edc30d51758d7e1e428b9c12b22e321a41ab50db8466436a719c4531c6545be0fe87caa2db1bf43fa516b87b60d548b4c19f0f353cf63648f3d22cf13143c45165875641ca8b1c3db02020d52675c76f19d615b2899d13313214586018802f0ce219628afcb271e9d45762de8788a2b7139c8acc3ff0939455e43983569f3f17247cf5155821615aa8a9c5f10b5145463168b26a29f23dc1a2514d925e24f262ec23318b93446374862b1a213d361e08f4c9c7f0f5c71f4bf98de62fe28a5c3f702ea0fc28a4c4bf098233928a3d14507e605dc0b98cd0a28b05f40bc8cd087db251c4768945124e1cb41f68608a2871bcc2e58796a2830bdc72187289047173c411513f872a1e2a89ec39b0f1544ee2bf8dd082a7207c0a95139819e0cc2885c031005e442a89bc3d91c861e6289ac28b0d4944ce008800f001a16d46e28942a2630044007800d0bbe234a897cc29177a306a896c3c906a544ae31b8788a25314fc444463796fe) (ReplayFast.packedGroup 6 0x10428f8c6af0d2915963ae8564a0c72b5c83151ef94ee368c53849af877a0c6c4d7901b06e947b614686a8a3cb0d0c19f818923c947ae19f91e9875e0ec403951e786860cfc3298655031213548f2c2c100e52c1634e82bf160a30028f1c28b0e261a928f0c28b070a0bb435251df8716169c35451dd859642828edc7890f1a1b141cf8c56a2232d0c585907f0ad215bc38087590a6e14e4888507f96862c2c83f51d986be0d8402851d7882a151419b83310556077418c8af8a3ab17b48e9c1610b5547460bf8166a39f156c3278344a39b23d443090bb0c85472e293858b0c2d32ae3648caaa3933c3c30086030a0a05d458151c78f1a47162fe8bc2a3871e645de802d059a2b6a8e0c029004e191a8dfd13b063a1f328dec061122e1b328ddc639217546e607480f102d1441688285aaa36f279c00a80170026247a8dac31306a546ce0c480f2a3631ba452e51af946e297c76c8a4ea35b400c53451a585fa2c0a824c4130ab6071c3b78947179e4692779c3fd209100360068ef2a1fb003487e4f45801a3d12756c00d1d593aa60068ea89d7f003475f408d801a0232740c00d1d013a9e0068ea681170034045403f801a00fa047c00d011d010600680408087003402146df801a1b7a600c00d1801393e0068e4e9bc700346f14b31801a2cc259dc00d16752c260068b0880e700340394b07801a2c1a673ca0301520294673440191121e2472384010b7216d471651ab95e239c28d4c4d50881469e0e391a5818e3b728d1cb69190546862c980f2a33f164c0a2519d899a12c28cdc2b9061946660c18166a32f0ac4147519586262e4a7dbc4df1f6d464e5b08c66a3230bfc8c7d06b123d46361a0834506be08826b6c5311ad9462e2e38600a313074430e518796a2115c24f8800a2ff188c898912322c245fa8c1c56d09d215aa891cb3f12c2448a8bfcf1f15b6092c15387caa2c308c47b48664a29f0654094513183fe448e0fa8af8a22f14c42a582011fe2106c19983370eb60c648a286410f9a0ab43f64ff183f60c5c1994edd820a04a2758c611091d34960238f2b221611d2657c453084240924b5c04712d52dee1c8831516f526762e78bfe932b158400f49918dee1e624c4c503130b0bc43a84979882e189c3214975838e04a240dc81b0a2d25c63f1804892d7113423a4963879a2c0a1a4c5b519c903f6298888880d714c42b640318b5200be27f86a2805b064c0ca879a805710542a5400f85aa003a010c2cf093a1a6a008c1e303b20cba007c2c907e10036016802f00d625e4898899d005626541a2838f001a25d48849160801b0044006800f00d625e4016802f068a0e3c0188caf127225ac4b180210ee6251449e894916422bd43ef83f107e60be417a823306a61d6c1ac86670cca06443c6878b09d605dc2648b0280570044007800d195e24e4898899d006201ac4bc802b005e1dbc49e894915ea1f7c75883f107e60bc47f889332306262407e867d222e09cc114835d22fd03f60188011001e0034657893906921dbc4a487df1d620fcc7f889332306262449e8af501fa0fc489182a7128e23b4585893f16fe25ac4b1802111de349417a8985229e3b744b88599132207048c387f90fda171426184c90c01461e008800f001a32bc49c876f127e2dfc49e8af5161600c44a487df1d620fcc89183f1054e3fc449980fd2306262447782f51a4a26148a78edd0a622514422806b12c600843f38807009603642a5863d083609348c2c22b0f993b76298803112d6258c0108105037a33541ac856d09d208ac3fa8edd1f01460e1a48011001e00342c48581123e071c4c840fd80620044007800d06920c7c1aa80fd021225c42c4894aa29f0044007800d195e24e41a4876f12921f7c49f8b7f006207148a389910b02252a89dc31f0a6a2222692ccaf069201ac4bc802d005e164c6925117805600bc33e826c9fe33ac43c58011001e0034657893900621dbc4a487df1d620fcc1f8893d15ea2514452893f11e601ac4b5896300420a9c8a7817709921fb462b88391fe20d641a981910eb60c7c18e87cd082e190c102824905ea11e423a84dd0fe93fc64b5914f099200840188011001e003465789390ede25243ef8eb107e20a9c1f981770f9622dc42b8945114a44c41648ff106022614123842108f211d42ff910b89ba145a7f8c96b0042442c3e58857005a00bc0358979068644c4657834905920c04121836b0b1e3fc40e08990a2170d240e281c31322163c4b84ff1805a00bc0358979068644c4657896b12c6008462b87cb0fea20bc42b83010486091c1b5811f227607247f889889d6301ac4bc802d005e43ca4d2c1c719ee1a3630484df0a29112e0568af8812f1afc034c421222e313a018c06b12f200b401790f3001a003c00883bd11c60f244d283bb00d2112c4ce80310e0e3ac43dc80970f661a340fb40978f72025c3d940318022003c0068031005e3ad432b91098d5a1e2a392c72507f132be1a4806b12f200b401789a18efe0d0a418c53111a10d260358979005a00bc418800d001e00440358979005a00bc1a2838f0692007c225d10b0f150d260358979005a00bc1a2838f0f1a01ac4bc802d005e0d141c78343069226941e4800d001e004422588d3195e26841af83610f7623bc48f82332212170c2ed8c29131246064ab810510da)))) (q (q (q (ReplayFast.packedGroup 6 0x22409185bf0b7a280c64c8a170f6e1eec50d8a1307ce39644f7881b071e0e544f9838702ca03d43bc834090370f2408289a7013225a43c586ad0d7e1b1c50587cb103643144f582ff07e2220c43f886d119e068c1ac8bad2249206e40d867313ed396606a83a506262c349284c99824616f42df80690a62279c4d3809912d21dbc49f893d15ea2c2c082856d230632641d38c570fda42fc6aac75b08ae46fa682c6f51cb132663b7893d161604148c18cd50bf21e2c3b789490fbe24f45b9809912d2326415380610f96239468285d5037a0f1c5e14d05934e02641e491c307e532664d3809907e20f141e483c7191f1ffc628c8e50ba92ed61d39072975b040c2e8856a973b1b1c3c582a50e512d7e2768f8e83472c2c5b98bb482ab08541a2412380d214c44f3809912d2048c50987bb0f72285c50d8771188e24fc49e89490196034c5bf8b730a8e1e343c48ba5098e0ab43e987cb104a05540d189a70132267456d8b0f87961c0c3cc41a38206174401683cd0345048e0918b0f14361edc68b4b0f82462d7c4fb8b0f0ed6285c339922114152c3e03485310152028c3b58a170b2e47f424b8495082611245874b5f824602140438089140601a4298853d08d21dac69e8a171416206c179878900ce1ab43588a0f0ca210fc25785a91a0a2e7240dc78123fa35c2091c0690a62279c04c8969127e251449e8b7f108a2c2c2a4854718a21e343c480d30826131c4f782ad0d5a1afc0308a0b112e195c0f8821b13d60bfc7578251084e048c1fe856c80d302a40528087010a02244ff8069142e160c92142f392ae23148ff409788262eb2034c9e705e6282c4ff8087010a02249178c9913fe02a40528087010a022430c858113ee10843b9893f128a24f44798b7f114a2dcc04b8a1b00d21b243658d5516be334c50189ff014a02a430c858113ee10845bf86c90d962d7c35a8a0f0d7e21dc4d3809912d216ac2d4814f095e206c6c8854b0b7e1e1c3ae85330a6a1fb43e681d703b622fc1bd9226903717e404c896901a601843f888b91076206c795820503ae077445f888902ca15049154b5f8eb2189c3148c8f0a9501a62108c4f00d21e2c3c486470c4e18a42de82a9191d025e3dc8a130d7e025c627878b0f12189c31483a70b7a323a179c9ff01520294043808501122d7c17989f69a4712bc92042f393ce14f46918085010e02241798c9913fe312c5018c610ed2018c3de8d5513de16ac60f836b0682030407a4d558ede24fc5eb8b7f134e02644b483a5181a3114570841d0b7e475a691c38f05e6279c3b489ff0a7a02a40528087010a01940318089191a1dbc49f894516fe2f5c422878d140616fc2de85db0c3216044fb8d5513de348c50983b70b56307c0b289eb06d6378c023823303e20932691c0670e3e1ac450785a9095e10fc3288d230cad35564d3809912d2475c60642f385e6331e1c79108993327fc05480a519310bce29e86ad0ed227fc043808500c6022403382f314261b3c3c58395074a27cc4f78a030bb6331c07a8d5496bf160492142f393ce1ab417989ff0ee624f45b985d78eca34fc50d42f38ed627fc05280a90b8618642c089f70bf2269c04c8969128a251c4a48927179e1f7c92982f316be175c47287ff05ee430439787290a1a0b640309255874e0fc25afc19f032a04a409680c701aa011c4f789eb04360d12179c945124e494c2fc87890b7e16f45af82f2a4a7137c276872696bf24f45b981a116bd0bce4d3809912d2174c46e88e50f961ffc17986f50e5149461e48b12a49f12bc2d4524d8dea2b6a925c087010a0224501524794360f249235245815202949228618a49303544f35247976e286a922c5db1b0227fa921d22f0c3149060eb88bea47f1abc6614725838e1c94303523d8636328a606cce101aa303291dc2a707e148e61898330a46f05941c55235900e0362919c5bd24631b243c44e4d97ae0eb47268336a45f176c501522d8aa6156c07185a2a4572e944f9508ba1161452914c8b70a29482e0438085011216d49058a06a44f05944f9522581d2156a911cb2112b232fa77bc5311ded48863db85611435487e0b285aea43b0904136521b9a1232ea90cc5b51881485e28884210e4e430c31f4d458152029c35686b51a8948563838a0ea42723cc46652118aa627ea907c31b1f2542964ff85e321494836444886b1625482e2ef8a02a413029405180851b79481e18e822b2259481656d83a70f95480e8a287caa403104c32851ff8a8e398e2098bad0f1136f60a5814d017e04726c0c0a9014647f43b58945127a2c845b98b0b1cc635844fb8d8113f614c42b48449092a19bc6de4d6196162dcc4d380a9014e02644b48453189215bc83f87590a7214dc37386ed0dee1c043cd86671426283c0ce86cf1e3e35843a84d818abe3604337843b14263564376907ea3fb171c50380a50b8602a430c51fb85aa1e62731cc31140e171c6188a0b0ed624f458587930abe02140448a070bea47ec731876b128e23b449e8b73127e23cc5e38623134e02644b4863f0c860aac65f85611bea1b244ce8be70e0601843e588b915b606740168df90a2a181a8fdc087010a02244fd85310ad235641da85a9140547e616c90e898631dac05480a5127a2dcc6188618a3ef12548768496a3eb119c20786a2a3e71b5421986a309fa) (ReplayFast.packedGroup 6 0x1c0c66b867d13ee32ac7208c290fea471c1d383a918ad018e042806319fe0064146816699ff021c03288bf02ca0a3a230c40f08c1335e00580a9014e1efc3aa4bf197e2363450b4bf187921e645f48a1312ae19ec0058a070ec627fc2e386230ec627fc68488cf0152029c05190810cc619944fb84490452335a5f4c3c90016281c05480a701461bb46c68a170ec627fc2e3879f12ae233c684908117e22fa44fb8449045219fc66bc4950efe09c237ec8cf1e1502962e38b1319fe3aca005c00b13f63d7437e89f7014a285c3db87bb16b2286c50985611415029600589fb0dfa27dc2c580a50152335a62ac17707e5259669889e68dfb1bf44f98f5d001627ec05480a512ca286c62a8a170b1a1eec3b18619142627fc2e186ed1f1e3a1a62ac96514361bf44f9800b13f602a40528c5513fe15e47bd861898ab1bf44f9896514360f0c1ca800b13f617e404c89691b02163c5e1878b0ede279c0e189490fbe2e941f884c9054e3f8a4b2c6fd13e63d7400589fb015202943db91d70f4a285c30c876f077a0c6c2c7893d13ce2bd458946fd9eba002c4fd86fd12ca286c3db91d7142e1dac4a2893d16422c2c62a858f13ce04147244c5592ca286c7ae80a9014a1e9430c4965814a02a400589fb12ca285c2c686190b861bf462a89ff0f2e3e3e858895698ab36ac4b2cd8d0dfb3d744b28a0f0dfa285c3db87bb18a91bf605480a50dfa335e30c85c31f1e335c9234f8f814a02a430c8f5d1b021e9450d46fd92ca283c7ae86fd14361ee43748a128dfb002c4fd858f13ce15e44ff876f127a2c2c57a8b7312ca283c37f86fd134e02641e48df32025259684c8f5d0f76285c3dc8a1b001627ec043808512ca1ab4570878b13de0e3c7c789ff0af243fc1f3924523720e1a4b2c6e712ca002c4fd84690d46418c89285791f1e27fa8fec91918ad4496005921092cb3d7484c87bb142e1ee450d800b13f61b9c04486cf1f1e27fc2bc924512ca154a7c7cf5d21321ee450d87bb142e002c4fd89a7013236042c789e70ede24f45b98af516160f246f98105177a3e3c1ac82d715b542665099099224a286a8ebc00b13f627fc2bc8cd6a24b449463051a582f63f8a892cf5d0f6e285c3b5893d16162bd44a28b21001627ec4d380a9014a02644b487a50c321bbc229858f13ce041475988531f421d643ae85390cce359c0d08b1ea14b40d419850998dda284a736c4351cd9404e56d8f8f934e25a40828fa106aa0c7418f87c89ebb02a4052861d2496177c50d800b13f642642c68d41142d312e7f1817b186305dc76e40698f3606742b5400b80d230c42c2859913fe27dc2988c4b127e36845bf8d43001536861d48c518b7e1e32005cc4b00d230c42c289ff0a62002c50d8c511eba3682625cc4b1a2d3d764d38099127a2dcc0d18b0f0fe936860348c4b142e314408f85f9013225a44168c571ab307241d3876f0f16252415387df07f1350e2de841d0a8d30c60058a1b189630c450b4c4b8016286c1e48c4a99f31d8c9044c518016286c1e68c4b142e31445db4c4b814a01a42cd80a30a7a002c50d80a90c32170c67c8361029603ec3cd8957119e312c7ae4cf9810e02140448ffb017e0d8c4f58ce7848a30a205fc0a50146018c0a6814b017e03da625c0a5015201a42cd8c4b0c3131460058a1b00d2021c04280890ba227fc501858524891e3e0e483f686530bdc8d2400b865201a467c87b7142e1ee450980a50f1e02a490586190b3227dc3b5893d1616251459088a5127e2dfc29887930bf2269c4b48453189215b40cf8ce70cc6350c317862d0a9611c405684df001631426a1c4530ed62514590893d161614c42b685bd0b7e269c04c8969082a042470487c7176a315a673c9a701322d7c3788c8e8f1f01a467c8ce70a621e3a67cc9ff0b0a335a673c3290f6e285c64cc53111851e3e19487b7142e01a4209878f19ae32643b54cd7815202944ff85e30c31326649e8b0b127e2dfc05280a31ab233442b680c701f605123c7c3290f6e285c3dc8a1300d202644b485850b321dac4ff89f7127e251449e8453083a10545bf8b21161615a42b68549033e02b43c78b51187f2c7c333478f8ed624fc5bf89a7013225a4317878d176a1f1c8a28c56865301a405280a3213242942cd85990a62285c4fb878f0652230c3b58413084224fc49e8a0b16fe2c2c2a480c708a615b407d8c3f02851f8e3f19012987f351c328865704c21a22194cc990f1e01a484c859913ee429429880a9014e335c3a986ad187e0ca4505862b0d9e283a3c7c0a9014a482c30e4329814e02a43a986ad08a614c461f8a0b0d9e19c43258a0f13d60ca447f8c9c86532dfc84785490f1e031c194838f1b41335e03490990b3227dc85284530b36285c3738d4316e1326685280692132166c50b859913ee02a405387550dce350c091c45316e101a60348a1b0246021c042808919cd01a6091909900d214c44f380a9014e029464c8a130c3a170c66b87970dce1d547c78cf91a2d3e3e03489e7134e02644b485970cda19ec4fb8a0b13d632bc708c4532222227a66bc06901520294091861d0b8614c470889e69933279c03485311932285c3b5893d024602a40528cd70b86187264cc0690246426405480a50b2e187429889f70b8635c240dce591ff5048e034853113ce14f4043808500c6)) (q (ReplayFast.packedGroup 6 0x286c35886c50d8e283c38f8087010a02243c98e8f0b86280c2d48f5d22af1c6c3524e8f8016281c4ab914311d6269c04c89691bea181c3cb87cb005a493273fc2f3197d30260058a070ec21d8c60448bf8016281c45f8ca113f5317e0f886549813286c61589fe917f302445f8a16814701945058675014e028c62f4d978b962ffa605c76f127e2f5c6cb4c098112021c042904918160194505821b181238ae0778d5b86ba0d0a604ce2b0aa60194505800b140e38ac4f3876b0aae031c4a38bcf127a2dcc044843b1812356c0e38129020a27fc2bb87650b8630a450d4e2b80ca282c605821b1cfe15447154e7f8016281c0328a0b1816086c3b486550ce219dc3b58a1313ee168c4a28511124e1c9c3768d2298bf086c62f4cf98b2a0d8c67c4cad8016281c2e38e8e98c70f248da4c0b93d6002c50389a7013225a445f8a1704661db44a2893d108a2c8457a8c0b0cce19a43c587890eb618bc63085b90b760d5c1a987cb0fda067487d8cad18c5348e3b28a1a9817002c503876d127a2c2c57a8b73128a2c844228233134e02644b48c0b13fe1d9450d87891c821e2c2dc85bb18c21f2c65687970f320f647e04cad934e0264381870115b5318615482a50495302e22480651416002c50389a70152028c04c89690aca114c4fb843b091e164c4f38cd5020a17241ab83590eb60c7418f91f90cc92d668ab8906917f002c503806514162d644fb88bf13ce1d843b18a1b13fe171c2298c29169e3aca4f9c12f025a031c0828dcd13fd22fe0438085011234c48244065a44e0192165c1eb04410196630800b00ca1c7c3e14065942e302c5098773127e490c50b8c610596279c3b9893f195a1ad450788bf1cfe1b2436587330e7618d40058a071a4601942da922b13f63514831406598c232b436586c90d6a283c45f8e7f142e1dcc49f8d230e661cec352863500ca1e345d2838f13e60a3411083449a472dfc16589e70016281c4d38099010e02144b48089018e03bc07089fb0b6a36842a48c571e5a348c501524396fe23cc16589e7181631845098cad0d6a283c45f8e7f0e661cec31a867d06ba27dc831862324561e341c790f713f62d0421081f10a9e031c1a3522b8016281c2da89fb01de156a605c087010a02247fd8a13117e32b450b83a5245608044f5867d13ee18f43b989490fbe251445286c90d960b2c0058a07013225a43c68e470fe21f2c42d87e518a60124605522b942e1dcc49f8bd70d921b2c165800b140e02644b48e4d065e0cdc3c687d3063216d440480daa42b0a3435248bf995a22fc50d80a9014e1ab435a92150ea132b63c58a170ed60e9465689ee98c3285c915877318c232b649f88f30016281c16589e7167e07c43c58789071e16d465689faa45731840438085011241265708ffa9a8b164c2ab4c61917e286c35f8d451425269635f90cc85970b2c58a8945117e286c3b58d508cc30ef47ff42cb934a22fc50d82cb0c461984509922b0f6a285c0058a0716d641246305241874a4652915c8bf1436351432042cb83e2198408f88bf1436002c50389a70132071c3b2876113fe285c082876b127a251c4a48b0b179e1f7c0948c73018e48ac4f78343068a0dac1c7824317860fe462982cb078e215491fc7f5245f1164873522b8016281c45f8a1b0eca1d8450b89ff134a188c91590490c7d48ae3308a13117e286c6a287b5142e002c503876b12921f7c36486cb038e02644b48201074a391c61b4c5387e60fe41658300986f0fcc1fc87cb0596215c18049a593f619845098623117e286c4d287b51a8a30dc33c8c52986f22fc50d86350152029c3aa8707186d26964fd800b140e16d433088bf143602644b48a170ed624fc4a38b7f11da48ac36586c91b421f2c45b89a508423394630522b80163284503497d872a25f2330c6230d7e18fc209800b140e22fc50d9227142e34f42da89fb0ab6031c3b2800b140e1dac4a38bcf127a2c2c57a89ff020a04a42fe85ff19aa15bc71d86610ac9489e45f8daea4430c4c1ab52118b6a34f2905c3a70f15018e03185aaa41318a40ec8640a3ff189491f51d78e0646e63cc82d51df5449649f8623216323cc31f483f907e0d5a84cc31316253d7604380850112170c5018f5d0b55404e15382ad07f13f0e26484c30c113e3e15283009ef7172c7e14f5d895e018a77dc6230cc933fe35a86251922190466bc38f03e20cfa5f8c3c919ad2fa64ab88cf1e9d22fe45f8561142522fe0058be913d622fc1e487930152029c67f87510ea61dd43df48bf97d227ac1e4800b140e18d44d3809900ca25a403386ad0dca1b8c45f8a170eda24f44a48b730fbe1e243c58e4118522ef40be85b90bfa0e9c77d83f6917f2fa44f586ad15c227bc0058a07079233fc04280870112280c3c983e70c6a02a40538067117e1d5433c8ca113f62fc42208d818ef6154a45fc085010e02243568a030f2622fc6c0878a9d1f1d8c4ff4d81871e0e5470289f299ff1b9c66bc79912ae188c90d48bf8d5a2fc43bc88be97e3002c25785a90ec63a3a45fc0650442002c50388bf137e0cfc4fd838f19792fa605480a70146021c5f48a1317e21b9c66b8a170cf61d443568ae113de0d7c1388241014e028c13981e904e1335e0058a0717d2284c5f886e70eda24f45b9893f11e61da41e48793134e02644b486230e02) (ReplayFast.packedGroup 6 0x21dc1ca831b174a44fc83a8ec706ee0dd426481710d62315c00781e1205d495e1148efaa29b14c418d914c822b0454045524d8d5a140c3a6524b8b6a171c67d853112ae256c46288cf11da339466885690f121e348c5842302f21164365908aa493002c1318050a48f0d8c72b520189de40028fcc95515c947ce1e9831b06b547c6087808aa3a306b406191d0a37f158452f51b1855e0c2a8d7c5b51b75465e05587c6a2630af41c250e983ca09ea853cc57109209e27e0c5d10f3606742b84fb788a63d1637b8c229e3f002c25784a902be05940398b0501193a9637b8bf09d1f114c35a8c229b5710846d4c4531845359618d8a4e9aa329cc53789a5147134c653782011471345e5278395235d33e653986bf14dd337e06181669997287c3308a4e9983297c5298d9514a100360058013001932b61008d2a9937188c31f4c09a362297a5f1cf4915512f7629981fb15f52e0e27784cb0a592c361da85a894373e4c696497581aa25d250bc1d303aa0614027814894272c345894a0f83e22eea505c04f04e1281e17580638016018a4ffc6b50d7e2a843838aa2800b090c002407b8f2601ea001c325000527ee1898cde93ef1ae466547178016060403947158e2a025438b49f38eb646fa002c793000927ae0139130934f00ec874407b864a01ea45fc0391e3d128625091f290b318948f8446189fe3a921ffc62b19810a860508fb683db00ec7e041e787fe429a08bc76110b102fe15081e681330b8c0f6408989ea1182043c1eb232d0216061811680cf038c062406580162f8a031c0151e89002e03189f700ca282c00586730cee19bc50b89eb14260bfc3b68945108a47e4119824b03e2195c209843b090a0224043808500ce3fec50b89fb0ede24fc4f58367013202fc924400b8112021c04280671ff6002c50388bf074a1ab44d389fb13cf16d43c649a780c627dc0328bf5141525a63158c5c92cb10ec2ad409997ae2dfc0448087010a019c7fd800b140e269c04c89690a96153c3ae85b30b6e326c19945d78636423a054c3d31d8d019e4b28a170ec602a44ab8bc70bae231403389fe92cb2d8405445d780c627dc0328a0b0ce6345a054c0a913fe302450b800b140e0194505806313ee22fc3b786ad127e24f45bf8af50bae431432889eb082610ec4fd85b50a8e1d943ae8a1b123b08cc89645d7917e1ab405489ff00ca282c03189f70cde284c9238a0f0eca36ac2eb40a99812285c0058a0700ca282c03189f7117e1dbc356893f128a2dfc42280670cee19bc4f58a1305fe08cc12581f10cae104c21d834913f5028e0e3810517ba04a2033c8bf0d5a018c4fb806514161944033843b13f5019e0328a0b0016281c45f85b50d5a4804672406380c6285c03391f900ca282c336865303e2021c0428089195a255c43080a31ff6029e1d28d2a8147279c4fd896500c6285c05189eb00ce47e465689571a12231405380a900ca282c33687510dce247420985470eb232ea4f3c063142e028c4f58cad12ae205c0058a071a62279c0e3804713e525960318a1700ce47e45c187b5143632b44ae87df0792002c50388bf0f0e16d41f989fb038e2592656c063142e019c8fc8b830f6a286c05380a900ca282c3368da70ea1018e03189ff0eca002c3b5893d16e61da403391f90152029c50d87bf1b51018e3b4800b140e019c8fc80a9014e018c50d87bf0ea61b9c70540638ed6251449e8b21161632b42298cf900c6199a67cc76b128a2c840328a0b00ce029c8fc80a9195a1d44338823313d5018e8fc891d010e021404487590c56312450785c315ae1a940318a02995b359403343ed8b8e114c238907f113d019e5098d5114361bb46a88a1b00ce284c0058a070a220fb450b8cad0016281c043808501121e5c4ad88ed0c0e071c4f38d3119f23fec12289ea995b32b450d43ed942622fc36386c51aa2286c0058a070a222474209809912d21dac5bb8945178e0f2c1f688a51d1e16ec81f847080cf284c0339247141d019e0438089123a35448fc806708d210fc38d8ad69aa33544509800b140e144448e84130eca27fc2298d990ed531ee0e08c7aa48f1ac445f4b8380ca282c05480a71705490e3c68603055a00b48e45241865e0cdc915c31901b53d760f891949b6737242d44daf8d762c0a6d5c08701121c6c3528f5d0d4535863748e3a9a6b26341c2491d923a019450591f90ca127be28886e91a6a39c248ec065141627bc4ff891d142e19b433a8a1313d636bc229800b140e14442e386ed20fe36ca48ec065141624748fc8656923b24740328a0b0ed211a4344821b03e20224043808524823fea48ec9ef13fe114c0328a0b0e3e19c48fc89eb1ac2195c0f887730466269c4b48945127a21145908af51616199c33487590eb618ac3178b5f1ed21c1487d891c9ac3002c50380651416171c3b98945127a2c846b04d238ade2d3c5f349ef9b56284c8fc8065141619b450b867113d6348c4f7865703e2490c11989670eca286c3b98945127a251c5908af511da48ac922c75b225948ae6588a0f0016281c33286670dce11bc35286a31eba48ac300524380ca282c8fc865703e2285c4f39227808e08cc4b34d239b56348a8fcc6ad117d348e0328a0b142619b450b8771127a2bd433889eb04660c4c8968d229b5736ac5e0800b140e144445f86ad0eca))) (q (q (ReplayFast.packedGroup 6 0x19f43b28d1f270b1ee430b4d1f80e6074c2ab8d1f1b7a407410891eaa6830254049938526820f9a9c3cad115324d5c55e533d95a24cf45315385876a4e0e5739350a6ff4dfc53150198f32255c47a8bc70c8640629c0c09526c14dfe5688a4d158a08045b5537d86164dee3df8752a6f32b445268ac51d32448453153778cea4d829bac233255d4aae1af92aaa6e74d8c73c8f45218634fc4ab88f51a1218fc55f8a9f1ce22a029b8c35f067d430e55e8a8915963a448618de69e8b39e45678ac715822a8c9b28f44a6df15849a6d34d153d4db65268ac5134a298a9b5cacf1546171c55c536988a62a82883cacf158e4d9437b9106a6cf2b3c9578ac69d4304145158ea1145d4d962298a84a6c7188c3158abea6c308fc0f7535f9a7e4d6e9ad8aa6a6bb4c6c0f75359a6b22b329adcabd06922a629accac9152e486455d53578b6a230a9aac1ef0cee08fa99dd33b26a14d4e55285c715754d4604a809307cd4d3e5fe863ea69b171c55a534b8b6a2ad29a4c33f068a0d7407a5347918631045645345953e2a8c6418aa0a6771d8499d5343953a2a2c551921915414cee99d864d2686441421d843d07060dfc0af868903de01cc12b82c2a6874cec9a0c64d0bde02549a08677047e07bc1c185aaa683007421f84cd0b51286e189845314354cfe1898af6a67b1db44a487df25d94cee99d837f22094cee2f786830d022c3488284370706057c039820b0586095c0f7533990d624fc3b58a3321322a9299bc47f09a210fa99ac2a51fc54cce0af818907154cc62c585270aae49d430c53238f26004c00b86e70dee24d46009323050a4c9c039532f974a238a996c23318e14cae42980d8a6532c7c1a9532782be1d8c2d585ed0aea15cc0098fd5264e0f9c1c35327802600f41c791e9030e06247fd8557028a0c4c4a18ce1236d4c8e142828b051a01bc254932326421a8c36a85af02c605949728017264b26544895323850a17a495d532180e612a4753531f8d4a1b44727926ba3d249aa98ec1b3035a0e3298dc2e907cd4c660d680c302394c5e229853108e2229c446531584020932578caf11df54c4e3378bf4a6230f3c1e88adaa61f1ac4374862b0cc61a5c986c7f711fd4c2e0df8603033e04b2984c2310df61992972c01525c9286e3158a1aa60f1afc6614bdd96823e542a78bdd0a8d4c168828dc90b5d35be6b7855aa6071d4c3a682db055e19c418550639d4e393c83153018ce24a5297fc323125d4bf62bf8c2498ff07140e38c7ea5f71f9402452f981de3eba97bc6b115c14bd61cd8e36a5e7216c62952f1838e0e945718c52a5df12bc35152ed874a0fca973c1c715794b8e97192e6a5d722743f652e985be1d4a973c1b709fe0bb4972c013002e24da971c4ff036e0bb400a52e18eaa1d3415d830aa5bf20e43f652dd895e4a2296dc18703a14b6600b8013002a252a96bd2750c39442e23a910b08f14b561c78346a5a709c413782b706194b46039843d0aa54b3e5408c9115052f46023877317a204aa4b3c04712cd4b362c78556a59708748f28656a4fb178493e52c98e164b1e183875092eb04144ba52c58a62371a8b6c6ff22d9426e8a4909a9df31bdc77c52c38a6233aa960c0eb068134862e385b50f1a1dbc49e894716e623b46908be6a57f0254049807302d212b495e830f0dba0b0a95ec7470e760b0a95dc5ab0b52057c95cc4a900e540663b78ac288970f2432e862d089530b61d2888312ae30b41f98ae1188a0a9c8e1817720314ade1d2888307e606ec30d52b590da222c3168d6688970e94189879912ae2574430886d0fbe0d4c1aa8c4515c231dc198801102f6132422552b386fa0de41908323073e0e7457c52b198ca3af2957c6f71afa32c2956c2ff20d54aae106833ea5530ef41ba42898512005256cc62b15b14a9e3a2861aa54b0cfc951cd1f068948ee156923aa5432b944aa929f90ee35aa94ec28107094a6e384870b00254a6635186a905ce1c2478c4b0581c63512005c00b1609476600591d8a3cb002c8f251eb801647aa8f3c00b23cd43f600590fc9d5b002c7564ea980163aa275fc00b1d7d3a9e0058ea6802b002c00a40138016004a00bc00b002d1b7e00586de9803002c6004e4f8016393a598c00b16612cee0058b3a80a3002c02840538016014a039c00b00e52c1e0058b06a52f080c59f82ad065d33663128cd89fab002c00b8fd49b97002c2f785f11b954a56005821b218a195426a91e4a5270f24567529196862bd464e875b06ad47a600591e8a1171804826908a9fb71dbc007c3bd001d3c6600580171fb539460db8e50885310a478c8606a51f11442828476a07b40f42b6528d8aae156c2c58440a517342c77d52898d521a8c173828ea50f002c00a8013002e238a942c7ad0d454a0e1de8d669c4f2c844ac8e26a503171c6b8527f88a639c46c1856ea4fb002c254807324f705642d55279841e3aaa93bc61b0c3a16042954cdf835a337a3a0c61b0e82186293ac18503a149ce3588a5ca4e306dc932526f884211c2936c1790f9549ae0af838aa4d30a1435252678dee2972505c67d141549960d785aaa4c7013c13452618de2269a92fc233046e081292ec10b19d5496e20a89f2a4b30e9c17e83f0a283143420f847092a7315c3f687f51072254c8a0502f859e212462b400f92921f7c49e8af5127e) (ReplayFast.packedGroup 6 0x2a9c5318ad1062a4f963158ccea7c72cac53b4b5d96ba25ea87cc5ab0b5206bc6e4809507c1320664093e51a3e4c140b294350b52170c1bf815f070649c41dd8413286e0f9c470809505be0234216843100e60b0ca1d93e321f21a1410b93fca1f307c433d90f9044550ee2ed93e90ec650e63df87530d0150de3d785a8a86b3724206808ea187430c5674d319a62293aa19c957286323d4684863f27293ede5618ac9150e2a9435a8fb6a85f2b145538a891d3236a2a16d0650b514f969f283e2a857509c2ab54298c1618343a95427a82e4c12a12ca6f158a2ad451693f7a7ee3a1aa11c8f9162a229c4a28771150e41645524781a7d21d4c3c087bea7cb1ebc9f2527f95022afc54f927f1459468e5388a6f14ea468c539541586ba0d029f4c48109a214a29f2cc81260a06bca0b85a9099a10349f24c8199020ed49e18d1f0776104ca0a9423284a2c342e193e9002e1774a0653e98b86104c9f48442a84b347c6409423076a4f0c9fc86790cf6110c223801700e216a427f877506161d4aa11d4150776104c9f18b0ca8431daca0fcb2d192950561da93c308262b9c00b8013088624d448986b51d1623c458a8b43128a1dac7ea86790cfe007c78c939f84662c02640d415076a347c1dd82ed07ba0b9416f85af0b5205941bf815f1902023280cc86d18d932069fc8413273e10ac03982c303e24064640867f27d532062e18c80a03319e480c539f8b86507ca108c81205a1a149fe879b26e2255c0f8939ea05b2b2c5678e91154e2a244788b431ce132069f38c810f36255c5e3876b205950862e185db2819507e2e187530eea4e42a0ecac515322b3c9088abca837114c9624c81a7ce1e6c4ab88f5178e1dac5618ac919022b32a0cc18319bd4fa633f93e8a82f03049de5415876a16a43d783e2a82721ec3af5411863614c4688540fa10e44fc9cd540ba6b21dac49f88f3281550369b194070f36255c47a940b9cf24e0aa04ce790f15501e54c8e9919422af2a00c5611599277e22184470036277a9fcc48109a2111a9f0c4d10ea54ece0378071076d39de23d840b0885347e68f9271002a4ecc9f093d51ced4f8632693f09cef4ecc68f8e7724e200541ee930506fe37242d485c302be0b7c17282ed0776104c9f093f927fb4d8c9fe867b1cf250043cd895711ea18fca02c78b28070e9452d5401958a298c9ffcae3159d4ff69fd879b27be255c47a9396a7f72b145318a4d1d3243329fcc01d0eea4f1c9558685086e01cc9f9c21105854f1e33c875309a211025d8c76f278e24f45d88e90a7c34ecc68f9271002a4fc41ee8dc90b52104c0f885c307764f845618ad115921e6c5fe8cd8a767347c938801505ca01949f9864d03dd49fe082927e9ecb4ecc5398acd14be1dac7b28c16a7ef3c0480753f58f1629bc1cd8a5aa7e74f540488e77003a00649828167277a01bc9f2d3b9088139de68f801d1cee4f9432693ed27e200540b181b70b5a3724254828d087e1a94337871aa7e30ba49f7c28703dd4fb61ee83df00294f9673b8d1f003a0eec20983b5088647b42d481b7002a0f749f2867f0cf24fae2e193e9a6c64f4c9ef879b12ae23d473c863ea7cb06dc00a83dd27c94f9e5688ac51596468c56753e5877647b49f1d3c90b864f865db938ca7b74d8c9ed93df948a2afc4c893dd9a16368a9edc64311e22dcc2b08991158d4f4e5268acb159e3a4411988f116862c0273bcd1f1cee19349e98dc927aa00540db93d524ca00529ecc76d14e94f5e3cd87990dda4daa9eac2ed05ca1a929e9c5a9036e005403282e503dd4f465268af715a14f3e43b8c169cef007422283b500de39da9e6cac514ee2b3c9e5c3951c014f269c98ad0a0334d8c2e19019278e190a80cd01915894f1e4788b1516e625143cd93c58eda2b4273bce77278706dc0d785ac9cef006473b53c196564efe53b8a6f0ac229ca9dec18102cd4eee52a8a5914c6297c71393b099672a9c6598a88a77312142ab53b7862a305a9d9d3b30ed62a1c5648aa515764ed673888fd1bcd4ece49f894510ee2c849d88c1714ca29a47388a70a763295452e8e7114a1347e68f93af812a024c1f053ad9c6e2b229d5c1490296061407b53a98c5619929d3ca950a622a8a9d2c62b15254e8e3748968a68f16d49a353a18466290a9cdca690a62299a9c1c63f0f124d2e9a58a90a67717bc2d64d1f812a4cec88283831a3e193433893609a3f4cec00e8d1f0cf211042669382a1f343e49ce939b273f4d8c47a8d090c864e529ceca89149a2b2c5628aa7146a114c64a8233020a4a44478539b92ae1e6a9ccc8f51a124e549cbd36326814e5655f8a9f1502114c1ff53418c86325452e8201148d4afe5448aa708a63a44909856e9a3f4d0499d83bb0826347c95f85c309ee47b49c8d38f176e4e4a95fd33b268244141bf8d1f02be0e0c00e80190776104c2d484a3095a13e4277844100e6121433e93910c2e4afc0f8821126c640649bc539188260eec2ab87bf0ea60bc49c7939327224e4c3b6893f127a2f1c4798b730f3240649c48027192a28344ea8c2d14b94e4607793910ee54e4e5648ac313222ff464a5391927a25245b987df13222adc8358a2ea71f2b449c6c76b165a3a4280cd36320324e245b5938b8dee2b229c4c6f7157d347e882815f012600742f78ae7094613bc22084850912)) (q (ReplayFast.packedGroup 6 0x53765628dbb1595536e24284810c2d53665378c9514e1535e5378a711a62189432154c9878629ba998cc250b52532499854d5a7122b92a69c3c314e14f2653a83d3279150ae99c848509024e143b2942aa9a317bc2f8947ca99f004c0b353858bbe4e12a15d4cd0be250ac20993d8a99b2c34a65c5a928d653260498dc8a7b353149ec94c795862a4454f934b193153166f094c39526279c55b53d98d6a325458a8945227e4f6299cd06508821a1c03784d10b5e2b9c8a985a902ce004c38783071f771e943a94c9399260ef453a8a6f14ca29a42298de49927324c5e3876b1f75324e43c888319964edc99c8a6f14e223cc64954c1a9021e346dd8de09997332c52c54bf8dda1bdc56345018bba1402a5ec63f157e3a5456054bb8cda19e422054b985ca0b7c1615489881a1aa49ea8ad7070616c40db9488a96f347ca5b8a91152a320c54954b79a3e4d148c88c991592320c56654b587ba17bc00b54b3988a296a6a9cac51aa62b3aa58c6710cfa1102a57c76d127a2dcc3cc9267132252b699f8a46a7a3298c18993d0a957244c5b58938810b02142bb54a98d521a9425686e70f324b92a53cc45276124a62f787111251529614294a38e0e1a92a50d3d5050a1a9435484ad0e35527e1c185b0a8eb2b445648a4b28ea2b32a4ecac9159a4bdc530549b965638ce5368a3914ee293c5328a69144208cc2e38e32a897512c5535499997e29a2a4bca751a9a2982133c14504ce051aa4acc99128552365d2948ca8d30234a3454939526264454c549194d2041451053b1a762297aa47d05914fd5236533939b1185522e0f7808ca91313fc00b5485974a29d2a40cba514dd400e4368bc70eda29d48018a4aa5d30bb4974547d9b96005c00a801328f324d4a108912a8e32b0c53a8e8d159151be1c79408a3232a4464c8ac29a3f23e458a8b89128a1dac54b8ce51549320673c8788932b0eec68f8c8128de265432693d5232210d4938843b087a5004a38946d011e51fc336852b0e361a9414280730eea4c9c3bd85f5213a155aa38d40127aa2c5c95d85ab011e0a141bf86a505861cdc38d54018f5e52028c8cc81132a4f54a378d1f07764644a0081b728da51c4339842f289951c6a0081b728de32044ca93d52322347c1dd945b290613fc00b947d28fd50068c88c81132a4f54326946f1a3e0eec9278b170b52499404789370952516c81d866f1faa2de400f51918f5e51bc1ef8c81132a4f543268d1f0776104c9278b170b52250c04784a928b61d9481d867712963f54477853115ee2fac18980c71ff6463e8f48344932b463ca38927128de5214a00946d1902347c1dd9191085a244c49b94790cf22652a3cc937011e170ca3c5191a0ca16bc1c186a8a31f51c4938946f290a5004a368c811a3e104c3d487b10bde177c56b948327d2419424289130c463f941dd918f127219e433f801f11de1afc4d2863f1ff623ec61287df2321463e48983bb231d521e524824514bd4db69b68acea90b49c4a378c811a3e493c58b92bb0b520a1483294870d4a24dc046808f07761b9ca428b771fa9521e640946f29034aec14287ad0d4951c6a378c811a3e0eec1da93c3243e16a4a4094830f6213fc00b85c30886023ca3894858cf21c6aa41c6a7070616baa40c2ed15ae0232a3fc013289951f6336871aa8f739a40094fd3a8b63f4c21f5451a49e250c04792d90a62193420985a90b5612a4a2d816720761214240817f12721864a285479976e3f52a37d27128020f828c7c0171fca004c5b5876b127e252447987df0c7e1afc00f87530cfa0bc447782011ff630948c7546b8b5216ac8329417277150069ea8c80a1f32b0ca008ad09fa701c49444c819a3e320487c83bb1fa610d4982946702ca1ebca26866d0cea51daa26c9370b8651ba7e9cd1f1902193487c944d287651ac33686750ce6516c7e983e6a8ef24dc49a801f11de51d69cf94739a1626427e9d21f15ce005c78c8935003e4e7c17f86e90d623f4aa35cd1f1902193487c944d28d551c649c8bb7126d51be3cd8b61127151aea35943b07cd513604a82e505be372490f85af011a0dfc0af8433289951b600984f7243d51aea1d841307ba519c2f794698bbe17ac6e5801700264b647f289430a624d5aa33cb1728cb50d42d4546395962a2456791ab154d40965418a47154240945175449a74e14c4a245461a8a650463c685b5152638dc54a4d119a22504452a4d11862601ec538939b14723444539541194be293c52e8a53282228daa2ac93d16e61e6ca2a4ef98a623be2793cacd15761ac4793545f95962a645679219157904ce0998268a8bb47bc51c545b899a103421f52f594ea2b2456692f514c151663768a72a8af24f45b9879928ab29dc5658acf25ea298a8d6d1ad147d514e55c8ab7273e290aa28d3571fc943e687c83e2a89f29d4530831506ed51361618072a89729a403d8a54a8931ac45504d8595962a245678aa708a614c431586e91b0940962299024a88f2b445648a87154a51164c884532887342c1ff47d18fa225baa20cacb0d622b3a87cc7af21f150fe9cd8a6914ca28e44688a20a87b4e6c5348cd5144150ee0498dc927854ff69fe94370eda24fc49e8bc710ee2dcc3cc9267276e25ec4dc89f1185950de54b8a7515922a9453083150a623b463158ed113214ff654c8a771596) (q (ReplayFast.packedGroup 6 0x29c453295579bce29caa30c8bd1fb50a5e0d68267087619c402a9305282e155c3268995052e17ac2f785a327d21e943d593190ea65184aab5559928a2c8464e55579d5a0c14a675461830605fc1a285d786ce050a14bc43b0ce24c140a7864d082616a46e4953d0eca025411f94611d5a059c00c8297257a0e3c2eb95549d7321dc18d8eb8aaab29d45648a8714962a9418d862b08a60ef464e837710f6241a2ebc76b0f1624fc4a2893d10ee22945908af516161e342eb87590eba514475c8a65147254c62298c9ca8a329a41de91ac8baf175ca9895550bf651446248a64aaab51445365531a8a24164532545190ee0c6ca9845d794d2175c550426784ce177c0d6864d08261d942d485ab099a516ca0b84850912120433b866f0c3205fc0e8807302ce337c08f8149053202aca288367064a0d141c795552759003e4fc898314ce003c54a53ada75a2b32aaac76b0f16550c4a487df0f1a16f42df944917d6009406c88090fa6027c76089f0a6af3f5400a8fe526ae250aaa4d39f147954ee5458c4914f151a65808ab684cf06b4209876504ce2ba4a34953b0cee5522a28cae92a7610e42d594510f4650ac352955100e6554ea8194ceaaa301b40ae954f811a0a3aaa6cdcf14095526aa4954b94ea292c8648accaa93550caa385b52919551e55c954594da28144c78fdaaa8727e44c18a952a833f6c533553f953a16d4545545195d21d944ca87b30e26004c00a94509a97352c2d4553ba8b63f4c5fe8014a8d319bc383942b1fa525f62f7946884cf26540d6897d04cd51866e4809500da057414981ef2869099e3e1953d0eca4d643b5894516421934a308267090a122433b953aaa7b3724a8285ef0f6554ee2d485af2672170c0a79319068a0d9c0a48cca84cf4d64a2d843f0b3e1a242d485af267201bc2e19103029e337c1a28267199551861c793b3087e19dca30497d8eca06b4326866f0ce2516c21f859f00aa16a42d7933900de13442e185ef029e533c66f870f0f4a1d4c17893b303a60d140a28ccb14ea25f45254ccb9aca1dac49f893d129221dc58587df287a332c1de8c16aa7321b443c5537a5be0812a9acbeb02f6230aa99c2ff148954c6444837b0d223aeaa97c31b111154b611c952b8212269aa94c36b1375549e2f094caaa4b059c14484ff0b59545ea848a90a9eb2ff4254942b0d4a09fca7a4bfd8d460b9c354478195ca29ba0d6c781082606b42e18bfd21f21dac49f893d2a2e23cc5b98d532a431bb47438a72aa2f24fc49e88f316e61e5c6a9532580264c926a9cac50c46354a992c015264a4b92a88c27f2a3e02325fecbfd0f021a04242847b035a120449495112a2e5482a91cb691b6d54862f88a751586372c56687130d7e50ac2ab893901d2547689e8a60aa2f1e045fe8681090a11ec2408929035a17c4a8884370826155ca8b80732a3a2e32a8fc23b03dd547620988f32a0636daa8dc33114b554661988a5e9b6f004c6db551781ce1dac49f88f31b6e54563899513a85602326dbc015122636dc00f5511888a0ed403780710b5e3a4c00c9288aa1f082c0f7519f83a6467aa86c0910e3653e2a78c5a9095a155ca3594f12a0f024438d55038e2653fe13f86a4961b058404541ad97fa16ac2d494ff0f021a042428b0d086e12242ab946b29e21c5c06081a5035a1b9c350808b041607bc114825b04ae052c161838f2a0629d456193cb1599540e3b58947179e1f443c58cf915e228247ed8ac0a99716b430c81a502cd52de73c876b127e23cc31f93f4a68f39e420983b50b52177c9ac94b70ed624fc479934b0c7e3a243ac8ac715264d1c55b4bfd8f0253fca8384132a06532ca7085c3090a15442208bfd271d537e10b833ea8ab1ef430e81a503a12ff65fe950d0ed624fca6f9454aa1b4ecc130c34104c20d12a81d5070826540aa85c5db0ecd54262b08a94aa0f541ca7e84850d01541e73c8413076a16a49b185df26b232043b5893f11e618fc9a554e1a9964c14a708556aa0b13e46e45503876a4f242d455018bc2177400a54ff8f021a0aa7ed4cb260a155c2f89416a9e70e6c1bd542b85121a928d8c1b501891e068d8942b29e652c433e806f00e21334221942d0b5e4ce47b38e9300324a6c353828f0aae025418394290f0153be7b384a9012253e42d581b50bc20314a77937ca9f305640b094ef00e553ce8d8868708f61214a798f67076a155ca7c94fb8bda1d9aa7cc5ab0302337c2bb8766a9e750aca7986e70e164a6c38480151e323f54489823315e153cea15868723621214a7c84370aae51ac99c85c3095a53caa7cc3b50d4553de5958a7517a629da596cb2d16c953ce35294f3051253d413f8ee2a9eb01cc14780e7011953ce07880e900e63d4449b88e31dce24e299cc5a929c216ba771c0131e324a1c7ea8ffb1dc6244a8d8d3390cfa1204242942b0e0e1a8c35284a9076a155ca7887a50ea60b6c8d854f18b5651ac38b80c129df3d4404547d9838e0e543ec54eda82e0d12a75c3bd06f953a611b94e78f8e41da6b2c3131ac953965508ab729a62f9aa70c1b1282d53362b28666a85750aca66841327912ff653a8ac315921ad47438bfd1d114f262e1938f279253843b654e38ed62fac49f853111e62a7c64a8aa0a9c324fc49e88f316e653643cd54df91e653661e994d8834f05344df81a70291) (ReplayFast.packedGroup 6 0x2b42ac1d0ff01de560a413d3692b0e209a793d4111c6e2ae2413d59528be565c2e1882712ae25645e389270ed62b247938a86ab2f516c2d45595a8b6564e2ed85a8ab231ac4394558f8eda24f45b98c290b8653b42d6558d8f7a176c2d686170b0a5152413ce87104e29c2ac5c38f2af7031c1a25369ab0e51649b49462a28728648a15575aaf655f4aba86b12b132b8452755878cee5614ac38a7507a651d2ac3c6772b0a52fc3b58945127a2c845b98ae528b956165678ad115964e8c5265583a1fe176c2bc9581a4ea186aabfc7d12a9d55f6539807b14bd4cd63588e3718821bac394872702fa130499a557b94e201ec52e5575872a01ecab8c78b24e749cc52f556f964232caab6ca6d0b6a299aab1cf6d270d3c860078f20a6d352fc3b58945127a2c845b98ae514e229949b48a72a6a74d4c568550d94ee510489f54f5959e38dc5655499997e29b2a31ca7507a6511aa2cd46315a13db67b68a989fa754843cb4f21812637247b3482799ba29ca061c8270ff1003e7e981ad018600c4099800f0c9a51649f48f209fa706b40618031087a04cc007864d1a424fa43388091047e34847b3866f0f7e4a8437386a1293216ac2e185ed1fa552660b081ef01153c8679087bf254151660188f210d4a50aca2c94990b5653dc2ab94f5250e0f0ca3f54f78c1a182c9505499aaa23ab413f94cea8b300c4a1586a525ca24dca7a82db04fe155ca148ead283305742d54f218dce1c2c94d928725ca3c847ea52a1a6061a927e9cfd31cca255c4678d09178e1dac543908115493f4e568876b2ac624f2732cae5293229b2690c5e10b5653e40d2873307db1cd430e40c3835a003c337945b1fa61a8c35487091ece0a22007c133001e06b4326841301861a24a92843d00620fb223dd01912ad0fb61f6847b1cca17d469085730026155c5fe80e729ea01cc35082e1058539961f685ab1a42004c0ae95749a4355e4a0c447baaca14aca8587bd2ade163c30b43ed812655a4ab8950d0b56170c95083ec806312b401840c3835a10ec33b8133082655b4aa58d21018612b473240c3826606b421c8413087619dcab6954b1a4255c4007864d0186170c23d93e316565164a7b447b867e0d141b580eb01c201cca30827f2915030e21c957108f6121432685ab0aee030c01f95798512522aab6c1330f7a55b2017c4ad005d0fb65438abb15a22b3455285110dda0fb2abbd50d282d55d6039827f06060b0aab9d2871d0e4b92ab7c7bd0b5618740bf9454aac72f4c5538a8908a641faaa7c3991fc55496a2d843f1fa61a8c3548bfd00de0064a9280930e3526be17f89aea5431dcc4a2893d114a2dcc6ce8c292287268c53b8fdb159d3046966836a801f4ecc09981ad0c9a18d4209800f0d1210fc60883b327660e3c34587672ae2553c0748d5b0aae15cc2d5947b029e060c16283b705320acc35286e7228629d49508ad0a2871dac4a2893d128e22945b98bcf0fa23674aa3878b0f1a13242dd87f10f962454366914318523f6c53b51439db636742fd91c703da06842388adb22862a22aa7d199220a553a608c3b327665594ab48c10a8330234a304c11aa9e1d9c07490fe801f4ecc09987bd071e06b43268413090a11ec21d86772ade558cab89419182217a42e1838f2a9e15d40098bfd0b4e03140c483b7001e0acc6c9400f8ede003c5e989e7157950662d594190aed55c6049950d0bda16aaab7c1332adb542ca6d556b9d0a16a2ab4d5650bc254342d5556791c601ec4985565895a17742d4554fa9160a24159954ea9171a94503948b0e35558e6908abb152e16d447b4d218ed624fc5bf935b0ee624f45b993d7078629b45338d2114d14da67388a689e0b2a0c782936908e155862d585af0bde3722aafc37b2abb0dd40cc8150aa2b0ef49db51539fba11c41a980ad08a2113458f4db380a60da41344c1194ea292c76c8acc97031cb4153872692bf2a3c54e8a59174e28aa4a6c37b06ee0b4413d491782b201ca12bc51108a60d245c08470826704cc2f881ad04ce253434580910126193431a841322a616ac2668159034a0584a7c807301161b9c35082990eca1e8c0f793610452096c12b8677058610fc295838f076618741a180ef122e2a1c55d8aa5159a14442298c110cd1245e3b58945128e551c4528b21179e1f4448b8a6514d2114c33449179b3a41e43c5878d0992018448b8fdb0d9925362f880931b65099e2f8809322a616ac2668dc90e0e53e2099c1ad0c9a2654133843d087604cc2ef85ab0b52505c87f894d12be2ba4a8a955b802605747b2d50300e5257e2ef85a9129a505c0a7955b1eca1dac4a2895f16420e949d8555b868a0e3c4afc95f1ecb29d45648acd1b331ac489f495f8ed61e2c49f887712be1ac4538831b1d75257e539831b077a257a4a6c5df0f7254f414bc7070f6504ce0d68267087619344ca82971eca1d946a581330d1104d600f893b129624e4499876b0a22114c6cc413395d21f0ca8a80130e26540ca7a86a50f6602642ab894d0b4e168c09a813301895456a8a94619faa0054943801f10fa5182aa9cb5b12ed3d96133829715d24fa40d6864d0e0e1a947b285ab0f4a4c0a7b2c7070d4a50acaa895531d590a5e0d6826708761934982814f282e155c14b87650d12168c6ad83b3068a35947b292f50ed625144939547077a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15403795a928ee16a47b387630efa440c6de8de2a8ef0e3c90f87612b264f042d7838129ea571c11481ef079251daae3d4f5297e56ec46395c592ae342465855bb95062a84ac6c4532b754fbe9f78014a7471a8c5fe86e71faa2f4c9724e398c9a003c4ca9373243e104c71c866f0ce210fc037807109a25634ae295c72b9216a42f493a30e3a3aac04653a38f7e4c0c9be875327460232ae4d5632b364d4c3b5893f127a2dfc5b98c672b0d571e90f932123da1b9c49c93cd126d5716007899526e638e4ac695930ecd56e61e49446ab1b099c337843f09a21934007921f082616a43d585ef0f4a25f43a99303002a4e8e16e81ee9e4f1c1c9904e39801e19344ca9373243e104c9d18689087e01bc2689349071e3c9c71c93c128be52fc9ac93cd97aa16a29e0d1ed011e56da71cc7bd2b1a185c85b85dd1ab6031cadb878b27824e9ca248e38a7834f3471b93c0ab6f1a8c5fe871a9e4f003c4ca9373243e4e8c344864d087e01bc9a4838f09a2104c3b284632b6e56e49ac876b127e2dfc7939586ab7324a45fe91ed1286252c045853126ad56de4ca937329cb177c2d453cd959a2fac54a53c195922fac54953a38c9a19dc21c91e9231e0e141c38717050a0a0449c88ef126a4e8c00f5373899a0ed48f4864d070a0e1c8c781650e2e0a1414094349a2353249ef400f801e4f3468893c10cf24dcaa2ec9571a125172741c0951d05399673286f729c94f0600793cd1a224f049b9d0652b6d4dbe8618f4526de4dcaadbc77b2a4f4ce42ab54f1811a023c0459324a783003c33f95b72a4e34449e08485279a155cab493cd086e003c242855701e201cc07495271a2256dca7887631d023a147a855b180f6296aa93c00f279a16342ab8d112a4e19e4ab35527801e4f342c685571a22549cab3d0652671549e00793cd0b1a155cab495b71a22003c33f95272b624f3421b858d29e2170c614895710da559c6a855b1958a29dc5679575949a56c45315527801e4f342c6855701e2309424094cb8eea42da9e6d3cd001e3444221867f0cf20ed4adb8d332ae94f6e4ab8c28a79b003c68884430cfe19e422295b72996104c1da8071276656e40f8822103d61aa49e693db19020f4cab654cb801e3444221867f0cf212149fc95b7132a0ed4222807100de4ecc18895b9044207ac0f480190d52549ca6587150bba0bbc99255b590da328a782c8a31a12514c78283ff196256d49b28aa2ab6b3424ada823308a628fa6c2cd851531343e03d8a5f146e08cc37683d31a1e2b92ae1d3e328962cac5328a3914da29cc2298e2704661bb433455c18dda56fe12288c6ab770f246f655258efa0d0a68bccbb146d3446a928d11087a003c33986750cda1934adb8d172aeb55d4865557780f60e5452f8ed9146d55a699c93051b92526e04994169a2f1d8c68b85950b1a526aab3c07b1c67509c51b4d178062155cabb85ab0a5601543ba877d2ace345c2fa81ab036a052c719807b2195559e01895690c4206140e880e32af2559c49b55259a22003c33695b72a4a34ccadd55bd9db2291aaddcf672b7534ce5fe80311a65549600795b70c9a19b43398d11087a54946e480932b75432e53b90cb159d56ee98294170ef6155aa92c4ad0a561dec3b187750efa155c612833f01e255dc1db90b70b560acc74286a49a23003c339866d0c9a56dc81d95250ce6516c32686730cea19b49d995b90ec63444ab755b9a6720d12adbc761001d35466a88a4ea193432452255b595064e7c51d55b395ea509aad6d5ad157156c635f8b7a84af29945368a6714e6095c53455af952a432451e55ada192290aad5c5b5157156a61a2833f06c203d2ad3d4271479569600f8c411269568e0099460ab1f21b4a134f9f9f3e4722091ca7f153a2adc3158122a84f08cc6ee4f218f1a329e1ca83a5149d329618d8ca4917f1e343c48de10d622e945394827811651820d6c6e715c904ce45f8666801f04cc0d68413001e3c84413866f0ce2329cac794272b463c1c209958f284e3c8cad1ca191346278453b8ad1149a2a2455e8b2b25fa08cc18d876b146a2bdc4a2804712ce0f441e78845114a4a3c127847915b641e4151850b0f95563eaac94632ab23c8e3b6894516425174791958eab170414778555995a22b2c5268a89154e18ac9fec4532ab1329e0d688270ce219bc00781330c9a4ff4ac58ca71e0f29d45648a4b0dee3c1c6d14ca7ab16516c65395a19e2a563e5389005148d562e209945b2b262b44ac593e2aab355643b853fd801e06b44138671026619bcab795a128b6563cab795a10eda2514590945d1a820f4c2d6814f27f9568653a8ac914962a5c552831b1b4618ac2988f92ab1f04cc00781ad104e19bc338956f1e4210fca2d864d2766563aab7ca77159629347b6831b046618acab7882aab172a6455e85b50ed624fc5bf854f2b161e325b7c6f716de3062acfc58f184956760bb83f8ab3756643b58ac9150e2a5c77c8aa4ab3324fc49e8b7f16e61e5c37b958795422adc1a48a92a6d31bdca614df18f361bdca6948279e42003c09981ad2b0e4da46f88826aaaf52fc4a2893d124e2dcc3cc83d314e22994aab8a6cab071dac5b1cb631e55509ea1390fe9be31ef4aca8df112821dbc97a4df1a97e560c4a0876f14ea2b245438acd157614443588df0928352fc4a05595a286) (ReplayFast.packedGroup 6 0x177c189894b12761dbc229897d128a251c5e38dc71d5a2c844768df50a7214dc14c86671e1e46143f653df801e519c79d921f127224d42e193df003e24dc3748bd2a7bf003ca3384132ac217c42f58165129624e400f8935235624cc21d897c99cf170ca368ffb25ca339c78c4f15a43e1a8c78a8938a6472b2455f8a5d2646291a70ac047020a20fa375ccdd0dd6385293fc5e90bba49fa9e3c28103dd4e8e7828956a72729345448aa711a228d2940ca83158e4a0455b537384a60bba9abcac314c231a4564534f86262222991c201232949fe9ab94c6a187430c97b8acea1871e546165025ab562a52706c7f70d2d347e9ac876b127e2dfcac393431a3e2a548d58a789a3f1dac49f8b7f11860d24ad591ab14fd2f46146838c923f47a4706918e861b247c3bd830d0aae03a4991800f123e2f444ca8d1f285a1d843b18e81123e104c007830d17a24c8c61289950aae347ca1685c320ca1d848f690c3088201c47b385f5012a13fc93f4e11941a27545418997145e291c7089024a66f0f249ef527f8cf61dd418593c6a1874d8c8618e79297e1d8c3cb934f24fe2b0268fc0e901e22f443b08d1ea6470c3448f858d0aae03a407889950ec2567c0078bd11a3e110426894ca9a3f10dc33c91e900e64a74a784bd18c9a10f43be91ea923f003c1868413123e12142a88bd120ca1104a1685af243e134468f85c30d0e4c8c9b1933703e20834a5553378d0e170c1a18d5b04ca168c2f59439271e1b9c5e99392a64747b449c89130c462dac0f883451ab60e042d186a70eca3c563738e3997a624da5d8c3c91761347e186800f123e12142a88bd10af24194a72876697a3193421e918e936f4e3c1e49390923f347c186855701d203c40638c25001e265420989b717a2133421b8f670b52170c71c8939011a023c48f876b127a2dcc78a8e8125ca4c8c3cb4f15811e0234499876526e64b6271cc00f061a104c4ca8c250aae03c40748d1f018e26dc5e884cd0b52170c21b80530d0e3d9c71c933723da2b9c2f4938f1a0656e25e8d1e900e60e14140828528f224e24dbce390c9a10ec21e86711d5a47a414c838505020a1449c8933006621f445e893b28ce247c47789350b861dcc315804717a225144a38bc7114a2c845e79077251e4c244db812e9c73104c71c8681086e51dc8f4929d00e538e621d843d23d201cc1c28285050224e4499893b003e24d428886e90d6238ea68fc30d001e26542ab8d1f01d2309471c8f1520ca1a1c029942d1ece564c2e185dd266e24e4499891f12964dce0828df8a66f083400a828704760c1c1c2833904d13c562ab8e3901d203c42408437270a47a40398385050a0a0449c893528ce24dc2e18f149c73347c07480f10d0210dc8f48073070a0a1414094f10bbe519a68fc0e901e210f48f48073070a0a141408939126a519c2e185df0f073c5449b430d801e26549b98d1f090a1834186877b0b3d18362b985a8861b347c24284430c9a003c4ca9373243e0c343c1859b1bc50c364ca800f26e6564c90f8d1f090a110c21f806f0c9a01c499b8413061a38e4a72860d16df24e4499894b126a2dbc49b460da9c618342d44e77868a04fc19f4b6f8ed618ac5b7460d8bba1834aeb4e39a9c6564c90f91ed1e4e1aa449c8943011e252c9d185310b862fac2d680c707020d12186d5930b42118c90f868906ba356c09e830d1c7224e4499801f129646ac49a4e39a9c6539438a8501002a36b611d93ee861b47b45fe8041061a09a268fc00f132a4dcc90f84131c72111422193f91cee01bc68f86792b92576ca7887651b59576e8f6946f070a07acad455d58b6a2a4a6d6c9431226007c49d894b0c461afc6d68348ab93487c3b094e32b91572e143940ba8de0e129abd35928161dac312893f16fe561a94ccca11569347e71c8445096a003c9fc8443132a4dcc90f84132532572c33e935723da347caea85a91ece170c2f48015050e0e141c7938f2bb23244a6155d995864e245e955d58826487c22284b526ae01c48f695d50b5217d427f809526f9575e00a93ef1d560b743a955d581260244ae9c71d26f9347e71c8995001e4dcc209921f088a12d494c84432b9619f49ab91ed26c64fe457382670eca16a468f81f12ba5347ea63864316d6347c54b85b51575574e00a870f27de0b747dd53579272250c477808d122600cc45e808f011624ec311876b0b6a4d5c49f8b6b0a6614d45bf89eb0a9e05e43c655cba53238e4007899526e6487c209947723da4d8ca05547792720234047808b2a454a6671c8445096a003c9fc8443132a4dcc90f84132b26538cae5867d270a4a64a3b938f2b9a573c298936327265734ae7876b127e251449e8b6b2a6a23cc5908b731616068c0138c950c7e425c50686cb1be657468eb8b02ab9f28fc7528aa0ab9b28f47528a92a7270f249c95477a6c6264c5048ac3152229145628913153e2afca3b938903ae1dac4a28bd3199e2c842e880b12612269c1ff52998d1647b494c89391286244c019887d117a252c3118c990ed614c45b585bf127e251449e894703fe1fb4030888916422c2c459918713e5572e007899526e6538c71c8e7727f2487ca7295c9a9e247b473c87150a024c9414395c7991a0e12a71c1630bc216b2a3bcac329c62a4271cc00f132a4dcc90f864d1c7219b433a86732076)) (q (ReplayFast.packedGroup 6 0x19e4832921f0cf60c34047808d285a3d9c6734135829a003c4ca87c5026a257c596841324fe13344be91b11f3e51da596c13512be2654007814d0f8a25f42098b2d243e51da596c995001e3a043e2495f932a003c0a687c512fa170c596895f2962133490f85af12720e0435386e70e0e38e24afcb2d132a003c0a687c512fa04d418686870902257a4bed1ed0b4e2f424afc41324fe13344be927f0b4e0e34142828b0d4201cc0c4895f29de51b2596c1350f8a170c0a6800f132a104c7028b2d296219f4266921f1ece24e443e88bd011a24cc489808f0eda251449e88a516e62c2c61489370bd6177c96c893b08a637e48278de508e214145934cdb9e4e4c8466d92e4965b04d43e2814d001e0c344ca84131e2a25f67cf895e826b1f140a6800f132a104c326803112fa19c433b8b2d24fe133493f85a717a204d48d8d27f0b4e2f442e1838d050a0a2c039818926f246c4a3653799272007c6978936965b4e448f181358bd6177c7cf813492fb19343e2814d001e2654596897d0cde4de49c8c28d1c2e07ba9bcc03126f23c562e18e811e294de62e187070be217ac7cf942b129624e4477893308a61dac4a2893d16422c2c64e8759189125f60a68b2d006219343e2800f132a104c344843b12fa478eadb8e818b4e0e1a596c7c5029a003c4ca8b2d0cde478c93f84cd0b4e516c5e8927f0b4e0e347408285036a022c039932783120312740d27f0b4e00c41c6828505161a84039946d264e062474094f70aad49fe2d783810d51478e01887070bbe4fa43d292a0965b19343e2814d001e26542098689090a120421d8439006225f4adb85a717a200c41c68285051601cc993818703121ef43108e81236217d24bec5f11f3e2cb44be4f9f8be205940fb946c8f8b05340078995082616a42d592bb099a12b414287c51f3e52c41c2828502c62c5c15e948b02c6478c7dbd5231fa93e7e3e2830d029a003c95d82850b56058c2d484ad132a104c1c28b17057a257c596cebf1d5600524afc9391262244c477876d04022cb23e2c30d029a003c95d8285132a19344af86710cee0e1412185a9095a16ac0b192bb050a1a9450386e705322c5c1c795112a1e522c7ea8ffb006624cc3b2876d1296251449e8453232a2c845858e490cc604243e2495f801e053495d82850d4a19344af82c30e6e0b84187495f829a003c2d484ad0b56058c95d82850d4a281c3268b17071e4f1c49c876d127a2dcc4af843b0cde250ca4589e70f46536c49d495f811a1a943448707126e0f24a54478384760bba133c6f7148d0536007927f1e763d9c2e1895f04ce1e0c0eb814d132a104c9bc867d2b360e1414380150bd217749c793911f6e1dacacc93630ed624fc4a2893d128e23cc4528b2116e623b46ce93950f2e18fc5b58c9505b21b2c3c3802713aa2a845418f9f156d566e4af9379296201c4186800f24fe3cec9b485aeab33251449e8bc7114a2c84585878b1b3a4e5435a86cb13aa265c5508a83156e37e48278c4920ee02e43e354ab958a3244565537984ce0534186800f24fe3cec2d7815f1ece170c3c19363132a104c343937929560e1470b898d05024fbc03985e90bba10dca6395990ed6558e56494e59576532e8d78a96a9574d8c9bc85c308260e3caec94ab19222b2293fc95f04ce003c3c1814d26c60c344ca942d1efe19f41408385071e49fc9bc54ab8eda24fc47993632682576293fd33719224c8a4afc14d0d02003c3c1899512be3cec2d78f6702be49fa776c5311dd949fe2099409071e0e14140828700e6005421b927ea7bf52fc3cb42678f06053400789952ac2058c9ef82670cfa419457380150e1e0a1c11d830705dd099e9ef800f0f06053418689950d0e1204133956102be104ca68870f050e0e141dc9479860a3eea133c00f132a3dfc140913104cd4f7e0078783029a2654ab0816312be17bcae58014a30b2b246488ac292bf3dfc140940a8f07003ca3385c31e76487c49c89350f06003c0a694671e76487c046841329a112264af8ad0829b19348c2814d0ce2099c00784891e763d9c3b395930bd24fa43df95d6a703170c2f485dd2b36558a9b4c15f077133869b48bd292bf298c54c8a3506263382133c00f04ce12242f785df0f4a4fa4aeb44898b523dfc6e48281270105360079185061a26540a6864d0826122433b895f1efe170c79d85af1ece057c039843d27be4fbc2f485dd2b3651629efc23b0ece17a40314f7f8b5216ac266815f00e5257e14093c7070a08a41c793ad12be1db49b38945127a2c845b98d3f1efd257e3b68945127a2f1c5908b7312be430ea5f88c692bf28644d189e114c62b2c86193a88913193434484390912170c79d85af02be01cc1408385071e53d4a5f8bd3293912262d485ab1b92057c04a8073047e4f1a0a6c00f230a19341868995082655843b2816302be4f7c2d485ef0bbe4fbc00a8e1704760e3c3448485091210ec70e93590ed624fc0e9836716fe0534a08895ea7bf55840af876503ae193431a8413099a3724039809509b20a6414093c726c20e1411482430cee0e3c9d6876d128a24f44528b2115ea4ec49108313232a00dc1a98207033a20d46ce83c50fe94616326800f061a104ca3385c31e76487c2d78f67127224c449a815f27be19c433788ef12661e0c49c862b117a21f401985c30bd6) (ReplayFast.packedGroup 6 0x4a4a596c01d08661c5411e807304fa0bbc2bac2b907090c0e21a842d086201cc34283030e2a51bc5a24443801e103409a85750886050c33c867b0cda170c00e801b08262cb4223806f00e24ecc74982212ac2501cad48df11656255c47a94d6965b050c3bd8143001e103409a85750cda53822bac1430cda19e42ba844700e2003c2068f670ec2110c3b1867b0bea02543ba8b2c8aeb003c0a1840d1ece1d842d7815f026a110c33d86790cda2654209843100e637f42ca857d0aea4e726fec00f081a16bc0af843100e6050c7b38761026a110c33d86790cda265420987630aea4e7461293fa8aeb1e4c33d86790cda170c2fa8dfd23d21dd41c282af0ae937f69cc93da8887003c0a18443081a178433c866d1bfa277e4ef85ae9bfb1634a9349bb95022a44a0d8a9e8887003c2f085dd002e050c3dd840d0b5e057c22189950ec22ff433693630bb619ec33c85c3003a104c72a86111bfa111c03881d11f760d841c289bb071e031ca5593372b9a573c298854b11822dcc585892f0f360d2c7a74fbb87720e126fec7bb082610c403983050ea61b9c0e8959f285e4e646fe4e55881a16bc0af85e10bba005c3dd866d1caa4fe43bd86209cab1eec33d801d0b1a10c43108073047a1d2439a8e548287003c20681430b513a068cc94ec99274a9c30c459f85864af43a4861c861b13243c5425d96e62c2c6f88a8904a72a9c7b68c4882870c34007840d026a3a042f585df02863eec209842f086a4d643b58489127e2dfcac38d9904ad050e74085df0bde003c2068f67002e17ac00e8135061a006c2d78e9300da0a540bf806f23324ce42e189950826167c0a1842d27b1050e387814f0826111c29e8687060e4d8c177822904a6096c12e83472632050c2d18c92a2af1e1c35a8eba99970ef4537459f8c9a10bc21a867100aa167c0a7834526320d9c0a58ccb14ea55541cd8a609d03104c007830d081a04d49e4842f086a4a742e1915728be3a049ac51578b86176c8ab9458a53b10d4217840d0b8619c494e959326be4de653b8a9926ef3f4455e535fab424d1e53a8a97257f3f4455d529d8b8655bc8abd4631d032d846f8cdf10f2d347e52982011479339e6738a82861b003c20681350b5e057c7b3830d0bde17ac2ef801727d2347c7408fbba68e10b43404e81801e10342d7815f026a0c342f585df1ece17bc00b93e91d013a3e1d28d069d03347c2e184131d023a3c21594c72ac63c563b5941f1a7d3a3e387947900e53a0668f870f085a10c4343807306063eea68fc4130c9a10bc21a843300e609f474093590ed624fc5bf95871a3e1a249d383031c6e0e3c1614e818e1e51e2670ca63136f51045704489952a409464c8aa2861b0c34007840d026a170c209848921f22f044ab93df27cd1226007840d026a0c3438a85af02be3d9c2e18995082610bc21a84330d124e04039801706062d141c793ad0ece564c670945e861b003c20681351ece16bc186815f132a26dc1c08e8108260e3c2e184889d031d1c399801d082610bc21a86712702005c71cc23d05dd26de4ca8413136e4e3c1c28275136e4d8c2098e3915922b0c64a86b50dee23c448486969c730e144db85c3082638e421584310f7e176c69f942115022a7c77c8a909c7301cc13e80170bba1efa69fca8315e6339e5498aa1176314c46244b4584fa4dcc16149b788261934217843508664e04039801704fa4af2186c00f081a04d42d78f670b86104c18689b6965b005c185857488870b6c221457589e213fc3a94489a9562ec48c2444384fa0b9c9f08072861b057c2e1801b0826193421784350ce210cc02a80732702005c13e830505860e3c8f480f72a164fa42fa91030ea615cc2ba81450dce12245e9879714c20914525414d92ae18ac6848c18826b3d9c0188bfd002d003e09a800f029a110c1c7830d0b5216aca338f7f099a37241c082bd297602549bb940892bf2b2c5418aa1156e2b1ca5f8e2718310c3609a876106191f1665d8a44861b003c09a8443029a3cec2d7838f0f8a0e0418694090b860e3c326867303de1d8c114936729ea52fc69f95c52b750c360a6800f061a04d42218f3b0b5e057c73594ba8f8b1d8479d85c312be1f12221c14d026a003c18689950886519c94e8f7e88871d8479d85af02be3d9c2e1841308861f141c28281050e01cc00a85e90bba2cb473c936f26c619fc21b8789269640949a088f111f22dcc5c4935e965b01cc20986750ce610f4a2f94bf27461e5a3e2cf3b243e170c49a94f1243e24dc33a87c488873cec7b385c3082619b433c867b2976110c25a895f070a0a1c00a84d90bd217743bd8557018e2cb452d8a6314a2297452a92671d1d2cb65968ce727322d144ab8e07148d339e50c89a313c22b2ca6e94ab257e2a9ca1785bb0756042c37d8b02968b4d8c9cc89570f2e4e2437b820115062a842298b44965b2adc55e93a1255d257e33d921f126a24dc3e2d37511dd053609a800f029a1f1458b85a90b564aec0b18381057a1d8426694bb095a55e426694bb095a02348ab47c5829a003c93f895f132a003c18685a7076a419424287c492fb062486b495f932a003c09a830d0ce649fca2d85a70ef61f1686b81890aad05360078995029a4aec1428384829b04d43b0814d132a003c7408d32829b26540078e05026a1d8409a866d001e))) (q (q (ReplayFast.packedGroup 6 0x16a40af84a500e5336e24591a119b607c41079375071a0e140b2815f071e01cc921919512614dd658b85ab02be01cc148808d248712942d451a18916003c10c8656a1cb12642d44e6782be506a245c0c321ca52fc733848aa1cb336c4c690e4a26b156c8d0855295bf2b7c0474cdb801e195a245c3bb28e9048e30e848b0c35030e00786710cde030c099842902464b945688a8902c62f542e181b70bc217b45e88aa70ed6114c49e8b0b20fe31243738f6d0d4a0a1432b814d043d2f5609984291ba24b92091c0c3085204cc0918bd529f641b25eac123018619c40078bd50cae087410a94fb0b8610a40998017002651341dd876b127a2dcc66d815f07620e1a5eac9c70d4a1b9c5ea4123818610a409981231ba241b60098fd48247030c00781230cae087495d4d7d8a62358a091c123018515fe3738f5088531c2c89a41238ce2003c0914253a262087a091c76b127a2dcc0914133895a1c2435141238cae26346d386a4818704cc3378a890ce22b2c091800f04a6556429e862b149a2b444f089a31432170c31a855f0bb617a42f68abd25ca0b143b5893f128a24f44a38845114a2c8457a88ed1e1e08cc64e93a909d6113437380c325f228d40238429049e140c178937a84a72b442e1876b127a2c2c1298a4d0c562a64568876b128a2c84984894711da27844d18a190b86176c55e85b50f1a1e2430186bd03824722099c57f0246170c337867102662a1c5648aa50dee35f460e41338b861dac4a2893d16422dcc58587970f362ffc37b8a0d132e2a0c5508a47209e114c6fc813318912dbe1d5906c8aff048c007857f0ae715cc2a9457f8ce219bc09185c30bb615fc52593751591259e35e8af88aff1dac49e894716e623b43cb86f70f361e5c16c954d13aa265c5418a93156e16d49218ca0824719bc338800f16de048caac8a4d159618ac568876b128a2c84984893d15ea24fc544853d0abe08cc64e8451089a030c97c89671469030e526823313c2286453193d106264884847819d0172030a091d48b16de19bc338800f0afe048c0a6c5530ab603bc2d1412382462a1c5648aa515761bdc0a68cbe82471dac49e8b0b16e6251459085a90932048c506899715062a845238ab717ce171c229899d1bf231248278133833a1d6429c813282471dac49f87f70c561bdc34a86bd02454e0638187f482471dac49e8b73128a2c8437b83ff1962264435d812327021e5c16a89fd130e2954723903e92cf2c6c4b3457f8afe2c5c007948b0ce2195c2d585a902be511a2bfcb6f001e16ac82f857f0aa5522e5b7800f0aa615e43b344ab8956023aa3cc4ab002d518e2e3893a9bd737ac9815381997e048a8b0d53f27012dbe5b78671001e2c5c2d485ab02be458432b9447843a085403984a3094a132c04695d2a2c34584a19ca99157a50c68bd8a62a2c345845258ac914c250be37b95bea1372dcc84d4e939d262b42913c38707160b941484e93949a2a249138a3496df19bc338800f1d262dba99ed23b0f1545863b6893d16e62f1c84dc3c9285d2dbe58b86570b5216ac0af909b043a085403984a516dd426e0f8898d28360e141dd94470eda24fc4a2893d178e2dfc42288a516422dcc5859493285e28644d189e1159629345448aa714c63db499e862b16a239348b08c4915c2114c84d81950d7a2c0aa17c79924ce264450689d5132e30b2749cb170cde19c400795930b56057c0b1942f0cae07c410e821500e6128c252808d12723a4c49988ef0b0a08cc4b391b6a85f16ac0af8671001e195c4c6941b070a0eeca0fd3d1283e292c5648a61048a2642a0fd4af27a1506e15e83b8a81b24c449c933f11dd501e1ff8ac8a7fb005c0b185b09a2334445624cf594962b0c67a8a60a7f71c3c3d953eb874a29829f4c5c5164d4f9e1e990d88baf01542eb53e1947e2a8411993a8a7b347a49a453d3a6de2a829e4cf6d27254f168f495a8a7473f5400a949525b14e765e393c4a72308cc51e5383988a29729c0cc4514a94dbe5648c9915254d9e28f8500a6bf0ae4177529d8e0e2b5a7ddc62b0ccd3c1611d950e9d27010c01f8576968b29241199366965b2a0c55b8d011525277e5329427147526ee5d28a6c932b1dacad9893c89134d64244876b127e2dfc620958688870e6c8c24143a7fa252a007c00f081a050c2d443038b2a309214ac58d1925050e0a187610606110c007840d026a050c4ca8b2d13761034209829513be19fc5a249df8122277a71cd36328610a564dd840d003a006c33a87150b5e3a4c0368295062238e2596c40d086a10b47dd84350b1a53824ddc5c30826395494e92a71e0a2cb433f941d26c652fc9ef8f452812095c4af940d12aa0dbc1b887f7166a26ea953c5e90bda005a94ece55081a10d42168fbb88264ce46e6936e9cab17742f080168607050c3b08303001e10347b38443026a050c72a80950ec617d272ac40d1ece170c20980170bd239547828fbb0cfe4dba7ddc5c3081a3d9c00b85e91caa3c142098b449e0b19d45964e55882610d4216936e9bfb575455b4b2da8be104c9ef895711ea2cb473c936327052cb6209842f1e090c0e007840d1ece177400b8135132a050c3b085db0b5e057c22185c308260c0c596867f0cea39e49b18d8528664f7a596c40d1ece177400b87610b5e057c2098b2d168b4f4c9f593370ac2) (ReplayFast.packedGroup 6 0x2c6a41fd25309d2249468483fe8d6728e44b48a708c931924061824d09161a2410d86b30cae1ab487e9003107e3ca610d865716971ab489f483f937227c45328a7314ce1bb43b58945127a249c5908b731616328439387990f2e341428383db069e306a359c83f0ed629c453986b114ca27c44bd94bf128a24f4aab892716422dcc2fc8c411c6e1acc99a872907fe4f7ca548d050b7e0a9481f4b1b937227c451c86ed18ba08cc682916b0f2e18b41ab86690ace13a45a549cb97ae44f45a386ad1635192612686490186272c6b2876b07a624f45b987991f123c8e5e3839b227a2e4e3568d92869f114c1a78e489397030c1268d8f14e51926061824d1e4619dc324883f8ed652fc61e4649a97e26e44f88a6514e629c48d586b10eda38ec5e994570a22141c1ed83d918350936061848b0ce219bc32486cf049a29dc5268a891396195c0f8821d042a4a2425484af00e624dc0ae80e5018a03ec3b3831b0466044441f80471469272e53b86cf0916298c18a839b0cae2b4453181f11725093632486cf0cde19c4061848b1396195c0f8821d042a4a2425484af00e609345258a8714ea24e40ae80e5018a03ec3b3831b046604445198047107d093624589cb0c921b3c32b821d01860854337867103e24a2425784a900e6093480288ef06360f4c0ae80e50ed6031449e80fb1e51401694484a900e612bc0f890050499400e078855a849b299451c88e302ba0394119876d018a25143b38845022209340238a209397030c32486cf0ce2272c80144758ffe22e423a500394c229d418a839b07a6400c6c9c87912ae0dd43cc82751b25272e06186490d9e19c424589ca99c3067c67053cd87360c541ba52d78c5e43ea7f9c4c92afd3c1e1188ff293971db449e8b731e0e272c5724f079aca1db449f8bd72aa624f457a8945164226e44f88a39149e08cc57b835707b23c1c4e5c6e713953c1e5e9866520d219a40f6862d0f9202b458d833299c30654096447588ea11dc25f85168c93030c338864914ee29344ca8ad08c93030c3388648897b0e741cf8371097a3b92324cf231e0d122e324800e8187030c24586d521fa33840af8de7a3d239141c54ce18186122c36b86ad19c235065708a6099c31ab49e8876d127a2dcc6148b758b864aea306d4550b59122e670941f0186122c33b860d288e51d2306c60d0dc2133cac294bf279918361d782b5070a0eecac2876d16ea52a2245cce1283e030c32586490d12122c37084cf0c1a379c6a095b92b264d626a0cde71a8216a26f3d4592b26517a306c5530c1a1d9a245c7bd00e201b496583af056a463c1ae9237070a0e2c07a83bb02c60f9c04a87670a5615cc96b848b15762b345688ac9150e26444a88de689171dcc49f893d16e6122ca54d4bf0f31525615a8384a9171fdc34a546d92ae342484dcae127613386061941f0d5a426c2e1949d0eda24f45b98c2919c1426e3c593eb0eda24fc49e8bc72136122aa2ac7bd0c2e1664a2a541f8186192c36786710db21b7c9f2941f231e47aca26c0eb06d5507e2e186ad283e511c68193d0a88f0f2456853e582be16aa9e8cae114c54cfe2298c490cce14c49c84ae787be0f740098ae6a6771dac99f893d16164e4499d878d207254fa99fc76b1a7e2514590862b0cce4cee8b0878d08a6478e53c85b514fd37ae18993e4828719bc33880c3001e195c8f182151bd60f741ef81431eab51b458b41438956050a6f5c00f0cae478c10a821d0cde030c99d91e91bd61d1426b8f550f4a16aa7aad1e9094608540b2816307023d526f5c0c3267e0e346f584cb0b5d4cfe0b28163070212ac7aac66f0ce208f40a1870f011a0bbc25287491ea9050e00b8fd51e3224d4499862b0eca050a99dd227070a05940af8291095601cc04684a508221d9423251e3801e195c33880c3131a478c10f933f2676506c0af87a707194cee10f8019131a4dd41ee837f15ce0c2c99d870d09de1d4a9bace6707194cfe9ba933ea3c719c44c680c3057a084c91b84ab070a2b9e1dd83dd07be478a255c4ab15cd478e8f18fd4a6eb1e9c1c2533f87160e140af83dd27da01cc185870d0a321d4a8f1cf19267e3fea8d8c6710e66263435251a181c20daa817c38d05de058c00a47d5a95a2972202d3d5036e41b2061c40501861f5401795b7095e40bc1dd93d5036e0054a3f502f805e56dc25784a92362478a3eac00f0186101432b8b170faa084c95d47d5801e1f54047808d0e363a5e35289b7850a4aea3eac4af08221a8c27e95b6896f47b414681ef095a1a94175871a880b030c202836d15a226dc531800f0cae086c526876b15962b3c374862b2882268c50c893f128a1fdc4938b21188238dc74b8697208e19940be84bb205d122e565862b28821fdc8728e96880b122c06194bf06da003c32b821b2342170c9ef895712aa25646848bc70fee249c3b58a4b159a2b24a0390690d6218ac37586950d2e1c9c59e84db096e10143ea51a18916003c32b8215043a030c9ba821b042a2c5c10e94bf0b5616a40af8073094a23bc4b4893499b7117c208448b891619dc06194bf2342336c1dd879912ae25545e387f70ed62b34564862b0d624dee8728694a343170c9ef895712b234245e389270ed62a1c5668ac91ce2379c55285db1575336e245800f19b6468432b820f26eb2c5c49c92438b56)) (q (ReplayFast.packedGroup 6 0x25243ef8bc70f321b9caf095e3165630b452755e38b864ef2af0c09d013e0fda9dec5ab249e48942ad94f92779577e1e49463801e030c34383db00ba170ca5887990dce3e162e1924f162e4aec7f38f5128c63e12a58c58b0b56472c6499565249e1cec399817f034a003ca5881d128561554071804280bb017468155dd80263c62aedc4dd0cc557663018601005a1fd445a85150846130c31f55d78952148c26b55d597fe3b943cd55d3a0f23b92ae5c0c106893f8677285bf1fc14df69be87532b930b6c35355bfa3d256ee1c3838502be459aadccd5926dd56863cc870315b61fd43e588550602452a5d4c94711da24fc47981c71f86182425f8c9a93631b440078f7480bb01745d48973136227a451e95a114861dac49f8945127a35645908b731942475c3659584ab4328f42fc89e9136225cc38f81958eda24f45b989451642475c4a487df127e35646d08f870cba1fc43e58bbd10b62b6c180819507ed3e1e365920a97531dac5d4805d01863e1c343559b8a2a18227c3c71f128e23b4ad0893f11e640446ac8945164249b43118d1b17ee251c47684691f0e2a3c2e585cd15b61fd43e588b50b7652b628a95209f0f24fc4799011128a2c8493686231a362fdc49e8af516e62dfc23494ad128a2c8493686231a3624fc4798bf716fe171c2e585cd1f0e566c3fc55a1814202744fc8a050b6a1822a56c65d295956162e585cd15b61f2cabcc5bb2aaf0ea43c64ba98ed6030c343805d128a21141278ba8a4db08c43818efa9b6b132431f4ba9975236d2127c09f013608cc1274ba9927e24f45b989451642475c47990110bf219745de893f11e6404431189451642346c5fb8ba91279459e14280729f0b0a147a88afd12953dd636895b29b6b24fc6ac893d16e6251459091d711e640445fb86231b6a24f45b98bbd13f225145908d1b1eea2a2c2e88adb0f9631564a487df075231543c64f758b8656126dac623128a2c84abc4d5991e61b248b38c9a9a3700ec01c866697532bd45bf8d1a8cbb188c49f88f32aaa24f45b989451642475c5fb8b7f0f2a068477d8663007213a4ab18c1a80bb030c1ed868700ba291202fd42714dd01763b5893d16e62a444e88a09132624fc4a2893d16fe2c8457a8ba90eb22c3c02e8ab52696172c2e68ca10f1a151c2a48adb055a131c936405d961e18bc316875900be01742768db480bf1d6c0d0819f0f3219741ad405d8bf22a444e88a09132611a460d87f90fde464444a87cd1066017402f842717d6032c6ac4ba9928a2c8454889d11412264c34584690e3e3dd455a934b0b8e172c2e68ca10f1a0ab45d4870301061fe456d8915113a1b34aab84c71f093dd623489931412274454885f91eea1e643818bbd12921f7c49f95a124aa4642ad9c4a909ad495617c9254ab43170c54f95858b0256128c8cb7f1522274450489932ac616f48c894f7898e1e227bac945164224fc5bf8795034241a43328663046213a40f68c1b11263dd44d38457111202c466894f717d531461d68c509b6b13a46da559b913a555a1edc3db1a0548c62dc9230ab3301843e588b915b614540168606ab2b162c2a94d1988263464007558f85620b2a9b7cda112c50f6e8c980c3157e0f6c9b186870ed624fc49e8b73148e4dbc2e19331156e171c55089451642291cabc8a470af6561649e8af5128a2c84119866706b2112407d8576aaf31e5465d55638ba22b6caac87ca9f0f17347c34d1b95ee08cc18e8d1aaab316fc8a2878ca6df23cc54989451642475c49e8af520222dfc4cb89d5141a36849b794ad977a52b2aabc009045a116c333555588461b2431f54ad8466481c68dc66706b2159c0cf8d1aa6df2a4c4cb89d5141a1e5433194ad207e108c2de936eaa430714304551189ca4562781c79712aa1fdc4ab88f51b76336464a8c9116661314154817d09c63c0c8ac550b927e251449e88f316422dcc66c8c951b7632441ff91d713220aa4262817d207d53ee4798cfea663162c9988552a9ef16f421354f5834a05fc0e8534f87fe13a4658876d127e24f44798bd716e627dc35b899103420b5481f8adb01ae3fc47ba934ea9af156c2c9901c87b7030ca6b83daa9df3bcc44b8424a9c31ad447989f7268233646dd8c91098a05f419384011fc552b63b6893d16e62514590893f16fe2f4c33190690f3213a40d08d1b9f0e306a1edca4714ba1db44a28b21127e23cc55f936322421b2c4cb89d5141a4c8ca5683ad19760f6c3808d1aa9af1db44a28b21127e4d8c37b8bd30b861f14a5dc7f721ca2ccaa58c5ab0a4e162c8e58c930e7606940bf800f03a2123c09b8554a95f15e42a952cb80e24b2aa45c4a5011951d637b8a70a8b3522c49f545799d2291aa2ac5e10b55243e24c86948c93243c4ac424dab1e255a061c24d0c92030caca4bc197822432a0fc5bf0b7a315a99ac5db0b0215da324c649049a2b3437680c314ea122c1e98ae512ae255468488771c124cd47948a75159a28544cf92f514c2525c83a868b227a4edc9e684c90d5a05c413a86a50d521fc425688510e360b1413d53358c920934061954a987b164c56a496993fa271460d46498186093432484690cee25a461e876aa00b192c36a91e4987b24f45b98c3d2a421e5418d86ed15ee292258dc62d0cc525a65398a390dda31743b6875b128a24f45908b7315ea) (q (ReplayFast.packedGroup 6 0xc9400785c30cfa090c7ba8073249e09a4a0c85c3249e003c7ba80730cfa0de46bd929b0e661cd430b861d039e168294dc133041a19f4a1581cb192616840758d5a9af724f45b98945164224fc5bf88f3128600cc49988bd10fa252c21086231ab2475c2e78b6b19360aacab1437982d6493c49e8b73127e21dc34595932aca16ac93e814f078644fc1ca8f8715ca1b241bc83770dce0b4c0f2827b2856214445e887d0fe115fe385942a84d305ac49f88f30b862994533897b13e210843118d5916d6326c15587f1107608140eb941911c506b600794050d16170c061871f053209a44c98a0914de15fc55a85cb0ed624f45b99079035a35ec52d8d4d227a16e48de4d7b94de2744504899300e20a64a4085b9277a574c6bd457f8ed624f45b98a6f249e53fc572857f1225338e257841119c63a9a134c0c30b86501494d8d21001e017433e85ab04d25814060855aac0b493c184806d2c120eccb0342698b520c2403893bd042e053437386a10ab64be43b582c30672014c4a282691642495aaf3c78d0f121b24afc85cb0b9a579c6a6839f13da25dc4da95d0abcf25ecaf355f994da353452c55e7949e26e44f895f89a4301c42d5924f1a42505c946529ba80a170cb02876b127a2dcc0d6d24f00ba0c2403880c30cfa06b42d585a902c212b494d95e6835b582cab694ef035a3d42b05c8f72c0e4cbab02d60500b9582604581670b55581e1058283058558163b589451642170c92785f90e3e53fcb0294b1850652c2a7fc5ab2aca0584009929b29fd58161218afaac07238c6a68930ac032e9453355ff974a2992a02c5c3280a57f636992baabf7108464d54058b86030caf79405162e16ac2d495fb122557de9a58c44a80f12a48f6540580ba501cafb9404abf7058c25690cca80b170c95d8285280a170c95d824d053257bc58b893b126200cc43e88bd0b9617343b5893f128a24f46ac8b2116e657e672395d0abef14f42e195ef0cfa17e42d59565162e4aec0b18299049a4334019887d126224cc45e95f58c462b8462286c90eda3f8c4a28c5516421e540d083cb0cc630642748c1aa9df250c2da893aa80f01742e194070ed6251459094ef257557ce93584a90d5157be257813308524ff2af3c529287149ae9358072a9df09349278b17050a518ca58cf512a1e1b9c92b5463927624c48bd8942a80f170c02e92bb0bf2170c121871f050a2bf458b8afb280b082c7a881ef0dce4df61148af0a19b10a400a4f758a4a3dd2126c3af0612093257dc03310fa22f40ca8942849b0a1410b82c280bb017457d8a75169609325bad13f14e92bee02e80c314962b0c9be805d049a1ab452580c315861a1c3698e4f0da22bec9dc90cd14c12bee3568a97280a030c5618a4b16ea057c95d85db1bce29841008f8727d62beaa02cca11575101630087cb09ba22dc202424d80ba292c0618ac3049a4df697785c315921bdca5d88ff1b454bbe56486f7142a267c78187971a16501a6a4cebf25de24e2126c24d1a9139760b28b1717460e342f6828b00253526061805d1a912bee54b8a1513ba267c552853126fa188c57d895717fe48aa57dc861239a3974445833708360c6457d4d4994962b0c530820127d635229bec5bd0f1948ae61690e987964dba6a4ca1513ba267ca238d2b07b72184616424d80ba030c0078ac314961a1c1268c3d2b2a28cc55d83db14ea35249fb4f858e0211643314d49ab2a3f9c9a943dbabc6188cadf83bb07b61e6c4ab895b12ba23d446788ed0fbe4044aca8abb187a28cc29e8a15133e11a40e383f307523f9c5528603203e1e1c03094ef0c7d1816779842487b756547c286e717e1093602e80c315861a1c54b8a4b049a0f6c77f8a7487b7292c7c384690e3e0f6c55d85b51faa1814adf80710952148c87487090e1641b40b18d48a1d31efc9be46058b6a28544ee899f07761e6c4ab895b1a1223b49368da100c21f2c45c84050e022fc2202cadb0a2a070430243db8a4e26c4adf83db0bba1012126c00f2bae093454b4fd58d923282126c5c307b629d4a4285bf0b7a09341ca83c30d1628544ee899f177a1e6438185fd117721aca1345fd91e621dc80887f10f96214456d819b06f243a41bb43dba3d22c5c92785a9127212b414684290716058c7ea405d81861a1c1ed805d296217f43568e4f277250122fec0c3296229144e88a0900ba14f41ed868b0e3e579c55a95ef14b61db449f893d12922f5c5b987df1c8e17f45e98bff0f361c0c1e68adb15c20e946228805117616e436681fd05f20e8419b8c7d245517f606194b12bde296c3b689490fbe24f45b9805d2bce2cac5378ab513a228244c9946315c231141e585fd0b72404cac255f185064fca66dc4af19b557be06194b107b60174af3800f0d0e30f43b589490fbe24f45b98a2d156a578c8078a6f2b7e0eeca31879aabdb293c8908a38a773400c07893b8a96352c468155eba00601caaf4ce47160556663b58cf7127a251c5e985bb0b722dcc47687010e063e1cacc55e7801e030caca8686a963030c34383db00ba578ca5855e5872a471aaf1c6d10952148c21b84d6a9630f6c02e85c329621b4c2d5871716d2188c68c855aabbf24fc4a2893d1ab22c845b98f8723ae5612a58cb610ed6003c061868707b601742e194b12bbe0f2431189451642346c49f88f317ee) (ReplayFast.packedGroup 6 0x3bea0b7c02101862b0c02e867d150e2a5c5ee816f14c232e453a831507361084311878d0b7a06b432188f111f624bc4338541066906b650a8c51133e315c424881f062a0e6c210868b0c4627740d681fb11823cb44458879129a066c7af815082df00845ee8a75152e017433e8a8701862b0c50a89dd133e170c121832502de2aec95c802100ba090c061899f13ba2854561867d150e2a5c5ee8a75064a05bc55d85c30b4a0de62d0837882df3f542da8ca10d9641bc210862312ae255447a88c51a1221dc5a0816f0a8d0de600783788b4b00845ee8a970b86017433e806d042e447c55d93530b6a16ac2d48cdf011215dc2d288f71ced447e02e80c31586188c2e18bfa82df447c29981d903b63bec3ca84ed2566066c0b74bfb85320c9453a867d150e2a5c2108a15133e090c92794ff227e368449c86c90fe2075c7a8883b0dce08145fd8ae497bb008454b805d0cfa2a1c0618ac3142a27744cf85c3229e29845ee8abb23724ae639d927b8e7a09a472751b9a4f64aea5eec5cb0b9a3f542da86231972314462b87f50e062f7447f895523712f7621088f316fe2f7293dca61188a57bc2da8b17157624e47a8857f0e661cd40b1861d035243428a7c05d0b86438695d824d8da60932837c5cb0b9a41e4ae98c5727021e627bac285246e581c49c43799eea01cc93d9419127106b6210862318a207ec62b8f2d115624bc18c87c7089a43843fe40218186017433e81ad26c60084504938915022afc3b5893f128a24f43fb8b2116e632c41ff899105aa13a40f6844d109622b463583d3059e1af414f878a804300840d680c300ba0de43b54fa7875e537a1bcd36306f1197626785a886f324fc4798d190cfa0de225ec6cb20dd0de649e8b73128a2c8449f871f1e4628344ea8997150635648eb837914ba32e432e899713aa283425e43798486156c06380ef1f0e0de2791c5c30dee52ea32ed2dd0b961734af444bd8a7a17e4afa437992921f7c4a38bcf127a2dcc49f8a0d13aa265c1e48a2f1ab22ef4ad0819f229d00860d680c326c6017433e8379132628244e8938915022afc548876b127e251449e87f716422dcc65883ff183a264416a84e9089a06840f68c1b109622b42da8ca10f1a1af435d84bd00410de606181ad00ba19f47918fa70ed64d8c121871f127e2514ab188f316fe229495c9363127e23ccab19555127a2dcc4a28b2116fe19741bc92dd0b96173483c91af19422e7c50689d50d96574232ec325127e23ccab19363048617e49a78cd9192236ec154865ca69f17e449f88f32ac64d8c5418cd3189e0aacafd4fa7835a030c9b1805d0cfa090c38f876b127e25144798b7f114a558c7d392b9a5724d3c2da8a8314ba313c65c8c0c9f4f24fcab18b7f1f4e4b748d78b9f141a2754aef52dd956e263c502950a9f4f17e4192893f11e63e9c2df92dd269f1ad48e08c4f13ea542a96ec93f11e655542e18b17141a265c5418cd3189e0aac3f68839040a075c94dd24312693c8e38f929b05324d8c9a7876b127e251449e8b2116e63c8caf38ab7151e281496e4f238ed624f45b9894516420a641bc95fb298241e42da8f22a69f0a649b182430e3e17e4b02876b127e2514a0288f316fe4ae44528b21181a470489e8a7114ce26e44f8934eac0b17e414c876b2bf70c949b1824329821974ab1ca9313f2260ca85465d927e23cc32e91c1189e27d4a858a828cbb16fc49f88f32aaa24f45b98945164221dc35a8787141a265c5418a7118ae1fb432e91d71682212441c829d040a0c841ba529b85324d8c2e1929b0ed624fc4a2893d16422dccab195e7a57216d42dd8f2393063c8aab1cb1700da0ebc10b9348a5370a649b1824325361dac49f894511e62dfc95c88a5280a30343c58641238218fc0be8327098a222429f910b93f23f8a606c6b50d921e1c506899715062a4c21085bf181a1f2c3f288b70092442aa02c93d16e6297452989ed25bb19744c852b991e62dfc6dd878d15062a4c52e8b4108420cb42a7529b80da170c1d78217162e4d2294cc08f09653e9e6dd8a0d13aa265c0ca8a92835b170c02e867d018606b4356873b0e7a393c7d3929b152209a494c4fa7835a393c39e873b0d5a50142e180c300ba19f47d3929b8b5616a40c090650ab53e9e0b585c304d21dac49f88f3238224f45b9894516420de43c58789073a478c79195fb151d3c8e2e585cd0b6a16e44e089f92ba109a630e817f0b5506b6a0285c3018606b42d082690b5616a4254807302b205742bf89129af74d2ca404269835a003c2e18afb04d105be3ae8535223e07640ed8efb0f2a1c0c1be83750fde05bc7d34afb8b5616a425487170ab509a63b59405035a16842e1805d0cfa090c4a2893d16422dcc1348afb253655b495c893d16e6251459094ef0afe06346bd85cb20f216d42dc89c113f2260c52991d70fea32e462b4d7b927e2a3c5028d7b062a32e432e8f22a5371e343c482ad2bcd2bee2d0800f0b863dd403994190b862bec93dd27b0afd2bee2fc871f15f509a60d694050b860174134929b257316ac2d4815d25714a6e33e832506f224fc2d082431af62e942da89c113f2260caef457f826615fc00a4d7b91e629fc4c78a8f140a273449d86231ab210840eb8c4f16821b2c102911f107654d43f845a1803a4b721bcca6d12f626e44f895de84d3))))) (q (q (q (ReplayFast.packedGroup 6 0x334288fc27d070943864358352a00f149c0918617034a16640e8490f9212243a791c0171fc93c0e727870b1d89150e4798bd70a862222767c01901e9397642482ce9bcf0b3c6354bfba43e250a5d1c32b17d514ee536831514b1017653d85c714fd0086061802100ba2fec9778ac284f705dc629419792fe27d454186f70f2e3c0ca21416f8d96330c033c2a90f15017601080c300ba19f40b78bfb133e277450a8ac3150e188c6cd90071576019c53a827b154a114c743895712aa23d44678d0910ee0d1c68c8cab210215bc25e9079029a1c0c3e58a6115b6065c9db427b97f6019c53a90071576017433e8a870042030c56186231b3628544ee899f02de14f4345855f1d0e255c4aa88f51a1221dc1a38d19195612f483c87f10fa6214413d8a610ab64894078933919c612a40398e4f296224e213dc825062a4edc9e6888b0176054429d807d001209ea1a3c8f3195636ca033cbfb200e2aec02e867d150e00840618ac30c46366c50a89dd133e05bc033895711ea233c6848d191956379c1a38aa5029a4204624904f14c21c0c29c8e4719721fb462b87cd0fea075c0c689391eaa3a0c58b434797f6030c561862300ce255c68488f51a32379c1a38e5d12723c8c837434797f60d1c384870b20da06dc6e8434787760174061816f17f6019c561862312ae342447a8d191bce401c33e8ecf1272059458b91d5243e2e8ca3f84a90a520c1c1a3943914c20de63568ae080cf401c5fd816f0042017433e80c30f2e1e6c37383bb20de059458b8e5d1d063d541bc81b500ce434e2d18552a0df3afc6a489391c9e12bc869500780ba19f45fd8a87018605bc7af8aa508a6008456186231b3628544cf900712ae40664678d0917da413c593856ea00f511c3cd4fe18eb23ebe59386669eeb154c2ad80f11c9e01cc9de830928513d7eac99065295d3c8e5e8873102c615fa767c28d166e3aa435284ad00da1ab495d8b3f0bda07c403293ee9bcf12bc8698ce297f7008468149b18142026c4fe845308ed212e2298eb286f3003c83290d31c9d0d1e12695bf24d601cc1c190031bce003a0b7c68b0042030c02e867d02de267c4ee8a1515862a1c54b86231b360d1c5308379119a25543cb879b0dce212c7438a7490970eec54b8a8710962aec6508bb10d5a2a9472e8d4890970eec54b8a8717622a9472e85db257235221bcc4210c4623cc5a09555197231440fd8c570fda22ac796849f11120c643e6844d08110d1e54b834714ea3b3c54b862314ea19f4543842111e618fc3568e8712ae233c5d88aa5257e176c5fd8378868f19f45438347119a25543cb879b0dce0eecadf86d11a922ec472e8aa4868f093433e8a870c46366c21088f316fe2d04aaa863f03e20aac425895712b6233c4768bb1154a26c455d85b50f1a180c2a7838f018e0d1c0e38ee586ba28ca4d8c5db2575212e50a89dd133e16963cb879b0e064dba0b7c0210186017433e85a502de26c4311868b1e46366c7af89c113f2260c5338a530ed60c541cd893f127a2f5c43b8d5916e6353425e879b200e3b94425817b02e20cd40fd894c9ebf188c6cd842119a61dac013893f128a24f44798b7f1ab222945908b73189e367468d879b0d962f747f08a4e9e4725fc4de89f514ca29e4528876b127e24f46ac8b73097a3144aea486799561d646a1416f8cfa05bc5408a910ed624f45b98b0b0f2e1e6c37383bb1d7e2ec454f8e5d122612bc4cc86ab05164a9c95d416f8c4619f438f88670ed624fc4a2893d128e2f1c4798d5916422dcc4768bf723ae346c5ff879b2a9a05bc7918a8f14a637d465c89629e472dcc3cd8bff11e6188c6698f23189d05be0b78a7890cf188c33e82430e3e17e43b5893f128a24f44a488f31ab222945908b730fbe475c5ff879b10ce2fdc68d8f5f13f2294c65c83a5188a0f347f1808302ee4bca7afc8f317ee188c2108cd3189e3674791c2ab2b712f7662881fb18ae3cb4497832b0a95219e53c8a5113ea26f44bf8d59197231444b145a590ce008406185a513633b9c53745a590ce008431189b11b362f743b5893f128a24f44a388f31ab22c845b988ed17ee475c68d879b2a9a16945478a671b6712f4ae945a58f3623cc31185a5189d2f764d888670042017433e88fb1b6601cc0b58b610c46366c3cb879b0e062f747438a6697bb188c2108cd30ed6009c49f894511e635644528b21189e367468d86cb1dca2f726d9cb610532188c6cd87970f361c0c7438bdd94ce25ec4dc89f10ed656e449f49b190ce008402e867d1dce299247dc5251361219e02e824d00421dac49e8b730f2e1e6c37383bb2b7e01bc99045a58d9656e20b7d1e32bb229fa010c0c300422b0c0b78ac90dee3c8c4aa94470f3105be01080c31586188c2e1805d02de1694530886714ea23ec2d5924f0b5212a4039815902ba24e42bf86ad227923ee06185c305321b4c6908abb0b96298453a8315142a27744cf85c3292e16e42d595d320de053c9e7895490cf298450a89dd133e170c33e92bb0da60c2400795ef1eea0e3c15e8313288e30b480c886110da222c2b18331236a2a9406382291f5e36ca2d2c16f0b86017433e80c30b4a16a4a1684a92bd51696010805d0b8605bc8708a7501862b0c14c86d31a422aec91890790b9a172c50a89dd133e41bc62b89570fea342438181ad8472) (ReplayFast.packedGroup 6 0x475c4b1447d8ed615844ec899b1422188c234893f2bbe23ccacc8d19187a28c20b7c0c3004243e40ca816f132628244e88ac1156a4d2c376876b128a24f44938b730f122e743cc87970d8a0f2cac2416faa121584508899b13b22ae43b5893f127a577c5b98bff02dd065601087bd018643e4340819508fa170c7818d2f15813c0e3118f030edd340e2c5959f0aae154c0788481216d11f6a6d9594832b008406181950b86340c87c416f91e62fdc31187970f361bb43818a1102de56e20cac47d0042030c87c8195132628244e88a5b0ed62f1c659c3c91859183658b8581196616ac5ee815f27b111f601087bd018643e4340860d032a2b04376919108fa2a7a8e8c185030e0d020cac021018643e40ca876a88fb1604091861708fa4cd48e885aa832b0084061868321f217e4a84893d16e6090c6148623128a2c8468d893f11e62fdc2b08a110329183601080c321f218349795191952214c43b5893f128a24f44938b7303462e743cb879907964642979cd8f1581183631180c3004243e4341868125e60e3c8f483b10a4218342549408a5e72c5c3b5893d16e64bcc73c94a919860eec0f8838702be4d22979cb17249e53c4106828d1e7f4d2499983449967085c1069243162e53c25eec5210c2d1cde2b08aa28ae708dc3e3402180422f7433e8a8901862b143118ad11e7e2af43b5893f11e632ac68c89490fbe251c476894516422f1c12187370b86268c50c92f30a7a15cc53b8df5072a44fc3568e990d961fb43e5880710ae32cc531831525e222247ee8ce38166036a659c14d0ab648942f680f119c515ce01080c3158a1cdc2e18bdd0cfa2a2479f8ad1157a1dac49f862311e61efc68c893d161625145908bd7178e27844d18a190ae6298c1d28cb925fe2a9c6598c49209e004429c94e6a5ff0e946488acb0bd217b497283070e160a2c1bc90018ea640043534573958a170c33e8a8915a21dac49f894711da188c4798cab25e6053456285c315122b443b5893f128e23b431188f3195615cc979cb7f15a22af44d18a19153216d46d28421188a33dc88087ed270e153c40392b98a6a036279fcbdd00421cdc33e8a890bb62a9c56885c301862b143118df90ed624fc49e88f316163464624875d1eda3cfc53183a51add3cfe553959f21b93c0e49f88f31a3256525eec0211e0629dc061868708d2293439b85c3158a188c56889a314321c7c95c876d072a23ac49f8945127a251c79f878d0f1623cc5908b0b14c61b2c68c8bdd157a4bcc88b8c3d14692f762ed9595154e29dc4f089a314322a647b68bdc9c5b39347164ce399c615fc49b4f0381861a1c2348021149a1cdc2e18ac50c462b444d18a190e3e4ae43b688eb127e25144798bd7164234648088f03157a4bcc88b8a35187a164c53183a504020cdc0638554a22f33dc0e385b90b76445c30352f38b86188c4d18a19153255542da8da50c02445e3e588b70a2a1384aed4f0395a21db449e8b0b127e56542ee85e125ca176c5538a4d0b862b143118a991eda3d3c2b4845725e623ec88b91e91e05445e56288f32aaa2f5c5bf8a4d13c2268c50c8a6326fe31142a29116a5e72b1431188f32aaa27844d18a191d32368444480b722453c0e47d828b071649ac2d3815f1e05461e2c98c2497bb188c4448321064623ccaaa85bf18ae22ac5ee87c7192a461a853cf2d25fe1f1a7e3c6fb214d34863689406989b08840f595f297bb106c29f888906460c843e34bd598ae1f2c3fa88b70382566a4cad42714991cde01080c3158a2b4439b838f19222b2c5ea93b3132a0ecc3c586ad249e16a400793bd0ab6489437386a1067a24dc9be81ee97ab0e3c6488acb17aa0b0495d4bd5871e32445ea8aca8e6f4ae444188790042030c5628ad1134628646268a77072a44fc64886ad1d321b2436589950a7a16ac0a78bdd157a41e462b87ed0f96212440388570e6e298c79f83151fba4bc47e3894c8e6f16a425485ab249e003c9de87370d42156c912871727e624da5eec00f1a422bea4cac0c300422b1495c8a77227e1b2c364839510f2188c56889e11346286454c8da118ae1fb440f8839132a1a1c54482430842334c3b5893f127a2dfc9778bdd04094bbe003832103b6557a96ec37b078205424cac67d132a2932626c0c300422b1431192b9121a2b444d18a1906da4b7474c8acb29ba2b843c58a63074e05f4979873b0e7a43d46268a990b5616a40b18499099e2ccc34c80730df60afc1a280ef0eda074449f861d11e62af466c85b9269d313674c878b02fa0e9c562862315a2268c50c85bd18ae21244558c4d25dd4bce061802129ba4ae474c878b02fa0e9c5708a6315960db44868ac50c462b444d18a19001e4bcc2d4933109322af45998699198616e437d934f83b6429a998c53d018600845628623134628642fc93311fc62a24a5784c50982508c65552f3a9ba0db456286231346286454c85bd18ae212445592f325df2b2c562862315a229343b692ef128a2c8498452f395323a645628ad1189b19f46268a88a5df16f45658e99158a188c568876d271e24fc20d853f211e330c0ee82790d2e1a6437c849ca5bb2c5c9278937051a38141c581af02be4afe727857ea57300849ce52b3850a0e2a953c2e5070d475618a892ea3732a1c56186230b523d7c24c8aa50d2a4c3460e514f818e)) (q (ReplayFast.packedGroup 6 0x199c29c832f03b2539a656c7071d2d0b2e13080210eda0b2c49f92bb17ae3e7c09a85f10afe24c448988ef074a32b2494c9290bde14a24edc06f1ee924a638387b3250a04cc7df426980421c1c4ed892904d219f478d90ad0bde17c42bf81352692004c1838753200214a413f806f1e4d42b638387b3250a1a949ea84a91a953c6e010870713b6177c47d93069a9712bc97f49db925200843dc87a513b504d6257813493b71c1c09986a3095212bc2d594f92ab615fc9a4492984c2008438389db1a963afc3d985ef0be2177c21480171251352ea52938693b71c1c3dc94a50f4e3afc352828b257617bc2f88f9f002e518a494cffb002653bc622426984c224a46a58687001e0084aeb807313b6177c3dc852704d1276e3b6893d15ea1d94a288d65128a2c8449f8f212696188c66789db1479352e130876d1252251c47680211e4e057c3838d4b02661a9421485ab095e0a3418585c30be2177c7cf87a50ea63f94a778f1a9253008416589291f331c1c7a880711a9604cc3529503095e4bfc8568ee29253008416583b30e0e3d441118071257a09fc38387a50266493c2d594f91dc50b2ea52802084c3008413082cb1c9e1d9407890032772155c83286870b5e16a40c185df273a168a165c261001e0b2c801867d001e00844948f7580e23c9a494c70700e609347ba814d0bd64ef2165c2610d0e578c165873fa77201ca165c02104c21c1c7cc86a505624a92147c013002e4df2130c02124f61c1c14787650da21b4c727873d0e7e1ab4165867d271e1e2c1c78261003a118c494820d068a479499c818104b61a7c9b7426184c2039499c84af26914e8e8f195fea73b03aca0a538fab7e4e1e3d792baa6fb4b644a18bb112650b2e93d828f0d5a0b2c985536f8b5617c43d782ef00294c2e3c4913f2ad90b2e36886d31c9e0ec493582cb23ca51341a250ad8be21eca147d27b00421c1c985936f00de01b42d086a5051e19f43b5893d16164e1c9a480e52aa24d242d580c50b8617ac07d937f1e9e42b42b7428f80421c1c352930b26de01b42d0927b05960a3c9be801906d6378a9bed37d26910a3e9b7806d00421c1c352930b0b4201bc93d828f270f15fc2f894f90b550a3e075806d051e554404685ab0b8617ac06280fb0ed624f457a8b0b26fe3d3c9c0d5a714cd4dfea9f8ba514d14df60729528a6df4c2c93d802126fa3c9c3838f51042e04cc35286a32a060acc9b7537d80421c1c00786872bae01cc7a8930b24f604cc35286a32a060acc158936f895e4d24ae580130be216aa97fc7af25fd4d2647194ef17494c2e93d80210e0e4c2c037816b00da057cadf926b03ee0eec1ef9483051a3d5425684af128600cc43e88bd122653bc3b586230eca24fc4a2893d12964e8c5908af5161614c4211841b22022d4499ac7ed266327cc6b3530b80423c9c126800f0d0e575c03980210e0e0a1498f411187be4fb400b8013128500fe088803e96db373c5b6901116a2422a93dc0210bbe1ee447d927b0f721c1c2ef93078f664a149ea86a5095e4bfe2d594f907060f82979c0ed1a894b5659089270de23bec1648728a0a71bc4390905315b5498699c855a910f221c4c8520b8aae44a42a95191878e359a894d01d260940d614292369aa7115c5934d2f8b26154a681c75d0a912f763118cc292a70f0c1c883151b25183625184a508cd10062cc835d01d6073c72b4327842e01ca0b7cceb08ae2c7c1ab40ff93324aea061c78b064e1002010c16f00422b3c0618ac50d7e4f440b780ff157a008456780c3158a188c87c86810d06090c3068a35038e1dac49f894711e62f3c68c8bdd154e254c54c90351db9254e3b5893f11e61afc905893d16162bd44a28b21124e188c4f089a31432090c29885b51b4255545a88cf70b92254a5eec76b127e23cc35f920b128e23b45e78945124e188c4d18a1908d2157c5ee8fe715312f7635f85b51b42555467b8c570fda494c46d87e70bb20134985460d82de03fc55e80c3158a188c0108acf21f21a04341835d0c1a1dac983893f03e223cc5bf8d19187a2a647b685b50a9245d406392d48c1b2e3435f862311e6346497c8ca1153103fe01080c321f21dac2fc802102de2b3c0618ac50d7e188c4d18a19127e23cc6a98bbb1a5e05bc3068aa701862b140108acf127e23cc5dd81f10c4634644a487df128e2f3c49e8b0b128a2c8449385f90d7e27844d18a1921f21a04234868304861ef489f8d0314ee2a647b6955516a22f7451a8da122523d3c2b4810301fe46445ce81f924c1464662b87cb0fea22dc37885131c7544a62fc84690b863ac463981bb02453ac662b87cb11b61f942ea804d19c12f761ae8599009e2f742e18f4f0ad203ec2248eb102952f762cc835d17ba47aa83dc78b1b4222241d387ed03ba3c0e41c82048c1b030c0b78ac50c4624fc4798021159e2eec6a985f90d7e268c50c860d1a5f298c101878b0f120eb419384c522523f8a306c0c300421a042ed816f158a2b3c35f86830f7a44fc681860d14ed258e19586428903158455c447d8c321204aca4195851a07ba0b7c021018643e4340819502de11f456086ed17a61bb455a89d11412264c3b58945127a249c5b98b9d0f320f2c83d958488fb1584508899b13b22ae423e8a5f0eda24fc4a2893d178e577c6ac8b2116e630b45ff8f871c8e) (ReplayFast.packedGroup 6 0x57843f84b6d928e23b449e8b0b15ea2514590893f16fe23cc9b18abf141a265c55b8a93148e2a846fe95550a623344808823316da199c2b383591b420f1481f53cf8cfa1cec00787b90ed630f449f894706d623cc5e787650ab6031c97f8cff27394df69dc89d78cfa0084130822313ad4d3e35a8cd915c2347c8d78a5893af4f3c3b6893d15ea2514590893f06da4d8c3b2934f148a2a7c52d831313ad4d3e9be85a909321db449f87f711e64d8c9a08c910d6a3364a5d8c69005213140be869905521bec4f6934ea79f2974991c3a526454ee6010873b001e1ee41119363279e0c949f9876b127e251449e88f316fe2c843b293b92832508e6dd91e32a7e32546488cd9195600a4210817d055227e43f684531072497c333541996162a045488a9f08a614c46be94058cce0d3449753f380424f663b2814ca79f0084130876d127a2bd44a28b210f720db411193630b5212643b293cf27b2264c50489d115022ad454f8a5b183231bc6228ae11c8e1bec37c87f50b721af462b53d98eda2514590893f0fee23cc6dd8c6914a227b44bb8a5914aa32ac64886b50b76114c1d3869918ae397433353cf8d0e090c3dc93630e3e1e4c55f8a5d141a265c55b8a83074a1dac49f8945129223cc4528b210fbe32ac65c9383154216ec6b9845318ae1f2c333891910ae0b5c629870518fe4a3a9dccabf15262a0c21087652b0d4e7655a8a9f252e28b297fd2ff15414e0e9be9382a71f14dc29c8b1ea70f1d94010537d9b7652ca9b9d363157e297450689d5132e2adc54192ed195646d411c8c7aa6df2a445d88a9ea3ab29e453d8a510a624752997ca6914ca4e6c62452bd8dce1c3c00a8013002e4b644998d73122542b65408c19153d401e04980950e1a0f843d943eda8f212ca130d0ad004209841f68eb98bbe048c2d5817f200d0fb601082610bbe16ac11183ed0ed624fc0a7936311e64af41ca8eb8a57b29bc5388a6514ce1ad462743ed804209842ef90ad0b56472c2d490650ab6505c0d781a507da1eca130c223250a1dac9b7867d08d209842e180210eca14f411193630e3e24fc4a2894711e62c8447692bd230e4cba9b7c2610b8600843b2853d04464d8c3b5893f11e64af40a6800f1a321ab49a4d13f14dd098601090ad0eca088c9a4876b0cfa4d8c49f8945127a251c47987f716422bd45e78261230e4dbc02fc05f14894dbe3b285a9093216ac68c855b018e505c0d787b30dce4f8459992fe84c321dc5eb8261090a53f29a4c76b127e2f5c43b85a920ca053413050ad844600843dc92850a7a008485685eb0b86088c39d800f0f724d8c38f92bd029a11a433e8c3d0ed624fc4a2894711e62c84476932faa9a4cbc4c98a6f156a2afc516913f0d7a445a997d54d265e3a34967c997156e291c9678a2ea65f25ec5368a3914424b3e8089116a57b53049b192bd08d219f43b6893f127a2f5c58592cf132628244e88a4514de2ad454f8a5b072e0e445a38e470b720c5419881f318ae22247e48ca8a59f2f5c4799341259e44fc1ca86b50c7a370c52e52cf91e64d040148a4f13e2538453852bda9821dac49f8945127a251c4a48bc71dc62f5c5908b0b11da1f7c3c384c92a9a4b3c95e899313a229bc55a8a9f14b62afc7a68e4721021af43e586f90df62b6a95ec6b50d9629744ea899714e22adc5508c49168e41dc82792bca15b088c01087b9215a4a16a60956d26963a346fe50ada15a008439d800f0f72088c3b5855b0aa624fc49e8947018e03bc3b288f315ea2f3c2d1867d06d6514494292ff19fe4c1ea138a44a5ff2adc5179297838e3b72942ca6f19fe29c28abcce1008e0c02856c0210e76003c3dc82230ed624fc5eb887704c25304ab6934b227e1ad452e8ab71f1a2a4a7bac391062a35ba130c5ab029e53042ad80c71dc635943c391572a35088e1118e4f1eea057c01087070da61ab413092bb15d216bc2f88f9f095e41247ccc3dd1d7e02327bac2230d5a09847714f1ba27e29bc31195ec9dc744fcac44cad8b560564165d46b04d33c6c2d5422384c20084383876504460b2c33e81351d2e170c2f885df1f3e15fc3b58933117a24c449d8033122621f44a5893f127a251c1d283130c4623cc5eb8b0b11da0cbc7ee92971956413c0fd904d1f922be2111c02104c209a41118cad026a17c42bf85df0bde170c4ed87070eca003c7ba867d1dc615fc1d98135011a3e649428f269eeb1a1c294876b0ea624fc49e8947178e0c1c5eb8b0b11da553497f4cad804242b4111c269001e098401087070f721d1465683b304461a1c7ba85c30bde17c42f587a90afe1dac49f893d128e2f1c5eb8b0b11da553409a95b325fe49ee046927b00e6039c2ad527b8e8e49ec13f9372a5ff3f9400992871ff64b644998033122621f45a3904f189232e483b92bd83f614e43e34f75995a1d14134800f00421c1c92785ab2b663dd2800c013002e4cba111c02104c232b41d987b904d2003c33e90010bde17c42bf8223026a3b8caf1808d24f601cc942c15d01ce15540c5859303a949ee13f92bca00309a4af18cad001e0084383924f1f7f16ac7bad4f91e37505c2ad4cad80421ee413082cb0cfa32b42e185f10bd615fc3b5893f128a24f44a38bc717ae2c8458588ed2a9a3e7c09a8933126224ec019891310fa252c2298c49074a0c4c65c8623209e))) (q (q (ReplayFast.packedGroup 6 0xc6c606886b1142233447f9427149619f454384531892413c5f6856f1d6614e411b8b270f924bec9474c0d872a21dc89f83750d5a3fe23a2c7070f6632b472786a50d464f544ed8d4a8ae700840088ac315921d1447f886b0e762aec53a83950c4628544ee899f270e2a94a518275284e0ef418d8a4b06ea19f443c8a8711ea222c2298cab0a6e14e489f907917da1b2c2b98c568e8b1cec00787450e0e29d45eb81352b661d9460685f10f52372c2bf893918c2292c4e1922514c131863a2873b001e56cc33e814d076649ea606c135001e1c1c7df4b6d95262a843b5914d14e1275e52289d3927a2bd44a28b21127e08cc18d89d28c0b1be4333859f8636222429b8539164e2c7c2e48df884c352ec37387b2844714dc29c85728023088c9b1802118c21d942cf826100221dac4a2893d16423ae4a0c40118042098463080111d721a1a008c605004209842fc8011064a1d941119363048619f43b5893f1b76251445288b511e6324435a8cd9192a47043e248b5936227d23e2c4c5055205f47f1853f20f51816010826118c2167c3b2822326c61c7c3c98abf141a265c5498aa10ed614c449f8945127a23cc5908b0b2aaa2d443028eb91505181629884531ae61084627866705ae1c14a9a86cb23f9098601082610b3e1d9411193630ed624fc4a2893d128e23cc3fb8b21161623b4302867d116a275c2e1954d16da264c4e88a4515222a7c3e294c7261214c47a786f91de6423c08589f30ff12db62e1954d0be217bc6dd915b07ba52d49f68f5529dd275e45a86050cfa11a42cf876b128e23b44a28b2104c2088c9b1871f13ae264c50489d1148a2a4455a87c5261216d437c878d0f123684156942893af4fcc3b548b58c0a19f4234859f00421dac3b282230e3e2db2302c59f00421dac49e894516421d9411193632832088c01087650b3e1dac4a288a5127a2c2c4eb8b21127e23cc008832526c6508a2cfc01118c2098401086050bbe16ac8e5959f0b52058c0af868703a2187439e873509961ecc8f480730706085c2cf4605804200443b2822326c6181460685c3116a19f43b5893f128a24f44a38b2115ea2c2c476954d1c5a264c5228a9f04664c243338565211e15ac18e831f221522d63b5893f128a24f44a388f316422c2c47688b52a9a264c9dc4c0d8c0a008463080110eca088c9b18c0d0cfa1dac716893f128a24f44c98a09148a2a7c5908af5261208cc65d86670dce15943d9908f07760c7418f83592217042c4d34e2d8ed624fc4798d19187a0dac67f4c0da85a053245acd190299181601080110eca088c9b1871f157e28344ea8997156e2a843b5893f128a251c4798b21179e23b468c814d08d219f461e8a47259e28bc80885c90b8a071c30285b90b76156c3e580c715b604a411885670ccd18160e3893f11e640444a487df128e23b45d486090a2a22d445b87f50f960bd486040118042088c00886050bbe38b433e8c0c9e2b005400b89129c5b008400886050bbe170c3b282231e2918160108c610c0a3ae4302867d0022088c606d34f26dd181600880210eca088c9b1871f0d0e090c30285f9181a1dac7168945127a2c84a0c4e2d9c5a31a45284e2d8ed624fc6dd88f3195632546488cd917ee10840be82a9221530369b18abf14ba2a4c541876b19a6108449f894504064f4c4798b7f114a303462749d7957e2adc5498a831542339c229842124de17ec9e946058ed60084630876504464dcc008826104464d8c9f99382802300844eb85df04460084008867d0eca14f43b6893f127a2c2c23489d70b8638b44a388ed128a2c849b1871f0c0a264c5048ab514b62b8435686bd001e445c6978a2c8c0b1db44a388ed127a2c2c49f86051b75275e4eb80118042088c00885df0b5241949be94390ed54df652e9049874a4f3a008c0210eca098411193632886170c9be876b128e23b42e1954d127a2c2c4a28b21127e2f5c5e38d1b2092264c5408ab5153e296c827845318920e9457086670a721af400894e6a0931dac4a388ed0b8655342f885ef127e1fdc47986b520920f748ad537da6fa1daaa21c02118c21d943b5822326e650e6130822326c64fcc52d83a515c21ab400793cf862635ba9b9c76b12921f7c49e8af5128a2c8449f88f3157e297455b8a83154235cc3738cb90f660eec9be85c526e531869e78c60a2b736ec64a8c910d6a336401484c5071e05f4154838518ae09d4455869722b61a629e7c7a500414d3e3b5893f11e64d3c9c1d34b29654dbe52e8dfd18893c563b5893d161634fc9c191e326de3c5435a842126832b84529460591e64d8c9a08c9117ee13140be8c9111e6336415493412a9a53843f68a55112a1812716c8f326c62afc52e8a0d132e291c550934120222b841008ef30d9238b29dcca81153e3064229904f1bf23ebe37c8faea6fb251c476954d127a2c2c4a28b21178e4d8c55f8a5d13aa265c55b8a831542114c65c904f1892199c29c94e898c300843dc826104464d8c38f93b908d219f49be93cf0ed6251449e8947108a2c8458588ed0eca2db49f98993141227445228a91156a2a7c9a587c5261208cc298878d0f122d7c6308da128531aec5ea53f392921f7c49f88f3192a36ec01484c51b7632444798cd9055205f41c786b50fee0db4a5d85a909321a6413a81db05a609e41c288510776) (ReplayFast.packedGroup 6 0x4334950867722161acc9c3876b128a24f45908af528a64b3ca08907909121e248ad839d0052131c1b7828f188228344ea8a4715422db496b87eca59f514c8128dfd0b6a55228adc93d15ea46b48ad86b38d6629cc3748a70a5434334008876b128a2c848859387250722fc81291e32a7e39c46fe510b8246122c0108011219a442a93dd42b2ab60232937c015002653bcb01510b8f861ecc2b986ad2a863284aa350cd80420044091848b0f863a5665687b293b718ac74a428f95462b1c0a1d10b1491048e01080110d020a3c4ed81230bf24332091c5ab29b6048c0d28142a4af116422b847c93b700444ed910f1ff240949e5956c93b70044937927b13b61dac937927b0596251459080210e261b9c0088683221e493c2d585a902c2056425486a1104e01cc92b950ea4f7008414787b324ca0b2a937c0930595354e22c8d5288fb0c6c941428f80420a3c2fc847d0022433634182430eca43343b743b7960e0acc1db5203835206cc0a550cd927e4334887c99314122b047ed8a6ea19b23cc3118bf7219a4f2c69f50cd9ff229cc571862311e629cc4f88cf917761e2c3e28c9aa0df4a1c6a4913e9ff31e243c6839519f135260098015221e244a6a3c31b01f934fe9d3952e93b71c6404882ca88fb0044340828f0b56162c16581a508f9271e3fb878b1bc21a54374913f14e50a3e00887c2828716ac2c594170aa900460108011051e34fc4ed85df1b96271c55d8d49152e16d46a3814293b7008400889db1a7d3efe31587309a7f0a3c53a80110cde2a1c3388a4b00421d94552845306361cc4a1383bd0c5621ac564870718192c8e2298731a84e2c8c64e428f802219c433780210e6234fc2e185ef0be217ac2ef89c70ed6251449e8b2116160a3c67381430db21b7c0af8fbf07ba0e1c1c791e926753efe00a801725b2004c7df8932851f19bc3678d49219a0a3a4e3c0210bbe17ac33786710916271c0a186df0aa6156c07685a29a7f004469f87309c672c5c0454d3f8042276e69f89db028534fe9f286de93b71c1c39dc6cf1d2d1cc601087310bbe004433785eb0b8619c4245873b1c6634fc494c7070d9e276c49492a09c67177c2f5814d1c661daa4e3c5df0bd61c1c36789c70d4934fe3b58d3f128a24f45908b0b27464dfc7dfc62b267d38ce49e8af51e423b8c6b287871ade38ca4e3c14d138d1cc6008866f0ce2122c0108fbf0eca1cec3d986e70e621cd43838ff90f661c34383870f0dce1d9483791fd8b5618748d8c1a502fe533a837c76b128a2c849f088a5116a24f45858af5127e2dfc83789de9ff346c47fc8656a36316ac2ad861d22e30694a0b4ff98ed624f457a89df128a2c849f0893f17ae07c40a68d650ab6031c1998c1d14b91cee0108765002219bc33887b91ff21cec3b5893f128a24f45bf88a516422c2c9d1937f116a41be8b8906f291a26ec3c4878d0052114c26382ad1bc218ac60e8d1b0cce4cfc37d939124063fb28b8c76b26fe45c4ab6915b8636456a837c3bd2ad91cee0108011091619bc3b287b9029a00443b5893d15ea24fc5eb848b0e76195c0f886711aca156c06383331c6738cc5274ff98022122c010873b0cae1ccc3dc87650cde19c435286a32362021c15881eb095e3c9c046955120060394062876b01f624f457a8b0b27464dfc6be93809f7f00840088ff920de3efa885c62b13a541be2fc848b20de1d941dd866f0ce21e4c3b58945127a22945908af51616277c8d688b50b5606bc1f082c5221618ac88b8c1d1a364cfc6be86f92373067c64751718ed624f457a91ad13be2514590878d1bc218ac2298ba50cce08cc51c515b927a2bd449f910b222e14c48474fbf9ff200847df8010a29b128c039511794ce4e44763510b96da291c3ad8af69f7f122c83787650cde1dac4a288a5116a24f457a83bb0ce24e8c9bf8fbf0ed624f4585894516421e243c6948d13760ab46f08029098e307431586fb0df2346c99f8c550b922c0a83dcffb07364a1a837c7070d9e15ca7fcc011091632b27dfd56d06360d4c9d085b527213ae6a7685aa9c5b294c2da8a58995b16ac2ad81af282d15ce9ea825b8d4a021c32b4011802200842b9825b1b96352456483dd0bd62a942ef8ac30c4628549ab8d4b102a5394656800f09aa1b8c8f4911e9a831ad46a04d498852393c0af81f684c3372c38783dd1f3e41ba12dc011004215cc5618623142a096c3b28cfd162e098439d87b90e66003c55d8d491592352c40a94cb195b004455d8cad062629840a68c3d0ab6469c5194d4b91e61fdc8ad4cad80222aec9ab855b029a30f4063867d1466292c0e38105046645c476e425b802200842b983dd07be41b4386802107ba0f7c83680ff00420f741ef906d162e16ac2d484ab02be0dfc1c184a300e64d5c1089361278e096c19f40ff895a03fa130c62304c1318629c85c9163d1d1672781328ae7004453a8ac30c4600842b985df0f721d945528745152e14c465682618f66318438388ff04c22b22656c39507760c6c44588791eb51d1601085730f72177c0088ac30b56472c3a285a91592419435a91b90dce1ecc0d782688ae7004455d8a75072a15cc4f38a968ae7004453a8395158632442b94c618f661b9c60c8665150e08cc33e8a4a8ae7004455d8a75158628544ee899f00422b2438385730eca2a943a285c3077a)) (q (ReplayFast.packedGroup 6 0xf6a1adc123032e188c33c87630cf601541ad8a691472299c9cd8a6504662344229842121e2199c51080fb11fe0d842cd814916fe42aa1adc1230cf6040c0cb86790ec6188c1ad8a7914f6277c298952f10d50d6e311835b147e27f44e28a8b08420c6c3989427281e113443586c911e644ec5a08da113d50d6e1e986230f76114c9dc93870dce0d6c4608a1d18430c6c88a48c188a6188c398435b86c2166c1ad83b7039e186a2fec6230cf6114c61084210a622e6c859892f0bfa23045d38a36984328f49c88d1f1c2a28922fec5310842188c65788a1113e23cc5bf8ed516862c2c6108cab0c7e33944da89ed1ae649b462485bf0f0e1e542fe50b3943e287418a8201125e23c45a04ef788422e121adc62308a63bdc2b18531279e32744838b2110e625641ad8e869def188c5c392a114792e1e2108341067e031c0f88b86808307a40204e11a6962e920cbc1230cf2065c1a38e110c4619ec8888d11072a42cc77b93b98a622c8a888d1e3174942ce1ca83c318263bde4f38a8a9827114c6094e1194d2299c5328a6d2ada4f4a6d9d24b1d0d34465218a9d151e114c29892a09847342c64e4563a16628fa1a3c7630245065e091866d1af5040e2b192fb024619b49b1867b0cf234440818acb1d321d8c5538abd14ee2a242298a1913c2268c5268d3b18460c6c47f8b21083e105c41588f30a7241e48914103824619e4336867b25f6158c1a38d1126c61d8c0cb8ef714e22a8455b85c71b362cac1818aa10b8e114c5238a0d13aa265c5178e112222107c47890111b6641e45f38c5712ae233c684856f24da040c3fa4ef7824619e42b1866d0cf64bec68893630ec6065c35a86f7227e357a0cbc05d032d357e5348c1916422564a4c43478ac6048c33692fb0cf21d8c1a34b85808e0f4c6af4347868e2e145418a8123c636ea5c2d363170a2b1454f934f269a3bda5c2c421170a4ee45508ab71bfa4f4e2e38cfaa7731ad437b8da92a7e1e225c2d35b170a3a421a3d363151e2a2c533898313f2270453c8a9115324cfc2e38cbf1b3625541a3937ca747299c5498e8d1521308e35a8c95184623c437b9383968634ea8b8c421272d158e97d81230cf619b433c8763052a158c53d8aa115162a7c9c084212772325214ac5ab0b1a0a548b885568ac74d8c9d1956f2706483c60c88ff164223cca6c93cf0a6210842b1882aa79f0f4c53353b991e22d0c9f053a38abe4d8cab79383270e483e51d8a8314f22994298920f1b454e1e5a68c188ac70c6c537435b94ce4e4418d835b0ac620aa9c1d33f26de51d437b853108a64a845235381954e1bdc550537da6c6306447f8b2111e625643cc949308423a429b9d26714c54dbe54186f715114d3e9c48ac4a67f2a4c37b8a98a5f71d8409152cf90da342460c89de964729e45918a3ca5430c6c7c98c9c82470084008812325424b3c5668ac925f619dc54387650d621ba43158aa5183a23fc3fb937aa6772434684939ea59f4a84245812300424b3c388871320da493c2d585a902c20564254893900e6084c7a052cf824629d4010924f15d216ac2d484a9227e1ab496752fb82460044aa5483d907a0812967d4f924f641b2950c1231586004456686bf16e93d2e7a58aa4a50729cc6748a38a4df509c524515ba84e291a893caa1162628ba7f2c6e915453d665368a69252e2882794c4591a5936d615e818300e52d267fd8b47250d1ace1f883f3058e063c5a4436f898a36d2147c62314b5048e008812306de008435987650ed60a3c6cc8f199bc256f260bc31510ee3d6460b4e2d8126024438c4123824619dc1b7848b002200843b284891e521dac49f89451642272c9d8448994e6299453491ab14e10dbe0108e2d0e261b9c1b78123091239a424587651e3249bc39f86570562084c57e92a09e33005c9438013002a4b6478c88bd10fa1dac18d823313a62bdc4a2893d0c5e0f3c1e88b2115ea19a4a9583569c5b0dbc0918e2d0916024412d86d70e7d38b601081231cd2122c71686ad0c9643f42d594171cc3060c1a28ee29c5b1a8c12d84a9095e49ec2d54b6d8e22398239fd27d0b5112261b781230916456c92780112aca16a42d584a924fa01cc0ae9461011a083c144951e86df1cfc1b786e7024600447f2868908d238b49c3876b128a249c49f87f70c6a449c244878d0f1200a426382ad0d660a3c1cf904118821fb444a8b6d0c5a109a893d0251bfa16a4358910a9c5b0dbc008873f1c5a0dbc87dc4f90b513f9639f81230022008433b8fe50ed62514590876525053f961b780110e7e3f94716c719012238b27f2c1230cee1cfc00880210eca3f943b5894516424a0a7f2c0931c5b048c24582688e7f1cfc09191270cee0dbc01087130e221b9c24580110eca1dac49f8945127a249c5908af51fca49bc32b808715fa38b410a92a09c5b3c84ab689cb1c593f969438017002a4b640098fe510fa53bc78c88bd0066007c83c8789208e41a4362831b18ba43ec3f6473f8042048c245836f0e26449c134926f0cae021c35484a9259e087439f52cf9f66535c2d5512782460dbc24580210e221c4c008868915f64e1c23289a9224e49bc32b820f2543474c045526fa1fa1a740ac85aca24f0054009926f29de086c8934afb95f6456e10c8f40a21712644ed50cd8c5a18bc3e489a71fda15a21b7c0110246) (q (ReplayFast.packedGroup 6 0xf0c8194c398c46288c51385311f26347a1f2c10300ba1eec3c2859b0b06165c2fc8cab21b630e45168a81077a14c4082831b08a60f9286dc1030bf201743dd87850b2e160c2cd8cab0f761e142cd90db1b6b36d42d550db8c461eec3c2859b0b06165c3b48d650ec2436c5318a1f14aa441e298900ea1b70e543118f8b21b60354198886310ba2184590892f23aa347c7b689fd138a0f4c61650db946a26b44f28a23144e0f4c6168d091a3d32ae4c189f9152228941de8a791516188c1ca831b162621ac479887719562e947ced0151f3a0dda864c1f11681040e3b08102a16732ec51c478195222ccc54941038ec6040a240cab509022af2081c781277e040ca0e50a9911630b23c0c7630f01428eada8c2ca0670354816cfe918591e063c08a6d157a2ad43118395151e2a7429885ab029e0c6ca098d6aa01f0c6c444886b24a13b567438ed512a93fe643b8f5a8f031d8c3c04db581ea0d041a193b31b693cde2988ee19dc23a1a3c0c7812ada54fc798c5ab029e389a752c98313f2315c40f8a992a7e171c743895510ee255c46783c31d4a16741654ea5aa7e478ca9d84530eba40cc2b747818e3e1e02713c5b515320ef418d8c2b072a3cda68fc5310c4620ac58a84211ae64c5c31f86e7249903d6060818101e92c763ae8b1d068125b655a8abd14863a9455b4781974a25ec4f88a6914ce29dc53785fda49630aa165ca99151617f4512425b94ce2a4454586231645048e6748a3680bb048c3b0805c84af25b48da405d82461d8c09182570cea19cc245825b00ba0b2c4b495c28597096c09182570cea19cc02e895f21963fe4a2586ed059601ec51c8a6504665632165c531149e298c7c48a3714a225dc4da89ed072a3cc41e1913f174a114c4ab89551bde1b1c36285bf119e342444588770fda15b4834862d06ee02d43e6425782461d8c02e8123059619fc68f805d04b6048c165867f04ae16443c086bf227e35423c0ca731492297c5bd86ad001e154a165d2fb04b6359402e93bf04ae048c165900f15822a045628a9f1f7e2ad41e98e270f021d6460c500fa01e1afc2b0913d14c5403e5678a5f26d60e6c74385ab12aa053c94f42cb92d20b2c8328f66a00b004c4894781941227444c9878112ae208c95a4fc19ff24efc7e0957515893fe6abe8ace9a5334a45624fc18ac256c27dfcac10dda2b1278cc0932a0d33066608a5a9e2b342496793e08d0b29cc5518ac714924d947df425b8d0a122c78a825a8d0b1a1412d81230cfe50b478acd8102451a16342825a9c2b52fc3748aca8d0b017434281231c2a003c21b86e5057e1df48f24e1580ba048c34285910aa525a62c6855284b74bec12d434795260d1c53c495fab5e299a1a3ca8f276a2a2a12dc34704b522ee78c8a7084b7096c09182570cea19cc02e895f2ade22ec53d8a830c56483a45dd4bf117625a45388a3923de1ac468489252505357e33987750ef616a430b8d1189de132c2954969a97e22ec2fc8d111abe2a849f08d0b12d1357e7e08f189a231ac478c48bb94e62b1c31588ba92bf517c78a94bf12be18ac3588e151abe34447e09219151525a63cb8799214620fc1eb89689f8318ac73888ff16421fdc4ac8e3721521a5a4afc95f15421d649404f1595464e9c9b5910684b7048c3b1805d04b6095a6c1cd830cd1096e09186750ce60154245877d0ef6493c96590050cae085494484ad0952096c0398091011a4744072815d1b7a046c0624e15a3c61e2212dc71b04b5371668488cf151e2a2c2e390809b8310845444257868e095a6d9c2b705720d12694ca991512108481642578246095c54887611a5135ee2298a2d020a0f92694ca9f0a6229bc504805d158227444c98123158a1bb4694867f1502208c3c083d306364ad44ab4d2980ba347e5608cf9a19229ba12bc1230ec2095a28bca7315464e9c9b28a3110a634fc4664257824633e433f862304ae17e402e93bf27962a8c56789d914222a549d38a8526ca10845cd8d3f0636233447f8955210e4c5c6b98fc10d92145c3818aea9a1b12a42d44cf982461d8402e93bf1183188c8658561052922ee5248d3f21b5095e02e8123117619fc4608a6714ca29bc2108256918323046bd4c2380263c52460d3cb204a3fe245dc05d117633e4ab687889177017445d90c9158122ee02e862327960a565248d3f1175040e70887930e6e54242b0899b14222ae49b58db2814b421c4458b9280bb048c336876100ba29dc33c8a890cf61d8c5538453158a188c3988a4c80bb048c3b086790cf601543368103052a1d8c02e8a6f269a2cac0d3942480bb19ec33686790c4601745348a3914ca29b422985c7184630a202ec0551656069c46080a514fe01749fb8a2291832a7451f8a27201e2f24a1340a587a6114c4608a1d14860c6c05245fd8b8e4fda0d3c0ef06c216540d3435b9a1a0d620cbcd2911fd040e09181030ec619b40cb8a6f0cda2a7c33c8a8108a619ec52283d3063608cca138ded10d61b9c6064197824619e408181970ec619b433d862306b617f44bd89f114d2299c9cd89b914ca293c698845308423e1c1d28dc1173647342de922a8bfb188c33d86790bfa28ec8ea8a5110ba270a2fec67b07b60e5431187bb0d1610846838d650bfa4c5c2cd8dc49a0f28fc52a83151a0d0f6e4c189f9138228f452989c30786) (ReplayFast.packedGroup 6 0x1b1436385bf1116194c9278c570c5a18bc1079197126147362fc8d1f0a620e546b291cd078647543768ff995ca3fe44aa51d5933627645089110a39b01746b285f91a3e0e5404b8d0d022e432c51a913f0d5a1944329820f043201cc94485ab039e516c70e93191c3144564b789ad13ca4446616886d1116112c8da4d1f872a260c4fc89c11532294c1de8a950f1a30b489f84c910c21b1caa74c179aca1d8460b897b13e226e49cd8a77149e29c41e48d1e982f040c3b08c1714be366452e4c17a2223854a8683c3182e2b92888cacf25262b1c4c88c17982e2552864ca951b322a4a081c0990206029281bc6cf0ca2194ca2d9036a14737bc5ab410380ba1d8461c87bb020640ae6b28a8b14d2261c4fe89c514aa2a9c1ca83bd206630b4513886d0b3646b4732c3630f09040e73285ab1c3a4c6408187bb0b361e141b18055028a073c7ebc6df2b2e1942591d3a516452e4e1e18b929ccb1b3c4968d0d0ca2194c21f898d15f9040e6b2810314ce29dc5278e591441040e1ca8103077a14c47328ca510d62f5c8478c4314b9399650f8a3512de26b44f28a2f1a3f347c6164103930627e44e08a9914a60ef451281050205341e3e08e2090471d0c60f409981321d84732882314ce29b4ab68a6914ee299453985c71a01208e02e88231cca029468395ad1d4b0d7c94a4d078ec23f446834e6590461d8404c80a500ba36d47528a6d14d229dc2e38e65169e4cba752c05d014a026441187611fad09765478a8b153229e41ca83c30b8e3994609825d12aa1d7447388772c0241e478790151d493f5e6da8d071fa22a74298831b1fad36d636786510ca6516c10e82152511208e3b08db501321ce46b28d071842263c4e68a05153a296455e8a7f157214c41e18823256a30b26dac0990ec2029402e8db49faf2af47328ab7211e25526dacdb514da29a49cd8a7714ca3f061e48c129b6b2cac6838db5125b1b3c328865328b608641079288812f424c04b913c908f211c4964f9390da222c315915a9ee7085459c4e8fa8b62e165fe80870d510266052805d0ec202647478b8514da55b453b8f4594d2171c9cd8f3185e630a25c2c05d014a1d8404c8e8f170a0d8494a85ab029e3f4455e8a43072a35aca9c9426970b1d8402e80a501323a3c4608fd1153a2af4298839507a60c6c652900f10da18ac5c28ab69d1f299c5478a8b15320f0c5f3895710da3a3c780c361252a569a747c3db14cd02663b08739165602643e08e210a751ce6ab68f2081331d84052805d165614ec2ce8363009e38846838db50d9e493c099865308ce086424a87390e961a9404c8a0a9b6b35941ca878b1e424dfc2da8dfd0a622af41de862b11163f5a68fc62b1115341e5478a8b1e622e9229dc5871182308429d8cf9872a263c4e68a0514b23e4c55e4c218b6a3c82460cfd11455161e5478a8b1532294c51283c320563c045f3458383e23dca1f2c18b035207521edc3bd151e2a2c5128fff052b2f2465240a58ec60292081c31b2145029608183e5014a2a7c298829514de0c6c6658586852b14c4537839507b62b04504899302060a543db8ac51f7e53243cc913f174a255c4aa86c50d8e16fc43b87d30fe22094428851790da0c6c6b5888b06ea3fac05f823923e50a561ed8ac1020601743c28a6f19f20c6c665836306be28b452d8b1310da4ada052c3db014a1d849df40a58c460a541f283db0206145c3db93cb0b062b3c1de8a85072a0c6c21080a51e89145e14a83db0206017428b859b1a0d145e31185170ac21d846104295852a040c1ed805d1a3e1edc4608d7b8b5216ac1da93190b2e013c7098615092d347e14a81030b2e0f6c02e8d078f0a0d8c1b087611f812e4e1ca83152065160e9d385611ed90a561ed82950e6e1d8455342959726188c1f283db0b060d7c14a87610ac2432a2c1c7610b052e4e081859707ca0f6c02e87850f6e36d42c1d13f0d7e2b3c5188e5914bd0f961ed8a912a123bda1edc76302060f941ed858314de4e6c3118b930b360d841b18cab149e359451c8e8f14c92e4e5348a211726299461cc59719552e4e210845311a2214c51c88cd06be2dfc5d38a4e970b2e4c3c5458382060f941ed85831326274450483bd06362e141b0836314b62914a13886d185a1d845624b85953e14c42c38a2d020a2c4c438888f0ada114c6558a808b0f165c2cd8d7b1501160e08183e507b6188c2c38583072a2e141b083631956341c53d4b8586360ef41ca89c513fa261c3dd8a27195629ec2108761154e40cc5c28a5506be28fa2c1c62307b61eec02e85310b060d841b18d65111221ac47f8cab1a3e277a2c1c6230f7601743b08cab0b0630e2655c7bb2191161e311810307ca0f6c3dd85f900ba165c2cd8c391956261c4fe89c5072a0c6c1de87611842161c819835f14a932ae3dd85970b3630e431187610b0730841e9831b0a62188c90643db8ec6299c2c187bb0bf20f6c65590c98a4e185a1edca9114ce0d841b183db1def1d8454c45838bf2165c2c1859b19550f9608187bb00ba1e142c183e514ce29bc9cd87bb0f0a165c532858314d2166c510805308a6188c082885311a243c44668a39045223cc864826e8b0f161c77b8a3e98730c6c61c50db8c4621ac437886d11122c844ab85370a723e145f68df3163d30867b68a89154e28d42298c209f27))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xe8429d85df0bba17842e1888d14d24e6c9438a7714ce0b144f8897b13720de4532845317624b145cd88cd119e0c5c18c8b7f12ae350c3cd8e07079a1ffc56d88b30f92127c20a840886f30c941bc8a730dda1e5c8e6895686f30de4613436586ca1e1267cc59721d522361d0853b0bbe17742f085c3062a17e4415888d13fa2a9c4c389c5174a0f0c1c885bd0b7e3a1c4ab895510c2222c43b85350a66150480a8375066a1fb40ed87cc9843045c3c2488d8a620c541cd888d125e2224447885d12aa2ec489f95730d5a30846138ed5159e1afc5628673232d309e3dd86790a4e309a610ce87151123066218a2c8fb70c1c3ed482b862a27e44c18a9907222e941e1913f1d0e13244aa88771f3914ee1d0853b10551ce63768a308a770c9439c853b10e9161e04386a48a771d8429d832516561d642c385c3118244e46108ab9157a35c453f48c18eb60c944608c2119f114ee3b0862b0c461d641928587165619ec29d91391c22040c7c68ab68a770c9429d458794ce2a2c5478a991656161c1e19139182629e26efc7551bbe1d3a97accd51469371e00980171b8d20ae41583a0a2731674027867f1d8617d40da81ab1c253fe63748ff89cb7004c00b80151265371e00a89428f9f34ac19881fb0f9d364e36793d490570c9439c85c3062a1d8441588750a62222c7c689571d0e2af243ad53f174920ae18a85c3153227e45458a8f13062e94743913f078613242dd895712aa222c43b8539276e40540a78c570b5e207c27b8151031a17d23edc67b0e9d168629b84571b8d0e8641580990c562b24317862d0c4629d499485f9154a2a5c4ee8a15133e0e84566819b9b4218bc316862b20ea0e4418a8c450b7a323c0cd885d07861f6a0cdc391062a14c464787d318ae217441288490f8e21d4585894d1fd63eb48c1819a874302645618a7526522a9454b853113ba28544cf805d0d9e15cc5688953118a21841d085a101ae16fc2a445a187220c5464785bd17490e86367809914ea0174994857315a2254c4308a97142a267c4ee8b93146604cc18a832505320e842d08a4b08ce040c2cc85271cb5323e62b91390f8d15ce36787b90e0e1ecc3a686a30ae6149ca2d4b57904a3faa415c099152e29d418a8aa50a622224466882b16421d7c43d888b07224ca42fc89dd142a267c192878b174a368435684c916ae1c7c97b916525ea1f4c62b88251092254c6c9819b08b213b48c1866b1fd64a240f0894c83370e443c58ba509920c54647819b07824eda6c9c3150a622224466875f10f63d3c7f5951496af026453a8391152e2a9429883150f161ab44459329064a2d5c56883c31b2650da5abcacd072214c418a892f10ba310c5198889119a17e44ee8a150f264e5c5438b571761323e2ea88dd11ca1f2c3ff83bf20292d5e44488cd08a615b40cf882b16422d445ab866705ae323a9cbc5270b324e12610c32518414e1e06b85b70a914cbe76682030f963ccc06b854884071b0c1018b3ea6530264866cabb152e3e3453a451787a6145a061c0270185422e3ac90cca067009484547eb874a40ca37fc6ff0fd5476e83a91daa33f013c8cf53258f264f5a97dc16125f5035618980d498ff027463f53098bf2000a70ac71f1c2947261aa810b02124ca2845cdcf211547066e791c8a2474704891508d814242326dbc0171b6d112e01c844aa387027c8e152fb96da556a971c635272d2e6e22c8b9aa59f005c9924c7f804631fa78fc69f1e3d4a46119929080170a340054005864a001211ac62f0469352600b8d48923f01c448f52b78a7a5122950c62b26114a7e1898ca29f331c4c7cc4f9f9f3e2c5a944c31529e546761b693e6897312e4a885159897245623d8c7b125c51036206919ca5071f2c62b8adb046a1f1a940d051084d49361e081c11785491e04e809f07f1485e2e481c10c0508d637882350cc9483e3778ada9003223c40085690b8a127a906c3cb0e061e7a8f7c6fb04724ea28f3c5c71c0d04ce3678132a3c702bc4a651d5988a293a8e6cd6511153a3e74786529e0321b4780515b9a7e2552888ca59143e04147be50e3a74e2a8c518936b19a9433e5458ca5144943265538a77146a3db418d90cf19493fe635792169f271d5c72f852881331d8c04c4257874a08cc17f82569d4b509c5214dc594e229dc75283c928ba2642654c5391951347e10a91e694271bb46e240d581aa284a496c59d248d040e4969036814b166c7324099814a026408187611a3e01747c98a7714e61bb41e4879912ae21b46848ea5147235a61198d6919753e4e02e80a50132040c3b08d1f1f263a94865831b07a63fe437386ed181a21ac9374ff9872a3fe27c9d0c91e2a512489f4f15aa1a52fc572913f12ae1ab418d90c51f25347e3b0805d0f7630e46da8ba71d4a50fc591cea52792305c4369451164614c460b886d1f26456c3ad86f71e29305e1e183951106255c1f8913f0f320bc435690e296472c8c89f86ad183d2e9e2cd83610f09160e06a88c510c22e9c2c18336812f0c5454c80971469040e0818761013202946b28c171a3e25ec4f889b9273629dc52783c92221347e1ca805d1a3e261c4fe89c514aa2a9c1de913f185a1ab443091978ca63b660f88d2a9a3f0e546b285f900ba347c29891cd14be25dc4da89ed14c61bb476c8ae5227e2e9451b89570d5a) (ReplayFast.packedGroup 6 0x3424436831318de222c29b8539134e1f3433186ef0ff11f3e3b0871f182e1d8448e8b1d15ba2a4431183a5151e27044fc8983188a0c4c61583c912be04842dd89570a6e14e443087ce982f27b44bb8a5514a6296452d85fd14c52c8e43688cf18de46d41aa952d0ad12c76a9f8c4495bb57dc298862322f6263c4e68a0512bd26563cd879707761b9c75f495f86260f24854491d953245ec55e48c195162a4499f8a7907924df2446c0131b8e005c00a8f2325b2244c43e88bd0bf9145e257828d0115097639b8a9e84b7042ca95419baa2e2a62081c10b02122b7204cc0990bbe17840818a4f2736299c53b825b0336170c5348a730dda1e5c4ab88cf17622994339859710da33545108361174e184c6de825d009e1d6c48e8a3884bb342494a90b2833702642ef825b0bba19b40cd8db51b89096e04c85df14ce17742e18a6f0c4629dc4f8897b14d226e49df819b14ca2ec467d88cf0b7a366c4ab8f870b49066e33c88228207040c12d88c1111a02642e1825d0bbe3a1c4aa887712ae21b43ad85dd0bc2467428b895f13fa261c96c8ba5227e0e546d09015058a16f40cd837492bf170c2ef8e8712ae233c436862b0eb217745d8895f163a46742e18e8712aa255c467886d13292c76339867513bd265643b875b0eb2170c89f8395181a1ab41bb871b026a56dc329814f0952087410a8073011a039406280fb0ae2197c8f9495f950619cc78a48c1911a02642e1825d1d0e255c43685171e6e44fca1386ad147e19d48624517a19e257c1b08516911b02642ef85dd0f7619b45d388231b6a2c8a411c7bb0b2e149c3c291d923ed097604c85df0bba178412e862b10462b2c31a866d1c2236d212ec0990bbe3db455385c304ba208e865879d86be145e33a929484bb1eec3368ba704b9096e08180990bbe17742f085c304b62a9c54f92d9227e3a1c39b86ad0d6a255c3dd8aa110da1c2c3ed9427147d096e04c85df04b6170c298879d0eb6188c5628a0913260e545d2913f07863a1c2de85bf12ae255443b901518ae207c42485168f3b096c29880990bbe170c3ce88231dc24f2c562479d84b602642ef85c30a623cdc3dd90c906362e9c444867b10d6265212dc0990bc217746e385df15324e8ca8b913f0f761c2c35687db184e096a081c0990bbe17742f085c312ee27b45298ffb14c60b141e1888d0eb6188c315862f051e29740818a5f1f120e545d2913f0f3a1b1c2de85bf12aa315c43b884920b5223604c85df14c629542e18f3714a521d62da8b7f1cc60d22434c21b1a3e0b76139826f05ba0902165c1c7194a21a476e40df81be4d1a12ecc8b146906ae26e903281bf06ac3ac80990b86188c06f8a6914ce29bc1658a730ec229dc3768d710f2e2994339956d05e5037e0d5837910ea1d8412e80991d0a170c06f862b0eb646747e88abd156e3a1c606895490eb02642e1876104ba037c31188750cda2d2c8628fd1157a3bfc52148759fa22ad212ec25d14a506ae0d58a6914ce29b44f8897b273602642e182cb14e61d8453b86ed07921e7c4ab88cf1a123df42b4845908ae21665938664859729a45338a6d13e225ec04c85c30e3e55b43b08a771852492c537866d1e8906ae16581aa90472b3c8ad8c288a772c9c58043db96fe222447b8b1c859702643b085c310ea14c4770937684bb3f4452c41ab86f2294c3b080df953202642e18e8712ae037c54a9517142629e43398f0107b5037e54780990a762a44336825d1b6a1b3c09986510ca617d421c842f042a087416581b50356022c03983610b3a037c0a3425d8cda2a642e18e8712ae21b474183db06c2509c68f8a3d048244e410d826b04ba208c3c2453b872a2a6404c85c315163a1c4aa887712ae260c54789f91f0e1e2c5d2907909921fc462b8851103e0e544368a99078627044c18a8f1c4e0c6c28b8feb06ea32a40f091f28743216435b849c86f3025c1d083790bbe29d454b8aa50a62170c29d862d0c5e2b441e18391062a277450a899f227e2e9474384c90b7e255c4aa886110ee4054647453b9daa2b421bcd0cd012f0e842e1853b0bc217742ef83790eb6025c94386230c5618b43178a6f14e229dc53389f112f626e4192810314e61bb43cb895710c20e945708da1188a45942648c8e8207223408143358c461d6419a8a9e905727ec51a4335958235c4540419b8fe2214405f40978b8617e42ef882b0eb2177419286230c56025c081819b00f6230433a913f0d5a1944a2d95b7158e2a846b88a82833720ac55389e1159e268c50c819a82070cd4460866d0206534c550858315052306a648a9f1502160e3cd8b4f17610cd65628acb0cda040a04bc6230b8617e42ef882b064a0ecc3ad87590bba17842cb8c17012e3a1c03d895712aa19fc43088770b06184c30788c1073644fc35686510ca610e4876842f03e208641078495066a01cc01e80c702ba062a460c62f0c5a188c3ad8325299228244e889931582386c1cd8c51202a16f4647458390c219fc1928e21233a2304815839b0b064452460c39b1181025e2cb8aa7158a0e4433980972196045c710804f0c2636f260bc62b0c460c943dd86791c22305c5a5825f8b2e1eec33c87850a4e309c3ab8653002a0adc12f821e982f188c3ad8a091326305c4368e65889644b2708d2e5158a2b2c446c6cf184d102633d8e6486f3)) (q (ReplayFast.packedGroup 6 0x3d5462f937123d61b44254927e98bf05940878c5f067a394495d4c5f82ca031474f8b16821f038408780c48e8b1da406f80bd005e3134179871f0e8a2232626c70b05164c7a3a2c4af017a00bc3b480df1ece005c1f3874500de56fa446c937011a023c045888c805f1d840174bfb83ee00549f68e1a97f305948f483390952031474f85b08443563c11082bd246d00be179876901be02f4017828d17f207bc5fd823f05d20bac6004bfb8ed2037c9b883af07622c1c74292ba97f31da406f80bd05e600bc146820d0422313493586ad099e2cdc74285ad02c623846468e04805f1da406f80bd17f200bc19f834506c203d41c5838705162cb693883e6805f47a41d784a9165a53c40b28b2f0b6200bcadb4bf98ed2037c5fc82212b1e0afc15e94a107092fe63b480df042e2cb4a788165165e4aec01785f52b6e394425491e8965f2cbc3724b2d895e2cb437284d5249e3d9c75185f4965b12bc69942f38ec20bca591c5f11c652c6e36c8dfa8a2f1ba428b473980de01b43704347842a0652179c76901be02f439c83470cda0bca511c5310b6a33c2179ca1705e6007410a8b3b00de0ec40af926b070e0a1c1f3809309664f0a179ca1705e6284a50bc06d043a2cea509d1e900e6057c91342f38db219445098a170db20bca50bc4cd08662fea509c4cd086625d690f89368dd730ac1ed895485e714c432884cd0866487c49d94ef05e630aa1a3c739017a1e743e78347151e2a545498a3d0b8e1ac417f86ea8f9f2b3c5658a4d2882385428bd39f11fa33a21a3c3470f3a145c1e489748a2f171c6148957119e52fc1a390e30b6a1f3a1a3c7c106c2145ca2f8a13068e2a52509d4bf0a62284c55b8a7f0c560f2422990a2942714c4a5f8cbf142616d44aa8ac70c560f6a509c5c70b6a310459647398ed2037c05e87390cda3e7436784290ca6085450995bf23d252241f38e511c65284e21c84a90866487c4a1893b126e24cc2988fc08e7302f43b480df0f3a2244adf83bb125a25d439c8a95153228f451285c721124ab24bacabd274228ac8c093248e7316d42988a130b8e25d4678873894272b3c51a8a4d020a08cc9568bc906b125d629885c70f9e33c4518492d86c216ca448c6d5095234ca3e7c5310b8e32fc6788d0112aa288c33988748b6747a48f58341043a03ac03945178ce6387a201c657001e194a05ed1610f9e1da406f80bd080616cc37386ed1e6a1bdc55c8ab70d9e04cc32984290d461a9479182b102c6145c9908dd11ca206d499344038ec2284c3e780bd286216d429885c722f63e243368f30817b02f44ab8403118e16ce3b08abc8a8b434414844038ec2100a17bc3c505ee0fda201d005017a255c65f8a6282a71444194872c817b284c3e78e7f0ec202f4531871f1a1221b40a98a371a2e08cc92241538a62233c52c85c718922944339856908923df407d911106c6013c2ce8e131f36125450b8439012614b205eca130ec202f468483eb157a28144c7886d0a622e6c71340bd9a120fac5098e7f0ec2233c45188c50f9e1da406f836d175e054c05e8453176239244d893e90cd10fae22b8b1a817b14c44679097118a2ebc9c38d0910da18d41898c6f1c120fac2d980bd0a96033c2018f99046644b450c4403862629344f4854487d714c44679097118a2ebc68485471f2a100c77b805b0a1e41447cc892b149a23b48c54153942623145d78d09119e228c0a984531762306472489b10cd217148a841538f9e284c73f87610ed2037c4ba836d0a62233c84b88c5175e4e1c68488a310da18d41898c6f1c120fac2d980bd0a96031c0a988b5151215162e383c91645054e1b1804f227216742d59319029102f66848e090a62100c2a284271dae2244084815301790fae6848e09062619d429888cf212e23145d7886d0c6a151c7ca8cd10826100c6ae8ed7018e02740dd905118be24b449083eb15122dcc5fc91c892eb205c4ba88c5175e233c4368531146a27942e38e629abb1f1c4488ed72502143c6ae892a96db1ab43588ab703ee2db47088f229def18d47048ed68807115c201866298bf218462f8d2a9cff284c29887cf0ec23bdc52c8a5f14c619b42da8e7ea00b45ec5094f9d8cda3f327cccd0920d221b41198c6f0cd246d41e289a69def1d844368a130a6245ec4c789cd140a2af4732c3131cca257a635c3131885284e3e7876901be31ac50989571f322a3c65f8ef69f331bb477b41e983d209027a2d39118c5284e3e7876901be31ac43087611532284c53c867314a60e9457086ad232d3cde36285b9222531ae5298a8f0ec22a647858a950ec20e94336886118d64cfc367919698d72a3c3b08a99197e255462285b91c8e2b843fb8d0910c2171c1d289f9130618d41b68c6b055634aa635c7f100c2214448a88b30d9a18ac95783ff1f0a0b3c22b8c6a9e2b07043034f0187924c9277fd5210f953b564798b7f265d398e2b4845908ae389e18983c923912b7601d8037007243c23e7c7cf15ba296c52f85610ec2298a56ec7cf0ec22b72708c3df1c35322e7088e1b184607de645816503ed386e0b18bd11b8938461ee93ed07be005c8024dc5812217c47198db5895e4ff2645c71305163e6425786aa82230f740884c178c46306433186c1163b115c2124add89022b748bd951695bb120454c8ac5159e16d41d29174923b) (ReplayFast.packedGroup 6 0x1d5219ac869005e28f42f085dd0b86026433687bb174e40dc19a8a3b11c20b7c5f9874f0dbe057c2d7945b096600747864a3b9476057c59d941b1a6928ee1c682870b5e516c7864869805e28f42f085dd013219b43dd80a500a621a440d830717e628ec0af8411013200bc51e85e10bba1eec33680a500a621a440d8d5f11c244243ed4d5f813200bc51e87bb0cda029402988690bc2177440d830717e628ec0af91091abd20ae54c8aa71056298a6afc7bb0fb60b9c1c64575855e15d2663c61d29ea16aa51eca3d0131330658b828704fa2d16921808c961347a41d88525231120c696c8e5b1b8e46dc41895dc947b19b42d5815f1fad28ee183866d0dbe01cc3ed8219140e09b240dd2d91b8e4b9440d91b6866b371c97280170026005496c8e5b1df224d204cc02f0ed20cd404bc0970131288e6d18a1c896f233c7e04411871e3a1219ac02f096e177423285e10b860db451d83351b0a4d8ca5f92cf033639e412e82c527be357c3c587890a62255c4aa838f0b7a222447a88cf0fee3a1418e8cd51f82057c0b285a7126e1a5434b83a72b520d8413c81f110a222c420894f1041a53ec0874411a6c60fec208849d0826138c3228a22866b28ec01784b70bc217742e192cf03360a2c51e8c2904ba0cd44ab8531119e335449b8361161247a493591eb057e477a584c071095257cc35586ad11c2571a51ecaa71eda2a245678ac51892484c6ca4335833630a412e89570a6223d46608313066a222a51dc4b70b8618d45848d85297e30a4663895712b21e744678d09124e2d149f08fc10d6233a451e8bb114753f065498bb11505331e61490051abe255c4ae84c924e61e1c430886d0fbe0c4c1e48245236a34ac0ec83f32bc22d6c91d820702ee4b7a584c02f096e1784448878128b6169c58483e727aa331c7424d5fa8da4f7a694cf9b0ca2133c0394a1ba61a1a5249bca310ac228b20f3d24f162e4f040f385ac896f00bc6e88937096e39e49b18d29297e0f24a5489550fee16a424c8695158e158455f44b7962e16a4ab292bb2056005400591e1057a12da49bcb17005e374449b85a91f82357c7ea8aa71eda2a245678acb1436298a6afc01d042a357c59c4fd5a8b640141e48fd529521ab43c389570cae218468481f11a564ec27e0c02f1ba224dc82d8fc0a0bb08749e25005a00a430a82dd4672486357c7cd4937926e0f9c9ea903b8dae4aea49bc891162e56ecadf924f126e2f440af90fd283640ea49bc931128624cc00f887d0066252c45e89370dda114c29883c912be112c6f6502ba49e53c2802c9571a12529a7ead4bf28da1e627e0c9351266252c49b8bf988a62fe27cec02d07e52c265e895bf21a20e3434f8b089f37195415f86509f33058ca2a4db59b6a058c58b8bd1011536d604880931b693e5656786bf15893df65318f35a37e296a798c99713aa28345814ef7932627445048b029d4b3a945364e85a54e0e2a73fc7570e9a0b841854e6395024dbc5f88a3a9ca357143cc4e338d6a2972713c78d0f1637f435a934a844b089416e4e1f917214523f5c3130fd5386e36f86509c27125424984d10a5937ee9378a729a73293c82e8a1e9a432d1c6a78ae090d319d41af886898bf018c969402f8ec600ba5fcc3c917d1288ea5f83c914452fa6a3983fe94472afc5a683fe81f3062407c496d857a089a446c2c107711e0669981e70b5d1cde3118b868dd7171c9ef45fd895a16ba179cbe91c0d079e0af90fc817b2fec6e292d8805f1d840178a9d1516079c55080bd235e2a7a05ec02f151654fc55381e7154218ac54e89c513fa261c05e83c91322255c4aa88c510da342489d8ca10f1a368435d86bd071e1fb462b82f3147e08cc9038bcd0f9a3cb41fe854685e7086c9b841e7805e2a9c54e8a8b138a27f44c380bd0ed2037ca9f81e7153e1cdc311874505e628fc7c38bf104663f5438186eb12ae21b48968da10eba17f43f646ebab0a30a2179ca9f15162a744e289fd130e09341798ca08bfb23144458547063e0c748be42f38c461b2436582f312ae2554462913b0f1a36841c787ed231a031c2fe854d1116106c4f945fd90da1d7429987cd046e44b2179c3c90f3230a4381958483cf00bc553876901be02f43ce8a3f0792079c33681331f3a1b3c3a28c4d142e194c96c82f318be252a179c433291256fa0f3c23315464c94376895710da342469c8352805f0bcc01781e70bfa2a443b095cd153117f63b081e705e602f45fc871f005e25b437583610f02328435a8e99132e28342fe4781958a4d345118a2c83cf0bcc05e802f26c61d84446898313f22a3c5488a99267e2a4c65f86b51b76255c4aa85b90b7623d468487f71ae61e2c7c38781071e1fb49b8889503e2079c322488d817a2fe4017853106be0bcc38f93630ed2037c375898f139a281455a8abd156e0f2437b86b50f323b444aa831f063a1fdc3c4878b1b423e1c34a85bd071e1fb424c921f25561f341fd888c8dd7328429893631d3216d43754bf98ec22fe2680cb17253533c618f87cc97f300bc1798e79090232840cd410fa66e2b12017c76901be02f401787450ec2043a3a2c28d189a4c7c384801502c60e2c69091e8821f02f401782f30ed2037c6268cf10e8a05947aa8221021e34045fc8b189a0347ac254921e99e31da406f80bd005e31341af824d0e8a))) (q (q (ReplayFast.packedGroup 6 0x19cc0f381b91036177458b84d30e92083c39c86110caa385c21c93c700e51d266ea84d28c231ce444644d395be10bc04741b98bc2058c0dc41e786fe206c2ee81e686ff17846da4119805e0264339837f1f32134c04a86110e7a006c0b28e8521a20e341dc806f0966046239ec613050e0e141c6858302be22343294611812a0a2c51e82eb0c22300c30946118c223812309cf0d085e0232308c58327dd134e11f86731f32134c2ee8b170b4a079e25681e68b4b1844309873d085e10e432785a5011d1cf669a86548c2734d432946118c2219543288739283518462178439011e160c32985a5a78e1b822c1c98d26e9134e00b80151ff64b9400995dd2b82007a25bc2330dda321a1bfc673005e165c02780a506c60dfc0488dbd0c262c5c08e93aa86ff4b4c120820f1c2e466c1394099805e1da404c8096866b09d41774119870216ba07bca9f150254c45224099813200bc3dd83350b06046407b837f0e160b9c1768385071e47a429287eb0b8612da1bfc02f01321eec19a858301ee046416285a507760b7c17284d3189a0dfc292873d23d249ac14c94b903e21d249b193371cc623045a088f111f22dcc5858b89114e1e6cae78bbd0a6217446d09097175e22d46a18b0286ff0264017811901ee0cd42c187bb0b4a313497486ad06fe170c25b8611071e1d2654c8f6d15122b149e483610e6d184699b8e6311821084305ce3927b50dfe1bf8e850c2e18742cd94f486ff47a41bf84cf0b59134e269874f23d249ac91b806d122516960178227071e47a42928a070b861d2425bd4ab266e573c6148c91096e255a113c387070a057c0b2958f2b5103de08c858301320cd407b86e70e1621a473188c1165a362a07bc1190b06026401783350b4a170c51d83bb05be0ba4172886901ee1e6c4ab88f510da089c22386a5165a398a223cf4514a5089e434809508ca1ab43c5838f280648dc1138e6322e22302113c8fb088e089a07bc02f00aa1eec3aa874f0c22182c356836501ee323491b40f79cfa051470e80f703123a1251ec28b180128ee2d285c30232160c04c83350e9221a473188c118522cb44ab474985161d2435247dba1ea28ea3a4ce4f02be0e322d2c1190b06026401783350f7628f42d283bb05ca21a43a4873d0d4a398c4609337165a1f6c44189570d961ad436495e1177a265c4ea922b14b91d2643483bb16124ba22d2ca3d023202542328583013200bc19a8b17140e1d2429293f90b4a025466082ef047a00746644b2d91ea34248b89394947b04642c18099005e0cd43dd8869147a0eec16f874f16131ab4afe8e6311821f6e9b187db08424e644ab8ae126e61e62113c091012a26a4369808d044e4fba51ec02f140e14943dd8cc10b56057c03983050e9e0bbc4468e170479169675f89a9011904660178099066a04642d28a070a4a147c7cc83e70026005c00a92d91cb64b94adf83c9288a24d2503c7bb0fd5244e15f93c4823300bc08c88319f320f9a3edca9f132627445048a5b0a62257a08cc02f01320cd42d287db0f76046439a87ea8233026419a8583023215d4418486995322a245628a63149a0e941898f90906300bc41885030a3e308c96c8e5b1b8e3fec311842106264c5a418c02f0b4a1eec3a995fd21ea223423183848fd7331c2cd861688c7392c598801d002a118c9b34119866a026401785a5162e1f6c0b18119005e166c0e68c928b4b170c2ee85e11caa004c00a8c2325b2396c6e392e51f0e21f401988bd0c4633ec5d88d9b0b7a233c4ab85a48fb72cb401780990f761f6c5d38583066a2c5c2ba88690fd628f4418486989a61d3c8f495bf0dc643d415f95a88fb7160c19a8099005e1eec48993c9123e2c5c2ba87db0dce1fac51e88689227160c04c802f066a1eec2cd8913123f37441f34913922615d62ba830a92272c5c3ed86e70fd6244c43492e49227147c30b4869abba2fc461147eb812636d438e47dba5c21d3c28f85ab02c6057caee8017002a4b947fd8e4f285e24d22c1c099005e1eec33d80a500a6244c2e185dd0bc2160c18387db06be1e14138860b05d61d523edc099005e1eec33d80a51226170c2ee85e10b060c1c0298335123e0eec470931b05ca1f6c3aa84d304da1ab428182bf00e6057c1c5838f10564d043f5853110d214c46b69115143d247e3dd83070cf6247c3ed84d3140e435c1c6828b21e9160e96c8e5b1b8e4b941e48582922700bc04c87bb0cf602940298913060e2c241af827104e608ec10b8b1716892c2604c8913060e024401787bb0cf6029402983351612238498d87db09a609b415f92bb0dc52c2604c8913005e1eec33d80a500a60c1c33d891f0fb6134c2d58a0782be01cc446911e923f024404a82e7140e0e341c28e6704d9244e01780990f7619ec0528335123e0d7c6e88b171bc6085c10692431226252c4a189331612188c2988b86923f00bc04c87bb0cf6029448f881b147b147c6634a3b911a0e1248fcf99005d045e08b8a628fd7261c4fe89c514aa1fac51348698626287c5288a5b020a114c210903c83732c5c08cc1190372072c86b4335805e02643dd866d147a17742f08869066a20c451d891f11c20b7c1728bf30e9e1b6c935491f9b0a057c07a86df123e01cc2928c0717e536161c3838d23d20b6c5f94a3b8bc219b43dd83650c1628ec4708d5f85be) (ReplayFast.packedGroup 6 0x2c8c4988ffb02ca1842432c013002e007a418cc5703f632a2415d4fb11fd208e311871490370ef494347eb94622ae45518a73052b0a5433047db838e04143c0c3130e711d2683286aa8e7b0d7c7d3473986aa2f2497647158c1e1d74468464996262f247ff4615956a28b453782cb153d184eab0855a8c2317bc5d0460f88a608cc0828b59193916967638a728b07192434d457195464e9c2b445638f121e3435f94028a8b15141c64501a976255446344d394b6111e54f9099145910ae5538a63213228d21bfcacf19d22932188d2bb04bf0a1436986a484af01bc73542278d2a19243cc4203812a024ca3c85a883730c4c52d4119962e16a4a338043007a2e0c24840d58ec20352052c7bb0cf6029207ac071257503563b18096813340bc1c2838d05724da204bc02f0ed2025c01780990b2e03543dd86790a4e046407a88230bba32aa08cc1b90bc206a430f40f581ea00bc04c859701aa19e43dd87850a4e080c61c85dd0bc247dc08c86791c42098c40d87550eae0b9c3ed42038f7630e42ee85e104be1b7c0af8cf9030e0e1a07ac02f0132035433c87bb0a4e03d461c85e1037323846af83e681eb00bc04c859701aa19e43dd87850a4e0dfc61c85dd23ee03d408cc365028233e207ac6791c42098c40d870b0ea9035606a80f5023206e410187cf021e52fc2b08bf11491080e06a8119037202641138739040647a4370905d056a48da101c02f0132035407a81190372089c35687cf0ce60eec2cb85210872133c24684490b52170c10142278ce6095a101d4a912ae25544ac88cf1a12249ca5f8203046633a45e68ac6840728fc2b18a470ae22f341a6908e837300bc10181b9044e47a4372806d206a244a113c4a929c623841f382e50d55080e44881b90dae49ac145869f29c60f9a08cc0f501aa0464113838f23d2502488484a9243e501c09a94f0823303d406a802f0132165c33981190e2a095c13885210872125c02882030f9d09c68f494950dc1095e3298651042a087421c8a12840752fc339802f0b2e24b41b0806f00e2148421c8d1f062234a4328848d047a16a43568e9b0b8639543cb82ef12aa09d43fb820303ce2b1a101d4bf0f2e25544ac89270fee515c0f3c62b0d2d046644895be81eb035401780990cfe0d7c3ce819b02320eec10181e701ea2a9c7b689a314322b3c5628acb146a3854a7d8105102a21ac46688ff12464bd4589835923060facac8831f04520bc458f8271008a338207ac25d126e52a42988957119e3354a0485c3071e16ac07a834083cf06e441882ed05be0ba4172826b0d56085c25486e483734f54a5083e70bc24aea08cc0d5005e026408c879d0dba50241c79371070e4aac10b816529e2284c21585210247129426b4119805e0d7cadf837f09525594adb85af03ce1ab407a80f9991a0d0206ac099005e04641dd80f901aa080c09181b926d9048e01780990232035410180f90776066c9b6825d0a62160c12b844702462b847c444478d5a4f5212bc5c3123d035607c8119077603542d29403074a46fa07cc119077600bc04c85970ce603e412b84d32952255ca438f9910da0f9c223809505ca14043c5838f246e184c00e93f108ce3a14109815f00e6148421c848c8a0349cc35892b7132e27545068e6484af2b3c53182571499134e2808830823708cc64340f9805e026433981190406134c7cc83e702360b943a48165246e03e406240d595322a9c5318a35074a0352269c11909a614069ea86ad21fa057c6468e8489a700bc41881188407165c027836324060f9c04a81e6837339e4a5f81238f322564493878b074a048c52f4119823206e4269819b04064db449b83c904ba14c42c185c30a0239e4a5f94a912ae2564a43886d124e42640914203823200bc04c84d3033606e416284690bf2090c101825d0a62183c9b1893707920414a54895712aa231443688cf111644ec5d79099175a460c2b69097063a27b456d84570f91183e08c84d3005e02642fc84690336090c3078203954e268c50c8acf158a298c51a86bf074a0c4c84988c918d627ec21185bf10c6219458a8927179e080c9298eb08c1f134c0dc828b023238a42d2c25d033624dc1e480d51e69134e0dc8091012a046404c802f0336079c9b683c904ba14c42c185c30a02134a2c1cc2912ae521c4368561132627445048e6514b514061458385162e493c04685831d563afa0f3c5970cfe013c052836323ee18546de41b9805e02640f381190b2e06e496785dd0a3614041c394f50c31140696d86188483146c22e94790a01079e08c8099005e066c0f3823f26da0f2412e85310482134e9b18e79297e52a44ab8959290e222c4938313024509061bf92cf0bba2c5c1208e05051a160c0f742418bba40aa0f3c02f0cfe013c052836325a635eca808240823300bc04c85970ce60464269805106ca079c04a91f70c1e2c5c39e41e789a6046401780990ce6079c11f81b91036177458b85a483cf04640f3802e89a7046401780990ce6134c048811b0c221d240b280c501f23a123a4c091012a1d24046823b041e4fba3a4c5f9085e19447cd86ad24861b842e184b50e92298c1d2882a8e9330a44ab88cf0f161e240be8749130627e41d38fe28e932b8452a90af143d184614586110e92300c0464749895e1e02308d2791d7d134e04c802f0232)) (q (ReplayFast.packedGroup 6 0x17e429e844305321db449f894512922f5c59087df27622b8462283a525ee0c4c35d92472a32266c8d24443a4860ee403984a30d0a340400f91ab129503de3b280f6827f513c80d8dbe81ef1d8407b8c07002204fc2eb84428d1f509c6528ee51495175e11287610b5216ac0a68bc92ad213348328dc92a0a155c04984ef0f5e168a221c76101ee04fc53a8c07002208942d485ab088634d4ab484cd1b9254142ab809309de168c34781d319be01cc36f87510612175a347c76101ee04fc53a82250b56110c60380111a6a55a42ab85a30b5205740bf9435263244fc2eb86ad1ba9110e2218a60827f03dc3b08c07002208942d485ab02be04fc69a814d26ad1816184821704e509c65508a831ae62afa07bc76501ee1d84302801104e208942d585a90f4e55a483295051b92133404984ef0aae168c34787af942e3324039830b02ba1d443278e808d1f1d8407b87a7044a16a48328dc909b2181400885ab029e35943b7893f128a24f443b8b2115ea1ebc5288a4f14aa2974a75913f0d1e30723d7cd6517ae554c69089f114d229945388c6f08a618ac847938f0ccd1e9e3b08605029a004407b8d5f0ab6031c6b2876f127e2f5ca608ee30f0e1eba07bc7610c0a004411285ab0b52057c07b813fa0ca519c7bf86df027b084c32940f7844a16a42d5815f0ec218140088d290ec218140a682250b5209c42d5816328f2057c58b836d0022126409f813d077624ec25184ef095601cc0eb829901ee0c243d3875481ef1dbc4a28b21114a24fc3fb88f326c603dc5ac88b506de2fdc3ea896d99221ad4599869902fa3f1a49dc015161104fe373870d257a005461188ff297624d209ec761044a16a42d5816328f2057c58b80110ede156c2a9893f128a4074452813f027a24ec25184ef095601cc1408cfb070a25b49b0493ba6c6396c00a8c231362352c49a46058eca09c411285a90ec21f0c302893b2a7a50ec1f0493b844a18143b085ab029e053466346058ec21f0c13882250b5212642d58b1702be058ca3c893b002a13e425187b300e60eec1c18c4d20ca122c109865303de4d8435682290c0a33248c780c70ede24fc4a2893d128e1fdc4938af5179e0d4c1ac92ff0eb61a547508fe48c0b1dbc4a2893d16422bd48da93b084e31d941388761002208942d480951b9202442d5814d04d21c3c04a83dd02be33041c2888d0772095c1828b4484e31d943b082250b5202546e48c4c844b089413885df0be217bc2f58761002218148368a75072a461469a843d0a522d2c6b6460584e21d8400882250bd6177c6358d5f2ad24c1421a843d0bbe17c42f785eb0b8635ec96c80131cb600549438f2308a624d443e88bd0ed618ac49f8945127a2c84302907e9af7177c2f785291ada1ab436f864f1cc135b638787a50e99357e2ad85532672168c0768d2898d708943b085eb0bbe170c6358413260a053c6af8a9f15022afc5378453072a1dac49f893d10ee2c2c83f913f18921a3c3ae837a9abf50844cb89d5141a2a845418a710ed6114c4a2893d114a2bd4585907f08e2413c270847c9a8744943b54c6b829a4d8c29e8d650ede24fc4a38ee317ae22244768f212aa6553426487870f5e031c0bd80b30aaa168c08f80db10121f4c36586bd157d1ebe59183311c6508962ef85f10bde17ac2e18761044a41b41ee8c6b0ec209c400887ae9a6b156c2a985a301da386a635cac915862cb49ab8a87154a114c3158a15133e05346a58413119a23fc6d4904f1f5e15ba112c2710ec200443d7822498731dac6a5893e8f5f1eac3d282710bbe17bc61d874d0db21b7c0af861398d6184a112c2710bde177c3b080110f4a1eac6ef87af0bd608942098c39060e534261cc76b128a229445a8b21127e4d8c61c4c6b8bde057c0c485af1d0a24c425942258bbe17ac3b0814d04e200442f885ef0b86156c2a985a301da04fc09e822500e60894294876f128e23b4aa68945164224fc9b192bd18d633ee1848273057e1d42112c76f128e23b4aa68945164224fc9b1807104ae1a141128c6b95ce30e607b8d4b11772a845419531148d1a1600a828727da0e12138cc390ec217ac2ef827118d655a424593050aae053c2d18c07198e332434288bb1b321222664c35d2529331e244876f127e251443b8b212a2a4ec2655d07f15dd31ae3b085eb0bbe313460342719872177c2f885ef0bd61d846038c6b09163cec21a843d260a487c0af80731276084c00a828727da194c1c28271111924ee49a801f1276252c9da8932980f2b2456686b1180d31ae3b085eb0bbe31360a6876f128a2c8482493b098731d849b185eb0bbe30e40a68e79180e1dac4a28b21213530e62098e79180e1dac49f894511e62c849a2863f15822a047388abe980f2a1c5528ac9157627bc5664c03a6c61dac49f894511e62c8431f8ac116022afa5e4c5a9012a02446e4826893c72b0c53a89e314c12e863578e3a96b31e34a018b591b7629725c4cca920ed247e6fa891e970f0eb47f14b599b764c8a5a2c5290ea12cb656486b515852c8ea01951a96133fec1d28eb4947707141f94a07912236f24fdd0ed1c2524c62f785f1002d247e6548c5692272c7c91048fba8065022434c86903ee3fec464c5ef0e2203fa460c013002e00f2448c1d3030a155a434c0931b89065e3118313193a08040cb461183ee) (q (ReplayFast.packedGroup 6 0x1e9c23888a111e63484209844119ea134496448bf914a11c4281875105b61a92418c9a9169626ca3d3c5030bfe2d243a845058bd617bc41884130be2170c5a2876b128a141445280131cb6005496c88b50f4d14165ac893d15ea03242f585f10ec2177c1128831082614145a28b0914ca44fc356857f126603a42ab85a3117e277a5acc5df0ec217ac2e1894711da553449e8af5128a229406485f1044a20c42098505168a1c1c0088b0916b21ab42bf808d01d2155c2d188bf28a2170c2298df908e203ec28180c50ea2169cae44b59a27e25ec07b8a68968b03242f585ef1062104c5848465026a26ac356876b127e23cc64d9348961317c42f785eb0b8607dc5fd8f551262396c96c88bd0f4f21f407b45059062104c06485ef0bbe08943b080110e3e17ac2f885c30a7a1e9c58485051e464a1c0098e5b002a4b647fd907b117a21f401984531bf21dbc18a878b1fba02b449f8945127a251c4a48bc717ae229458588ed0fbe37d48008b4708e2413c78782ab0bfe3ec461b45058d160b14282897f13ea29ec53f8a5114ca1dbc1c88315127e24f45e38ee3249a37d45eb8877161657fc5a383310b720aac7e487f10fa62144412829d02a24a22282c7070ed6251445288b512921f7c4a388ed127e2f5c77182c5168a3c3c5ac8987138a29a452a9079168e0aac7a687cb15b61414228847096b31ab43b589490fbe2514452845308e2140c79087510f0e17fc5a4c2f107f12d163b58945114a22d449f8bd7131e2a745368a592bf2523c5a384c107320aac7f14b09826a286e3568ee28f4f177c2f885ef0bd6170c0fb89310f4d20c606485ef0bbe08943b085eb08ca17c42e189a9029a1e9c23289a91062396c77186ad136715fc4d948318022357c3b58945114a22d44a388ed127a2c2c49f8bd708ca26a477186ad0afe26cc791928700264b647fd8c23169241e4787887d0066312465c8830936748b4046494b85b61d423d3c1f717f63c8c0098e5b25b23fec18988bd10fa00cc229876f074a24fc4a2893d178e2f5c5908b0b065e31243ac878b0cce0aac0ec8b88844b1d842f585df0b860324112899f142a2a1c6e58abb154a2b340fb84530a2229d4221847708e2104caa58243029a0c6c1de8a15133e29846a685b90b7641d43e58c7f0fca1ce408280488887114c44f8b43161641fc624904f0ade1bbc7f042258bbe17ac3b08225029a104c06484430bae170c3b58945114a22d43d58e6d0f4e22fc2d195270aae26cc078848b21fa431245fc0ef282a356c9d9821b08811e9e3b5893d15ea25144528ea51bf6514460280f688871d842f585df0be217bc06481f717f624c479180131cb64b6400f84530a221dac4a288a504e338d40a64225888617ac2ef80c904e2175c2e184130449110e3b085eb0bbe110c86945d792fe2a144fa84899fb62992221c0c90bd617bc23289a90be21d8413892610952110c2ad80e301da3b8c03986ad1ea2540c41344438e264a1c7ba8ffa84e3177c2f885ef0bd6170c0fb8bfb12623c8c0098e5b25b23fec45e887d0066007c2298df90ede0c4c605851117c2251449e8947015a05ec2dc8b21161641fc4768569209e1bbc303875903821e9a112c76b128a229445a89490fbe24f457a893f17ae3594aa980f7153a2a8c5348a55253e14447a683bd0722454a07bc76b127a2c2c4a28b21114a114c6fc904f189211c483f80b902161d642708c3e81931d9411280f70b5212642d5814f0ec203245438ac9154a09c456687b90886175c28f8a751b920e5418d83bd1d2a0ddc3878879236221b430d8ca50b1e28ca138c62b0dd21ac450d8e708193089407b85a90932032402e88bf2b3e12243dc84430a4a147c6e490031d2a01cc3738a1726c61dbc49f89450fee2c848568b3304e11226244894b132e28347ed8ac692971224315876b127e24f44e38af50d622a8c6528a30917f032411280f70b5216ac45f87b90886147c6e48e950e1e46c430d858f20bd22fe11280f7019216a424c85f90a7a252c2c78b09091228345638a5d0ede2ed489e893f128e22fc3628bd7179e55fa584c4890c561dac49f8945128e22fc5eb89c7114a2f3c93986bb0d7a22d4abf494b8aae55a42a940c9844a03dc2d484990bae03245428a83044718ac37486b128b21daa064c22501ee175c064959f0446265c5068aa1158e28bc3b58945127a244e5908af516161f56229810510a63e8472487590eba14e4377866716261ebe1e38b1e8f4f2ed49414223844a03dc2eb80c92b3e16a424c85f90a7a1e9c14c876f127e251449e89470fee22945908b0b179e1f4445a82231c6e1e2c3c68aa314621aec62542238752088c3c38fe313b6131426090591545088e3158d1b0f12310435d8aa31462315c22988530446199a3d3c22501ee175c064959f0b56057c0b181650b5217e429e92431efe01cc2ad84b50946031c3b78945128e22945e787d1116a1e9c71b878b0f1a2a8c51886bd18623f8a3d3c38f074e0ea43428fe32b49175e2d581630b521ee422185250a3e12cca3c83dd27f5110e3dc85ab270a18742c794f4819303dc2218997141a2a845418ac714ba1dbc1d28313127e251449e8fdd17ae2c8457a8b0b018e31bc2ab858f224e28bc1a7810501921bbc7d089128887110c54292f714a1110e11280f70b5616a40b1815f02ca) (ReplayFast.packedGroup 6 0x300a151c06f086e435c0b29134844b296452a9297143d058612192a482674a5c51840c98dd22c0439482a324bd018e09980c902c21c1c1888063044a1d842d58d0d0f722ba492785d71d2a41b4a1686cf24f504ce06481610e0e0894188805d079e1b3c0998c3b0d4a194c3a882db010d0f3e064822502c21c1c2eb83ce82c30894188805d00c603243b0846502c21d840318acd0622161e53a93cb1585058692785a90b5612a40ac816100e643f409e893889131f0c3d9446581922ba406483cf0eca11944d5822506220174064876100c641b43898e5314ea16ac134927b0d021ab4a8e43cf8b0e0c4603180c90ec207dc102c8c901ef38448364063844a03243b085ab15d2493c2d484a900c61c1c00885d706221224367927b079d018e064822501ee493c2d58063040a167c02e85a50b3e032411285a90952493c57485ab04d21a7438986808d3b03245748225249e1d84ad14681a4f643f4327815d1d01167e06482250b5212a495d95bf0dae5002102c0630192089407b924f0b56081402e859f0b4b1cfc0b086d7027a022a2cfc225040a017406480630b522ba42cf87130d3a4a1c7fd86530ede07c4617893e8b3f03dc11285a9040a16aca0b85570b1e43fc0648ae90952493c2fc853d0ed624fc4a2894717ae22945e788b50b3e004c00a92871ff6007c83a8d4d1fe644f22cfc76b127a2c2c57a8945164249ec356913f12f629945398a690faa28821cfcaf5194908163b082250192018c9278ae90b564aec0fb8f9f02c62fec14286d71cb622f443e86a50eca1db437392d9128a24f422988a516422c2c83f8dff0cd20fac1a78b27281a137c71a8afa80c7032407b8ae9044a16a4254852b249e16ac7af806301220634708873f02c247f414c808b03ae0a0c3b58945127a22945908af5116a0e7c19282110f4607bc9b086a50452090c356910f0c46330c77d8bed1a36081427588350fea1bc416c85a4873f089407b80c915d216a4254852b0b56018c0d286190b1e50b48304063844a032407b924f285a3d7c57480632b3e4894244876b03ee2fec4a2893d1cb64b648db801f117a21f44894063844a12243b0868101ee3d7c0648225249e2ba495d81f71f3e2fec3088c8b050a018c72d88c125b2352445e887d003e0c4c311876b134a330c49f8945127a57740f888f316422bd41368db71ae60ae420b86ef070a0eec8e440f7844a03243b080f70e0e00441cf85d70b3e1b3c0998fcd1ca6194c352929d0b5649ec04345d7a49e16a42d584a902b2393ca7c459f81ee0e7c2c3c225091350b413443cf8b0e194a1cfc0c9044a09c6383831081ff08747a040f78eca03fc3b080c9044a09c402e85d70d4e252c0c687930ed6251445288b501ee25fc2448a84873b04147d4923e81ef1a2c2cf88310c6a1dac4a288a5116a0e7c551899b157229cc9b280f720f211c42fd850b0f1a1e241ce91bc873f1dac4a288a5116a24f457a8927110a0e7c76d8c050a2241f4238845308a21fd437883cf0e4e46b435690c4873f0c6c3b5893f20ea251445288b510ee263c4e68a9d291e03dc26f850d0baa237447288db0f961ffc8ed839f02e20f3c1bb488594da35dc534459f8ed6251445288b5127a2c2c590893f110a2a8c4ec899b157229cc9b28ac117da188c18d859f046608dc444928f21ce32a44b848858ed6251445289270a7a22844d48edb180a144483e8885153e1afc39392d50dde1fd24d4d075131e2a7455a84530d7e34f48a0878b073e3f8a450c76b128a2294450494ba5b2396c00980151e46005c229801f0a221dac4a288a508e2104c134427181fe175c11280c9257601c41d795bb206a0f7c4648bfb002e007c3b280c9044a4aec1d780712b760f7c4648e5b1e4614443b0876b128a229496c845304e124a6654888890d344f435686a3249e16ac25494f88d4f2ba406440ff8eca089407f80c910d21b9c345876b127e25145eb8877124e229445a86a712fe2a1453f8a5114ca41f45ce8391168e41e418a881f109216ac977814f12991a9e11280ff019221a43b58945114a22d45908929031a1b9c02e86a7227e1ab492785a90b5612a40ac816100e6022c09e910f1ae627fa353c76b128a249c536897b137229a45398a4f0d4e3cdc2e28e4702a524a611285d701fe0324434871100ba4a1c7fd876f227a24fc6a48bd71a4121a607f87610f86175c11287b324ca0f8207fc0c90bae03fc373871117f63844434801700260c4c01987651cb63c8c3b58945127a22945908af5161622d496c8b8b21020fac1a785c51acd03fe3b080c9044a4aec3e1806d1d2e1ecc44690fd05760afc1ef80ff0d0a1a04460806304da2b9a2ebc76101921c4c11281f70eca24a43e185d70f664f54356876b128a229489f88a092671314238492981920894389876103ee1f0c3d98a1b27a922fe3fa907c914329b45348a73110b114c28882709063104c0a647a784ea557a353c76b128e23b449e8b0b128a2c84536897b137229a45398a4f1e1e114c6fc907f1892413c81385110dde1d6429c860722ca064494145058eba0dda112c761019217bc2ef82250e0e00442828dcb04c229d42f585f10f4e05345a581350d4e1e9449446a7a0ca110435384d112951e9e5438aa508a629d455d84651062104c53a8a61072a2a1c0088b4b026a22fc4318885292e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d8406181d10826018c21d842d0bfe17c42f782550e260234a1586ad0d061dac34ec93f11e6326c9fa468394c244f453a45ff8bde07dc5fd8c8b1b96159600f84898d7e350a233c8c91c22004a232c9e315990fb6537839b2a3507460e880c300c61d84574924f0b5216ac2548b8307da461c80192251fce156c03980c7080e103c134808b04220a0c02e84671e824d840f78491045209648f293bd0dce18545788132881f1d840b180a3814641b2203c09103ee059a1f6c1d102310f4655a8a6f145a2a7c1cec39d20f909562f885ef250e3fec6a4913c83a307442f580c300c609548c39003244a156c99c84af09522e0c207807301fe17c42f780c300c61d84232906f061f023413f8f0485970f441ce42a380de01b44e786e5095e544a12ac5eb03a2156c06380630aa6164c3b08106844b35941128f1d1eb107462f885ef0bd6170c061876103ee2fec6e5893100264b6479188bd10fa030c0fb876b128e2f3c49e8b0b15ea018c0dfc5530ab6164c06391b719aa3acc76e8539080e159422c81bf163d04de0638107820e04ce55d8a75154a0b2c51941078ed6251c5e78f591eea0892061c0630186177c2c585ab210616a436e81071b92003c049851b09ea186424a817f03a204dc2ab41078186565403140c380c61d84061813315922b34083841308762b0c9b186af0dd23254478890f0b51050e06382ca8267018c083843b0186104c9b18e790b5212643b5893f11e61fdca5e41078ec2041c0618269195a38b4244411980c634bc83041078186018c3b08143020e10ec80185a90232126456481331599046606181070286018c21d8b170b5216ac2ad8163023201c41d7859f05460fb208cc1630e2e128c26781190447085432b4119a4863404046801f023218ac374867718ba5772083c143018609543b0822315922b0c56686af157628544ee899f0186018c37494bb11fe248c39487270d8231042dd85fb0bfe16a42d58fe70932053c55289db28120fac580890d12220a9416488f50fda3af490487cd020e0fa43fd42238286030c11182558dba018c21b91e928ce3dfc1e7828104220b0c8f58255061d167e1ee911e84471b743b080c30286018c61e85a90b5648945c181630ed624fc3fb822300e20ebc1e79479253212cc140821109ea47ac161846504ab0954a8743cf998245ba111c5ab02c616a45c184990ab6018c7f392251cf230f43b08717094618342328223002a08ec1068cc103dd088e9218d0113b6007a0a1c0c300c6050c21d822285470254031843b15be3e6c109828126a9050e06180630ec2050c5648acd1586189435786e90b5216ac58b849902be2ccc48688f51aae44d2111c5ab162e057c89a4143818616ac0af85a9162e018c89a841328ce3dfc6e48281012a39e40a1950f0452300a0a1ce7926c61db49b0893f03e223cc32288fa826734a4358867713b64cec52540c38ec204cc0a18abb0186018c21d855b0ec23ecc2c98a33018e1a720a1c7610bd604cc5528abb159a372c5648063018610ec1ee82a3187a28cc2ad80c70d6218ac3749297102a1fdc34b82752b8d04ce03180c3087617ac7d9855b0b26088c80181332672126469486770ed624f457a8143154229c45178a4706364cb20a1c76b127e1fdc1e78aa3028629ca1e7c6b113b504ce06182230bd6018c7d9859308764894801855b018e17c42f780a307ba04cc2d38387071a0cf4598865681473c8c96c80a3236d04ce3b7859f0ede251c5e783cf157204cc55143cf87ba38dc1c78685070a023413a8ee908924c3a111c0c300c610ec2ad80c71f66164c80e85af09320a8c1118a5d1eea29c2111c3cf0446297c1cd8a728547030c031843b0ab63ecc2c9901d0b5e1a0c15143cf879e2e32151c5f10bde018c4988013054612ca341c0630876156c7d98593203a0f74340c97d070d167e4a38bcf25fd030e3408f3b00c610b43b080c315922b0c56686af0b3e2dd2340c68100c630f4061876114662aec2ad80c70d061d8434eca750bd60b2c55246838ec22b2456686e9244a400c56186af0c4a372c50a83dd0dba352c49187270a061a0c1c683850b4e135c8f4468384fa0a1c03981231271167e56185f10bde487c49c859f0d091a063b080c315921d8456187611a81167e1c78c9081871eac0614555a3d21a12061c5f10bde030c2aa893100260054611801f126a1abc312876b127e23cc3fb863f0826156c88593388aab030c2cf8555244a4d8c2098e790ed624fc479863f221d155606187611cf217ac031859f0be21554209842d2ad24c140469199068a4d8c0f8820d19861dbc8d189d7153d103e2078e9a8c27131425f86008b4b332c223459f818615542099363296d1556061855b2672126473c93630ed6271c49f44658d06014424842a380de10dc89a40c38be217bc2f58063054624c47918013002a4b64611801f126a1abc8ff876b127e251c4798bcf1d16104c06191870ab6469c8db40c391e617c42f78015002624c449a8625117a018c2348ffb13ee030a151c5f10bde0f74151846523d21a141c2827d142511962f58063230e0f742e184370ab6031c3b5894711da55343b58947179e24fc9b1939d1a964bfa1e7cbd7247255c2188c0e30b261552151ce7907ba018c15183110c26435a188c16502be01cc13e838505720bbc11491350826) (ReplayFast.packedGroup 6 0x1dbc49f894711e61fdc5e792ff273a52ec34c86fb04f23364781884c814716ac0b1855b018e018c7f391870ec206941ee80a2834b16ac0b1855b018e018c7f39225230e16a402f876101460f3c0d291e900a2148c3068490834b33041e783070f06522c8f44119837e046209fc13f157504663b08063018604643b285ab029e069421d841304d506fe0318119034a55a46a241a580c60464216843b0186017c0d295050e1e1c342d88b1702c624ea0d2c0c300c6046421d84130ec2017c00885a90b56372427a816302be14743b29319034a40740df83bb03a22aec5308aa50fb628ca0e8d3630ede24fc49e894711e62bd45e784d3192a2dac52e92ff0656449a0dfcf7f28ce0a0402f8063070a0b0415c81d0834b164c0d28495018e013c9ab876d127e23cc5eb92e301e504fe9f5813f146506960e98593034906e62c98f9682330464061c06300be030c2f785f1002606fc3878f3b037210dc982921f2a4e0574039830504aa3ada11dca6114ea2b0c5bd8a4a8373017c2f785f10186004c03181bf086e4c140ae8073060a06e479d870f2a4e11fc24287a50ea906fe0619225018606fc2f785f10026017c031866f0e1e006c00c81b90ab6039c99c86df096619640388523258e087a0dfc0c3244a17bc06185f1002606e43b085eb00c6030c188855b018e04ca0dcc01b02ca487c1ee838704ae12ca061c5f10bde018c3b081b9082610eca3e81b9018617bc2f88063086e10b404685552ad21d84982918723320c3c74041b98be217bc0dc89311e46005443e88bd0bde17c403185eb25b21d846e585c30ed624f44a38af516162f3c0df41b98186400c02f806303721b7c98941b98186156c0638063187a17ac3b085c3037204ce30a81330ede251c5e792ff1d1a3d620dcc0c707ba4d8c0dc8a1515922aec5618aa514664a5c6a5881483731dbc49f8947179e23b49ce92ff2a9a352a061c5f10bde018c3b080c3082610eca3e80c3260a053c031842d011a10ec20987610bd606e411d826ba8e235943b7893f127a23cc43b8af5298216946a18c950f0e3aea11dd305203a017c38780630be217bc342815f111a0ee418281d19d6e155a0dcc0c3260a018c216808d1e76164ca9380630b26017c38785f10bde17ac3b083dd0d0a057c143888d0772440c04c800f060a08ec3a88367090636f2061c5f10bde017c03180c31262005449a8043118206e4611866f0922148c25985af226a06042ad41b998d23fea0d2d19f06ce051a083c26b129e0bba079c1b91645030e2f580630ec2154c89a855b0b26031c8d981811d0a041a02fc05f0bbe018c2d5858b018603042ab40c38186017c2ef85a909521d8403190830b56493c574858b2b2a104c0798e11034a186c3d194f90d5a2dd43b7893f11e6326c88740f39f6e024438982a3080d017e03181d1087610dc02f83d1018603cc1ce82550dc90f463b0806303a210ec079805f086e10b40618e6907a2111c37383ed1c22022c34e828304221d940f79361045238ac3f5858715e2443a1f6c1d100be03cc1e8876100c610ec0618e6908260fb2223c1d100be03cc1e880c300c610b421b8e690876104c3b083ed1c22022c34e876500ba01b41418211160e0cfc1a281ef26c2154412c89fa87db41b45b48db687a3030c031842d086e39a421d809103ee1c4c046942b0dca0afc74085aa861f0d04165c20d06d503ce02f806303a210dc06185eb0bde17c407980e900261c4c5828e9f018a169c0ae80731d8a095616082bf1a4d03ce2f885ef00c60744216843b08261d8407995231b9503ce061806303a210b421b805f0be217bc21d87610e260234a1586e505820afc8f2830f2545017e3b2805f04aa03cc061947b04aa474c079405f8ec2074420980630876095406180f31f3e119421b8d6500be1dac49e8af516160f441ce86ad1a862824165439da5f616aa02fc06303a210ec06184370ec2095404a852d01e63e7c232805d0b2647dc027876d127a0e7457a805e873b1194209876b127e23cc3118d19073a013c8fb439d9a862dac1f682010d7e297a12ac1d10826018c21d80c30bde03cc2f8801303ee1d842f5825508ca1dac49e8af507390b2e560899313a22ad452d8a2d153e111c165907c87db1afc52443d194e61224537439d8fd617fc35f85a484ab018c58280f381860954734876100c6074421d8255086e10b406185651c22022c34e806d08ca0f44079876507390f46061806303a210b42b2808b1c2209543b0876507d90e7621b869d00ba063421d84130ed624fc4a2893d11e62f5c5908af516161a0c37383d104520e7435384870aad0e7601c8d6527423544aa98233147e27a450e839d14911a9e10586a687a3359477d8ac1132628244e883d08d4f0da4137469d922e16aa1f6c05d087610dc209859325e627ec039804f08ca1db449f88f30d061b9c1f680c71a890fb63b6893f17ae359434e83ed14b51a763b68945164224fc4798d650c46345c3218fdd073634c2341cf510d5a326c52d886914dd15963b2869d0ec2018c0e8843b085a104c061856528ee005414487130d4a1ab42ff86828d3b1d9403181d1086e4bcc03985930ec210ec12a842d0826030c2b2805d13f600f400a84652a061db4356869c8acb07dc5fd8c8b0aca41b22ffc76b127e24f44798af5193616962d28a5a84ab)) (q (ReplayFast.packedGroup 6 0x2a420a1d13f287903f63b0805f26b217ac02f80fd268504dea9f8c4081fb03f40b38635064a017c16285c3026e2a4c3b589d5141a2adc298893d128e2c2c476856b207231246d28459028504de0b386350bd603f4192805f058a170c09b8a951422276455c93a70ed618ac4a2893d128e2c8458588ed16a215ac81c8c491b4a050e22b876b128e23b449e8b0b19aa042c0848adb100a224c06c8beb0c26109a09bc62b026e170c3b5893d1616251c476954d207214c42b5893f16fe2ebc4a28b21028504de02f85c30dd232ac22c84570ed627e44c18945127a2c8457a8b0b160204dc4fc8983031714e43ae87af2391059e2f5805f0b864d8c3b5893f128a251c4798927164223b4aa68167130e2a2c54e8aa115463f9454f93451ff236946968ba10d821abc20d85090e52116c17e92ea82cf017c2e1876b128e23b4aa6893d16162514590893f16fe4d8c07e8325058a059c2988baf20723d3c84b818b158e2adc55f8da516a23b340dfc4570216042494189a70d8607e4661418b80be03f4192816703162ae48d78ac0834b34fc539418b80be1dac49e8b0b0b8603f419281671e9e40e449f8b7f175e14c44a388ed2a9a2514590936302872d440a141678ed625145908927127e23cc5478a93152a2a4435791ff19061ba45808c1719d21ca4904889705fa20f20a1c4570a7503f6a4e80fd158e297c3b7893f062617ac315805f274e222207ec05f0bd6170c3b58945127a251c5908b0b11da553407e8a5314ba25dc6048a5507d641fc9d4845922bd03f602f85c30bd61dac4a388ed2a9a24f45858af5127e0b1497b8a93132e275455b8aa120723d3c07e875b0cbe0d4c6378109211503f62f58aa100be2a4c18980fc827f354ca344137964e15aa099c2f1066904662988c8308361adc73d8b5107422e845768512820f106c4f540a395162a547388a7880c72a3c53f8bb11539017e031805f0146177c07cc7b92395028e05180f900be1c1c2eb810715d2018c09b9187236e51ec00a924f0ec241b4021876525b222f4019887d1e46004409981c70ede25243ef8119250e400489f90791ffe16e480987cb077e3fb209bc0a315d2041c07c805f0e0e175c7fd876120da16ac0a7876f127e21dc08c928710364eda08cc0a301f209c402f410781f2017c051870703ee024403195e30ec2493c2d59417020e461c1348557023205740c1808d06820b2c1a24107814607dc04880f90b56505c0318137020e15ec2ab413781f216ac0a780a3249e017c0fb809100c61d8453a83bd031604fa083c063020e017c07c85ab0146493c38381f70876104c04894172bc6062c2ab876f023224fc49e815d11e62bd404685a50afe1ab464d4107814607dc048826901f317c42f785eb0b861d84031805f0022028c383810701f2372c498800d1e4600544608e9b026646dc077859311220512099c015118233dc0e3876f127e251c4a488f311da1f7c3038503092247dc209843b1846326c356878716923ada07cc0a3020e1d84031805f0022578c38391870f4a050c07890030aae11fc3a68dd30d5a0dac07c41199c9e01cc1828eb6820f041c0318119085a10ec20987610be217bc2f585c31b963fec0098f23002a4b64611831310fa00cc45e876f0c46350c5b5893f178e1b2436581fb123e2222083c05f00c61d8400880a32bc61c1c083814325e6017c051870700c6578c3b08011020e050c09b83b3023210b42f881d50266023450d857e8287393c03983050e9d041e3d4805f026e0ecc0318119085a10ec2f885ef0bd6028c383876102ce062c0ea8107157629d45528143026624e42bf82890f061ab411d414380c6017c216818b0ec228cc3838e4f1d6e050c2ab41078be2018c02f80a3023210b40c581d5026e0ecc0b387a9087617ac3b080110e0e041c031805f0146578c7278f6483172c1497992bf0119059eaf18743060a15fc039808d25e60754099413780c60464216843b082617c42f785eb0b861d8402f80a30d1609840fb8bfb08ce322c3088f2325b221f401988bd0ede188c18983a5127a251c6a18fdd232a2c2c47686c90d9641347e481fb18ae22ac3e38ca908ae2002083c36907661dac49f894717ae2f3c11280c70316169c3558bfd05c61ab40838f1a826705748064119826604642f58761026e156a099cd2f00c504662f885ef0b861d84031805f0022028c13081f717f6119c4988f231182010c3b784910926251c281859311da316c8db40c38d1e29d2051c11901861d84031805f002216a42d59187014604ccab48557090e55a46e4809300c610dc21d805f0ec2059c1b58341137e46620b3cdc9012a024c0b3815d286a0834740416780e6059c10b830900324872099c7610232018c06185a90146372427a805f0a3a10dc00894671efe47a41088345067e4a942a8849504b24f1a051c11900c6461c06185ab0b521d8402f80112006156c7f380c701461c3c386840f0265028e08c855b018e018c7f39003018616a48c3876100be004405181339a5204ca051c1192006030c2d4876100be004469480c302320db42ad80c700c63f9c8019225230e16a424c83250ec2017c00893630146147410184a309ea023c248807323d2075c108828100a20a6418482c304861ab40d2899f142a2b2455d8ac3154a28cc94b88150fee36ec2dc896c834b) (ReplayFast.packedGroup 6 0x2f543ff87f9019a22cc0b7c9f304d605ba1b3c2250a62046402f876b127e0c44887876b127e157c311921103490c465368ab50c4654ba112c1190abe017c5478a671522089494283bd072a471c0c8422580be1dac49f88f30232299c0488063152a1afc5dd878b227a07c41c78eb914a5046603181f7062204640088225066b02542d585a902be3724694432b8ede251c476893f16fe096c66785c50b920c7c18e8adb0f921e346d08419074e2f52112c1f726c61c7c298855f058a017c3b5893f128a24f44a38b7f16422c2c4768d1b16a208945068ab72b0e37f455f84210846485c88087ff1e6222e4a5642258a621dac49e8b0b03ee4d8c49f894516422d444a388ed07ba0b1402f82251b420cac2da91af0b921e343c483a70d763bda195ca051a962ad209fc76b127e2dfc5d7914518ae0ab41548cc28233017c0fb831100c60f7408c8635058a1f0c3d986e705ce0e141c7832b29861dac4a28b2107d624f458585310c5630745a88663027e56ac3c6413f8a621dac49e8b0b212e24fc5bf8baf128a2c84493904104d204fc2b5432b95722db43c54119a6c604641ee87c30f661b9c1738385071e0b14195876b128a2c841f58531127a2c2c5a89097127e2dfc5d789490fbe0b2c92387f913e6423a195cdfd158e45d455f411982322ae2188c3dd03ee017c1628a8f274a0754143801105450a9659d821900e50a8e3b7893d16162bd44a28b21127e27e44c182a314a60a94444831d063e0b2c4d3830f99d60bbe1a68666859717248aa42a593f2260c29b94cd2722062c664845921ce2892151c3a515c2353c8ca4287952627e44c18a950ed61ac4374893f128a1fdc4938b21188250444ed87290e4e0fac2dc85bb054a136c3f4426b8b92188c29885670212199c1358b1e82331dac49e8b0b128a2c8449f87f711e64d8c55a8ab7213e046213bc53115b109ae20d880084b314c43b5893d1616425c49f8b7f175e2bd44a28b21140a29b455a82590c4615a49618b51237109a62e487ff15b6225c9408c990bf62e0479942618ee6251449e8b2115ea0fac23e423587260fc414d837280c71d842f885ef00c6005449880131e4617ac96c805f0b86372ca7781bf80be371c00a8013008622f443e80330a6200f43b78c47127e251449e894716fe2c8458588ed06923d3c5d890391f923694300921708263bcc3098e5b08b2140c2488011003e06fc76b8427046a3c5a0dfc10908b2115c0858b1f0ed62514590893f16fe14c43118ecd037e1bc477d425b8a6233dc622876f188e24fc49e8947178e2dfc58588ed1bea0d243c68fc90c02036425f83a71dbd074e298893f127a2224585862f2072096c7a7406380be170c2f5806303ee037c0e981918d16095c9bf871f058a07440c8803b08b2115c3b5893f127a251c5bf8af511da2ebcaa6847c83a329b44dc89f12ada1dbc49f894703a22dfc476845908a60d2490b86010ffe184c70f42579516299c1ca83bd0ede0c6c62a893f127a252443b8af516161f7c80a837506ee3b1c0f08fad0d65074e16282570ed624fc49e894703a22dfc57a88ed00764dfc22c8457175e553423e8baf14da29ccab68da50692485c30086131d7a074c83942579516095c54a42598076495a12bca67035727044fc8983077a0c6c3b9893d15ea2c2c7638355046e042408589a720fe15a4377853708f906460e8876a827f2dfc5d79219027d018e3b085eb00be018c9bf85eb00be018c06f85c303221dac49f893d128e074458588ed1e9e55340d58ab71fa229c20d5c45708b22dfc5d7803b0a620b143158889016e06ac2da83490f1a184c0e9c5b51b4a485c90241ab94da26ec89f83211b4216f44b34191930627e44e08a8f15264e94533876f01fb0e5449f893d178e21dc5858df5227e1af435d8c5701fa22242b483230642074a07ec81f0eba14e465482772abd018e03180fd0022017c0c88ac915762a5c8bd8a61035609568d78ac28323017c07e83dd00c600442f5819113fa2a84a9f862b188a29540d5823b98722a7a0c8c05f01fa018c23480110e3e170c0c881ab0ed60f740ea853126c60b1449f893d128e23cc5bf8b0b11da2ebc81c90972a9a11641128ab7157e37f46d2955522021012112d54d16fe352c55a934b1b420d243c692170c260e9c77b41d593f22a4c9d28c39152106ae2f885ef1636285c2aa8a1283231dbc02f85c301fa1c7c0d5853100c611a4162893f127a251c5bf8b0b11da2ebc81c8f4f212e55340ea85b506921804301861309ba14540c88aea83ab14c455b8a5908ae2b848478c510d7a1aec18c831715f106ae4c189f913822a3c54993a514a60e943b7878b127e24f44a48bc70d7a1aec5eb8b0b0fbe37d43e987f118ae202442d81ab125e15a418c831703a7115c3e341ab8eba14e4654832f066207cc06d81c718a5018e2f582c50b86074c031899f13ba2aec5528a870b6a2ec446788eb0f1a485c1d391c080c7017c2f582c50b86018c4c389c5153a29eca9f876b128e23b43c68603074e07048e0406383a6017c07e85eb0e3e170c3b7893f127a251c5bf8b0b11da339c03190390b6a0d243c4860119a2184c6ec86bd0355074e02f85eb0b862a5c4c189f915162a4c9d28a7908a61dbc4a2893d16422bd4585907f0cce312482786f90315074649e8b0b20724dfa0b3ca931922))) (q (q (ReplayFast.packedGroup 6 0x326458588ed084644040d5917b02220f1456d87f50f9604fc6d2917504d504de547825714ce0ef4af241118a6229b44bd89b913e255b4537876f127e24f44a48c4716fe2bd43ef82a3069103363b5893d15ea29b40e88259063608e41a940bd810203f4102808101fa033457480bc819b020403180cd0f5a0444256949f0d55044606683df0776017c07e80810222004c00b80151e4614c4a7781bf10fa00cc45e81530ede17242e283a1127e251449e8949188e2dfc4938b2115ea2c2c3ef8c99228e496420786f1188a2b6c0b781370449054e1ef805f02221dbc49f8b7f0692104c1dd89490fbe451c49e8af50a62311c0098015002e22f4019887d002245ec09b8fcd191503360408ae900c62c5c0408db500be03f46e38017002a3c8c43e803329de22f40df82030dce1c1c00f81d50c6a1dac4a28b211c120fac49f8b7f19a225243ef893d1616249c64c8b9d02a607148a380cd069e35720a9c76b128a2c841f5892720a224f457a893f0b8a17240a9840f078a09a2101c9b71801075602f8dc72422322a064c7ed18ae1f341f681091f51020602f8081152e2aec55280c9119a06ac56488ff11d228544ee899f0b6a36848f781d481932b2402f8a970b6a2dfc67287892432104c3568b2d159a0044328408180be020412d8011019253149bf8107250a0d9c13b410794ce0ef419540c980be020412d801101fa1e4c064898713fa27145458a9d2a7e2a843b7862b127e24f44a3894922762bd447687df0f1a36843c4838f074e1ab435d87ed00c2315c40788e5020e4b6426c870d04061fd42ec83c5047233dc08683588407070463289890c11041e0b183df070d032602f808104b60044064810700be096c1b3876f127e2dfc298806300be2adc2028287162e080c25582151672195458d84132156463a143c0fd00c63744791416f8ede24fc5bf89490fbe451c49e8b0b0a620b2c0d58adb100a1dbc49f8b7f175e24f45858531199e44ec18e8313134e4caa083d3630ede24f4585806b0ede24fc5bf8baf12921f7c4a388ed127a2c2c57a8945164214c45a881070b6a0b2c1a48c47050e283455f8c451d9a4404210903302de0a8e8a3813682df1dbc49f8b7f0692106c2da91010a623b345068c47127a2c2c1658af5128a2c844a383c51fda3cc43fc88ad019a05ba143c5b516fe423c8f791af0f1a44ec6d0831d14120e9c7c04107820e2ada0b3c15f22990326008805f00c62a3c064805f274a059a0eac78d0f12485c1d38dae82cf017c549876f128a2c848f782a3151d032602f876f127a2c2c49f87f711e62a4c54881d502ce36ec088817d0191096e54a8a1113b2266c55c8aa3158e56ac315876b04b6333c49f8945127a17142e4831f063a2dfc5908af5282236843c483a71ee21aec3f68239078a1bec130413796fe14c4766910108361f4c3f6880913e60d54589810901b1041e4798a05156a368435a8dbb1922336431286b71d122b843e2913b020d032626c805f152627044fc89831522059c35a8dbb0c4a3a241d385b9162e12ac3e5806118ae075c4598ca922b20b2c59990450d31020602f871f0ed6032449f831126fe2dfc1438081175e28347ed40c980be032409b8aa08193017c3b589490fbe251c476893d16162bd44a28b21124e24fc5bf871f0f860a1c1dc8baf0192283455b8dfd2b0e06ac90b84070776451c92c840f0de21fe479884192661103e1f590512669101e07e80630f6643ec38c40c98ed624fc5bf8baf128a2c8449386e91a5a46ac064845916da42343934287850e2a3a1e8c2b105210efe10d835d067d09de13b8a6c84c319ac6aa8352835711641e8408181021dac1dc893f035603263b58945124e1ba482085310c5624f45858b2116a20fac58091ab127e2dfc5d782cb04722c9c56d8f4f106e09a435791ff1daa03220d5c62b077d02064c189f913822a3c53386e904c202042e281aa880b37ac52c406b807600dc03589c487db1fd43e3810923050f462e29038877f2a746a38a6c877300ec01b92c313890e861ef93ed10c906465438421158503f63b0819101fa33f21cec87706690e4e4c389fd14d23f6c551437386360cd61ca8f5a8657260c4fc8a6715260e543b7831b127e24f462a878b10ee2bd435d86bd1fea0dda0c8c05f032203f43b2937e8623299c5368a71243229ca12ad24f011907461de8a6c832303f403181f707ba0644008876513fa2a843b7862b127e352c19a8a9e82330464560419180be03f40fb876526850466a5d8b8c81fb018c02f855f01fa2aec06f8a9703ee4d64008833504aa2b2207ec05f00c6046402e819101fa0c4438783690b6a2e9438f855f058a25ec4dc89f103a21dbc2e285c9127e1fe45bf834908260cac7e68a7086571dbc49f8b7f069216d4298862b0656496c84743698a6229b418d876f077a24fc8478c0d156d08d67f582348623017c031811901fa064402e831115720d9e43a8b8c86231dac49f88750ed624fc5bf8baf140a3f6c53642258b8a18b431787c9021235f4961865b04d103f62af898313f227045478a67077a1dbc1ca91c704ae18ac07e41918232157c02f82c5044a0d9c38f92850d160644135c5310ed624fc18885b529021dac49f8b7f0692106c21184210b6a3344298893d1616425c2e485c5175e251c4768af5128a2c845d2910113e2) (ReplayFast.packedGroup 6 0x18c2ef809900d6041c566870d0f660eec02f8a9719fa14c428f8093159201040648167023208fc52592e10d0e08cc120816d062629840c78211044224e20c7c071278e463c8f591a1127105b684790e0823301ac0b78107159a026438680630a3e03240b38ac3165a01b4564805f152e33f429887650c56024c02083090eaa1d4c33e8463057e0b040c8818f210e0c4c53041078eca017c0358a97154a14c456486b10dd218ac08c8a750636041a08cc06b00be2a5c5648aa502320c7418f805f00d62b2454b836d154a28544ee899f02d905be3b2816e831f017c91b8f3e82df01ac4cf8a1500be2a5c56480630f722b34552811906360c7418f89dd02db38dc0df8da1074e315c42487c708ae1ba43588d2d11fe34243fb892503ce2cf4ac841198dd218ac29886b1020f222c48681d4817b063c0b6902081331d94035804120da046453a831b00be2a5c5528531159218ac445887900c6177c1de833480d71d9404c80630bbe01ac083805f0bf2401c05e41078eca0264083816f14e1041e04c806b0082041c534816f86360ef45c6813f80c6177c1ce410780be018c2fc80bd020e018c2ef876f02de149c8fe40998eca02640358041023207441028ac7176a2b1c02f8a93154228344ea8997026f1dbc49e8b0b15ea251459081a5127d032603185df027d0266020805f00d6026403181190bf21e4c06484d9040a2a543b7893f128a24f45908af5161604da102c0630bbe004428f870d0e9a1d5415d861d0b5216ac0bf914c826f28444ec899b15464e9c847862b046a27cc22b813719d62394085834b0ffe1bec10240c980be4b646e38017002600543158531117a21f4019876f199e24fc4a28b21046a03244f942359b4208943c58789074e16f43f642258d761af43f642058a6227cc1308457069a33aa0eac0630bbe4dea035c76500d5074600b8013002a24d2035c06b00c617e43dc805f017901ae035805f15262a8403187b9158e1dac49e8b0b15ea2514590893f141a27544cb8bb5034b06940dfc6c522b906966d085310fda01fc4f9875b0193115c187406b80c61ee40358aa301331dac064893e80d701ac04c81a4826f07442b8409980c61ee4315805f0bf2136409b8ccf0626297c3b7893f227636844cd89d9142214c404980410f263d5425580990b7a06fc10a81d50f161ab420141d58ede24f4585893f16fe14c41c783a7068a1fb462b80c713e6236c2a584571de6074692e85d4837f16f4479899b13b2284473c8ac12812326c59f841b22461f1204cc1bf190101ae0d2805f0ede24fc03185f90f72136409b893d161601ac4a28b21176a0db45bf8baf0dd20264696413793062a5435886e9235604da0dfcc45188e1e3452f80c7071e05520d6d08d1b71069603187b900be01042ef8dd106da371c96c8013002e005400f887d006624d43b5862b0dd224fc4a28b71176a2c8404c41678db6100c15b8752827f16a40b385aa8233018c2ef8dd0813318ac332845708b214c43fb888913e621344578de68083018c2ef80410eca017c04c8119152e2b245528a750a6218ac18d888b10f23664566870f0f660eec19a41198132018c2ef804100ba04640d28ac70e1e1ecc6f082df027d069602f80630bbe010404c805d020e17e405e870f0f660b7c3a787550d5a149c0d2913f14d106963b5816f8a6218ac49f8945127a423c5908b0b0636299422982ef1af9054e1ca813fa2121d3a08cc09900be018c2fc871f0179032635880630bbe1fdc87289da8133018c2ef804107ba1ecc38782e7070a0e3c9d6804100c6177c1ee87b305ce0e141c7870f0dce1d9458b805f01922a545638aa301321e2c1d781190d5a490c20182150119032603185df07ba1ecc173838d070a060c1c7870f027e1e2c3568e7908060324a0d82151a0104fe1c78e3681bf2e3453983bd10ee037a07ec98313f2550206fc0630bbe0dcc53940418eca018c3dc804115922b343588b7500822b2403187b902a62b32020c05f00c61ee42fc8041017b0e4c05e85310ed624fc5bf8baf01be28345638fdb14e1037e3b5893d161625145908927127e18ac0d28e710d621ba43938b51211901063d1804081331dbc49f8531211e04fc189927280830f740209363013227f411d8aa0813303f4020c3dd00c6177c58b87b901320b8c1c2804108060b0432e86e08083018c2ef80410192490a04cc3dd00c6177c58b809501be0324921808d1982085404c40c9857a167a03fc531199e18b431780c900fe464209fc0630bbe04fc3c5415380c6177c71b813f871e0f3a07ec05f00c617e43dc80bd0a62177c58b8e7926c61dac49f8945127a2dfc5908b0b175e03f45608abf23561ba45a88137a11a38ea07ed36307ba330c0f880df05c6502a06fc3dd00c6177c048809527de0234921859f04fa4d7a05ec98315262a54358876d23561ba4040c9451c762c84794908c80c71d843b2805f017a037c0318ae90101033683a941f23b5018e04080cd00be02f4345806326fe04dc02e83672a8a0da43838ab8819b017c05e80810d1603f43c980cc82231bc40d640cda6fe04dc0668137022214c43b7893f127a25245bf887715ea2c2c3ef8baf00d606ac165831b077a376caf0914706aa08e411b8adb0212208411a8f70822329b44bd89b913e255b49438a6f0ede0634311893d128e)) (q (ReplayFast.packedGroup 6 0x1f24408844d07fa043472d857b0b02250c791854720d60be47994203846602a20e8cbff0e0213a43344149927a2bd41198945164219943ad835706a60674316866920d22c2c422834f020a04244d387c721223c1a07acaf31ac500f620483c908fa074401e893d16e62f1c00f8793002a005c00988bd10fa00cc3cd85c3185a3fec0a483e7104e234c07a95be82930524381803d127a2dcc5de879b12921f7c57a893f10ee080c00b8015002622f443e803308f6238c18d839522d60fcc1bb8c1b090602f223dc03d178e005c00a8013117a21f40198c2d1ff624f45b9879b0b8611f40e8824d08f5120e5858af5162604143ae831f063a269c2b6447d807a24f45b98c6688f74aec4694203803e41b43b5847b127a2dcc373801f20da1e4c00b801500261f842e1879511a60f9c63391c703a20e5410188e288f70f240a4c01f16ee41b2081c5270cfa125201ec01f0ed641b200fc46525ca0f2400a8013002e040c00f803d2bba1bb404cc2330f32321c4ab875b243500f604c8ffb08ca040c00b8015002600f41af8c5f0cea53c204cc76325b2119497284631e46005c00a8013117a00f443e8033001a11ec18984670132031c8db83630b36052223dc31308ca4b941e495dd002a004c00b8103096e007a231c465002a004c00b8103003e4b94376876325b24b942e384631cb617e43cb895708fa342423d447d8ec64b640818015002e004c021803d0a62250c2c88e130ce64b3a23dc76325b20fac2e38463002a004c00b88bd10fa1e5c5cd8957119e15ac42c8e5b0bf21d8c96c8103002a005c0098043007a188c61186731c26167466a91b688c71d8c96c80150026005c081801f08ca0f8497241038ec6005400b8013008600f40818e5b088e19e411d84630b221d8424992e507ce10dc4699465002e005400988bd10fa00cc2d58557018e505cadf847a8813119497241978cf207a2081c017002a004c01e84630ec611f48db8595020623bc05284088207118c23e91b70b2a004c00a80170ec64b640cb8c2308a619b423292e5079208cc0818731193a238c4838873236a3fec56a843d1259040e1198453002e005400988bd10fa00cc3ac875b0c5e18ac316912d03a221bc43886cf108a2c8444786530cd215b47fe81f11ed2040a23ec76325b211f4aee847f8e2a1d6446841978ec64b640cb91b708fa208caee447d8cf611949728463002e005400988bd10fa00cc1b48f230f7616343c2835f1ff6069e1898098832f18d423292e508c6005c00a8013007a16543b192d9032e1eec7918c2b034e10261b18a06834f004c00a801708c61d8c23292e5007a57740d382451ff5065e0098015002e118c2ca876325b218d401e8453081257740d381971ff5111e2cb844688f73fec233c3c906260962232c0411405118e06a8a02888f19e47da442b8a4e123a213c6d724d107a62ca804f1c420d8c5038093012247dc3a58a0b03d209ca211c109164e19a433386f11e7110662da8a98881f03c48e74407a3ee3b0c30b4405826a25d21f6ca01008228621f0c6ed0772171c3ac8d70879f122c4b443b9a44630621d0c58d0aad0dce53b831b06e50e7674c839380820b8a1bcc1c714510dce1878abd154e28d43248a7686d3171c615895710da233c711925086cf171c5f38b4f20710d367b6804105950d2e4298a2886570e2c1c281af11c10c461dd8385061f0f2486c42ef9d8e52441ac42e395561ad455642e19cea2a6a165c20515190aee5138cef15390a8e0e38a24850f0254185426b862609aa13bcc29079211ea138d0d514c509ae1c88f530f2109a668488cf10da1f52130c53d0b2a4374619425da23a18c4366425b8c66222212cc3a52059095e674895115c909560da823a84832aac2b08aae847717cc02085f4804301040104235833643e496181f6844308145f18548840b14c454d41f784ba2a9a0eac01b0239069647989f70c4a36ec648836f170d0646058817915f1063e2c88fb282df2a2451a8a4d0ec64e4c553816d8eb21c5209fc1670ca20254170813f0e99059e3288e5f0eae04fe23f8c3a826f1d7418f831d0ada0b2c4d340f781aa2aca06fc42b146a21b44418dbe8193035453540c3808229aa04cc3c924a201fe4368c2c80c7064c818405f95323704562405d83222a5a020c76100c6177c0208e6900fe018c2ef876500be02641bc8a6114ea0c6c02e8a97154a14c41de813f10d6509c0618a4b252a2b0c311875f10f60cd204cc07f008207dc07b407f8082018c2ef8e690082037c06480630bbe026402e876500be01fc38387b30ae6046439f8f2700ca0f842d582e527aa0574356825503de1dac0f8893f11e62cfc9a441198da639bc3a7407f952a28444ec899b154629cc1de831b00fd026603185df04e20262064c0c90081041e10e865281931d94083805f0191041e38f809881fb146c70740df80822ba403187b90082026407e80de80ff1dbc49f893d18aa21dc57a8b0b174a40542de807e81fb017c03187b901321d94064c68b01fa041c18d80c8820f1db44a487df127a2bd449f8877020e0e541de90751bb6328c62a837506ee078405a86b2820f03f4064c97b137227c40358a688133017c0fb8bfb1c22371c00b8013117a21f4019801f0eca4b64035cbb5026d010603185df00d602640b78107159a1c343d993af02de) (q (ReplayFast.packedGroup 6 0x95e0c381850689050e10a81ee807b050c3ce86d5125a01448f4802f0dae43f436786ad0ec6095c01e82cb05f20eec188838705161c5c0ab800d231e193c325838907924e4a1c4c5970a36125a17ccaaf15661bb43cc8959124e33a4520403d81e2163401e918e84af1b540a191e9005e43f4356840f05f1072e8658aaf148229ac3768256828700bc87e86d50d9e1ab40e591e50c9e400c8e8879d02850be65f1878882871d8c86581430b863b241c4850305f22aba1c4c61d0eee18620a1c7631fa61e2c4ab838f119e17d40a141cb8f3a1d8c01790fd0d9e1ab41b091d90efe1df43bc90cb0712023455782f90a06101c30b86210c0e11840e585f685f31bb417c43898d9e432c18786ad0fd64c944ab886d235a3a941f08ca113be063c88b402fa1fa1e942fe8389005e400c078864f1342155a20cc41915790e261c486ad16ea01043678389228617f43d2838921fa1ab42b88a6d0f1632841c7840f14cd15c635686cf0f4a1dbc3c4893d15ea2dcc3c5838f0bfa43f418d83d31dce2b948b58ef1177a390c01b840f204a15c44c78a05151e1fd406645719942260c4fc85708f8729dc5328a6d07c229a23d2c7a50f4601043b3415d82ba022a3d7cd1f01ca0d023d5c4dd0cd11e963d1804121fa1b5436785db2aca16ac0bf87bd24ed1e8e87e85fd01aa03c41d045fd94360e2681d90fd0d5a1e2c0af838f071206dc2fe8e8500190e261c78e4507111e7e29881a28a7f1d643c4853f0c7d05264a2893d02922c8457a8b0b2522327408587590eb64b5c5af8e430ff11ade35b859506061d2c52f4791a0ca39b48d486a28f070c4c3118f248ebf08cc98a407f80fe46d2375c3130dd512de25b8ace8ea7461c06a4485890a32a23a5c4b7159e28444ec899b0df7155c06384668dd70804361cc2d074a242a35bc0d5155d1a9e56785f90d4d15462a98557260a10dc38b452f808203545448763154e14bc181816e8a5f0104565879d0b5a2b1455e8431105635ca218c04101aa048c33d84310afa16542c8938100a6154451a86b706be18141af81c700822b2c37c86fb1d3227844d183ed269e04146dd8c91227e16e42dd838f074e29dc3e592ab244e2b6c0a794fb0b920f1c3f9443180820354218836306be1c549b986f713aa28344cb8a2f08ce0da40638dcd154110c602080d50ec64e0435b830308621bdc297443181aa01049a78acb19220e3c2a98557260a4aaca6f80e908621c5a35bc0410ec64e0406a81230d6e065c2a887148d6f01043b193810d6e14bc56546b780821bdc38a45ad824619ec06a858d0f761e1406a836306be1b0a2d0cf7915791546020936f0b8e4d3c9b186f70e02114c50689970aa2499c1e483130b42436c8e445518dee0354181852f86d228ba091c0d50dba048c33f800f008225a4240844f0ec607da227ce7926c60b74a5f83b90b39048e020812306be1d2a091c0d50ea6048c0208f7d0ec6113c2c8873e889f01040fb84811cf21da416e85c70dd616744ab895b10da233c47694090756113c2ca8553082638e2227c3130d0a04147c5847d1f523acc6e79365089e344a16ecacb0d6e2b3a091c0d50ea651bc95582dd0f0a16542c8812285bb01043a987c08247014c36e82dd042e1544912855b2006022c03984a502463a742979243293616b22a8c55106811d4ea3780d5074225a4ab4930501821d4ca6f92ab142610c6218808a8ea701043a5ce790e872b847be473f8f821e1238cc3c914c51c56531870d9d322b82361c3a1225225a2360cabd1dd6293235bc9ef15111a9e551936b020a09da174c2e9047d1a663768c888d1f28dc5318f8901330f2404c46878dda0c4c1e48c8704662902342c93714691a0e3888713001919ae06a8a8c8cbb4abc550460f8eba1d6453e8a410c1e28a232dd3cf1531195604980910e39192669c8a58818b0314045413f82ce04fc32944b984f2214445884b88c5f19bc58d461580822902308ca470d6a29120f1c62f1112078c333460d958a01045554607803a3dca2f8c1b7047504fe09f82b706150396072808a8bcb17942f845ff9532010454645f586c24b022f9c6cf1de917c62f3800c8bdf16343dd8c208bd719443298b85131a103427c86a481bb04b409780ad01b9177e384870b0019176693e8f668baf1c7c1bf8a4d09c236e22e2cbbb17ca44622d2c0ed0aad005e17f8db90d5a005a2ceca850ac22a020d7c38b070a06bc1f34587957a3624567457f8b1a4b442ab8fab01cf039c0454573862634522b8c5cd117d159e9278b170115159670e86808abb2934a138a768aab0a341c543d58e060f543cc453b8ca6194410e843d00e5023607885568117022c046408f96160d2a046c08f011a0032296ca370466379228fcadb1ab21f2a269c4c11b7112de0208aae89570104558448f81e201ca081c599009e040a243d09d216d12160fd80071fe20cbc0bc8fce890719dc664447d806e00e4910447b8cee2fd2204c72307f10d3e8428a4085f334dc46340438f3e1bb4557403d8c9e1572019c5530aae135438b40179d5e3d8c79540158b7a004e35d8788801b007c836803d2bba1194972877312921f7c49e8af516e62514590893f16fe005400b8013008622f443e8033001a08cc1e4920706b244b43ad875d063e30a40e887990cce170c2b3819f0e064b6456d87ef0aee) (ReplayFast.packedGroup 6 0x39e427d887b0a4e1dac4a487df127a2dcc4a28b21127e4d8c35684310c2217b43e18875079a00b43cc83f70dce26122f6c35b10b239e427d887b0a4e1dac4a487df128a2c849b186ad075236843c6886502ee162c17183f905e21d443738bd30cc6170c22485a92a0a123227dc76b127a2dcc58784fb1b2e3904abc887c8863090c3b5893d16e6251459093630f860f243b5893d16e62c3c4a487df173213ec73c871f2bc2315491d87cb10fa215c20bc02d0bd90d6e1c98e99113610c4596936317321dac49f8945127a25245e38b7f16422dcc3ef8d1b082e01d41e6802d0f3230b43cd934f106a173443d835b1062567c43283f3084222b63c3854686b70e4c74c893d16e6105c1e68799269e1b2c4c88c5506b5105e1c98e99127a2dcc5879363128a2c843da8d1b082e157c27d887d00ae0ea43c685bb183630a220bc3931d32226c2348431165a4d8c5cc84fb10d21dac2298add127e251449e8ccd173622945908b73161626c40f188b1272a0ffc6f98d6315b602dc45687c9093e105c3fe489b91360e72458c66705ae198a450c3cd1f39226e2188b2d0ede25243ef893d15ea2dcc4a28b210eba4d8c27d83c90f6a319c8b5913718aa48ec798435b88622cb49b18773128a2c843da8d1b12921f7c4a38bcf127a2dcc49f8b9909f639e438f8a0d157e1f2c3f5835b10ae0f340de879b22ae0fda007c00f12d110c6218876310d110c6234936308a60b8c0208e990792226c4ab8d09193a18442d6887b06d210c44188d731109226e0208e9901aa30ac3cd887b0b8650b44b441b988be10b40dc48918d7a381c4c8903f07fd21d69b18d1b173213ec43e887525422afa2f6c30107ed13ee36486bb157d13d627d84f50b5117a62f685e900191c763a78e5f0e39221641b8e790ec23a6444280a5266d22163b188691cf21d849a78e99023e2afc35e899313a221ec9a68cbf12ae256c4ae886d1a1223b43ef8891032e0f2442c84530e722f34171810b047222148e0878c912321a4504899313a22afc3088233179a0f2422c8457225a481c1ac831f0f92042c3e68adb044a0bd48a5488d9656030a442c0411d3228244c989d110624d2c2ca8557184a031c233883484b70c7412d487b90f62ad243ec87d157e1b2c798487d8d7a1ad477b487b8d6a2ada43ac6b50d9628343f540698ba201a2434caa10d6a2a7a432ca930d6a2a4242cca830d6a2a0241ec02105c50ee61dc8a9e906f035417148359c66296a418ca2f0d6a28b2415c76301aa0b2c3b087f70f161e24556838f02fa1bdc31581e7211e0c6c34a8275053e079406184bb131628043f8885104f20b140d7482795c2309452747f38c02180c2618c7a8fb71bbc3908eff20a51f0e5ff870113011ede189916a8f6b1c045b3436386260eb471e878c86b71c0c8fd8af085df194c10e82150afd09162e68f148193173c5d940c381921d841778a4f048a030c51c8763031e29a4532830308fe2882177c0c3147208cc53b897b13e226e4187807e8187030c3b18a688187030c1af8a4f06c628844bd89f11372069c3ed40c385de1d8c53480c30f6a1eec53b835b14d9030e122876314d20bbc0c78a6512f627c453980c314da1edc4138a7714421bb4463826912ad030e122818f0186157c3e18a7286b7209c41a42ef848a19d43c287630ec216342ca8a6914ee20d4536424581861d8c53493bf14ee03244bd89f113720d6c536858d0f76091433d80a50f0a28841af81a7149d09169df835b14da1eec064858d0ec629dc51c8233105619e43f98785061e255c122886d149e0d84177482b8192163453585572ace25a23f9d3bf06b629b43dd80c914ee1fcc614435b8ec629bc9df8a77019220c45328837147220ac1198a6914ee171c4bd89f110da3424936835b240e042c08489a717d904de09b8356906f19e42fc8a6903d220d61b48a2090631d8c5348a770b8e29bc311897b13e2114c6cd9019105729dc3b18f0b14d10d6e1198a77061e0d6c61447c38bf21f0a413ca6b0082035432f8595149e29dc4bd89f113721bea32fc30301a914ae3ad865f06ad13c6295809309e256022a1c1fb0a86226a411c67d1ba5204627688109037144465b872f24a6204616687f4900b36e486092b0900316fc0698c468ff716f4a7b8c98802b368400a8c5721d245b43cc47f38b86472a3f5cd592ba11fa62e6802d0c05150e3ac875d0a851f6e0618a768f8b43f429d47a58b1e155c7d580e28847042c211418b8a6e062a12ec00104b9088629e82208e7f15849254191804a064239cc5c71a4510160208404832f02940cb464b8c46446a0b4c0411a6503a61b48ab2812f010404b408b81d2022a0adc15b0115038e071808a81c30384045416582ca022a060c0c1011502ae055808a8037006c0b44019803205a208ec0190239181e0dd8618830f254465b403d805e1ab401e81868bfb1d8c1c4867521fa1b3c2fe859501da0d8c3b092cd0e7d17f601e802f0dae43f435685fd0b1a15fc2ab80330312155473945fd831e00f401790fd02d61b3c3568aaf15522a6c4c58a0114ae272453e82e114520c4c1d281c704d2444c39c888311d616e41e383f922ee0ca20c3cae114ad05fe0c3817f0aa917d635b8a308ae300bc207c76115650e263b086ad0d9e00f4570868e82af055c5e8431191a228a201ec7610079)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbfc35f81110b8a192c490887f03fe1bc4402411196862bd45858111026d05b65448a4d02da050407b85950606298c9f183db0c6a0e946488acb0f161ab455981350aae154c071940708810f6e0a080f70606110c9f18595158a19b41ed846d0b4a1b7a236c6530ca210d421e8ab3260a16940b2821300e50f6e07b8443158a0c0c5318a4d0ec62a9c54486cf0be607c44c6823308a60f6c0534443828203dc1818a63149a16543b18abd15122a9c50c89a3159e048c28882ff0466114c19c8ac5071211b432b840308263b24221847088db293417f81f1131a092c35288430dce249479743db8d4a240c4314339846608043c18f6e82df2af460a8ace828329340a08a8901ee05bc181816d946a1d8c0b6416f94c603dc0b78acf0bde19b45628623149a08040a08a890b1a0e943c18b7d108223fc3af846d1a7505be07b871f02460ce456283db02de15c4284898d219647b435284f90e360bb48f090df17a114260b7801d0e3e048c19c8ac50806195c21e8509051a072a284c71f21950f6e0b783db06722b1428482150eea194a28dc657086a022a284c71f02460ce42b88ac482df1c7c0918339158a15c438f812302de2acc06a83a101aa04d407144b188062aca203c0e30aad05be0a0816e87b705045448339158a03dc2c68763149a05b451a83030a12298a0b6caa702da2a9c08284530466214c87888d50eb621cc432433b993a0f6c47f4339867225a407b43398826050454486bf0c6a1d8c5538c9b08a64e0c47842f9882618d4544828b0e921b9c6d4414182821eec56782f9158a1afc52684690bf2268c19c88f31246175c0d6433985f205043dd861114c62b1456786bf177607c43c5838f0ef20cfa0a0c1410cf22b3c17c8ac50672298c52685970466432c2e281f10efa54948f5833f0312148407b959f216d0ce617c81410cf2184217cc67302821eec09185710ce62fd407b41cb8d4a1aa427c84b08283165c0e581410a3614843c2813b0ec20be406a818f12d20e8421680c7080e0ce41b2868f0d6e2b8c50489d11326119a19cc08d06720cec04580730d5e3d44ab493c705d2385a357ceab0e35101e09190cb022e47a441a91e100190be62cb87630396050428d85210f0a04ec3b082f90246432c08b91e923b2478438d91f50d46103424942f982762abc37681410a0629041e482ff1af1072e09d81cb174e1ab43b087430ec204ec1c482dc83971ab40a085210b2e04ec3b083650036063c1c480d50dc2072c17c82b505822bfa00dc6ad0dba1b9403682bf056a0b041a28407070a0cac0d7838b27e2266404880c11e3e006a203d13f018505062cb86170b2e1e140a0840700a10dfeabb80c28283165c76185970ec647da09dc6790f76149c357813b00e2135473f413b8d5e04ec1bf85970cf21eec3c2852719f2185c0a081cd039e3b0c223800d0816309c36f84448d5f1eec29385970cf21e141bf90ef080f0504310413b86fe165c33c87bb0f0a149c2038559027643ba203c7bb0cf21d8c1bf85970f0a149c203844702764b32203d0ed012a13f4970437f8a4e1eec33c859700a21d8c20342dd8d6e0b7429e837f0bdb03542f6437f8f3a035452b92f715590b76091818f0d6e12dc54986b107921e64415895482470dfc09182dd0b5a2aca1bfcacf05ba2b2c71b83a7158a1abc3c4817d0c4a048c2fc88751432268c25b837f124a23d41b78fe285bb2b2c56782dd25ee298a284cc21079e2aca16ec79d0f9d048e43a8a990246063c5658acf0d620b72091c715146a2b2c56788750d622af454c8a19134612dc5628dbb156616ec2dc8123149a21bc54485910aa6104c74488f111e624244918b33166a411cac8872709321fc4030850910a222cc24e8009167a0db4a934715959e2b2c358871505bb0b7455e471590ea2a640c7887515320c0c38a42dd85ba415a437cf2f10de24aa43ac53d01ed21be02381c70a222f3c453812f1e56031c64f46158c2a2932432cc71154d21666f98b4f175920f61e681bd25d912de25b8e1500821ba455644b7a97e12da2c3c5871511039607280c4906f20d474285ab0b5e13dc006483582c62c62418c0951b591d2e1d5907121751a9e06a874b008217d455c87630d4d1d2e2c6874a8e77036c00391e28a3f56fc3a284a90da216bc09a816483a328dc41a8a610466287c4f68977136a1dbc49f8945127a25245908b7315ea1f7ca138a4f14ae0104531871910621a3c0e88b0f24ce315492a83590dce30a408085c30a3e1cec52d4835906a035452b4835946e08cc0288a1f106e296c41a87610ec6298c38c8a55020a0da41ac8a5910de2c845f68efb0892111c7c44835946e20d450f4837943e063c41aca5108fe3fda418c7930dd71c645bb468f8f261a3a308d3ff158917b63e794bf14820bfc556959111fa368a27dc6f1241d028e0518a9287733294514439da6c64d3c5408ac507722ad21c9c7bb0b1a1e121adc39d032f2cb42f683931d3213ec41888850d6a28344ea835b10b22e6473c83c9106e20d437586110ec6065a41bc5ed09f620c41ad918710b117b61ce8837165913ee1ce8b2d0ec60e745968e7909f61eec43d87611d320da443444fb873a2cb473c835b10b21d8474c811f0d5a1d8c27d886906d221ea27dc6790a4e165c3ab87852492101a1cec39d08631da441e835b10b2) (ReplayFast.packedGroup 6 0x36c53e811f0ede168c4a2855f114a20a4004896b040d0d3e0208aa91c8e0e6c3c6833515562f8c556834f13160e6c3c6913d09921ab404f887717ae0c545a3833113960aac059843d086a315c0e5881f0f4d0d3e19a804107361e345558aa91c8e262c1398ab117c614f489e84c9013e21dc5eb831511122d1c19889cb0e96077c209843b0fe21fb48de8a7d10a2201c3b6851116c61cea19ac04104e6027c43b8bd707360c54558898b1552270c723913d0f1a32e464884c90b6a1f2c3f887ed10ae214440383310e761db45e292f083bf0aac96f81de84e70cd4139840e866b03540208bd707360c547d282730b2a28d42c68abd0a7a0a54619427384e610bc31a834f0cd60f0c43b8ae1085e103418a8335276e053c622910502e2132480a809f17ae23cc1cd87631f4a163411d818d0c462fdc4448c5701762d4a206c31515c21ab443b83c3279a09d4139842f0c6a0d6c5eb839b0d4a1aa4384840d21490d3e5eb839b062a14f47c68c4301aa2f5c1a78aa9014a28a2217c2730e3e311443b83c3276e05c457084c9062a405404f8bd707362d6c19887f1122a1b3421785411da110be570831510ee0f0c80a8c450992027c9db817117ae2d6c3f88b47279a20ec0ed82070486018446c8c4510ee0f0c9db817115c2132400185f90b8109ce622887707864edc0b88ae109924f3418a9015013e2f5c1cd8331004a02bc3f88c571076214440f827308722b8c6e181db085e081a21cca95188617d2217cc4502e20c941b682432afa4bdc14e841f80fa0542139cae1188a132443b83c3276e05c418a9015013e0e6c5eb93cd066200943f8883b18ae031c6e68b4703b6001410381df0d7e27644948aa2813f0fb413989f9083e285404f809d07360f0c1fa887f16e610bc063826a885f37344fe8be70742281220fcbd707360c54712827313f20fb42ab855b08261dbc20f8945140a22942c58d9c883f1dbc4a28947114a23b46ce8dcf0af6171c4fe427384e635320efc63903bd09ce1f6913d00ee01d402b887717ae0e6c18a83d306624f349db80cf0a8205444448825109e02fa105c0411391011602081110b222af4184867b0ec62a9c0f48a35020a0a540e38a770e7a298c3c083bb21ae40742ac842d02ca082c9e382730452011464b922087b719ec18180530c09045e088835f022d0dce0b2838a80431624010849682db05b420142fd9ece08ec2d4426d8ca23e6c3704017802e2a2413682fd158a0dcc21d84190f110dce5688abd0ed6251c5e78ae114c61e2420c8fe70ab630f455380c706734a5c51a42fd959e005c1368ad1067234f43b58947179e24f45858945124e2af420c82fd0b7216ec2da8413151228644d18c3d146a3f9c2ad81c7154e031c7c3812f0fda1f9c44a804d084a36e42fd8ef286732b443b5893f157a23cc50c89a305fa18fc32383250c5207c43c58d3d071e05f415484190b720584a9b42fd95c6298a136c017159e510435f8ac50d5a2a24568826d153210645598ba514ee00846228a63218a194452684130872230cadf875d07762bda136c6bf158a1ab45fa80211565005e5688acf05fa2b1413686ad0672298c25886c70d8a2af43b5894711da25144528845124e144450c89a313c2086c5268f2f002e28d41b984190fb50dce077855b25fa104c82c8aa686732b443b5893f17ae0e9476c84b084db4f4417e8ac515a22b3c3b58945124e11a43608ab30042332417e8ac515a22af4567876b128a249c23486c104362acc0108cb505e2251c476893d15ea28644d189e100a628d413681c70b0e08a40b785bb0b72494c194819f03420d6217ecabd15a22b3c3b584690c6a251449386bf196a0bf4244805f083e104c4a388ed179e28644d189e115c21e2c69e8a6302fa0fbc62b816f029a156c40d92f9018e067c0948a3485bb18a4190892e82eb05d40bc812e85771aec44842a3857a0624039416d841e0864039815d0b55050638586a504fe4c82043c0d5010e2aba09bd26d0e060f2c5a64087810e044406a85611555021e043867301aa04dc01e8140810f03543b18086826f17b45574087810e2abc088805102da04dc2fc94bf08d20a8c1e4879912b2249c5208a9b13162ab42e786b105fe423439542a382da04446148aad1482256449394bf0d6233a209bd4bf0ce62f8c3b182cb1d9230a44ab88c5119e04dc8718c41156d05b61c486730ca6194410e8215054610e4039842f26a205b48f4815b070d05b604383890ce6194415180d500a2030c0b686a509fa13cc5d284950b2e2f8a151c0d5081a56da0b6c0c301aa09d45578395135e2902043c67305ba05b41c480d50ca6194421c842f125a072c5c28087012a10320b6c2dd0ce60e2406a81418ca619444c68439085e072a09bc79712ae256c46788ed0576180c30085690a06112424884130a8e0a8a088c16d0222063c07b411182da044453180f70b2204dc33c83a5158a188c5268201014e2df44318413108a2c843af8d3b008a1124249413782da03dc2c88ac5149a04445318acf05fe0ce2088c76302da04443a98ab282232a9c5268233158a05b40a08abd1432268c4f08051146a041455980d50b220dcc0888acf026e148c28e91e907b60eec1ac8871179e3f1494b43dbab760e141c3855104fa058c00641378cf203542c891f709ea1252088c1050466)) (q (ReplayFast.packedGroup 6 0x274201ac15101aa0e8406380352b3e26d423e8b8f21a900d606a83a1018e00e401a8037007626b48b9812b0eba232c409416f8f7603541d0858d0a4e33e40c290b682a301044f089cd0dfa01044f089cd0b8e00dc01d856e824f0c7467841198b1602fc2ab862100e603b493a40a182ba031204ec091035d026e061807995ca09cc4aa40778b7a3b2a03ac10506ae0d643ae81a119a9016e02b802320aa013202cc057004600d4581405780b2015c02d807500ee01e40a889e90232285450083ed01aa09ac2c6809b13ea19fc8418261049d026e5008119142a0354135896908260e84063816f04ba27f404d809d0142114c23988a9103a0414093426b87da05bc12e89fd06d22812130c119142a05444f4839306be09820b7c119142a2794135816e84c309844f6426b82322854500865f13da1654130cfc5074a491c5ef90d484bb046485a424f9dee158450841db81e2463a0ccc58f259a03b4968415182a2046450a416f81aa28020a8c1512bc20f243b08a1882a3220c421824e824710b42a941198ede25243ef95e107920fb208bc35b0f110446352874f02320b6c18540f7961a5152071c0031719037e834822d17da13ac22d40d18d1a180a066c02f25662cba05fc58b179501165e58072803f03dc00f8045074a02fc567818f1c022b12022c111003e011433f859714c60d7c3b187850f3a2a9c3dd8ac50c462b3c35f80f7011a03347d3821714ee38ac04f839f14690336039843712d1007e00f80f680a7014c32940bf808a163408887bb0cf6045c3c2401f803e2aca04fc8f10c821e2c0f8838f26e1007e0228111003e2b1433a809f0f46048c08b8392813f0444022840300a7083c10c857e803f01144b4858d022218d42d690652aca549c7b39593003e2a9c17c86ad23da1012022c0f7008a048c0298111013e2b1433a85fd0ca619441078219086a10f403980e70aad027e0228acf0d7e188c3b18aa701ee014c55e81110aa6104c31f88f9179e229c6bb8a891a0e03dc0298557018e2a9c19c8abc808b03dc08880530cf60114565809f184a298c1d28ab30aa6155cab48c910f162b14356846c813f01140888053157a28d404f835f0ec62acc553852f052a15447d38a76813f014c022920b15650116559811100a62af42ab80c7013e29dca9384a9095e02fc51a81c704d6298c078807306be01141ed40bf8606169407183b31c9e01cc1849606813f014c2ab8abd013e28d42d28e4f026a00c421480e308c60a3405dc16324e20e3204fc0530aae031c0888abd0ec62a9c94b881517ae435453180f10e7a147c95d87b12641014e07b859500a6027c5314053957a03dc2ca8a35038e1644544853d186604444d18a191566014c5678123052a09a453b88eb0e7a4aec2e1816e80a7044433d80f70b221654029835f0c0a2af429e8c33146a2acc2be852f052a29dc95d851f1d062efa04fca35157a268c50c853d0afa16441308c331512027c473887f10ba204c44f80a708a628d455e83250222090c4d189e11432071c94b80d118e645dc19680df07f20f141e3808315b6216c3e583010a1624cc6c4409f88a6041457a8b0b2442214c7d0884b245e3182002c0270fe2245462b81f31e5a033c444825d1e8d000e19280af000602ec59585f917ae0e6c18a8331185e29340f98397138627840138005013e44f43c684c902f61f4c8de88d7033217043188c8e817702fc1218c2f004e027c43b839b062a44f43c682ab09921f4c0ef882511120a7405d800703b64b7205fcbd707360e643c64003817e0e6c3c68bd72612000c0668150817f0e6c3c68bd704860e6489e839b0f1a132461782ab004e027c43b83150fa6077c41280be853b30bc43b93cd03b602ea0cccc2f004e44f41cd878d09920aac04f8c57015e0c54192888916563cb47ec40bf911202ec00381db017e0dd205dcc2f227a0aac1cd878d0992027c01387f110a21fb441c87d3104a21dc18a82071922253405d829c82a30e6418a809f185e009c1cd878d227a13240ef8889055617e45eb834f06610336617913d05560e6c3c684c9004e001404f8bd7062a270c1988399237a0d3c89e8877062a22241e98691279902fe1bd83d702a10016002853d073602bc3c6913d0992459404f8bd7064a30bc01380bf04862cac1cc8fd8817f30bc89e86bf07361e348b28e3710ee0332002c0af0e3e44f435f9165073638dc3c68877185e02fc54c8005019b03340b89289081a076c62c884c819b009c89e86bf07361e3426491651c6e027c43b83150fa61fc40ef8825107621444448207081a02ec0cc40bf985e009c1cd8e37013e21dc5eb8315019a207c424840d017e0cc20ccc1db2ab902fe628839b0f1a44f443b83150a82033c444815103324f349db841f017d02be04f887717ae0e6c18a8041066a44f43c684c916b62d1c198839905561f4c3f8882510a22abc71b840d015e0a760a8807d07820a749e6440d87360c541bb928905a20a7219ac33507361e3489e84c90e3e027c43b8bd7062a22245ad83990e9646ec8de869125510cd61cd878d227a132419a85f9013e2f5c18a8b4716b60cc41cc82ab069f15047f14335866a0104139809f17ae0e6c18a913d0f1a13245f18aab1562262c5548e47069e089435e88071072315c5a38331211e02ce063853d1ade02cc209843b0aae) (ReplayFast.packedGroup 6 0x559404b896907421d8400f87a3079e10f4029840305de263415186a50e3647841bf40318ec6025c2c6896900621e8c1e78fab087a17cc02982ef131a03da018c763012e163401880a50cf60e4c0b7835f217100c63b180970b1a25a401885a50362052c83140318ec6025c4b4956521da16340288447217241940468f670bbe3a9a017c763012e1d8400f802f031e16440188bcb01361d4c05d813f0aa6155c21680f1011601cc7278283042205049b0413f89020a740fb40bb8ec6025c01785910cfe026c1af87850ec200c45e587c1003e154c2ab842d01e2022c0398e4f05061d147a8950f01860c3c37382291df9026e04d8763012e00bc0c78761003e02ec24087c103ee388414e40bb8ec61d8404b802f031e026c05d867f03d200d402b8761003e1d8c09f898f153a069c515413f80ae00d43b0801f0b22063c29e8763027e261c37d413f80ae00d41d2831318560da44ab878b12de28b4430886d0d921b2c7328e47090a315a05dc67f003e295452c8f7d03d20da450f409f95c61a9a04dc763012e00bc2c8818f0ec2007c3b48557018e026c02b803503ee12047be85c704ee1f5c233409b8ec6025c01785910aae00c40c787611656030c16d85df02c649c43404031805e00c404ac763012e16442a880710aa6155c982842d2ad203048f4828104220732018c763012e00bc0c7835b006219e42c885510ec2026c0f48b2b104e02540f78552812b19e43b180970b221d8404a851d26a208fc2ba90d1013e12342168165050244c49e3409f8a3a117427e81650ea20afc9e3409b8ec6025c017818f06b616443c5838f194e0be42ab40318ec21d8c04b802f031e120473c87430ec2007c3b18097031e07dc3a9829c805f1d8c04b809b005e027c01886ad0db60b0415a82bf01760cfc1a2877d1f3610d410540bb8ec61d8457093ba8063027c04d840304260adc10e8219005e1d8c04b8761003e00c42459305086a03040b28557018635943bb81671a1d027e017809b0ec6025c3b0801f013e02ec201803109164c1421e843500e61c5c0ae815f0aae083c0618d650eee04fc68740bb813600bc04f8763012e1ab405d9305087a10d4327807302ba057c0b681ef9b920bf20b6c761003e030c1e98d65012a0a4c0f78229227a4dcc64340bb8d5a026c017809f0ec6025c3b0801f0ab6154c2ca9061203a170c74185af220a003426784b3036e00742a280c31be2329c4ae913d0fbe192204fc763012e027c05d85af260a133caf540bb8ec6025c019877b0efe347c05090030ab634a406082fd1d4616a2050c43d0c9e479204fc763012e100c10a803109164c1421a815d0a7500c66c08650805f026c3b18097005e100c04f813500620bf42548073017603c410a80a102ba09542d540bb8ec6025c04d802f013e00c417e84a9026a100c0b680730ec2087c44692bb02be17c45e8409f813600bc2018761043208741588213057a2bf41b9888c81371d8c14a809f04d61c2417e8295013e09ac2ef86a10176026a139cd0b1ae5026e04f826b20ca0a54384809b00e214a43698763012e030c2a987610eee1dec3bf875706120adc15c833f1655026e14a809f04d6177c3738763012e1d8400f8f6709524194350827300e61a7480180ed2666170c061809b1d0e2954528830b12ad09ae04f82950ec6025c16d832d05fa16a4351926104d61182196c09f052a1d8c04b82db0186480483285530eee1dec5a5874c85b71d8c04b825f2642057c2d78837031209ca04fc761003e027c16d8a7f17f22ada04fc7630ec2007c5508a9f2702027c2e18500813f1d8c54f88690ec24e045509363003e1974703823312aa2dcc51f87f72976027c64881e71d060e3c6538275035d0c2e68488cf109635cc51642db86b61d8400f85c726c61d8c04b839d05b630a44ab8b731c72027c209878b071e156c2a9859505f2329a16dc7610ec60e7416d80c306b61d8400f85c726c61d8c04b8c2912ae1e2c47a8d091c720e3c45d8413106e156c2a9877f0b2a33fc80e42f9a03a20da16dc35b227d0a563b0876303ee1204227876109021d8c0fb801f012e0a542ca829d86d21a1214ac763012e1d842a9879120ca55aa139c55b0aae1644832426b803a46a20b6c16d0432083c12a85a700e6039c06242618ec20af419540f783961a942ef80f7027a17620a5c14b0bbd09768318968849f19b436f853a8417022cab481cd8ec206bc9f883848363029409d4079803e359418780c3023601e451b414b8b3601543dd87630ec21b9c32a81cd049e052c3be861b0ece166c02a81cd003e170c2f081b7036a06c40a28681061e030c3d0895710da3424a2889df04160e242f5420b9ae64c1a0a5c1cd0f76166c0a5820b0f09093e0e687bb0b360d845d3814b04171cd40da861e82a3123c946414780ae00d422981490ee104ae18d8a7481732b4453a8ac30c463b8201dc0e1007e051a01cc057006a21dc18d8ae51d0e0f4c778913722d613b47698083017202d442888891ad60df414f8692806f06dc2fb4035806a27143b189dd007600e401b8b9519090356583828d076d00ee10589e0806b272401b803b0082278401a89dd01aa27342e38df681ab00d44ee8037007604ac4de80d525862702095c039006e00ec3b58945127a2c8458586670eb2358a06ac03513ba00e401d90831bca))) (q (q (ReplayFast.packedGroup 6 0x3a60748aa8814b312453e4087874628ea01ecb4315ea35a201bc761003e003c1e4898b006e1d8c01e82cb024e295c0528aaf010e15843ce8aaa824f0a5443682fc814b165c3dd867902760d7c3c24057826a00ca01bc00f00ae090453e8763007a003c165803706222a6a02bc037001e00f402a8057151a003c5148761003e00f472c810504861d8c00782cb0ec2007c4c58aab14fa295c311845306be1cdc807885321e2030c466823723d223cc5bf84b52ab201e62108b410c7e0aac19a40578f3a015401b803d001e1d8400f80571452396452b4057930628940d38a5280ab1d8c0078a9a806f1d8c0078a9b001e29f401b876100aa114c05286b70ec2007c3768763001e00f41658b9b0f3237bc4ab898b04ed00de2cd803d001e1d8400f8763006e0d8402b87bb0f0a1d8400f83c90ec6003c54d87630ec2007c0078a410cda01e4380870304660b2c4c58aab14fa2a343118f8708a643c419d810b0b7e16f408ec0cd006501e63cc895710da34246b48a4080af1adc1e48a9b14821bb41198eef1bd900de0078761003e00dc35b868714ad01561e4801e806f1d8c007803d0ec2007c01b8aab14ae0c4c1658623125e23c45fb830a806f015401e866d00ae2ce459d85f30ca61ab477181cf0b3600f400787610ec601e40a285650e824d4401b4079803a1d8c0ea80911c964c7202bc00f007a263402b86ad0db201e41518e1d071639ca02bc66d0f7600f43288057056e39fc10f8525003a10fa03cc59b0f7601543b186df0db6073c10f8145023a06d430d40578f7619b45f9898d007a1d84328874f087e1b9c00e821f04c201e201ec057024e00f42c6808d049d049e01e8057031e049a120c00f1481063e33d835f0725049e0078a41007a04ec02b959f0ec6049c54f8a2d08fe2a02093c03d0276015cacf800f031e049c53e418f807a04ec02b858d011a1d8400f876317e2573c373825c824f188c3078453193a2414447834a8133311452b40578ec2007c007858d00a7155c063898b0672295a01ec127031e1d8400f876300ae19d43ce80530d5a00f425b946d118d015e3b0801f0ec6015c5518a3f0dda0262050c9570eb6240202bc761003e0904050868f00ae1adc37688c712ae21b46848e0918c608e4119897305420c9a02bc18f0ec2003c02b801e81431d84007858d003e02342ab92d100e24b2c10e8435014247ac19f808b01860c3c15981430636072c11484b7190d09060c78761001e163400f87790efa09045d38057948208cc02b42418efa1de43b0800f003e1a3c1b286870d6d049e3b0800f0482007a02bc60f1dde2abc51488530dda360a01ac035024d001601a80570009077e02b81de873f015c8de439d806a015c659439980ae42f215dc05705750e5e01a8057225d0e4601a80570fe50e2601a805709f50dfe02b803510210df602b80350fd501fe01a805700fd0dee02b80350d85052601a80570291005601a80570029064601a805703210dce02b803508450d3e01a805722190ce601a805708cd096601a805704b1069602b81a4834f015c01a81a684d3015c13440bd806a015c05e41d380ae074a19ac0572a6d062e02b818a844b015c112406b80ae00d4035432d80ae1f52194c03519510c9e01a805712390c2e02b803512bd0bf601a80571cc90be601a805706510bbe01a805717250b6e01a90a6858300d402b8d66857f00d402b922a857b015c01a8c1a857300d402b90e8856b015c01a95848563015c01a84748543015c225429d80ae00d4988429580ae00d46164293806a015c8b64277806a015c95a426b80ae3f6a10cc0570e7d084e01a89f2841f00d48e1420b806a015c4f541ef80ae00d48bf41ed806a0a820f4c057006a42fa0e6c05703d906c602b907c8303015c4d3416f80ae40fa0b6c0351e5905a602b8fe282cf00d402b8ed2829700d402b8fec828300d43e4413f806a1f3209ac0350f8d043e01a805715b503de01a80570ff1033602b80350fe902ee01a80570ffd027e01a80570fdd020e01a80570105026e02b87d2812f015c3f8406180ae018204ac0570fd901ee02b87ca8067015c62b403180ae00d437f402f80ae2c9a00dc057163d003e3b180970ec200bc1d089690b1a006c982956902c6003c356803305820afc15a838500623eac9ae80c0806325a4209801f0b5a0ba49e3816528ce10b42e1860a801f1d8c04b802f12d2006c98284130b1a0e843b0801f001e01ec2d68031027641942d485c31852255c1ad8e3880f706047d592d1027a0302018c01b096e1d8c04b802f12d2104c3b0801f03ee16b473c810f013e3df42b08da9012a2a1200dc763012e00bc1d080c70ec2007c018809b003601ec7be8313019a02ec061895307223fa2066c02f0062026c356876100361d0c03dc763012e16344b4808d06be01ec26a832723c901ee1af8763012e163404680312aca0e843b0813502d2022c254820d255647ac35783b68037026c01780310ec6559404b858d12d20e843b0807b011a006c09a8169011612a403982110d5e3d4200dc76109aa006a03dc09b005e00c43b19565012e25a41d08761003e3df403d80c31f32003414593330176135403982c1019a56ec78f82ed139d02ee3b19565012e3e64006828b00620e843b0813502d24f548f086a509521a0415186af0181026e01780310ec6) (ReplayFast.packedGroup 6 0x72e8b381ca881f068416a82bc87d32a6c51482e118e90e26364807a8697188c3e1837c83f304240c04023801e2ac44c586bf083e008c3b68b15124e2c843118009046e0c7449e8c9b167e38245f68af503f20d4c1e3838911260fa48ba834b06de103c29e846b08490fa61d483e900f612fc397440f8d7e003c558841f124e36e4520872f162a2cfc0ee92090c46103c52b81f10ac22acc164893d15ea0d5c1a983e90696108e715876505c1107e0078b551561103e35f81fb198510361e3810e8047003c558876f127e23cc69e80230c460dba011c98b001e2ac43b7893f0d7e2b8452b878b074e0e3c69e817d11e6008c59f4405a4120c741a94023866a07c412192a50045100e1b781a687f33ecc55543c186da0c061648a6b000624fa104c8550601023e0078ab1155625e453e86270c860ff454d85370b26023a0dfc98b0556026c404807b116e00cc455800f156218f431a86390d6a14f4557876f128a229449f8b7f066a05b412185470782152c44485b517c602c40df83a1026a2a6c08f8d2507f6014453e85810a4e082422484550856111403790b70f720b92104c945164224f43fe8bef09ce127a0dfc00f15621e2c155898b006622ac3b7893f16fe14c410481bf0d6a18e42a58ccd03ba02c409a83ed927a2c2c4a28b2116a2115c24f87fc84130aac04b883b073e08240ee8633199d06fe0078ab113161e2c155863d012e0e7c41d820903ba18cc66640998b7a02640078ab10b7a1dbc49f8b7f0eca2acc9198789037e2aac35684c7155e151c60f875d14820f2457b43db8b7a32642639112876748cc0078ab10ede24f457a83a9055214f44c5803307661d74165816d03b244b41e7c76515650f0631e88ac8767003c558898b05520ea404a876f127a24fc5bf83a5071e07c41d5854b2af6295a1d5c41b0c7600d449743a3927a2c2c4a2892716be494c6f48e3a84d701040078ab1131609aa196c041001e2ac44c5806b0ede2a344a2893d16422bd458583a30436567c514832d06fe11ec53e43a38082003c558898b0f2618540a3908314f90e862a5953501b104763b7893d03461fec08e43939e261e6a047c76f011e24f21bfc6ad21fa1e2c07890f286cb1e243c68da1055a131c1cf436184720f141a9435f93162a342de807a86970d2c3c5406392921f7c49e8af5078e018c1f9434b801e2ac454685bf0b7a262c3c386c700f61db449e894916e61f7c19d806b15361d944638ab286771c8c1c4819387e2064c1fc4213973a199404a81d918b106b654685bf0b7a262c44481df0f1504964a487df127a2dcc15c803300f61e641bf882f0f1d00ae1198d9e804700ac17f876d12921f7c16c8945124e084c4228023127a2c2c7a48be3035a411c6d88ce9006601ec2818787105e22dc1fc81bb032607241a58bd3024a2acc19d84dd0a0e40e453e8a9b0bc6160430c433b867603321a5c8b703da137c19dc2d51e86144a092c2ff0eda25243ef8945124e0b640d68ce90f0e0fe40c98213108a008c823807b105e3d240e481bb006636c449e8b0b17a62acc19d82cb151615a42b584dd024a033416a8cf28677140c5f185e30c32160453c8507008e3c1c06642d9875256720d6c76d128a249c10982ff108a008c1e381ac84271b1426940238046009c12841ad85b21bbc0668bb5006500ae7a48a8d0eda251449389490fbe0bfc1f8878719d236e427084c1074a0fdc8a59259127a2bd449f8b7f131606b403d8095105e201c19d81bd00c61d7418f821301b200aa19dc76d128a211417f81c906760b5c7a1433b8e4213843c580cd074e00ca193c313127e2f5c19889490fbe24f457a8c7718da36fc04a80ad1f710c461e48b61238a30a2185c7450acd02a64a388ed127a2dcc3f44039927a2bd45b9893f015208ac01c42eba47631e45ee40138b72004a174c1bd079a221a11fc13f115d08f611e823f05d20bac75f40d7890e1344278409f8392027c41940cf8a26018445c4057819e035c02b4303812e216a17ec3a5066e42ec0638d1d0c850b961728ab3001e2ac43b7893d15ea2dcc1e6879b033e08cc1ac42e5801e2ac43b785f9156624f45b982e5161e0af2172c00f15621dbc3f08ab285a30e9c809878a8593003c78842b78b7216ec08e42b38de6043a151d28b0f3101fe1e4807e814302843cc4253931a094a150c3c9046601fa143d2a1057509de09a818e84c3022c2ab425da3e2031212bc0ef06ba086c1a1424f9cfe3e4c1438528817b10f412740bb817a0fca000c0010c561bb441f879712ae255468487f70cc6138c4ed400196c233745e080e916f2068405d88b3021e1bb44ed81e70f161e240be829f097601ec000849c81d318ac376825712b242548ee82d101d2564212bc6ed124e2c8439482c91961093e36c865883fb07f41d591948483268c37b899683ab47a474241b5898a069e0be816881570fec045401b8452006c0ca80aa822b0454062418f8d7a1aec019413b89564d4a074ce0d12450196006806505ca050a02ac1c503822d4c0194053927a2c2c4a28b21280a15b201bcc1f04361b7c12b861c801f00dc0078aa900aa04ec07485950ec2003c029801e828b3f1419c413b860603a202ac761003e01546158957118a03a401b800f17c61e34622838f14ae2a341b0914f068103a601b876100aa003c074800f1451)) (q (ReplayFast.packedGroup 6 0x24fc4798623003a262c3b28a9b006e3afc37386830e0e3bec33183eb031a2abc22c8a0f003500de0078ab10eca2a6c00c8aab0eda24f457a862314d60f044e98a571482083471583b88033003c5588019006e29ac1e08a57042a1d9454d804306fe1dbc557893d183e2bd4a138a4080870014554800f15620dfc3b78657128a104c21d88a51aee29f201bc01d001e2ac47028bd1071e060c87e81cb087a06240218656803300740078ab1006e29ac75f8e0517a20e3c0c1801921fa072c78c807103123ab4021cf5d14ad00de559800f15622e340078ab1000a2aa44c5800314ae1db449e8b7315ea38fc6cb83d5019a06c455786cf183e080c5204023978e262c1ce4005800a008c08c83ce805f06f408081288047003c5588023000a262c0e44005955e001452b802f0792003c55880230ede25243ef893d15ea2dcc29e85f9131636843cc8c29177a00dc1d380430abe37cc3fd80a5024a0b5c8bc4043801e2ac4011853d155e001452b876f127a2dcc4a487df005e0f246d08037074e2ef461487930bf2262c54d82e5013200cc03d88db10ae174c03e8416806f0fcc3c583f10f1a48ec1af820e805f010c53e802f0a0600dc1e78a9a806f003c55880230ede262c298893d1616251459088a5127e114c6be814903c6214c23884770212105402481410fc900be0218a7d15661ee40078ab100461dbc4a28b21127a00bc4c583cf1536081407a8453029250145208623006e2aaa021cab30f72008c29383cf15360814234800f1562008c3b78947179e24f45858af5005e17e44c586170c3a16640dd8a291cea3b7485780cb19d6460c09684570a56333c18e80350282237c3f285d5009a08cc03a4005874a0c4c0078ab1004614f43b78c450f1624fc2df85bd17ae43546958541055600140d640238bf2003c558898b0046295c1d29195062631143c580431fb9008e0368aab00a6008c557406d80a62abc164893f0fee01b45598123065a09aa029c00f15621db4546806d00a62aac07c8a7d1316054c53583cf1536114c0a48a410ce2086c05e81db1675054e2fc898b072a2e941de815280a7003c558806d15661ee401785f9131618d43b6805314d60e545d2913f02a60b8c1dd829680a7003c55880f914fa1db449e8af5128a2c840368ab30f7200bc4c583cf1536188c6b984530dce379402987b303160f7c1ee84d908c906268f4843d0cae0cf42ad4133808e037205fcbc7052901b60078ab11b1e2a3407c8a7d155e01b409982c9127e0f2462a88f3128a229449e8af516e6262c5e3829514ae1e643738189036a1e2435683a7071e2ef459081f9155602fc3648033012a08ac87f8345153607c46f98979019a00d4721422b81e201cc75485250116129c56b84d683f31ab4557800f131618d40e980f100e6307c25a8a411b460e7a0e9c3450682086c60841b5874e2a3407c8a7d0bf2262c0d38399096a131403980f121fe416454d4189879217e44c5878d02a725240c487df267904ce0078ab1079217e44c58a6b02660c6c1ca876d127e062443b901480db054c1ca806d14d5054e0a98299001e2ac41e485f913161db40c4cc55061a05a2036c00f0f2601b4546417f86561a920a9c00f0f262a34099878d00db0e3c1d28a5700da02fc12f8285065501b603686df043a307c9524133974a29aa07cca8d131604cc55780f915660f24164893d12922f1c5b987df052a319c3cc8a57155a1b9c01785270b16020430c81bb07e60e54535817f1d5103e601780f88267162c01183f882471d9454d4119801e363c558410b8e2e06240788555060102fe0078ab1155617e43b6893f11e63e1c0078ab11556262c5568431022e32440da8e88814b003c5588a9b131608146d0811c8103048c130402f814a003c558876f005e295c2fc898b127e2f5c08580a721aa3114570804382f613241558168805f003c55885e50086020401781330ed900be115810b151a003c55885e70bca054c54d80430102170c4c58a6b147a2ab405f8a7d1bf21dac229862b128a24f45908b0b209e307433386f9005d02fe3dc8527017e04648f4859e8217003c55885e5058a054c54d85c313161dbc3ee8ced0216074c18e81f8826725243ef893d15ea24fc43b83bd026509ae0078ab10bf2262c55686b11ac246ac4ed84db211908ae4c5800f1562170c0a98a9b155e08ac53e8773127a25145908b0b209e114c83f856f0dde0dca115caaf00462aac8418a8d001e2ac44c58aaf02a607260358a9a82670c6c1ca8ddd1d820dd4114813282a7178c052cab30b860f241c940438b86003c55883bb014a054c5598b610085054e0528aaf083e0f741358a6a814b107c1dd800f156210ac3d483dd14d60c6c0528a7d0a4e208c57b8a40814b003c5588081083e10ac3d485e31536054c55583dd14d60c6c1dd85c3131611a43b88945127a22945908af516163774652904f039202946b98453058208dc19484e10fc507260078ab114d624f457a923d0212042c6528ddd0bf2262c1158135105a0e5462a81c91785054e1ee8a6b05be364c556862b085a29f42298731148219c40a9442d8a4e19bc3aa442b8b862acc1dd8393801e0e4a20fc1b70bca0f9a040c6e70bf2003c558898b083e2acc2f185e515361c3c3898aaf155a1ac48d580810ed90c061808a56883f1b9c2e18d7f0591) (q (ReplayFast.packedGroup 6 0x328404c80a9127a3154003878d16e60e9c6148bbd00d9023e00c83c925fa0072036c015056a34141cf4007800a2f8c003878c809b0f0c10783ef104201ec14d900a80370f0c5b091c51d0d006600c800f15620014554898b072a1dbc3c5805509922e9200cc08f009a295c559800515521d9454d82c9128e2f3c00d804d14ae0064555808f156629ac3b28a9b00da47a421e855a80db003c558898b06820d1410d8a4100da0daa047c00f1562013452b801915562acc002898b151a2f8c3b7893f127a2dfc57a8b0b1b421e343c4838f074e023c0638341068a086c1b5811f014a151c2638033012a201c06c80b1015a1d940f49183153502963b282ca811f003c55880050ede24fc5bf8765044101b60a38a7d0b26217a02ac31b077a24fc49e894910ee2bd43ef923d06ea0ddc1f983f1053602d402a401980322a340078ab1000a2aa40368a290ee225243ef894711da24fc5bf88f3038e262c5f18da105a234f43c687890d92018445c80d107663daa03ac7590c762faa036c00515520064546806d197a1b240078ab1000a0064546876b127e01d43ac875b17c618da03ac019151a01b40078ab10ed601d46d085330a6214d43ae893d15ea047c4c580630d960254407813f021a08dc1ab40758032003c558800515522a343b589490fbe251c476893f16fe01b408f804d13163b34444913b063a023c1e286cb00ea07146d285b72a6a182420d814103d9023e76683f32476071403ac095069e201c1d0406d809a0064003403b96fe23cc2a3854f0eb214d406c880901360aa41568644800f047c0078ab1000a2a344c58be30ede0e9c1d4893f16fe1e243648095100e001c2a392b90a9d001e52b811f001e2ac469e800515521dbc49f878900da29041ae83a713160ea43648061117202544038033128e23b45bf8aaf0826108420d8a7d01a2013c33e81bb00ea075c00380d90442162401d845f092501d63c486c902da44ac0c88c4680db0e9c4c583a90d92018445c80950fce003c558800515521dbc4a388ed128a211449f8b7f11e6012c0fa81be80973dac068804b07de094200cc04d14ae00640078ab100da29044c5918725fa29f40a38a9a8033003c5588005155201b4520876d12921f7c4a38bcf127a2c2c57a8019009a295c29e898b1452071c16880750f1a31f41f985bb0b720bd404a807b100e0374023824714fa02042bd8a9b02960fa203ac00f15620014554806d14821db44a487df038e0b4449f88f30032013452b853d1566262c1c783a90c46023c2dc8787012a2f7431f889503e201d41a280ab0849023e3b689490fbe071c168894711da2f3c69e8cf71752182404a806109be201c45c81330a2901b629e800f1562013452b80051552262c31182c9128a251c5908bcf11da01b469e8dbb0f121e3488086c9071e0ea404a803300c2201c48c88b9011e28a40e38cf701ba182406884df08de22c43828bee811f03bca0a406d809a295c0028aa9059225243ef8947179e090c55985bb0b7201b420980750ab6031c0778a29038e04bc168805a80db0b2449f88f319361afc365806c80eb0014007846908264f62036c98b000a2aa42dd85b900f6215c16489490fbe24fc47986230486326c321878703e2314c7158378803318d400c82e3155a013452b81d7001e0014554898b05921e24009893f0b7623cca7d8e8919b21e2c20982a90ab60cd4077824306d5014e11f849c809b003c558800515522acc4c583a500a601343b78c450f1625144a485bb0b72249c59087df00da4594571851100f60cec6d8919503be084a036c00f15620014554876f127e2f5c62285b90b760e943c5898b014e0aac04a806100660e7c3b288b30c4607ec31e808f153501360268aad00320f045358a7d15c21ab403680051552003c558804d155a29f4164893f1c8e262c62285b9155632e403088b3012e216c04a889500662b8c5578ae112921f7c5eb88f30032188c03a8a4125e219f4514859305fa07ec31e808f153606e4203408f86520fb4666807d863204fa03acaab14fa14f41008b6505fa10942bd808e80db0c9421d847b0cae087c12987ad084d014e1648005155224fc4c58e4715c21af41128839100e063c1d28c9117ae24f43158aab009a0e940078ab1000a0c4c8ca90d5016624ba026c00517c63112018c0310b96043a018c93d16e600c43cb40498cca19a4316845a808738240b640378a1e410a00dc0c701de4a5c5144019801e2ac43b7801b003200dc555804314d60a349f68711166e109c35284cf00e61ab4085878b15c20e3c0aa8a56808724f457a893f001e2ac400d8019077602bc18d8a5715ee0d5410a8423148100de49e8af5127e006c00c83bb0c4600dc53580af14ae1d9454d831b13a60d5452082e1041a38aa01bc00f156225243ef801b00320eec0eb80051552262c14693ed0e221a9462a82eb0d5a1e243c58bdd15c216e41c781f1066a058452b401b80320eec0028aa9001e2ac44c58ab300360a345bc8aaf059224fc4a2893d16422dcc3cc8995177a1b9c2e68ea90d4a05ac35686cf0f162aac1be82a917b900760028aa9001e2ac45dc8a9a80370f8c00cc0051552003c558898b00322aac3b6893f128a24f45908b7300362acc6cb801d14d612f471f907906f900765598da71d7d006e0078ab100322aac3b689451642) (ReplayFast.packedGroup 6 0x153434d88ab026a126c8ac4261855e0c140d741d9815a04ac0b9814b01ba01041ca81790c560ef400f899112ae25540ed8877047e0ddc0a7829682e7030c16481970522058406e86ad02e604ac60f81ad03b20854acf813308fe054c2bc8fab04c1076660f81b9075e0ec4756417381861ab40cb82c9183e06b4119804102f2007c0eb800f1649030e0bc81970282072c06183130d7a18d40c183c900fe0ce41bd829503b221b44438b1102e6081c41c82248523065c84180dc83230d041a2821b0369037606e80c2823716d40c540dd81ba052c3c982e1024a062c356811b0322059416485b505220c1c47b82e68523062c0a58793024a0bd433885b502ca1c74184829111ee0bb217ac1250ce23752176c793035d0b9e338871d0e9e0bb41738384832303740a5818b0b6a078a08dc00f032206b43c981d702350a4e0a9813b1dd90a1e00191f8849f10d432840dd85c21e4c0c8818b02f2060c35e86bb01ba1e1c2dd8095100e0bf429e8179024a060c0998287028218ac63389571116338c19c40dd85c204940c880dd0266093c143c79302f2095c0d6800f03ae375a06ec17905920b84092853d0316060c35681c7049e0c9414983a9050e037460f81ac850f4c4c0b040dd8d7a1aec04a8807008e037440c881316422dcc14342938f260bf40c5424f83961e320c8c179032204cc020801f049e06b417a82eb06020f24192853d0316071c0c186bb0d621af43c683a9012a00cc0308807052622e44ab895b102e23b406e804701a10c060c881330082062c0bc8787003e0bf60e381d7110d0bd60c8814b0266093c0d68041003e062c0e3817903060bf44438991055a256c4ae88ed0fbe3f0c1fb82f50b6a0ad467742fd8082075a127c2e1024a0b243568c1f05d506460c8814b05c204940bc86ad02560c4c18e831f0282095c07782c90d7a1aec98981610082007c0b2824f25f20bf2127c43d231e193410e824e85fb062c0c18153027630acabc8957012a233c827813e83230104170818b02f21af435d85b5188a062c2da812502f205040c8878d035a0e3c1df4191803e075c18e823303222642175c313028106463ae8957118a34242a48547179a1e341fe819085cb126410940cb87163a1406542e39c822ef408742939c820a4c3cc42e18c6a065a16bd23902810b2e0bc800f04e6479a164c1790d6205c215bc62b0df22d9a152c3a700f50a7e39484c30e590a6e0e786188293114c0a440018d620002002c5af00090a5e2d5800482bb0574002426b8b4e00120acc1590009057e0af800482c7058c0024263894a0012129c5e1000909462ee8004847f176c0024237895a001211ac4a3000908ae2578004824f12a400240e98d6217e438f86e90a221c9c49187f70082005c074892116e61e5c2e68d97124a228c60281e71c6e0a7c15b878881bf0f2409340098012037a02ec05d015908862968140808b162c02240578ce20a92012c02500ad00a6014834e804f009c19a40fd8b3203f2048c0911061041e36b8106843f2e5c0c142199716060a109c5a90009083e2f48004840b16c400241f982e2062c811816083db0784359400f801e4e2a0e9c00f03a504ee007813a83d7003c749412b801e04aa05cc00f0171005e007801683c7003ca4241df801e08d20edc00f1e95075e00794468397003c9f5414d801e05320e4c00f21f106fe007954a8373003c95241b5801e0daa0d8c00f0f7906b60078a4a8317003c55d4183801e267a0bcc00f159105c60078acc82cb003c3df4161801e2a1a0a9c00f1549052e0078a968283003c5304133801e28ca096c00f0ecd04a60078688824b003c561405d9bca29ba01dc20d2a3d004600780410f7e2aec0928011001e2aec00285c3152e16d46228ba514c20c2c05640118082007c0088c28804356ec0024011801e2a5c2da8ba5015a555c4cf868b0e3e255c4aa895b11ea231442188ed000a31143c4878d19de180c3008a610d5a0e9c51981bb0a06130c3a2807b073e00ec3f288b70c6a18f4209805d0096004466d85890042292c3ab80e104c6395a092c00f15762a5c2da8041003e267c345871f154a04ec2989557174a02b400289e7074e049425a8033173604a44ab8219118a0d941a441299c8248340664125801e16d44cf93eb074e56fc1dd879b06ce255c4ad88c511da0d24309860108d61374055411988ae04641f5412381c2386208cc8b10e09043633e804f0b3247da085c00f26ad04269b1876d127e1fdc34b8a47157e448452e40f9882642c207ac76d003d035e00787bd01ad03663c58e87174a1b24365895712aa05a4467887702e2141462440cb83d60f42061c041003d02d672e8bcc8083010400240b382ca0012057c025004e0cda056c0c314e9007e00f8ad0815701ec91440a5a46a0252018c3a5188a1dbc3c585bb0b7224f45e386bd16e60a5403d8e41079600c2011c6cf0d4a4c4c00cc6a324024c0a002c019000a295c01182c8800b003c558800515dd001e6fa901f0065001600c8b73079200640038a290f361e640028aa9038e003c558801913161dbc8e3894712920e9c47687df07ee0b3415a80999f8638c2036c06d1006023c06c81791475023e0588f8280db202c0668f7705ae0d6200ecc471a0614d40b34007801e2ac400c83c9064a0014554898b003a023c5468be30ede))))) (q (q (q (ReplayFast.packedGroup 6 0x324a03ac16900b705ec0be8336809305f4320836f055205a2012c041004a04fa01cd0230091009601c8a91004a2a545718a52807300e452d82210c1900e601280411efa1db449f8945127a2f1c4798b2116e6303c5718cb9159e356431187c3057d00960128039031605048bd814a804b009452989830ede2f1c020839d1531009601c81fb2bee00e43b7893f17ae2dfc0fd8cb900ea554c012805a80eb1dbc49f875b0eba08e2012c7590c52189c03b802500ea0cca0fdc04112ee296452d8a63194216d43b780a90d9624fc4a2893d128e2c845b988ed0f1a3d841d4837c8073010401c813f8296007c09282eb028232e43119233028231440c181cb054614d42998095027e150c0fd88ff12aa0cbc3e18861057d0a8e3118889125e222c47f895511e20a543e19555057106061ff8cb113220b540c0423991e62dfc2a188891972314418c802912c6152a0cec16b1c9e08fc151829680f31dac4a28b21127a2dcc3e1893f19720a4c3ae8079026a0df203cc5d1176e06746fc40398072294c7178a910bfe260c3b5893f128a24f45908b7315ea32e43e182930eba04d403c40618a6e14e40304135875a3f7c3c6406180c200cc44b8135084a0c1a01cc0410071019e0af8e4f054500e60338ac5007208864c98372838b08fc2c08527069e1862033c03900ce1db449f8bc711e6303c1ce40d38c461f0c03cc7b706f9019e4d1862300b71dc449f85430ed624fc65c88f318a25554019816d199a0c640148ba316d500e62fc8a5b14c60a3c033855f00b62944210876b0702350c49f8945127a1ab436488f316422dcc57a91d700f2161411f803904861c646d08397038a45aa01cc11f128a2c842af8a370442345c01c84490dce293c2bb9215052200fa03cca51051e1dac4a28b210f6a24f457a8b73127e2dfc52d84211a86334c1558977143e074412180790eba458c1be85bf01a6364203cc76b127e23cc6ba8889100201e202dca5b14c6019c3b68239127a2dcc57a805b07020a6e2c085270abe298c2fc823f05361c647278799072e1b9c8b582631ac9016e147876d128a2c8449e8b730f86251c5e78a5b127e35642348977143e07441218c291f0e368402d8ce106f907165b58c9b055607121c0ca5b0ed624f45b989451642475c49f8d59051e25dc1ad9267022e2f743c587990f2e2dc42df82a902dd019e4bb8a5505e61dac5cd893f128a24f45bf8b2116e62c2caac806906fa1b2c0338bdc86ff1dbc49e8b0b16e601a408e4379842608ac06143738ede2f1c1ce436b86b62b821b3c41d0a9d0ace107816385660a5c0b1800c810b084c14b808901090d4e16a8f4285e7294c2988a5485270c4c666422f80f6025c170810f10760d4c117820683cb1d748998034816f33bc09940538316060c0a9813b05260bcc8f38b9b016e255c4aa88c5119e1fdc766903903ce1a5422b81e500a5002629a8533128a2c8449f88f30066082c44c816d168200220ffc6250d7207fc3204365843225da1afcbaf130d0d560eb8798869f53d414b40cfa292033a19ac3f71f1e0fca14fc29f06690d2626384c919c90cf60ae8296866b033c396432d8bf20e5a03cc75b06260c741b78078863f00d407b430d90d61b9c43b901686172124019407d862e01f2183c1fb16d50c16093800505470a8c0b185de8603156c832800485fb08fc8338212838b0774013404d927e24f44a3894910ee2dcc5e787df0fa20fc41f9804d25ce28d2026c79b0f322ef401682cd057a071c0e2804d14410b9e1f883f3037a0b9a17cca3514ee329455342f5800a3cec14b42ed957a16846c642e783860be206dc08f01b50b861e2840c810f25243ef8087064d0ace11b8212855f049c35442a382be0a4475480b2852308ac351423987b21c0c11c82a28503049cadb427997fa0034129821284db1bd415942638d46097c09380728197093c0654187830e1e62111c073042b057c14b41d9846e094410940eda5a203b487f4197824e084a0b9d00902e6259480e8677087611ec13684cf000905ce33b843b15a5050e70a8ace81bb115c09a40c58d020312065cdd5018702cc14b409d84a60944006406582c6094c14b4043818601040eb8179003e05cc0a5818300ca003c4c889571a123684021818e80cb1ab406e81d90592065c04e8065018e0d140aa821d055e032a04ec1790d5a03740ec86bd0592065c02081d7003e0db40b9814b03060e3c8f48525042a050c11184d7013a098c768878d01660c742df838d052e063c5df826190920b1413c41438082075c00f8179099a10cc00280b3028608a40078e50842b47a42928041003e09d41c0809d099a001204ec17909ae003c24c862b0b062642032c0dd03b20b240cb804103ae05e400f81730296060c13085bf044a019413a800f0c563b444c8803512aa0fec3fb809d0d361264002409d8706057c0598163042a05547678e1705024fbc19f8e77027201cc28c82510c31019602081d7003e060c1c2809d07164d4403280b307f600d476842618d5a03740ec82c9032e01041308291070a02741c5935100ca0abe0af80b300e6098c292843309ad0a4613a804103ae05e400f81730296060c14842618d5a07641648041032e075c0bc801f02e6052c0c18261043a0b0c13a8291801e18ac76889910f1a0c7418f895712aa0ea446287f7031e) (ReplayFast.packedGroup 6 0xc40488025010e038c4bd82a11471024600d85810a4e08fc6538091149e0f0c0538a5d018b181c44340a7949e006c3b6893d16e62bd40e283d5053502463b6893f178e2f5c5ae839c810f19c43678e8f1f9900c600d8025025a420c2bc90ff047e02140188213010e03b4044813d027e15da042c579047e0212043c6df030a1d02018c579047e1e94042401b803600c40c58057829616d400880430f1100c600d943301221c7c012801b0c6a00c43b7894711da24f45b9893f16fe009431a871f0b6a32845cf80a90f1a3d84156917b1b422c3c00a80cd073e200c2638fc30a8e153c0e392b880631dbc4a487df127a2dcc49f8bd714a6260c6228ae11c8e365c1d28031161e39042dc80cd073e200c16882ab038e490200dc0250036060c0a0801f00ae0a840d640578316007c04380ad025a05948258057011f010c57040578ce21b3c7e6824f087a015a043c003078625545f3808e8037009438f801b010e2af44d18a63149a0e943b6878d127e251449e85bb0b722f5c5908b0b15c21ab40538aa7018a2b2c950818f01962a2422982b71f76033411685c906523122065c43b0cde3ef42ad81f1018e3312062cae10d5a268c0b286350e3e1a2c011839f26261b9c3a58c191511029e49f8ae1127a2bd44a28b2117ae29341d289a30c6a412c5448313014e07f403181f3073e0adc1174087810e024652c898f06e5021e00d8b2b010e00943b68165127a2dcc048893d16e62f1c6148365017e004c49e8b73128a2c8431586f71322198c38c93a91c8e2dbc16a816e817f0e7452e409180461b9c38587970b86058a043cca7044229b200dc02502ca006c0438a6314b2295470586e70046499a043c01b0ede24fc012867100b6000c5708a770d5a032c6ea824f0166001427b823b04aa06dc062405b8ede2f1c10c839c80370594012867100b6298c3b5893d16e6006c0488c671f9a297200dca59149e329c00d8f2080b70094825853d0c6a1c7c02d8abd13462a243b58313074a465409a8c45128a1e2c15585b9164201ec043839f056e0b8202dc02502ca02fc02d8091a09610f421a805701a6412c21e843500ae19c47c98309012201ca02bc6710d9e07ec02b8dd50bbe056c073811480b719c43b7893d16e630a42e1805b042a1b7a02dcdd5049e19640f8805a81a71b7c048c15f05e9016e059855b0196031c1078411198900960208037003e050409281830c4600940a981d70626037c14a853710da34247c282c0804b00dc0a0805b004a007c0c185790289016e0208037024a016c0a08ae302e1016e01b805b0315023e7208183062a000c57283c31d0e21ac44084ed20520964047816680b700dc00f8125004a016c08581cb0282060c29e809112ae2574430886d0fbe32e49188e47013620240eb82d71b7e036a048c01f030602442e18067052d02467208d97241a043c65c92311c8e01ea030ce07255e25541678e0c80b7188c0a08183015a000c1cd88ff12aa1f0c8eb8e3f021e391c3c580398d960e2201bc04100c2296c0698ac10eda24fc0018a6f22ca25243ef893d16e62f5c4c980250a7a2b147df80010f2e2afc2e180370ac62b84362821302d2058c14b822b05b2016c059953303e2024201bcb790eda24f45b98797034245944a28b21124e264c6cb8e0b1c8e00dc77b809523ba0b5444e803881a7018452d836b171a1a2c030871f14b6264c5eb8c4515c2132407980a702f60aac1cf40618082034c030876d127e23cc607893d16e625145908f7d0902005c31187c31c8232e4723837c81a70184012853d0eda24fc4798c0f01a6298c55e80031c8e48c43868a7700ce001414b822b046e0694107800d04aa06dc5e880c4834b24fc0018a77074a0a2c1c683bb064d034e3b6893d16e62514590893f11e6188c0698a5900ea06767208109aaf20d2a069c71f01a61db449f8bd7075a1e34016820100b5034e3b6893f0c4623cc03a893d15ea2dcc4a28b2101a5020e368830480c301042fc80250a7a018412180831efa1db449f88f3181e04240168ace8213188c3b6893f197223cc35f8d3d08061e2a041c0610bf2009429e86230eda24fc4798bd7181e01d40418a6315c23114364836302d1020e38f8243005b1db449e8b73128a2c848eb893f1ab2188c479807512921f7c03c802d079a3154181833480f3188c3e191d70696020c1d4885b04f61e3203ac6cb0f160aa43204061834a17e4012853d0eda24fc4798bd7181e32e40308a4d04023cf403a4061834a1db449f8cb911e6303c5eb81090bf2009429e80610ac23564524820100eb01d462240618eda24fc65c88f3181e25243ef893d16e625145908003004a018403c8a39033a0e94450834a80f315e43c140619ab2188c3e191d70e3e32e429e81d104021e0c2c78e4d0696018441e8a2680c3188c03c80610525074665c8a3f1be631141be80cd04120b620d2c109004a3df414781a514aa15e417e8a630eda2514590893d16e6475c57a829b03a10696531876d128a2c8449e8b730f8628dc49f88f3202225dc6f9837d0e323152084c5f9004a14f4084835b26c61db4890893f12e60694523410986b6298c52e8a3724ce1db45788bd3021224fc49e8231045a23cc3fb8b73193625843c58b330f320dc425c422186221e320fdc74d24021a8a05fc30f0ede0d9405f413f8262)) (q (ReplayFast.packedGroup 6 0x47dc39983b680ab2b143b6893f11e6188c5d2836f072a268c02a8abc80b7016c5378993299201765bc876d174a24f44a4807f16e61f7c89f8991247613241cf405b804a188c3b6893f128a24f44a488f316422dcc3ef8c0f00ea475c02d805d14d24e6c5338da11be6047202dc76d127a2dcc31189451642475c49f88f300ea303c4a487df004a016c02ec07d00ba021c1a5807f8786315202eca9d072a0f0c450832c80b7000c29e876d127a2dcc311894516421f0c8eb893f11e601d460789490fbe251c5e78d59004a29a402d8df301ee0d2c44a83a90f1a16ec0bd82d902ee29b4acf8a21025e30d412482470c862c7402e40638006162c040404d834e1e2a012c04d061e018c5628a6f13260092031c30f009a018c54c8a770c460e5418d876d127e24f44a48c5511e621dc89d8af50fbe01d4648837506ee07b4763406380fe157c3b6893f128a24f44798b2116e6303c25e807d00c501fe187897b00b61db47c3802b127e251449e8c5516422dcc8b4834a80c70f4c18d8b7315ea3a1c89b8bbd019500965488b790eda2e9449e894918aa16f4012404d80fe1db449e8af50aba01fc3b6893f11e624f45b98945164201341878003118e1b9c61485c30af202342af959f0aa6104c06980630426065c832822b02a2020406a82110371034e51c8a6f1442475c01581010659032e8b582bc80ff090c026805b000615e42a984132b3e08fc3b6893f127a25244798b730fbe01fc3068c9b0d7e084c56781c520c901fe2fc855f072a3a1c4508ae507860fc427682cd0579018e1ad93630c7e5352026c04d0eda24fc4798c0f127a2bd44a28b2100c601fc55e860d149a34ec311831b246241e48088cbb162201ec275829c80ff1db449f88f3181e24f457a8b73128a2c8403f8203148901fe25e807d0406290a031c76d127e23cc607893d16e625145908a77147229b4537901103390136121805b00060e54187855f0eda2e9497e913f09920132003c2b5019a001a02dd3bf12f629dc537871f005900de19280038082000c0658037030605040e58171003e072437681d70626037c19c807f25ee0a1c3cc878d06f615041148179015a04840f8814b026606543d24037800600dc31a805b14c62b3c4d1876f074a0c4c4a2893d1292018c3c69195026a249c5908af50fbe459457083610d8a034c04a807b1c1220e4087820704661eac6d840d388120cec0bb807a8197000c00b80cb030605040e5817103921bb40eb80df06721e643c680c70a8204840a581331652000c0b886ed0316072c0a0815302760f8465f816112b6257480488ed0fbe04cc3928ae08197000c00b805b80b6000c38c8b7914bd027e04f90c1053d032602081c8818b1b5409381d904f102fe11f8197044502d62e18068813f1dcc4a38bcf128a211405f8047013e05d43c6817702f630d204fc93d16e6032402380b5013e01ec49e8b73128a2114136810f0f3247741a9409f8ede251c5e785d1013d02fe36382fb0f160aa475740b58d8a14343c484c52b0502be2de8366813f3fbc5db409180ca0764006408fa1060212043c5d107ae1e6a03ed0791c7e0d2a001c041000500c64cb8aa11506051c523402596e61f7c048913e80371dcc49e8af52b15000e01880250306050400f814b0006054c29880de800700940a080030036021c04740698fee0b9434a4025800600c400d85f9004a01a454c89a314c60e9404f8aa7069a0f6c3b78c450f1624fc4a2893d129216fc5908b0b0fbe02bc565862b044a063c84788db00fa115c3ee8ceb033e2d442ea40af8d5a18d438f868b03b209e4214839f024e08ac00682992476094c03983bb02ae030a04fc01b171a08fc5318c45052e019c5658bd714c609c41898541211d01a6018809f12ee294c0578a5505e61dbc49f893d12922dfc5b98b0b0fbe55640348b0f023a0e9c3c58719247502be04f80030036021c93386ea813f00c400d8025019602bc2fc86350e3e02fc3b683a5127e251449e894916fe2f5c5908b730fbe0d7c6288ae1188a2c3c45084c905762a841cf80b50f3e0b4408f809e817f17e44c18a8b15261dbc1d2893f128a24f45eb8b2116e62b846228b6f1be613240b4817b06620c5c18c8180815f006c065800306da00c4062876f0abe17e405740b5945e0e7c1558572815f24fc62889490fbe24f45b9894516421fdc5eb8bc718520e945708b0f114202bc1cb82bd017e1e5427284e90c562dbc0c780b50d3503162af85f9267e4e9454983a5018a29e43b68bd3128a24f44a48b2116e61f7c3da8b0f11420af2062c23f0a4e16041e480c48197000c00d80250d9e076421480650019029e293810c810f019c11f82968007000c00f8a6301c629da001c031003617e40438141029602b4001895511020e6c0c18c5105de0f0c57288a107e62ef4381809e810f021c018801b194e029c4bb8a53149e295417983c30ede31543c5893d12922dcc3ef83d524760dfa053c5f901c6329c9cd897b14d2299c3fd876f23aa2e6c3c5893f127a25245e385bf057e0aac1538bd716e61f7c168857303262c3c04f40878062009431a871f194e021c4bb8a53149e0f0c3b78c55174a24f44a4878b0b7a2dcc3ef8091a47626441cf40878062024404380e3194e25ec5328a6728ea29c48ea876f0f1618ac2de8bc70d7a2dc422882be810f) (ReplayFast.packedGroup 6 0x542fc83c90f321b9c02f82670f361e645de8703057a067c015405f84be02fa00ac037000a006c3b689490fbe24f457a8b73127e2dfc2af804b0c6a1c7c08f816501ae0f245de87990dce017c99f85a104ce09049b78da11942390492a8015073e01b4057405f8d9e021200dc00306ba006a025c05f00320014071804a80bf001400c800302ca120c02586cf01e6019c069808501c209742ef404b800619bc3178a1723d201cc0af80eb02aa489a002c05f01aa1db449f88f316fe042c0028ac5149a2a2454c8da110ce03b2002c10b00be012c002410b800a0426acf800281ab001402f8019014a1dbc49f80d5149a2a646d080e3005103d68f492b280532b14479835b15963a4429f862503fe096c89d802881ab0294025c0190096038c08b404b8ede24fc4798c0f127a0064071933706b64d8cae6853f06de330c31f80750b7e0eac04a400580be1c7c002876b127e25144a388f316fe211447680d1023e2b140258a4c800b000c00c80d50ed624fc49e88f316e64bf40a6841320ca084c00285c300ce30a474840d580be1c7c08f80d5158a293407a893f128a251c4798b7f108a23b4052804b957a48c44d1841915321e24880878d1b4200e401987e5116e012c31e81f502da230a06ac0a501a30344085835b19420bb2068c76b127e23cc607893d16e625145908a91151e39047c38108814b461c001405f80060064052959f01aa038c068805f27190346001801901c60d6cacf85f906ba090c068823f0b0a1e2c1c78101052e02242bb833f068204c410b87170a4a1862071c00300ce0014048812703a903560018019014a567c1ae804f0cfa16642938103092e112420583b501aa040474d80c3041a09bc11480e31bca2b12071c35b01c5040611f821281c74d8c33e804f0b32149c24b8413020611243b5893f11e618fc9c48b7081ab000c33e835d009e18142008073017e019c07180a681a300dc1ad878b0ed624fc08b817d128a2c844799363272a03549198cc300ea313c29f80271506077484740a58486047c0688101021a2a6455e80f5127e279c1d480a4821b042c01b835b0ed61e2c49f893d11e62bd408b83a9074e4d2c6fe83c9080a189466c836f004d042e00c80db01e7000c033810c81b71dac49e8b730032019c079838b1d0a0e1c1dd8bbf07ce1e6410281b30dce036a080c00306ba006487b838f23d2020c1ad878a81a3000c00c871f023e11a48c3810113462b1420c8a99157a03d449f893d128e2dfc57a88ed0f123684880878d022e1b2401c8095071e019c40688b703ca0e1c068912b0776070429885351ead036e115869f01b6098a080c003006e461c121871f02021dac49f893d11e62bd4085835b022e4d2c2df85bd1bfa3e1c1e48405004e3362085c0030032019c085810d851a15548f486d1055d042e001801900ce461c1ae80f31d0a0e1c5df83e7035208140d9822b0245040600191870486260c07bc02d152103ce0018019071e47a40418e2681db108447982330c462d946f2913b089a082a073c51b00050396001878b19ae330a071c251046a081206fc59d1511036e072800281af4bf400140d5981e38bc02440a5806e23cc6078b7f158a106402f8a990c4601d489d854f2aaa0292069c66f1c05033e04d8b56819714c41bf40c1800615e497e90ff01ae154a045c00305221a8c09386a5011601cc1db828301820d12045c29102b250ac0ae405d8d7e4092012c0030a4e1664241835d009e181424b84d50dc50066020801880472eac001401ba602000a00cc0192286006418780250c6a2de4539899b00b900660018025003600644d18a7715320c3c18d8af7149a2f64565876f0c560c6c1ca893f127a315443b908f15ea44fc1ba85331d8e063c0f082da803304b400c85f90abe008c00c830f004a1b3c5b0807d847e157c2fc88c718522ef4373870305221a9435182bd024e08dc0c6800d051209fc19e80728047009431a876d128a24f45908b731be2008c3158cb113221f0c2074023a9a629c44cb805c8033006c9bc802500360594187876d127a2dcc57a930b118e264435686e70046021c752807d0b6a1e346f080190d49021e60f80028047009400d81650eda24f45b988c70dce4c2c356830f13222bd433780231d4a01f42da878d02223782011c003004a18d45ec84830045021635286a302224c0c337920080471db49858947179e24f45b9894516421f440458a7114ce2c3c6d082ba8037000c01280232106567c042876f127a2bd417c80030046567c0129083010a1dbc49e8b730e3e021c5ec830f118e26449c09475003628ba043c0250c6a1dbc4a38bcf0fa224f45b98945114a021c045c3c300b9021e2fc8a39144229945348df3161e011c229899d0561008e0018025004629dc55e830f06361f6457b8a3504ae2932011c30f02ca009431a876d127a2dcc3cc86e7004651d4120805c81030e8c0674071887a01c436a8045000614ec32b821b025101fe1af898280fb196c88b405b9a0a047202ac003042608ac0938151251a1b4c7a8808a804b009402d89a3154e29dc5628623072a1db45d2893f128a24f44798b2116160dbc9e5913f192201d402a834d15320b742df8b51007200cc48d811905b5015602d876d14ee009402a8003127a2bd4acf82f880c7000cacf80630a4e162c02295f1216e))) (q (q (ReplayFast.packedGroup 6 0x1dac49f893d128e25245e388f316e623b43ef8c0f003a02fc11f80af050a05fc159810100160de200ec0050d0a120400b8007838e39041688bdb161e026400340098032038c00080050eda24fc4798c0f128e23b449e8b0b128a2c844228b7f003a00240138a99149a2b1451a8abd154e10649ad8b911b42188c0d592171752333c20d80b103dd002600c8067001202fc05792b280130004002876d127e23cc607894711da157c00e871f004e2a645268ac5146a2af420c91010c4633dc0e38ba91b4200243048d7509be02aa013c0d1003b0064000808300ce03b41c5958f01dd0006020802d048600a41ad9363006a1c7c00e80010eda50243c48cc307520e9c49f893d0b7a009c47981dd0a7e24ba01ac02926c60d6c01682430ede1e2449f893d11e62dfc5b98c0f0f16016c032817d0a7e01dc03a8cc300be3332014c02d000a00dc3b5893f128a24f44a488f316fe2c845b98af516161f7c607805d0d0a07dc0cd85312ab200ec2de810503be460c014878b074e025401981e908ae00d2014c0050d0a3e543c38df307920b9c014403b83361dac49f8b7f2ab214c44798c0f127a2dcc4a28b210f121e347ca8349055a37cc0d182b901964284014403780ba1db449f88f3181e251c476893d16e62514590802d0336006401b87890b6a0acc240828b047e00ec1bc4037800a1a140cd80191f2a02a461483c9090200dc6d085cd0b961e640e380290e421822032c0f71531017638f8019005a090c002806701c603cc3b5893f127a25244798b7f15ea1f7c60780db15322b1451a8419157a440431195551b421e340e38095012e0e3c0f2885b070e0d841dd8334805b0104016405b80b62b12016c02d0259012e020812c805b0104016804b00ca4d8c3b6893d16e6000402e85792186005a000cac1158a000455f4065805a1e2c1c7801905663a14145832b0d5600ec1358378809700c4025405d8eda24fc07c855280974d8c2af802d0a7a090c3b7893f127a1e244798b73181e012c306805b98ce2afa025c78b02fa23cc320807506de009c04d8fa303ba2222018c02b003100b6016871f0082363c7ca402d80820d6c121803115823e544cd802c8063006400280e301f6020c03380ed00e60e1c07583e48057020c03380ed1d0a0aca006c0d5027e04d2002c05d000a0034018401d95320004549400580560074084800d000a010402d81f70336087c035402b8056012a02fc1dd004d016e015800d000a2b3c4cd8aa30ed61e2c49f8945127a0e3c1d383a916422dcc0a08df306962b02015c00d0056016c018c76f127e2dfc03f80410062363c54c806b154d00c600680050ede24fc5bf807f12921f7c49e8b73159e2a54524929315464e9c6d08df3161e495408e402b80b600ac006801d000a4024094805f0d6200c4083819880bf00340028a4913362a8c0a38a8480b700ac356800d000a00640098123003604f409080f50cae031c209843328b61dac070893f128a47b45bf8b2101464adc2a5402b801a00740028041021207dc0cd8f95043e1dac298893f128a24f45908b730f3e36846f980290d8e016a014cac10d960df2006c019000a0074014802b0f160e3c2c28041047e003408082970362186c267815f024201cc09c805f0189012e646814080570064002801d00521ab4006c041036208fc2c28101052e019430d861702be132c27780ed024201cc006813900be09f408682c280530064002801d01521e24002801d008201740cd81b1047e00642c285bf0202019430d8617039e344426584ef01da01cc006827d070a4c6c16f876f127e24f45b9802b0096430c014861480970de402581948057004c0159262815301043568e79017e0a14057817e80bb042400e403780ba4d2a00ec01d000a1dbc49e8b7300823c0400b401d800a010400b876d1282006400e8037047a042c0028041002e1db449e8b731852170c1bc403781ae007400280190026050400d813d02420e3c07a878b0f1a1ab481286570d62516c2198dfd23da038200ec0d7000a157c0208017033612042da876b015224fc49e894712922dfc5b98af511da1f7c7b0811f07921e6401b801c80070644001403b8076000a036cbd9000500de01b806c82830efc001413f8312000a09ec483000504d60e9800282632b4c001412384ae000a07fc0ff000504862d9800282331ebc0014107820e000a08ac343000504463e2800281c30384001408d811a000a013c037004d04366d9800282170d1c00140fb849a000a07acd5b000503c68c7800281df06e400140eda3d2000a075c0f100050356077800281a70cfc00140c5868a000a057c3af000502161d8800280bf0874001404b8422000a015c2170005006e10d8002802b0834001401386ba000a002c04100260064002801b009600543b6893d15ea25145908a89149a268c1198149154e161411f802b15964a8415b8fbb089211342bb80fb06b20d5c1e3831e8057000c062806701ea02fa009c0151346012c5448019000a006c3b68a4d02922a9c1198abd128e23b449e8af5128a2c8401580d7153210646d087890f1a0e3c156805f1596004c95082b7044a3eec03d8391021e11340e6819f006a0d4202fc16500ce10a4042817f041e1a84102402b80061b3c36f83b102be03ac0aa90c6802b04b400c80050036157c3b6893d16e6) (ReplayFast.packedGroup 6 0xe3c1d38275006609840d7400b825a0004005801f002200740bc80430c56003c0a581d70f1200b408d400f8002007c0058011003a003c0bc8027035a4f741aa4011800202b40108001003e02b41e1839500161b3c03681ad0256509c119830d190d002e000801902a6002c1b681250c46007c015814b002205e4021800f002606b47c381372466005c00485bf0052025c428803500c1004e000801f024a0064015800b002205e4021800f005e054c0a585310c46004c09988591736009400a810e804b00040a58025022e00a600485bd0b7e01ea012c0011f0e049200ac2c50796027401440138002002c0158011008600640a981250296007c0078dab02c219f40bc802f0a4e004c0538103009e166407e802503ae0d54049825109fa102c3a8895d1b7a030c17887df037600541fa838f01a500be0008153029614c4311805280230004071801080570004004853d00160494311801f005617e407181790086003c0eb8789044e12ec7c3804c8057000400f800b0032054c015813306d2062a015c001024a042406a80a503160c040b0806705950066000802f000200640998031035a049400f81371f0e062c005836d0056000400481250c46007c0bc8043001e00dc17485cd0f1205f403085b9061500de000801f001e010c0bc81250c46045c00485bb0b72025c03d8851021e172c03040318002090c00c81330316071c00581250c461c7c0eb802b0002002400f81790086003c44389910f1205f41d3895512ba16e404b87f70fbe216c34b83f7058e0cd200cc001003200be00581250c46007c0eb802d800208fc07181790086003c014c99100d2255200cc0010316035c02b400b800200c4005802d00a206b400c80ad0042049400f802f029600a40ec85270b1647dc0468e4f216e1d1c031402d8002002c00c85f9015a049400f811f005900be00080ad03c60004004801f2466054c09b8f870b7e01ec01780358ba2173c087402d800206b409b83c3072a509c5f8886b10da1c0443b8883017635aa005c001015a0494311801f0016052c01681330062441c0a940318032000411f80ad0042007c1e18395052e053c89f8d6b0d5a21dc4aa807c805f000400481530c46007c743913f174a255c36586c90b7e233c0ed803320720c8c19080dc805b0004004800b0296007c05683c3072a0494311802d02a614c409580b903b617442e7887912ae44fc6d08375118e00e4169810e805b00040058019015a00842c2823f005a000411f8585015a07640808297011208ac2bb803f227e044c00a86ad0bbe022a016c5270cfa013c24b83b50425002e00c8109001604b2014c0010016054c29e85f9024a058401485c300aa1b9c1398ae4805300241e1839501b1002e2bc800a80330004056802100320042010c001008644fa00cc001003e062c09280190002002409980ad078604ac330913f174a220c43f84c90d9616ec4368b7300f60d84171401980020024056801f03160f0c1ca8125014a058491880d702a62f9c2298c13227e55e44aa87390eba1b2c0678fca802f00046dd81788013060c000c04100010016076808500e100063b6893d16e6002400090c3000200243b689451642249c49f87f700320db44d1944115962b3c0a187890f162c040f389db173a05f416784bb061500060968009000a005c0008019000f02fc05782850656109a002c12d0abe00243b689490fbe251c4768bcf127a2dcc5e38001003230a42e18005000e00841dd8b78800f049c36a828123da081425080b2800b0014518899b2526001c587802f072d00860768020801304b4004876d12921f7c4a38bcf128a2c8449f87f700020014014802d134628d4565862b1b4247bc89d802f00621be45b88e0909c6115413b869480630334087818f0f121e2c2de82a4805f00140de83c7005e00c41f9402d8abe1db44a487df128e23b45e7893d16e62f1c00080050fa200b41e48b0f000e0e5c450802f00630e3c0638002805b00146338a2e8053006400ec6cf08520aca004c12d003a1db449e8b7300122a641e4949280131db44a38bcf0002001400c808f2096009c0da8009146a293455e8a8903d6071c02381f1025e031c08a4009805200143b68947179e1f444a487df11da24f45b9894516422f1c00380088053464c55b4027803619c404380bd0dbe03ac078401d806204b2004ca23145d0006020800926c60d6c00080050ee224fc49e8b73003a4d8c1ad8ac5157e4e2405a8e06803b06d4072400b838a0bf2004c00500121a14000800b03ee1dac49f8945127a251c4a48bc711e62dfc49388a516e623b43ef8c0f004e066c2989559003a17e40148a4d158a3e545679011195e02046dc4029800a1a14000876b127e23cc607876b127e2dfcaac893d16e62c3c0148f870195009e004876b127e23cc60789490fbe251c476893d16e62f1c29e801d0bf2009c5628f950c461e2c0248788804f002400080050d0a002c0fb876b127a2dcc00c8df3127e23cc6078bc7128e23b44a487df003a024414582c50bf2267406680291ab23e1c0139557006500a63b5893d16e626744a487df128a249c5228ac11f7e0bfc5da809e804f17e429e89490fbe251c5e7893d16e62514590893f000a1a1400c8d591f0e15840b4807902d6070c62a817b077630d41c280df015e0112005c0090032)) (q (ReplayFast.packedGroup 4 0x1040008005802a000c0a58789227e16d4056818b000e04b2001c04100260004005800302f2005400281ad02e60584074818b003e075c5f48453003900160058001002605e416485168007002c0008013002a002400181ad037e0bfc119800502c204a4088806f01d60214078813503e2062c12588471969001600a843b1fce012a001c0010016002400a801b02460034008913f015a001400180d301d6044403890fd00e60994b0380e6802300040b0818b00820004009801f03ae1bb40c3400d8cee10ec09840098002002c00a86ad001206fc0088017001a001409481b50222093c08c40118082004c0058001035a0bfc00a801f03ae1bb4008803d124207e2004c6ad002a048c01180190082002c000800900260584099801f03ae1bb43cc895704d2007606081528033000400a86ad0036195c209802302c2048c099818b0082000400981c70a221b14363801f03ae1bb43cc895712b6257445188ed0fbe11e46c382451ef60bdc2dd8058802f0004005843b0b160b2407f808d008900460008013201204cc0d6843b03163f9c0a98cbf12b6257447687df00221e1c7844015801600040644013801600040b8400b8082002a008c001027602dc0c5400f80020024315814b06da007c0eb83550f123b444aa85bd0b7e0c743fb878b0d2e) (q (ReplayFast.packedGroup 2 0x24020800b0002000c00380150d5a0b2400d865728b61a8cadb84ff000e000ca2d8212800f001c006c0410016004c00081790dd218ac16480030296007c0eb802106aa1e2411380ad12ae16d424c818b0202003c3ae81da800f001c004c0410002004c0d68233003e075c37680a10d31001e00a80230d5a) (ReplayFast.packedGroup 0 0x340208001000a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466228 : (runProg 6 (evenMask 217) (s2466228,get4 s2466228 0) p2466228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h32 h44 h45 h51 h52 h58 h59 h61 h62 h64 h91 h105 h110 h122 h123 h125 h190
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u190 := negOk (f:=f) (i:=190) (fun eq => h190 ((endpointIff z 61 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466228 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3405,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z860,(R Z3997 u45 45),Z860,Z860⟩,(R u1 Z1649 1),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u7 Z297 7),Z3615,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1035,Z4106,Z1035,Z1035⟩,Z1837,(R Z2694 u115 115)⟩,⟨⟨(R u27 Z480 27),Z3787,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1186,Z2005,(R u51 Z2823 51)⟩,⟨⟨(R u70 Z664 70),Z3916,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1462,Z2254,Z3095⟩⟩,⟨⟨⟨Z35,Z3443,Z35,Z35⟩,⟨Z894,Z4018,Z894,Z894⟩,Z1707,(R Z2487 u110 110)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3653,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1067 6),Z4127,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1879,Z2742⟩,⟨⟨Z528,Z3826,Z528,Z528⟩,(R u57 Z1234 57),Z2048,Z2862⟩,⟨⟨(R u7 Z706 7),Z3934,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1492 32),Z2273,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3509,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z950 u91 91) u115 115),(R Z4039 u45 45),(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,Z1742,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u65 Z399 65),Z3707,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1103 70),Z4149,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1920 6),Z2765⟩,⟨⟨Z570,Z3860,Z570,Z570⟩,(R (R Z1318 u89 89) u122 122),Z2124,Z2899⟩,⟨⟨(R u32 Z749 32),Z3957,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u32 Z1537 32),(R Z2351 u45 45),(R (R Z3314 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3566,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z992,Z4060,Z992,Z992⟩,(R Z1795 u115 115),(R u51 Z2613 51)⟩,⟨⟨Z450,Z3754,Z450,Z450⟩,(R u71 Z1146 71),(R u7 Z1968 7),(R Z2803 u126 126)⟩,⟨⟨Z619,Z3896,Z619,Z619⟩,Z1417,Z2181,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u1 Z804 1),Z3977,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1581 u91 91) u96 96),Z2412,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3417,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z870,Z4001,Z870,Z870⟩,Z1661,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u71 Z303 71),Z3620,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1043,Z4112,Z1043,Z1043⟩,Z1841,(R Z2698 u115 115)⟩,⟨⟨(R u27 Z490 27),Z3801,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1202,Z2019,Z2835⟩,⟨⟨(R u70 Z676 70),Z3920,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1478 u125 125),Z2258,(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3465,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z898,(R Z4023 u45 45),Z898,Z898⟩,Z1718,(R u57 Z2497 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3660,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1074 6),(R Z4132 u45 45),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1886,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3830,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1275,Z2059,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u71 Z720 71),Z3941,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u62 (R u32 Z1497 32) 62),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3247⟩⟩,⟨⟨⟨Z162,Z3517,Z162,Z162⟩,⟨Z963,Z4044,Z963,Z963⟩,Z1746,Z2579⟩,⟨⟨Z424,Z3713,Z424,Z424⟩,⟨(R u7 Z1116 7),Z4159,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1925 6),(R u62 Z2770 62)⟩,⟨⟨Z577,Z3864,Z577,Z577⟩,(R u27 Z1333 27),(R (R Z2140 u44 44) u58 58),Z2904⟩,⟨⟨Z761,(R Z3961 u45 45),Z761,Z761⟩,(R u32 (R u27 Z1541 27) 32),Z2389,Z3319⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3572,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z998,Z4080,Z998,Z998⟩,Z1799,(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z457,Z3759,Z457,Z457⟩,(R u71 Z1153 71),(R u7 Z1976 7),(R u51 Z2807 51)⟩,⟨⟨(R Z628 u69 69),Z3900,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1424 u91 91) u96 96),(R (R Z2191 u44 44) u59 59),Z3052⟩,⟨⟨(R u65 Z821 65),Z3981,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1589 32),Z2419,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3427,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z876,Z4007,Z876,Z876⟩,(R (R Z1687 u105 105) u113 113),Z2470⟩,⟨⟨(R u71 Z311 71),Z3632,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1053 u69 69),Z4116,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1848,Z2707⟩,⟨⟨Z504,Z3808,Z504,Z504⟩,(R Z1215 u96 96),Z2028,Z2846⟩,⟨⟨(R u7 Z691 7),Z3924,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1482 32),Z2263,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3471,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u51 Z905 51),Z4028,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1724,(R u57 Z2505 57)⟩,⟨⟨(R u1 Z376 1),Z3668,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1089 70),(R Z4137 u45 45),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1900 u69 69),(R u62 Z2755 62)⟩,⟨⟨Z554,Z3835,Z554,Z554⟩,(R (R Z1292 u28 28) u58 58),(R u57 Z2067 57),Z2886⟩,⟨⟨(R u71 Z727 71),Z3945,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1513,(R (R Z2328 u105 105) u125 125),Z3257⟩⟩,⟨⟨⟨Z188,Z3524,Z188,Z188⟩,⟨(R (R Z977 u28 28) u52 52),Z4051,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,(R u51 Z1752 51),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z433,Z3721,Z433,Z433⟩,⟨(R u7 Z1124 7),Z4166,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u70 Z1944 70),Z2782⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3880,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R (R u27 Z1343 27) u28 28),Z2158,Z2908⟩,⟨⟨(R Z786 u96 96),Z3965,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u27 Z1546 27),Z2401,Z3324⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3578,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1002,Z4085,Z1002,Z1002⟩,(R (R Z1820 u44 44) u52 52),Z2686⟩,⟨⟨Z466,Z3775,Z466,Z466⟩,Z1163,(R u71 Z1993 71),(R u51 Z2813 51)⟩,⟨⟨(R u6 Z642 6),Z3904,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1430,(R Z2196 u59 59),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z845,Z3987,Z845,Z845⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2424,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3436,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z884,Z4013,Z884,Z884⟩,Z1698,(R Z2483 u110 110)⟩,⟨⟨Z315,Z3642,Z315,Z315⟩,⟨Z1057,Z4122,Z1057,Z1057⟩,Z1852,(R Z2725 u61 61)⟩,⟨⟨(R Z524 u91 91),Z3818,(R Z524 u91 91),(R Z524 u91 91)⟩,(R u57 Z1226 57),Z2040,(R Z2855 u115 115)⟩,⟨⟨(R u7 Z700 7),Z3930,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1487,Z2267,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3491,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u51 (R u27 Z916 27) 51),Z4034,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,Z1731,Z2548⟩,⟨⟨(R u1 Z383 1),Z3696,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1097 70),Z4143,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u6 Z1912 6),Z2760⟩,⟨⟨Z565,Z3841,Z565,Z565⟩,Z1307,(R u57 Z2080 57),Z2893⟩,⟨⟨Z735,Z3951,Z735,Z735⟩,(R (R Z1533 u96 96) u126 126),(R u62 Z2343 62),Z3298⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3547,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z985,Z4055,Z985,Z985⟩,(R u51 Z1763 51),(R Z2593 u122 122)⟩,⟨⟨Z442,Z3749,Z442,Z442⟩,(R u7 Z1130 7),Z1958,Z2791⟩,⟨⟨Z610,Z3884,Z610,Z610⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R Z2167 u105 105) u122 122),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z795 1),Z3971,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u27 Z1552 27),(R Z2408 u45 45),Z3333⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3593,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1025 u5 5),Z4102,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1825 u44 44) u52 52),Z2690⟩,⟨⟨Z473,Z3782,Z473,Z473⟩,(R u32 Z1174 32),(R u71 Z2000 71),(R u51 Z2818 51)⟩,⟨⟨(R u6 Z650 6),Z3908,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1452 u61 61),Z2250,(R u123 Z3085 123)⟩,⟨⟨Z852,Z3993,Z852,Z852⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2435,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3412,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z863,(R Z3998 u45 45),Z863,Z863⟩,(R u1 Z1650 1),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3616,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1037,Z4108,Z1037,Z1037⟩,Z1838,(R Z2695 u115 115)⟩,⟨⟨Z481,Z3789,Z481,Z481⟩,Z1190,Z2011,(R u51 Z2824 51)⟩,⟨⟨(R u70 Z667 70),Z3917,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1468,Z2255,Z3098⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3445,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z895,Z4020,Z895,Z895⟩,Z1710,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3654,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1069 6),Z4128,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1880,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z529,Z3827,Z529,Z529⟩,(R u57 Z1235 57),Z2049,Z2863⟩,⟨⟨Z709,Z3937,Z709,Z709⟩,(R u32 Z1493 32),Z2274,(R u123 Z3242 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3510,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z951,Z4040,Z951,Z951⟩,Z1743,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u65 Z405 65),Z3708,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1105,Z4150,Z1105,Z1105⟩,(R u6 Z1921 6),Z2766⟩,⟨⟨Z574,Z3861,Z574,Z574⟩,(R (R Z1319 u89 89) u122 122),Z2126,Z2900⟩,⟨⟨(R u32 Z751 32),Z3958,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1538 32),Z2382,(R (R Z3316 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3568,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z994,Z4062,Z994,Z994⟩,(R Z1796 u115 115),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨Z451,Z3756,Z451,Z451⟩,(R u71 Z1148 71),(R u7 Z1971 7),(R Z2804 u126 126)⟩,⟨⟨Z622,Z3897,Z622,Z622⟩,Z1421,Z2183,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R u1 Z806 1),Z3978,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1582 u91 91) u96 96),Z2414,Z3351⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3422,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z872,Z4002,Z872,Z872⟩,(R u65 Z1670 65),Z2466⟩,⟨⟨(R u71 Z308 71),Z3621,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1045,Z4113,Z1045,Z1045⟩,Z1842,Z2700⟩,⟨⟨(R u27 Z493 27),Z3803,(R u27 Z493 27),(R u27 Z493 27)⟩,(R Z1210 u96 96),Z2022,Z2836⟩,⟨⟨(R Z682 u110 110),(R Z3921 u45 45),(R Z682 u110 110),(R Z682 u110 110)⟩,(R (R Z1479 u89 89) u125 125),Z2260,(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3467,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u27 Z900 27),Z4024,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1720,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z368,Z3661,Z368,Z368⟩,⟨(R u6 Z1076 6),(R Z4133 u45 45),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1889,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3831,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1277,Z2060,(R Z2883 u64 64)⟩,⟨⟨(R u71 Z721 71),Z3942,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u62 Z1499 62),(R (R (R Z2325 u105 105) u110 110) u125 125),(R u123 Z3254 123)⟩⟩,⟨⟨⟨Z163,Z3519,Z163,Z163⟩,⟨(R (R Z973 u28 28) u52 52),Z4045,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1748,Z2580⟩,⟨⟨Z425,Z3716,Z425,Z425⟩,⟨(R u7 Z1118 7),Z4161,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u70 Z1935 70),(R u62 Z2771 62)⟩,⟨⟨Z578,Z3866,Z578,Z578⟩,(R u27 Z1334 27),(R (R Z2141 u44 44) u58 58),Z2905⟩,⟨⟨Z769,(R Z3962 u45 45),Z769,Z769⟩,(R u32 Z1543 32),Z2390,Z3320⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3574,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z999,(R Z4081 u45 45),Z999,Z999⟩,Z1800,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z459,Z3760,Z459,Z459⟩,(R u71 Z1155 71),(R u7 Z1977 7),Z2808⟩,⟨⟨Z633,Z3901,Z633,Z633⟩,(R (R Z1426 u91 91) u96 96),(R (R Z2193 u44 44) u59 59),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z824 65),Z3982,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1590 32),Z2420,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3432,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z878,Z4008,Z878,Z878⟩,Z1693,Z2471⟩,⟨⟨(R u71 Z312 71),Z3633,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1054 u69 69),Z4118,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1849,Z2713⟩,⟨⟨Z507,Z3811,Z507,Z507⟩,(R u57 (R u27 Z1220 27) 57),Z2033,Z2847⟩,⟨⟨(R u7 Z694 7),Z3925,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1483 32),Z2264,Z3211⟩⟩,⟨⟨⟨Z88,Z3472,Z88,Z88⟩,⟨(R u51 (R u27 Z907 27) 51),Z4029,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,Z1725,(R u57 Z2506 57)⟩,⟨⟨(R u1 Z377 1),Z3670,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1091 70),(R Z4139 u45 45),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1901 u69 69),Z2756⟩,⟨⟨Z562,Z3837,Z562,Z562⟩,(R (R Z1293 u28 28) u58 58),(R u57 Z2072 57),Z2890⟩,⟨⟨(R u71 Z729 71),Z3946,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1529 u96 96) u126 126),Z2340,(R Z3261 u125 125)⟩⟩,⟨⟨⟨Z189,Z3525,Z189,Z189⟩,⟨Z981,Z4052,Z981,Z981⟩,(R u51 Z1754 51),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z434,Z3722,Z434,Z434⟩,(R u7 Z1126 7),(R u70 Z1947 70),Z2783⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3881,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R (R (R Z2164 u105 105) u110 110) u122 122),Z2909⟩,⟨⟨(R Z789 u96 96),Z3966,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u27 Z1547 27),(R Z2404 u45 45),Z3327⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3579,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1003,Z4086,Z1003,Z1003⟩,(R Z1821 u44 44),Z2687⟩,⟨⟨Z468,Z3776,Z468,Z468⟩,Z1167,(R u71 Z1994 71),Z2814⟩,⟨⟨(R u6 Z644 6),Z3905,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1449,(R u123 Z2202 123),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z847,Z3988,Z847,Z847⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2430,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3437,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z886,Z4014,Z886,Z886⟩,Z1701,(R Z2484 u110 110)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3644,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1060 6),(R Z4123 u45 45),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1864,(R Z2726 u61 61)⟩,⟨⟨(R Z525 u91 91),Z3820,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u57 (R u27 Z1229 27) 57),Z2042,(R Z2857 u115 115)⟩,⟨⟨(R u7 Z701 7),Z3931,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u62 Z1488 62),Z2268,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3495,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z925,Z4036,Z925,Z925⟩,Z1733,Z2551⟩,⟨⟨(R u1 Z386 1),Z3697,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1099 70),Z4144,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u6 Z1914 6),(R u62 Z2761 62)⟩,⟨⟨Z567,Z3854,Z567,Z567⟩,Z1309,(R Z2086 u45 45),Z2896⟩,⟨⟨Z739,Z3952,Z739,Z739⟩,Z1534,(R u62 Z2345 62),Z3307⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3550,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z986,Z4056,Z986,Z986⟩,Z1768,(R u51 Z2606 51)⟩,⟨⟨Z443,Z3750,Z443,Z443⟩,(R u71 Z1139 71),(R u7 Z1962 7),Z2792⟩,⟨⟨Z612,Z3885,Z612,Z612⟩,(R (R u27 Z1348 27) u59 59),(R (R (R Z2168 u105 105) u110 110) u122 122),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z798 1),Z3972,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u27 Z1553 27),Z2409,Z3335⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3596,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1027 u5 5),Z4103,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1828,Z2691⟩,⟨⟨Z474,Z3783,Z474,Z474⟩,Z1176,(R u71 Z2002 71),(R u51 Z2819 51)⟩,⟨⟨(R u6 Z651 6),Z3911,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1453 u61 61),Z2251,(R u123 Z3086 123)⟩,⟨⟨Z854,Z3994,Z854,Z854⟩,Z1640,Z2437,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3413,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z866,Z3999,Z866,Z866⟩,(R u1 Z1653 1),(R Z2459 u64 64)⟩,⟨⟨(R u71 Z301 71),Z3617,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1039,Z4109,Z1039,Z1039⟩,Z1839,(R Z2696 u115 115)⟩,⟨⟨(R u27 Z484 27),Z3791,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1193,Z2016,Z2830⟩,⟨⟨(R u70 Z670 70),Z3918,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1476 u89 89) u125 125),Z2256,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3446,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z896,Z4021,Z896,Z896⟩,Z1715,(R u57 Z2493 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3656,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1071 6),Z4129,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1883,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z532,Z3828,Z532,Z532⟩,Z1269,Z2051,Z2875⟩,⟨⟨(R u71 Z714 71),Z3938,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u62 (R u32 Z1494 32) 62),Z2275,(R u123 Z3243 123)⟩⟩,⟨⟨⟨Z141,Z3512,Z141,Z141⟩,⟨Z952,Z4041,Z952,Z952⟩,Z1744,(R Z2566 u58 58)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3710,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1110,Z4152,Z1110,Z1110⟩,(R u6 Z1923 6),(R u62 Z2767 62)⟩,⟨⟨Z575,Z3862,Z575,Z575⟩,(R (R Z1320 u89 89) u122 122),Z2135,Z2902⟩,⟨⟨(R u32 Z755 32),Z3959,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 (R u27 Z1539 27) 32),Z2387,Z3317⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3569,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z995,Z4078,Z995,Z995⟩,(R Z1797 u115 115),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z453,Z3757,Z453,Z453⟩,(R u71 Z1150 71),(R u7 Z1973 7),(R Z2805 u126 126)⟩,⟨⟨Z625,Z3898,Z625,Z625⟩,(R (R Z1422 u91 91) u96 96),Z2185,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u1 Z809 1),Z3979,(R u1 Z809 1),(R u1 Z809 1)⟩,(R (R Z1583 u91 91) u96 96),Z2416,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3424,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,Z4005,Z873,Z873⟩,(R u65 Z1673 65),Z2467⟩,⟨⟨(R u71 Z309 71),Z3623,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1048,(R Z4114 u45 45),Z1048,Z1048⟩,Z1846,Z2701⟩,⟨⟨Z496,Z3805,Z496,Z496⟩,(R Z1213 u96 96),Z2023,Z2840⟩,⟨⟨Z686,(R Z3922 u45 45),Z686,Z686⟩,(R (R Z1480 u89 89) u125 125),Z2261,(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3469,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u51 Z902 51),Z4025,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1721,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u1 Z370 1),Z3663,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1077 6),(R Z4135 u45 45),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1892,Z2753⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3832,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1286,Z2061,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u71 Z723 71),Z3943,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u62 Z1500 62),(R (R Z2326 u110 110) u125 125),(R u123 Z3255 123)⟩⟩,⟨⟨⟨Z164,Z3521,Z164,Z164⟩,⟨(R (R Z975 u28 28) u52 52),Z4047,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,(R u51 Z1749 51),Z2583⟩,⟨⟨Z428,Z3718,Z428,Z428⟩,⟨(R u7 Z1120 7),Z4162,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u70 Z1938 70),Z2776⟩,⟨⟨Z579,Z3868,Z579,Z579⟩,(R u27 Z1336 27),(R Z2142 u58 58),Z2906⟩,⟨⟨Z772,Z3963,Z772,Z772⟩,(R u32 Z1544 32),Z2392,Z3321⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3575,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1000,Z4082,Z1000,Z1000⟩,Z1803,Z2684⟩,⟨⟨Z460,Z3762,Z460,Z460⟩,(R u71 Z1156 71),(R u7 Z1978 7),(R u51 Z2811 51)⟩,⟨⟨(R u6 Z635 6),Z3902,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1428,(R (R Z2194 u44 44) u59 59),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z830 65),Z3983,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1595 32),Z2421,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3433,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z880,Z4009,Z880,Z880⟩,Z1695,Z2481⟩,⟨⟨(R u71 Z313 71),Z3635,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1055 u69 69),Z4119,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1850,(R Z2721 u61 61)⟩,⟨⟨Z513,Z3816,Z513,Z513⟩,(R u57 Z1223 57),Z2034,(R Z2853 u115 115)⟩,⟨⟨(R u7 Z695 7),Z3926,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u62 (R u32 Z1485 32) 62),Z2265,Z3231⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3488,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u51 Z911 51),Z4031,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1727,Z2541⟩,⟨⟨(R u1 Z379 1),Z3689,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1093 70),Z4140,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1905,(R u62 Z2758 62)⟩,⟨⟨Z563,Z3839,Z563,Z563⟩,(R Z1294 u58 58),(R u57 Z2074 57),Z2891⟩,⟨⟨(R u71 Z730 71),Z3947,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1530 u96 96) u126 126),(R u62 Z2341 62),Z3295⟩⟩,⟨⟨⟨Z190,Z3545,Z190,Z190⟩,⟨Z982,Z4053,Z982,Z982⟩,(R u51 Z1758 51),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z437,Z3724,Z437,Z437⟩,(R u7 Z1127 7),(R u70 Z1950 70),Z2785⟩,⟨⟨(R (R Z605 u5 5) u45 45),Z3882,(R (R Z605 u5 5) u45 45),(R (R Z605 u5 5) u45 45)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R (R Z2165 u105 105) u110 110),Z2910⟩,⟨⟨(R Z790 u96 96),Z3969,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1549,(R Z2406 u45 45),Z3328⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3589,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1004,Z4087,Z1004,Z1004⟩,(R (R Z1823 u44 44) u52 52),Z2688⟩,⟨⟨Z469,Z3778,Z469,Z469⟩,(R u32 Z1168 32),(R u71 Z1997 71),Z2815⟩,⟨⟨(R u6 Z647 6),Z3906,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1450 u61 61),(R u123 Z2215 123),(R u123 Z3083 123)⟩,⟨⟨Z849,Z3991,Z849,Z849⟩,(R (R u32 Z1611 32) u64 64),Z2433,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3439,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z889,Z4015,Z889,Z889⟩,Z1704,(R Z2485 u110 110)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3645,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1063 6),Z4124,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1874 u5 5) u45 45),Z2729⟩,⟨⟨(R Z526 u91 91),Z3821,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u57 (R u27 Z1231 27) 57),Z2043,(R Z2858 u115 115)⟩,⟨⟨(R u7 Z703 7),Z3932,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u62 Z1490 62),Z2269,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3496,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z948 u91 91) u115 115),Z4037,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,Z1736,Z2560⟩,⟨⟨Z391,Z3701,Z391,Z391⟩,⟨(R u70 Z1100 70),Z4146,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1915 6),(R u62 Z2762 62)⟩,⟨⟨Z568,Z3858,Z568,Z568⟩,Z1312,Z2117,Z2897⟩,⟨⟨(R u32 Z745 32),Z3955,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 (R u27 Z1535 27) 32),(R u62 Z2346 62),(R (R Z3312 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3563,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z987,Z4058,Z987,Z987⟩,Z1773,(R u51 Z2607 51)⟩,⟨⟨Z446,Z3752,Z446,Z446⟩,(R u71 Z1142 71),(R u7 Z1965 7),(R Z2800 u126 126)⟩,⟨⟨Z613,Z3886,Z613,Z613⟩,Z1415,(R (R Z2169 u110 110) u122 122),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z800 1),Z3973,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1575,Z2410,Z3337⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3613,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1032,(R Z4104 u45 45),Z1032,Z1032⟩,Z1831,Z2692⟩,⟨⟨(R u27 Z477 27),Z3784,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u32 Z1178 32),(R u71 Z2003 71),Z2820⟩,⟨⟨(R u6 Z653 6),Z3912,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1454 u61 61),Z2252,(R u123 Z3087 123)⟩,⟨⟨Z856,Z3995,Z856,Z856⟩,(R u1 Z1644 1),Z2439,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3415,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z868,Z4000,Z868,Z868⟩,(R u1 Z1655 1),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u71 Z302 71),Z3619,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1041,Z4110,Z1041,Z1041⟩,Z1840,(R Z2697 u115 115)⟩,⟨⟨Z487,Z3792,Z487,Z487⟩,Z1196,Z2017,Z2834⟩,⟨⟨(R u70 Z673 70),Z3919,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1477 u89 89) u125 125),Z2257,(R u62 Z3178 62)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3462,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z897,Z4022,Z897,Z897⟩,Z1716,(R u57 Z2496 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3658,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1073 6),Z4131,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1884,(R Z2750 u125 125)⟩,⟨⟨(R Z549 u44 44),Z3829,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1274,Z2054,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u71 Z717 71),Z3940,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u62 (R u32 Z1496 32) 62),Z2317,(R u123 Z3244 123)⟩⟩,⟨⟨⟨Z161,Z3515,Z161,Z161⟩,⟨Z957,Z4043,Z957,Z957⟩,Z1745,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z421,Z3712,Z421,Z421⟩,⟨(R u7 Z1113 7),Z4158,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u6 Z1924 6),(R u62 Z2768 62)⟩,⟨⟨Z576,Z3863,Z576,Z576⟩,(R Z1321 u122 122),(R (R Z2138 u44 44) u58 58),Z2903⟩,⟨⟨(R u32 Z758 32),Z3960,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 (R u27 Z1540 27) 32),Z2388,Z3318⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3570,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z997,Z4079,Z997,Z997⟩,(R Z1798 u115 115),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨Z454,Z3758,Z454,Z454⟩,(R u71 Z1152 71),(R u7 Z1974 7),Z2806⟩,⟨⟨(R Z627 u69 69),Z3899,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1423 u91 91) u96 96),Z2188,(R u123 (R (R Z3050 u91 91) u115 115) 123)⟩,⟨⟨(R u1 Z811 1),Z3980,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1585 u91 91) u96 96),Z2418,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3425,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z875,Z4006,Z875,Z875⟩,(R u65 Z1679 65),Z2469⟩,⟨⟨(R u71 Z310 71),Z3629,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1051 u69 69),Z4115,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1847,Z2704⟩,⟨⟨Z501,Z3806,Z501,Z501⟩,(R Z1214 u96 96),Z2025,Z2841⟩,⟨⟨(R u7 Z688 7),Z3923,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1481,Z2262,(R (R u62 (R (R Z3183 u58 58) u61 61) 62) u190 190)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3470,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z903 27),Z4027,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1722,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u1 Z373 1),Z3665,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1086 70),(R Z4136 u45 45),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1895,Z2754⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3833,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R (R Z1291 u28 28) u58 58),Z2062,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u71 Z726 71),Z3944,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1512,(R (R (R Z2327 u105 105) u110 110) u125 125),(R u123 Z3256 123)⟩⟩,⟨⟨⟨Z187,Z3522,Z187,Z187⟩,⟨(R (R Z976 u28 28) u52 52),Z4049,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1751,Z2586⟩,⟨⟨Z431,Z3719,Z431,Z431⟩,⟨(R u7 Z1122 7),Z4164,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1941 70),Z2780⟩,⟨⟨Z580,Z3875,Z580,Z580⟩,(R u27 Z1339 27),(R (R Z2143 u44 44) u58 58),Z2907⟩,⟨⟨Z778,Z3964,Z778,Z778⟩,(R u27 Z1545 27),Z2399,Z3323⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3577,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1001,Z4083,Z1001,Z1001⟩,Z1806,Z2685⟩,⟨⟨Z463,Z3763,Z463,Z463⟩,Z1158,(R u71 Z1988 71),(R u51 Z2812 51)⟩,⟨⟨(R u6 Z641 6),Z3903,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1429,(R (R Z2195 u44 44) u59 59),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3984,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u32 Z1601 32),Z2422,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3434,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,Z4010,Z882,Z882⟩,Z1696,(R Z2482 u110 110)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3641,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1056 u69 69),Z4120,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1851,(R Z2722 u61 61)⟩,⟨⟨(R Z521 u91 91),Z3817,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u57 Z1225 57),Z2035,(R Z2854 u115 115)⟩,⟨⟨(R u7 Z697 7),Z3929,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1486,Z2266,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3489,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u51 (R u27 Z913 27) 51),Z4032,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,Z1730,Z2547⟩,⟨⟨(R u1 Z382 1),Z3690,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1095 70),Z4142,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u6 Z1909 6),Z2759⟩,⟨⟨Z564,Z3840,Z564,Z564⟩,(R (R Z1295 u28 28) u58 58),(R u57 Z2078 57),Z2892⟩,⟨⟨(R u71 Z732 71),Z3948,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1531 u96 96) u126 126),Z2342,Z3296⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3546,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z984,(R Z4054 u45 45),Z984,Z984⟩,(R u51 Z1760 51),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z440,Z3746,Z440,Z440⟩,(R u7 Z1129 7),(R Z1952 u110 110),Z2786⟩,⟨⟨Z609,Z3883,Z609,Z609⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R (R Z2166 u105 105) u110 110) u122 122),Z2911⟩,⟨⟨Z792,Z3970,Z792,Z792⟩,Z1550,Z2407,Z3331⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3591,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1022,Z4089,Z1022,Z1022⟩,(R (R Z1824 u44 44) u52 52),Z2689⟩,⟨⟨Z472,Z3780,Z472,Z472⟩,(R u32 Z1172 32),(R u71 Z1999 71),(R u51 Z2817 51)⟩,⟨⟨(R u6 Z648 6),Z3907,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1451 u61 61),(R Z2218 u105 105),(R u123 Z3084 123)⟩,⟨⟨Z850,Z3992,Z850,Z850⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2434,Z3384⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3441,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z892,Z4016,Z892,Z892⟩,Z1705,Z2486⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3652,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1065 6),Z4125,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R (R Z1876 u5 5) u45 45),Z2736⟩,⟨⟨Z527,Z3823,Z527,Z527⟩,(R u57 (R u27 Z1232 27) 57),Z2045,Z2859⟩,⟨⟨(R u7 Z704 7),Z3933,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u62 Z1491 62),Z2270,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3508,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z949 u91 91) u115 115),Z4038,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,Z1741,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u65 Z396 65),Z3703,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1102 70),Z4148,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1918 6),(R u62 Z2764 62)⟩,⟨⟨Z569,Z3859,Z569,Z569⟩,(R (R Z1317 u89 89) u122 122),Z2122,Z2898⟩,⟨⟨Z746,Z3956,Z746,Z746⟩,(R u32 Z1536 32),(R u62 Z2348 62),(R (R Z3313 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3564,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z988,Z4059,Z988,Z988⟩,Z1774,(R u51 Z2610 51)⟩,⟨⟨Z448,Z3753,Z448,Z448⟩,(R u71 Z1144 71),(R u7 Z1967 7),(R Z2801 u126 126)⟩,⟨⟨Z616,Z3895,Z616,Z616⟩,Z1416,Z2170,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u1 Z802 1),Z3974,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1576,Z2411,Z3339⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3614,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1034,Z4105,Z1034,Z1034⟩,Z1836,Z2693⟩,⟨⟨Z478,Z3786,Z478,Z478⟩,(R u32 Z1181 32),(R u71 Z2004 71),Z2821⟩,⟨⟨(R u70 Z661 70),Z3915,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1457,Z2253,(R u123 Z3088 123)⟩,⟨⟨Z858,Z3996,Z858,Z858⟩,(R u1 Z1647 1),Z2450,Z3390⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466228 ok2466228)
