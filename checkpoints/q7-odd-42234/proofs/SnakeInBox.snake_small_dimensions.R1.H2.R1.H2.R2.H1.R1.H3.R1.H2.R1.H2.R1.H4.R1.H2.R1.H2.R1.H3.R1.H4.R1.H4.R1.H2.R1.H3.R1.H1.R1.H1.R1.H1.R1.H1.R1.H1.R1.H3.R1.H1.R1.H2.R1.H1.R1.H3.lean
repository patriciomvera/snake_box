import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2473539 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3522875) (lf 155653) (lf 155653)) (node (lf 6912598055) (lf 16912449608) (lf 6912598055) (lf 6912598055)) (lf 1017924579749298371) (lf 135805726941383)) (node (node (lf 1433745) (lf 3441003) (lf 1433745) (lf 1433745)) (lf 15906218149) (lf 1679437) (lf 132507057873069)) (node (node (lf 5838675991) (lf 14362386518) (lf 5838675991) (lf 5838675991)) (lf 11363464594523139899412) (lf 1531274456545656852) (lf 1085497268139327664)) (node (node (lf 4228112411) (lf 15435874321) (lf 4228112411) (lf 4228112411)) (lf 68723570860077) (lf 122060287901856) (lf 3178765))) (node (node (node (lf 873787397950718084) (lf 3490121) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15637815461) (lf 15302606948) (lf 15637815461) (lf 15637815461)) (lf 125908377247941) (lf 16175145189)) (node (node (lf 1450129) (lf 3359091) (lf 1450129) (lf 1450129)) (lf 11879702695) (lf 15906513101) (lf 9298240007368015970476)) (node (node (lf 88520954929301) (lf 1105937) (lf 88520954929301) (lf 88520954929301)) (lf 3422871575) (lf 12617996332616565440534) (lf 25233924152)) (node (node (lf 1297054836638056464) (lf 14630977560) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 139101174472885) (lf 15504023779) (lf 3178773))) (node (node (node (lf 1237127) (lf 3539285) (lf 1237127) (lf 1237127)) (node (lf 10994736881380318609451) (lf 136355146301546) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 118211393151171) (lf 131407546245291)) (node (node (lf 801725406134829203) (lf 3375485) (lf 801725406134829203) (lf 801725406134829203)) (lf 12953460911) (lf 14966989007) (lf 110620845065368920025317422)) (node (node (lf 102815008792731) (lf 1785863) (lf 102815008792731) (lf 102815008792731)) (lf 16711622837) (lf 16711885013) (lf 208915598639164)) (node (node (lf 2886000675) (lf 131953475846196) (lf 2886000675) (lf 2886000675)) (lf 516127) (lf 1603336999258325028) (lf 3178789))) (node (node (node (lf 1286289) (lf 3514795) (lf 1286289) (lf 1286289)) (lf 4094009387) (lf 1663051) (lf 59930565189709)) (node (node (lf 99516339626131) (lf 1187845) (lf 99516339626131) (lf 99516339626131)) (lf 3959840803) (lf 16174948557) (lf 1657386792662171696)) (node (node (lf 6241394717) (lf 12080021521) (lf 6241394717) (lf 6241394717)) (lf 103916399648939) (lf 1826911) (lf 3219847)) (node (node (lf 55528894275619) (lf 14362869846) (lf 55528894275619) (lf 55528894275619)) (lf 869299194036617376) (lf 1892455) (lf 3309873)))) (node (node (node (node (lf 548883) (lf 3350935) (lf 548883) (lf 548883)) (node (lf 15503581351) (lf 126458065109076) (lf 15503581351) (lf 15503581351)) (lf 55530505150531) (lf 9076870068535266394278)) (node (node (lf 1695879) (lf 3244397) (lf 1695879) (lf 1695879)) (lf 3288719403) (lf 7315497035) (lf 139104127639757)) (node (node (lf 118207768879251) (lf 15301910628) (lf 118207768879251) (lf 118207768879251)) (lf 99517816152213) (lf 14497259668) (lf 203416228479026)) (node (node (lf 6375858207) (lf 16107044881) (lf 6375858207) (lf 6375858207)) (lf 11658617006051033448476) (lf 14497218720) (lf 3293453))) (node (node (node (lf 303109) (lf 3244363) (lf 303109) (lf 303109)) (node (lf 828759099600830600) (lf 16644784248) (lf 828759099600830600) (lf 828759099600830600)) (lf 8412670172895966150788) (lf 1925227)) (node (node (lf 1812111379) (lf 3506547) (lf 1812111379) (lf 1812111379)) (lf 12819226795) (lf 5436465227) (lf 62129856929895)) (node (node (lf 101715631349909) (lf 12080021511) (lf 101715631349909) (lf 101715631349909)) (lf 1396146674166186006) (lf 122609976533143) (lf 136905775456441)) (node (node (lf 10805829785) (lf 131951596797976) (lf 10805829785) (lf 10805829785)) (lf 139100905971869) (lf 15772475619) (lf 3227927))) (node (node (node (lf 9739988966106397196292) (lf 3473751) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129204227498147) (lf 138555109113976) (lf 129204227498147) (lf 129204227498147)) (lf 963883583311200390) (lf 131407411962027)) (node (node (lf 29139004465171) (lf 3473789) (lf 29139004465171) (lf 29139004465171)) (lf 16174686381) (lf 16040714443) (lf 132507192058063)) (node (node (lf 120409073885339) (lf 15435874311) (lf 120409073885339) (lf 120409073885339)) (lf 136902151184537) (lf 1117012018962530456) (lf 2072764)) (node (node (lf 87650737709102135901454371) (lf 12482838586) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 105565935583390) (lf 128108474425541) (lf 3162407))) (node (node (node (lf 1679493) (lf 3424613) (lf 1679493) (lf 1679493)) (lf 7315267629) (lf 120410416455883) (lf 68727060930661)) (node (node (lf 117108525703317) (lf 10201636888) (lf 117108525703317) (lf 117108525703317)) (lf 12148170899) (lf 5704933395) (lf 132507192107217)) (node (node (lf 10805813403) (lf 1572881) (lf 10805813403) (lf 10805813403)) (lf 105015911276699) (lf 14967070935) (lf 3318163)) (node (node (lf 11611185315) (lf 15705047146) (lf 11611185315) (lf 11611185315)) (lf 5033730115) (lf 1612349146651181094) (lf 3473717)))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 1335429) (lf 1335429)) (node (lf 12416508069) (lf 138552693194836) (lf 12416508069) (lf 12416508069)) (lf 55531042054213) (lf 9076870067985174806694)) (node (node (lf 927837191354318982) (lf 3285391) (lf 927837191354318982) (lf 927837191354318982)) (lf 3154468903) (lf 6241755205) (lf 132507057823917)) (node (node (lf 963857191877664902) (lf 15704563818) (lf 963857191877664902) (lf 963857191877664902)) (lf 828761849185206420) (lf 1761367) (lf 16510632114)) (node (node (lf 10671579287) (lf 16912449553) (lf 10671579287) (lf 10671579287)) (lf 139101174472891) (lf 6778806339) (lf 3244303))) (node (node (node (lf 1351813) (lf 3178833) (lf 1351813) (lf 1351813)) (node (lf 1044936280432230536) (lf 131956697071716) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 56629748359235) (lf 61030076801067)) (node (node (lf 5570256915) (lf 3408249) (lf 5570256915) (lf 5570256915)) (lf 16040583343) (lf 5302214727) (lf 62129856897071)) (node (node (lf 7969822190145161576596) (lf 1572871) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3825639449) (lf 1108004270018969750) (lf 136905708339384)) (node (node (lf 12953329821) (lf 12886376500) (lf 12953329821) (lf 12953329821)) (lf 9298023808194401632412) (lf 15772442787) (lf 3522841))) (node (node (node (lf 368657) (lf 3195229) (lf 368657) (lf 368657)) (lf 129205167055019) (lf 44535120453701) (lf 1071986469458493610)) (node (node (lf 46731190542357) (lf 3383707) (lf 46731190542357) (lf 46731190542357)) (lf 1466419) (lf 8781650092566125297862) (lf 1080995317913796814)) (node (node (lf 120409073868947) (lf 16107044871) (lf 120409073868947) (lf 120409073868947)) (lf 34638710399019) (lf 122060489179290) (lf 7449862207)) (node (node (lf 15235063971) (lf 125356808634426) (lf 15235063971) (lf 15235063971)) (lf 106115691389089) (lf 130307766132901) (lf 3162411))) (node (node (node (lf 918828892453732484) (lf 3359079) (lf 918828892453732484) (lf 918828892453732484)) (lf 11879686315) (lf 129207314784459) (lf 68727060930605)) (node (node (lf 7822122132367603810436) (lf 12483338298) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1482805) (lf 51132995625029) (lf 132507191877809)) (node (node (lf 12684894365) (lf 14227767313) (lf 12684894365) (lf 12684894365)) (lf 855787295844221082) (lf 14967038111) (lf 3449251)) (node (node (lf 125906229436579) (lf 14227767368) (lf 125906229436579) (lf 125906229436579)) (lf 5570617411) (lf 13208364209366475784230) (lf 3408183)))) (node (node (node (node (lf 1597575) (lf 3342663) (lf 1597575) (lf 1597575)) (node (lf 15637815463) (lf 128657222615126) (lf 15637815463) (lf 15637815463)) (lf 97926681115943859833552900) (lf 136905372803303)) (node (node (lf 401425) (lf 3441009) (lf 401425) (lf 401425)) (lf 7449468967) (lf 14027432139) (lf 139104127590573)) (node (node (lf 10330428900450345598996) (lf 16644087928) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 4228325399) (lf 1540282755446358086) (lf 136356019618006)) (node (node (lf 14966579351) (lf 12886147096) (lf 14966579351) (lf 14966579351)) (lf 139100906021037) (lf 6913024035) (lf 3358995))) (node (node (node (lf 188423) (lf 3391829) (lf 188423) (lf 188423)) (node (lf 58827831894059) (lf 131956831289446) (lf 58827831894059) (lf 58827831894059)) (lf 56630687883331) (lf 13355929156955920744490)) (node (node (lf 12013707411) (lf 3506553) (lf 12013707411) (lf 12013707411)) (lf 1369155862660481040) (lf 7449731143) (lf 7449960527)) (node (node (lf 32437673631771) (lf 14227767303) (lf 32437673631771) (lf 32437673631771)) (lf 12953526453) (lf 119311441764505) (lf 2072701)) (node (node (lf 2617548835) (lf 14631206964) (lf 2617548835) (lf 2617548835)) (lf 516155) (lf 55531981545509) (lf 3277083))) (node (node (node (lf 368669) (lf 3211615) (lf 368669) (lf 368669)) (lf 1053944578930204834) (lf 12101424440460528091144) (lf 62129722712165)) (node (node (lf 83418980732527781374738436) (lf 1105925) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3557187603) (lf 12396576851988690042896) (lf 1076488969238724782)) (node (node (lf 1946378261) (lf 16912449543) (lf 1946378261) (lf 1946378261)) (lf 11584834534455803985946) (lf 68725718556701) (lf 210014103650366)) (node (node (lf 12013887651) (lf 136351925076026) (lf 12013887651) (lf 12013887651)) (lf 7121298999747529801888) (lf 1062977070778040484) (lf 3359023))) (node (node (node (lf 385055) (lf 3506535) (lf 385055) (lf 385055)) (lf 11879686309) (lf 129207314768067) (lf 110016824881924623630434348)) (node (node (lf 1677910035) (lf 1089608) (lf 1677910035) (lf 1677910035)) (lf 33538661720085) (lf 1531274456545771588) (lf 1085498367919587504)) (node (node (lf 2214846487) (lf 1785873) (lf 2214846487) (lf 2214846487)) (lf 1548349) (lf 14967054497) (lf 3383707)) (node (node (lf 125906229502117) (lf 15435874376) (lf 125906229502117) (lf 125906229502117)) (lf 13624713411) (lf 131407277777063) (lf 3522871))))) (node (node (node (node (node (lf 286725) (lf 3178813) (lf 286725) (lf 286725)) (node (lf 10847144907794593103878) (lf 117661971955796) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1613893) (lf 131407143297191)) (node (node (lf 1695889) (lf 3457387) (lf 1695889) (lf 1695889)) (lf 15906349229) (lf 5436448843) (lf 139104127639781)) (node (node (lf 5838659603) (lf 1785861) (lf 5838659603) (lf 5838659603)) (lf 11363464596172608667668) (lf 119311307415701) (lf 811091)) (node (node (lf 6375596059) (lf 15436226662) (lf 6375596059) (lf 6375596059)) (lf 68723570860061) (lf 14899937440) (lf 3195149))) (node (node (node (lf 1089541) (lf 3539273) (lf 1089541) (lf 1089541)) (node (lf 15637880997) (lf 15436824678) (lf 15637880997) (lf 15637880997)) (lf 954875284410613892) (lf 16712016101)) (node (node (lf 1712273) (lf 3391859) (lf 1712273) (lf 1712273)) (lf 12819243183) (lf 15906480325) (lf 9298226494919463764140)) (node (node (lf 84122774184073) (lf 1187975) (lf 84122774184073) (lf 84122774184073)) (lf 4228177943) (lf 122610110881991) (lf 25233924152)) (node (node (lf 106113677910173) (lf 125354526933016) (lf 106113677910173) (lf 106113677910173)) (lf 139101174472877) (lf 15772459235) (lf 3227925))) (node (node (node (lf 1368199) (lf 3359063) (lf 1368199) (lf 1368199)) (node (lf 102816082665643) (lf 138554169589866) (lf 102816082665643) (lf 102816082665643)) (lf 127007486173379) (lf 130307900334283)) (node (node (lf 1220629) (lf 3391869) (lf 1220629) (lf 1220629)) (lf 16174686383) (lf 16040730831) (lf 132507192090855)) (node (node (lf 120407194837147) (lf 1785991) (lf 120407194837147) (lf 120407194837147)) (lf 136901614280857) (lf 14564368537) (lf 1711436585126035516)) (node (node (lf 3422871587) (lf 136351522422836) (lf 3422871587) (lf 3422871587)) (lf 106115691405487) (lf 13134568224772871192612) (lf 3195173))) (node (node (node (lf 1417361) (lf 3228003) (lf 1417361) (lf 1417361)) (lf 7315234859) (lf 1486230763086635074) (lf 59930565189677)) (node (node (lf 117108525670547) (lf 1089553) (lf 117108525670547) (lf 117108525670547)) (lf 3959840787) (lf 1080978823360118928) (lf 1657386792661942320)) (node (node (lf 4093878293) (lf 12080783412) (lf 4093878293) (lf 4093878293)) (lf 103916399648923) (lf 6376054863) (lf 3227907)) (node (node (lf 55528894341157) (lf 1786048) (lf 55528894341157) (lf 55528894341157)) (lf 869298094524989600) (lf 56631493189671) (lf 3375413)))) (node (node (node (node (lf 548899) (lf 3547567) (lf 548899) (lf 548899)) (node (lf 127005338427555) (lf 128657088397396) (lf 127005338427555) (lf 127005338427555)) (lf 55531042021443) (lf 8781695141208057757862)) (node (node (lf 1433759) (lf 3309933) (lf 1433759) (lf 1433759)) (lf 3288719399) (lf 5436448837) (lf 139104127639725)) (node (node (lf 118208171548823) (lf 15435874309) (lf 118208171548823) (lf 118208171548823)) (lf 103916265447573) (lf 118761551593620) (lf 2023651)) (node (node (lf 10805829787) (lf 16107315312) (lf 10805829787) (lf 10805829787)) (lf 106115557187765) (lf 1859683) (lf 3326221))) (node (node (node (lf 565253) (lf 3293515) (lf 565253) (lf 565253)) (node (lf 1044936280432230564) (lf 16913219708) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 1026937276964839556) (lf 61030211084387)) (node (node (lf 5570207763) (lf 3539315) (lf 5570207763) (lf 5570207763)) (lf 16040452267) (lf 5436465223) (lf 7584211051)) (node (node (lf 119307280490633) (lf 12080701492) (lf 119307280490633) (lf 119307280490633)) (lf 1396149973103722518) (lf 1108007568621101254) (lf 136905775325369)) (node (node (lf 12953329823) (lf 136349643374616) (lf 12953329823) (lf 12953329823)) (lf 7084401006900703232156) (lf 15504007363) (lf 3375385))) (node (node (node (lf 9740205138888510980100) (lf 3490135) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 129205167038635) (lf 1035941177349128326) (lf 129207851638955)) (node (node (lf 46731190509587) (lf 3506557) (lf 46731190509587) (lf 46731190509587)) (lf 132504104607917) (lf 14966972615) (lf 132507192058031)) (node (node (lf 102815008776339) (lf 15436144742) (lf 102815008776339) (lf 102815008776339)) (lf 16711622809) (lf 122610245001371) (lf 16980476092)) (node (node (lf 11208532131) (lf 116560715481146) (lf 11208532131) (lf 11208532131)) (lf 105565935485086) (lf 130307497681093) (lf 3211559))) (node (node (node (lf 1417373) (lf 3457381) (lf 1417373) (lf 1417373)) (lf 4094009381) (lf 129206509478091) (lf 62129722662989)) (node (node (lf 117110136316053) (lf 12080021509) (lf 117110136316053) (lf 117110136316053)) (lf 12550824099) (lf 5839151171) (lf 132507192107185)) (node (node (lf 10537361557) (lf 1573009) (lf 10537361557) (lf 10537361557)) (lf 105015911211163) (lf 14967070927) (lf 3326211)) (node (node (lf 12148056227) (lf 16107700336) (lf 12148056227) (lf 12148056227)) (lf 5570601027) (lf 13208364209366475784230) (lf 3506485)))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 1597573) (lf 1597573)) (node (lf 15637733541) (lf 14631485526) (lf 15637733541) (lf 15637733541)) (lf 55531042086981) (lf 132506789404901)) (node (node (lf 1187857) (lf 3309935) (lf 1187857) (lf 1187857)) (lf 4228243499) (lf 7315497029) (lf 139104396091597)) (node (node (lf 963857191810515078) (lf 16107044869) (lf 963857191810515078) (lf 963857191810515078)) (lf 846776247694688404) (lf 52232641470535) (lf 16712130791)) (node (node (lf 12819095707) (lf 16912621692) (lf 12819095707) (lf 12819095707)) (lf 103916399665325) (lf 6778806307) (lf 3260687))) (node (node (node (lf 1613957) (lf 3211601) (lf 1613957) (lf 1613957)) (node (lf 1044936280432214152) (lf 136354743648356) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 47834058006599) (lf 13355938164705535475786)) (node (node (lf 82814444134824463330082835) (lf 3424633) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8781505959783715651750) (lf 6375989323) (lf 7584211023)) (node (node (lf 7969822190145161576584) (lf 1572999) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8120639541) (lf 1108007568553853078) (lf 136905708208312)) (node (node (lf 12953329817) (lf 12080185396) (lf 12953329817) (lf 12953329817)) (lf 9298010295745849426076) (lf 8634112179769926238370) (lf 3162395))) (node (node (node (lf 630801) (lf 3244381) (lf 630801) (lf 630801)) (lf 129205167022243) (lf 40136939708425) (lf 1062978719843958954)) (node (node (lf 46732801155093) (lf 3408255) (lf 46732801155093) (lf 46732801155093)) (lf 434227) (lf 1712209) (lf 1080995317913796782)) (node (node (lf 837756402579759250) (lf 16107233392) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064487979) (lf 14698496154) (lf 25636487262)) (node (node (lf 11476983971) (lf 126456320278586) (lf 11476983971) (lf 11476983971)) (lf 106115691323553) (lf 128108474179749) (lf 3195179))) (node (node (node (lf 253969) (lf 3408231) (lf 253969) (lf 253969)) (lf 11611234469) (lf 120410416439491) (lf 68726792429645)) (node (node (lf 7822230218758660702340) (lf 1572869) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 33538661834789) (lf 51132995624981) (lf 132507057856721)) (node (node (lf 12684861589) (lf 14228267092) (lf 12684861589) (lf 12684861589)) (lf 855787295844155546) (lf 122610245099727) (lf 3482023)) (node (node (lf 12148121765) (lf 14362001480) (lf 12148121765) (lf 12148121765)) (lf 5570650179) (lf 128108608643271) (lf 3424567)))) (node (node (node (node (lf 1335443) (lf 3375433) (lf 1335443) (lf 1335443)) (node (lf 15637880999) (lf 131955757547606) (lf 15637880999) (lf 15637880999)) (lf 117111747289283) (lf 16175145191)) (node (node (lf 663569) (lf 3457393) (lf 663569) (lf 663569)) (lf 7449600047) (lf 13758980293) (lf 9298240007368016167116)) (node (node (lf 10330428896601853558792) (lf 16912449541) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 3825524759) (lf 1540282755446358038) (lf 2039929)) (node (node (lf 14966841503) (lf 10201137176) (lf 14966841503) (lf 14966841503)) (lf 139100906021021) (lf 7181459523) (lf 3391763))) (node (node (node (lf 319495) (lf 3424597) (lf 319495) (lf 319495)) (node (lf 58827831861283) (lf 136354877866086) (lf 58827831861283) (lf 58827831861283)) (lf 56630687948871) (lf 13355938164155175485482)) (node (node (lf 10403111059) (lf 3539321) (lf 10403111059) (lf 10403111059)) (lf 11879702701) (lf 7449862223) (lf 7449960495)) (node (node (lf 32437673615379) (lf 14228185172) (lf 32437673615379) (lf 32437673615379)) (lf 106115288703129) (lf 16711885015) (lf 68726792364093)) (node (node (lf 2885984291) (lf 125356405981236) (lf 2885984291) (lf 2885984291)) (lf 4228341807) (lf 59930162274341) (lf 3178785))) (node (node (node (lf 630813) (lf 3277151) (lf 630813) (lf 630813)) (lf 1417261) (lf 1477220814650114056) (lf 68727060930667)) (node (node (lf 86321931657363) (lf 1089543) (lf 86321931657363) (lf 86321931657363)) (lf 483379) (lf 12396716465226540220432) (lf 1974385)) (node (node (lf 4093878299) (lf 16912539772) (lf 4093878299) (lf 4093878299)) (lf 11584825526706189451290) (lf 1567303803253391388) (lf 3162371)) (node (node (lf 15235113123) (lf 138550948364346) (lf 15235113123) (lf 15235113123)) (lf 869299194305118384) (lf 1044961022799544484) (lf 3178801))) (node (node (node (lf 647215) (lf 3539303) (lf 647215) (lf 647215)) (lf 12685025453) (lf 981897982156300482) (lf 132507057873125)) (node (node (lf 47830433718291) (lf 14227767301) (lf 47830433718291) (lf 47830433718291)) (lf 11363464596172608782372) (lf 1531274456545771540) (lf 8892402629997261095088)) (node (node (lf 4228128799) (lf 1786001) (lf 4228128799) (lf 4228128799)) (lf 33539064504365) (lf 14966988961) (lf 3178761)) (node (node (lf 8412526040113556504708) (lf 15704342600) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 15235326147) (lf 135805324288199) (lf 3359035))))) (node (node (node (node (node (lf 548869) (lf 3195197) (lf 548869) (lf 548869)) (node (lf 11745419427) (lf 14631469140) (lf 11745419427) (lf 11745419427)) (lf 46734143692867) (lf 135805189808295)) (node (node (lf 1302663) (lf 3539307) (lf 1302663) (lf 1302663)) (lf 8707709976289488486564) (lf 5167996997) (lf 130307900350669)) (node (node (lf 5838725143) (lf 1785989) (lf 5838725143) (lf 5838725143)) (lf 103915996995749) (lf 14497259716) (lf 811059)) (node (node (lf 4228112407) (lf 15704342545) (lf 4228112407) (lf 4228112407)) (lf 68723570810925) (lf 14899871904) (lf 3244301))) (node (node (node (lf 73733) (lf 3162443) (lf 73733) (lf 73733)) (node (lf 15637881009) (lf 15705260138) (lf 15637881009) (lf 15637881009)) (lf 1026932878448541828) (lf 16712081641)) (node (node (lf 1204243) (lf 3424627) (lf 1204243) (lf 1204243)) (lf 16040468655) (lf 1062963875027697860) (lf 9298240007367613317292)) (node (node (lf 119309428007063) (lf 10200743943) (lf 119309428007063) (lf 119309428007063)) (lf 1396149973103820838) (lf 135804653084887) (lf 25233924152)) (node (node (lf 10805829789) (lf 126454038577176) (lf 10805829789) (lf 10805829789)) (lf 139101174472861) (lf 15369789635) (lf 3277077))) (node (node (node (lf 1630343) (lf 3408215) (lf 1630343) (lf 1630343)) (node (lf 129204361732267) (lf 136355548954736) (lf 129204361732267) (lf 129204361732267)) (lf 127008023044291) (lf 130307900334251)) (node (node (lf 29138736029715) (lf 3416479) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607919) (lf 13893198023) (lf 132507192090831)) (node (node (lf 102814874558611) (lf 15301640199) (lf 102814874558611) (lf 102814874558611)) (lf 12953526425) (lf 136903762026649) (lf 2072812)) (node (node (lf 6644097059) (lf 138550545711156) (lf 6644097059) (lf 6644097059)) (lf 106115691405471) (lf 1603340847750348836) (lf 3227941))) (node (node (node (lf 1679505) (lf 3375461) (lf 1679505) (lf 1679505)) (lf 3288703013) (lf 1486246156383649867) (lf 68726792478797)) (node (node (lf 117110136283283) (lf 1187973) (lf 117110136283283) (lf 117110136283283)) (lf 12550840499) (lf 5839167571) (lf 1657386792527724592)) (node (node (lf 6241361941) (lf 12482723857) (lf 6241361941) (lf 6241361941)) (lf 103916399583387) (lf 6376054815) (lf 3285391)) (node (node (lf 10773132750418740527108) (lf 15302393956) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1597507) (lf 61029808136231) (lf 3391797)))) (node (node (node (node (lf 9518817198302440767492) (lf 3359043) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1035923583015338118) (lf 131955623329876) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 46734412161093) (lf 9076843046387410583718)) (node (node (lf 1695903) (lf 3342701) (lf 1695903) (lf 1695903)) (lf 4228259887) (lf 6241787981) (lf 139104396091621)) (node (node (lf 118208171532435) (lf 15436128358) (lf 118208171532435) (lf 118208171532435)) (lf 846777897163571364) (lf 14295793812) (lf 2023603)) (node (node (lf 12819112095) (lf 16643981329) (lf 12819112095) (lf 12819112095)) (lf 106115557187757) (lf 6913040483) (lf 3162383))) (node (node (node (lf 1122437) (lf 3342667) (lf 1122437) (lf 1122437)) (node (lf 1044931881714614408) (lf 126459138850916) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 1630279) (lf 61030211084331)) (node (node (lf 1812127763) (lf 3252619) (lf 1812127763) (lf 1812127763)) (lf 12819226791) (lf 6376005711) (lf 7584211047)) (node (node (lf 119309428007061) (lf 12482723847) (lf 119309428007061) (lf 119309428007061)) (lf 1396149972701069334) (lf 999917878962077846) (lf 136904835801273)) (node (node (lf 106113677893785) (lf 138548666662936) (lf 106113677893785) (lf 106113677893785)) (lf 9298023808194401697964) (lf 15504007331) (lf 3408153))) (node (node (node (lf 684626317392527492) (lf 3539287) (lf 684626317392527492) (lf 684626317392527492)) (lf 102816082649251) (lf 1035945575395639430) (lf 1071986469458690250)) (node (node (lf 46732801122323) (lf 3539325) (lf 46732801122323) (lf 46732801122323)) (lf 16174817457) (lf 16040714439) (lf 131407411994831)) (node (node (lf 120407194820755) (lf 15704342535) (lf 120407194820755) (lf 120407194820755)) (lf 1116998273120764056) (lf 14899962058) (lf 16980476092)) (node (node (lf 11476967587) (lf 117660227125306) (lf 11476967587) (lf 11476967587)) (lf 105015844126878) (lf 125909316706469) (lf 3227943))) (node (node (node (lf 1679517) (lf 3506533) (lf 1679517) (lf 1679517)) (lf 7315234853) (lf 120410282221763) (lf 62129722662957)) (node (node (lf 117110136348821) (lf 12080685108) (lf 117110136348821) (lf 117110136348821)) (lf 12550824083) (lf 5839151123) (lf 132507192074449)) (node (node (lf 12684861595) (lf 589841) (lf 12684861595) (lf 12684861595)) (lf 102816351084699) (lf 14967070879) (lf 3350935)) (node (node (lf 15369281699) (lf 16644571256) (lf 15369281699) (lf 15369281699)) (lf 6644342851) (lf 1612345298024710182) (lf 3522869)))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 1204359) (lf 1204359)) (node (lf 12416589991) (lf 125358687682646) (lf 12416589991) (lf 12416589991)) (lf 97926090784102505085681668) (lf 136904835916005)) (node (node (lf 139273) (lf 3375473) (lf 139273) (lf 139273)) (lf 7449468971) (lf 7315628109) (lf 139104396091565)) (node (node (lf 1253401) (lf 16107217008) (lf 1253401) (lf 1253401)) (lf 846777897163456660) (lf 52232641470487) (lf 16712130775)) (node (node (lf 14966579355) (lf 98966247473176) (lf 14966579355) (lf 14966579355)) (lf 103916399665309) (lf 7181492323) (lf 3293455))) (node (node (node (lf 1105927) (lf 3342673) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 138553766936676) (lf 1400875) (lf 1400875)) (lf 56630151028807) (lf 13355938164705535475754)) (node (node (lf 10134659219) (lf 3449251) (lf 10134659219) (lf 10134659219)) (lf 1450033) (lf 7449731147) (lf 7584210991)) (node (node (lf 7969822190145161560200) (lf 589831) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8120639513) (lf 14564384981) (lf 1121531562716496056)) (node (node (lf 7084274890716363292816) (lf 116560312827956) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9298023808193998979228) (lf 1876069) (lf 3195163))) (node (node (node (lf 237573) (lf 3277149) (lf 237573) (lf 237573)) (lf 837765199746654370) (lf 1477224663142154308) (lf 1071985919098699946)) (node (node (lf 46732801187861) (lf 3441023) (lf 46732801187861) (lf 46732801187861)) (lf 3959857203) (lf 62127843434569) (lf 1080995317913600174)) (node (node (lf 981871590655615122) (lf 16643981319) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584834534455804051498) (lf 122060489179290) (lf 25636487230)) (node (node (lf 12013854883) (lf 128655343566906) (lf 12013854883) (lf 12013854883)) (lf 106115557171377) (lf 130307497435301) (lf 3244331))) (node (node (node (lf 385041) (lf 3424615) (lf 385041) (lf 385041)) (lf 12684992683) (lf 129206509461699) (lf 68726792429613)) (node (node (lf 7822230220957885309060) (lf 1572997) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 29140480991253) (lf 46734814781461) (lf 132507057856689)) (node (node (lf 846764701413228692) (lf 14362001425) (lf 846764701413228692) (lf 846764701413228692)) (lf 846779546229620890) (lf 122610245099679) (lf 3514795)) (node (node (lf 15369347237) (lf 1785928) (lf 15369347237) (lf 15369347237)) (lf 97322144410151951708749891) (lf 135805726957799) (lf 3473719)))) (node (node (node (node (lf 1597587) (lf 3408201) (lf 1597587) (lf 1597587)) (node (lf 15637733513) (lf 136353804124246) (lf 15637733513) (lf 15637733513)) (lf 125907840311491) (lf 16712016103)) (node (node (lf 1187977) (lf 3482023) (lf 1187977) (lf 1187977)) (lf 91277957943850287122169894) (lf 15906480331) (lf 9298240007368016167084)) (node (node (lf 10330428900450345598984) (lf 16912523388) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 4228276263) (lf 1540278906820018198) (lf 3080313)) (node (node (lf 8191210140627843104918) (lf 116558433779736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557138605) (lf 7181459491) (lf 3490067))) (node (node (node (lf 581639) (lf 3473749) (lf 581639) (lf 581639)) (node (lf 10994520702001000833058) (lf 138553901154406) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 98530627489893313900199942) (lf 131407546245347)) (node (node (lf 12013723795) (lf 3187075) (lf 12013723795) (lf 12013723795)) (lf 106114751783085) (lf 14027448523) (lf 7449927759)) (node (node (lf 1270031589472165906) (lf 14362001415) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 136902151184565) (lf 14564384921) (lf 208915598770268)) (node (node (lf 3422855203) (lf 126455917625396) (lf 3422855203) (lf 3422855203)) (lf 4228341791) (lf 1603340847750594628) (lf 3277089))) (node (node (node (lf 630829) (lf 3318163) (lf 630829) (lf 630829)) (lf 3288703019) (lf 1477224663142154248) (lf 62129722712141)) (node (node (lf 99516071190675) (lf 1106053) (lf 99516071190675) (lf 99516071190675)) (lf 417827) (lf 14027448525) (lf 62129856946257)) (node (node (lf 6241361947) (lf 10200743953) (lf 6241361947) (lf 6241361947)) (lf 11584834533905444192282) (lf 1567320846287667228) (lf 3187075)) (node (node (lf 8338730055520019054755) (lf 1572936) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 869299194305118368) (lf 1062975421309026468) (lf 3211569))) (node (node (node (lf 9961593105864873607174) (lf 3359083) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15906250925) (lf 1053955576194228418) (lf 139104396091627)) (node (node (lf 2080579607) (lf 14228168788) (lf 2080579607) (lf 2080579607)) (lf 11363464596172608782356) (lf 1531270608053633044) (lf 1085498367919390896)) (node (node (lf 6375612447) (lf 15301640209) (lf 6375612447) (lf 6375612447)) (lf 33539064504349) (lf 14564335777) (lf 3211529)) (node (node (lf 1368103) (lf 16107044936) (lf 1368103) (lf 1368103)) (lf 13624729795) (lf 135805324288167) (lf 3391803))))) (node (node (node (node (node (lf 286739) (lf 3277117) (lf 286739) (lf 286739)) (node (lf 15503515811) (lf 125358553464916) (lf 15503515811) (lf 15503515811)) (lf 55530236715075) (lf 9076870068535266394310)) (node (node (lf 1433735) (lf 3178861) (lf 1433735) (lf 1433735)) (lf 1433647) (lf 6241755211) (lf 130307900350637)) (node (node (lf 84023517438318590189256710) (lf 15301640197) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103915996995733) (lf 118761551593620) (lf 679987)) (node (node (lf 6375596055) (lf 15704662122) (lf 6375596055) (lf 6375596055)) (lf 68723570810909) (lf 122060287901856) (lf 3260685))) (node (node (node (lf 172037) (lf 3195211) (lf 172037) (lf 172037)) (node (lf 15637815433) (lf 16107913328) (lf 15637815433) (lf 15637815433)) (lf 1026937276495052932) (lf 1117024664621465828)) (node (node (lf 1543675923) (lf 3473779) (lf 1543675923) (lf 1543675923)) (lf 11745452199) (lf 1695823) (lf 1957999)) (node (node (lf 88520954912905) (lf 10201653272) (lf 88520954912905) (lf 88520954912905)) (lf 1396149973103820822) (lf 119311441649815) (lf 136905775456473)) (node (node (lf 106113677910169) (lf 128653061865496) (lf 106113677910169) (lf 106113677910169)) (lf 139100905971885) (lf 15369789603) (lf 3211543))) (node (node (node (lf 1122313) (lf 3424599) (lf 1122313) (lf 1122313)) (node (lf 102815948431523) (lf 138554572243056) (lf 102815948431523) (lf 102815948431523)) (lf 127008023109831) (lf 130307900137643)) (node (node (lf 46730922074131) (lf 3441021) (lf 46730922074131) (lf 46730922074131)) (lf 12953460909) (lf 14966972619) (lf 132507192090799)) (node (node (lf 120407060603027) (lf 15301927012) (lf 120407060603027) (lf 120407060603027)) (lf 16711688377) (lf 16711884953) (lf 16980476092)) (node (node (lf 6644129827) (lf 12886425658) (lf 6644129827) (lf 6644129827)) (lf 105565935583406) (lf 130307766132963) (lf 3309861))) (node (node (node (lf 1417349) (lf 3391845) (lf 1417349) (lf 1417349)) (lf 4094042157) (lf 1486246156383641666) (lf 68726792478765)) (node (node (lf 99516339658901) (lf 10200743941) (lf 99516339658901) (lf 99516339658901)) (lf 12148170915) (lf 5704933443) (lf 132507192107241)) (node (node (lf 6241624093) (lf 12483436602) (lf 6241624093) (lf 6241624093)) (lf 105015911276715) (lf 1576312102153994270) (lf 3293443)) (node (node (lf 10773348923200854310916) (lf 15436611686) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 4765294659) (lf 1612349146651181126) (lf 3424565)))) (node (node (node (node (lf 1204357) (lf 3391811) (lf 1204357) (lf 1204357)) (node (lf 11879637157) (lf 136353669906516) (lf 11879637157) (lf 11879637157)) (lf 55530505183301) (lf 9076870068535266164902)) (node (node (lf 1695919) (lf 3162479) (lf 1695919) (lf 1695919)) (lf 7449485359) (lf 7315529805) (lf 132507057823949)) (node (node (lf 711652314142883974) (lf 15704342533) (lf 711652314142883974) (lf 711652314142883974)) (lf 846777897163571348) (lf 118761551593620) (lf 1859763)) (node (node (lf 14966595743) (lf 16644186232) (lf 14966595743) (lf 14966595743)) (lf 106115557187741) (lf 7181475939) (lf 3211535))) (node (node (node (lf 1220741) (lf 3457357) (lf 1220741) (lf 1220741)) (node (lf 1044936279761125512) (lf 128658162139236) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 47833655337027) (lf 59930565173291)) (node (node (lf 5570224147) (lf 3375481) (lf 5570224147) (lf 5570224147)) (lf 16040452263) (lf 7449747535) (lf 62129856897103)) (node (node (lf 6789122479188201341064) (lf 12483354682) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1515577) (lf 1108007568621101206) (lf 136905708339416)) (node (node (lf 10805813401) (lf 102266661453876) (lf 10805813401) (lf 10805813401)) (lf 9298023808194401697948) (lf 15772442819) (lf 3490073))) (node (node (node (lf 237585) (lf 3178845) (lf 237585) (lf 237585)) (lf 129204361715875) (lf 1035945575865442438) (lf 1071986469458690218)) (node (node (lf 29139004497941) (lf 3359103) (lf 29139004497941) (lf 29139004497941)) (lf 8855301943827497320592) (lf 16040845519) (lf 131407411994799)) (node (node (lf 120409073901723) (lf 15704580202) (lf 120409073901723) (lf 120409073901723)) (lf 1531963) (lf 14899962010) (lf 16980476092)) (node (node (lf 12013838499) (lf 14631256122) (lf 12013838499) (lf 12013838499)) (lf 106115691421857) (lf 130307766132933) (lf 3309863))) (node (node (node (lf 1679533) (lf 3539301) (lf 1679533) (lf 1679533)) (lf 7315365933) (lf 129206375243971) (lf 68727060930637)) (node (node (lf 6641530511650192507012) (lf 12482723845) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 837768498751226002) (lf 1744981) (lf 132507192074417)) (node (node (lf 10805813397) (lf 1187912) (lf 10805813397) (lf 10805813397)) (lf 855787295844221098) (lf 14967038159) (lf 3416479)) (node (node (lf 125905692565667) (lf 16913006716) (lf 125905692565667) (lf 125905692565667)) (lf 5033746499) (lf 1612349146650951718) (lf 3359031)))) (node (node (node (node (lf 1335431) (lf 3211591) (lf 1335431) (lf 1335431)) (node (lf 11879637129) (lf 126458199326806) (lf 11879637129) (lf 11879637129)) (lf 97926681079912863791333380) (lf 15638257893)) (node (node (lf 270353) (lf 3408241) (lf 270353) (lf 270353)) (lf 4228243495) (lf 100344827939109294114947140) (lf 139104127590605)) (node (node (lf 10330320810210796666888) (lf 16643981317) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 4228325415) (lf 52232641372183) (lf 16577781975)) (node (node (lf 12819095703) (lf 102264782405656) (lf 12819095703) (lf 12819095703)) (lf 139100906021045) (lf 6913024067) (lf 3326223))) (node (node (node (lf 73735) (lf 3375445) (lf 73735) (lf 73735)) (node (lf 58827831877675) (lf 128658296356966) (lf 58827831877675) (lf 58827831877675)) (lf 56630687899719) (lf 13355938164705535279146)) (node (node (lf 10403094675) (lf 3473785) (lf 10403094675) (lf 10403094675)) (lf 1369121227842879504) (lf 6375989319) (lf 7449960551)) (node (node (lf 1269787) (lf 1105992) (lf 1269787) (lf 1269787)) (lf 66524279119897) (lf 136903762043093) (lf 136904768684216)) (node (node (lf 1335331) (lf 117659824472116) (lf 1335331) (lf 1335331)) (lf 1564735) (lf 59930162520101) (lf 3244315))) (node (node (node (lf 630789) (lf 3162463) (lf 630789) (lf 630789)) (lf 1053937981860438178) (lf 12101424440460528091144) (lf 1941613)) (node (node (lf 83417800140907063963435012) (lf 3473791) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3557187619) (lf 62127843418185) (lf 1080995317645164718)) (node (node (lf 1286173) (lf 16644104312) (lf 1286173) (lf 1286173)) (lf 11584834534455804051482) (lf 68725718556749) (lf 25636356158)) (node (node (lf 15235080355) (lf 131953878499386) (lf 15235080355) (lf 15235080355)) (lf 106115557171361) (lf 1062977070778040516) (lf 3309867))) (node (node (node (lf 647185) (lf 3457383) (lf 647185) (lf 647185)) (lf 15906218155) (lf 129207314800843) (lf 110016382146554406048989228)) (node (node (lf 1237015) (lf 589829) (lf 1237015) (lf 1237015)) (lf 33538930286629) (lf 51132995510293) (lf 1085498367919587536)) (node (node (lf 1302559) (lf 14362484822) (lf 1302559) (lf 1302559)) (lf 855786745484361882) (lf 14967054545) (lf 3547567)) (node (node (lf 15369412773) (lf 15301640264) (lf 15369412773) (lf 15369412773)) (lf 13356277955) (lf 131407277777095) (lf 3506487)))) (node (node (node (node (lf 1597603) (lf 3457353) (lf 1597603) (lf 1597603)) (node (lf 11879620745) (lf 138552827412566) (lf 11879620745) (lf 11879620745)) (lf 125908377182403) (lf 136905372803301)) (node (node (lf 1319057) (lf 3506545) (lf 1319057) (lf 1319057)) (lf 11879702699) (lf 14027432133) (lf 8855504637150434525356)) (node (node (lf 10330428900450345582600) (lf 1187847) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 4228276247) (lf 1540282755446259734) (lf 25233924152)) (node (node (lf 1318945) (lf 117657945423896) (lf 1318945) (lf 1318945)) (lf 106115557138589) (lf 106993846205060452603936802) (lf 3522835))) (node (node (node (lf 1122439) (lf 3490133) (lf 1122439) (lf 1122439)) (node (lf 10994736874783114616866) (lf 131957099724906) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 98531217785703672605851654) (lf 131407546245323)) (node (node (lf 12013756563) (lf 3219847) (lf 12013756563) (lf 12013756563)) (lf 132503030849709) (lf 14027448519) (lf 7449927727)) (node (node (lf 1270046982769180699) (lf 14362402902) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 12416622745) (lf 136903762043033) (lf 208915598770236)) (node (node (lf 6644080675) (lf 128654940913716) (lf 6644080675) (lf 6644080675)) (lf 516143) (lf 1603340847750594596) (lf 3359011))) (node (node (node (lf 9887797121271134814212) (lf 3342687) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3020251173) (lf 1477224663142137864) (lf 68726792478821)) (node (node (lf 117108257235091) (lf 139269) (lf 117108257235091) (lf 117108257235091)) (lf 417811) (lf 16174948559) (lf 1657386792662171728)) (node (node (lf 2214830101) (lf 10201735192) (lf 2214830101) (lf 2214830101)) (lf 105016045559963) (lf 1567320846287601692) (lf 3195139)) (node (node (lf 1351717) (lf 14228652116) (lf 1351717) (lf 1351717)) (lf 869299194305052832) (lf 1062977070777794724) (lf 3244337))) (node (node (node (lf 1302673) (lf 3391851) (lf 1302673) (lf 1302673)) (lf 12684992677) (lf 1053962173398221003) (lf 132507057873101)) (node (node (lf 47830836387863) (lf 14362001413) (lf 47830836387863) (lf 47830836387863)) (lf 11363446580124630417428) (lf 12544200348022960848916) (lf 1085498367650955440)) (node (node (lf 2080595991) (lf 15302008932) (lf 2080595991) (lf 2080595991)) (lf 68723570860085) (lf 14899937488) (lf 3227913)) (node (node (lf 6912532515) (lf 16643981384) (lf 6912532515) (lf 6912532515)) (lf 15235342531) (lf 128108608413863) (lf 3440955))))))
set_option maxRecDepth 524288 in
private def p2473539 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47408d817b018a2a5a2f5c0a30142027429b85450c4a25dc4af86ff045a08cc21b86a703fa0cbc1a085eb12c621dc16981010ee61fd41944c2f8f02017a616c5610b0930ae1998720983f158460f4c2996ae1d0252bca571165309e27280d309f5309620885bc984710445ef85bc98430cdc3904c1f8a9a25ea60ec2950479306e43585bc94eb1d7453a4c19876e305e1bc83de982b15a44bd4c13886e1462608ca571075303e38e80d3181b22e458a84fa96af2d5c4634c0b81a60bf2604c5bd180f295c4344c058cb6300e39e889397a6230a412c07d0d821e5442e8892885322f441243af87f2126c21443ad875e01ac1d64c018b1a163c51d86c314812ffe3a08bfd91822fee3bc88cf14bd2e062708b80817b02f408743a3874a0e8a5fcc4a1093e175a5fbc6cb041618225f9cbf317eb1a5c3a24bf396721d125f8c1b10b052f1e2238bc697df1b2c37f4be98e8a1a5c34c8be897db16842ed4beb8e8a1a543498be980e20e943a44be7899212f437f4be587420c3a55ac6cb15692f8e075854302612f860d9813097bf2a7c38e4bdd85861bfa5b8c33316e12f565ea88fa97b70b1c1194bd9840a08ba5eacbd516852f5e27e8bd590722f4e3b788b10e392f463ab8bcf91aa2f365ac871c9797227440f4bc996061c725e3c6c90c0d2f163538b6897870fdc2824bc183fa18425dfc90f0cbe241a5dec72116862eee58788b097730d0c3994bb7961e14025dac779119e1d625d9c73d17632bfc4604baf95ae14625d6c8b5108d2eae4688842975303ac2844ba78a7e1cca5d2cac910c9015608080549747134c2c24ba183ee18842ec4805917e20125cfc595173b10dc2f34b098b461c4202ac0551612245c19b8b718052009c1698b1696df07dc31085a30cf61762590c4ad16dd237e19c8b4480ab0154475485786722c8202ac025004e2c2448b833501fa23cc5b8811f033e015446f8721115e1de44678b9d0eaa1d5c25d81a10f761d7442b8566973b0edc1dc88ef07160ce41ee485b85ca0e2c186479786720b341ec476d80fa1db43cb47658f261d9442d8566961304045844b9b86fe0d5a5ccc70f0c9d2e5e4858aef120d2c2647f853b16112e5638384fc961323fc07b871516112e4e1fb844a97230e5c3a64b8f82a20dda5c6c68f00e12e2e1d0874897131af43a94b8795fe21925c2c86b158d2e0e1d0830c95df00ac0148aee97031a3c3804b618d262d825bfca550fcd2df63568b7b8b1a179a5bcc58d0bd92dde2c686ad0bd12dd6156809096e718643974b718f5e1dd445c872096df12bc3a94b6d867a1cca5b5c8c50fc92da6575875296cf15a42974b658e2a14ec3994b63918a219a5b0c69500e12d7e43087ae95831c545604ad595aa1d525aec2d106e12d6e35b85f096b31dc445947b3917a1eca5abc77111661c7a5aac19b07952d4e3ab84bb0ea92d461bc8748969f0b941b847b5917e1ed25a6cb010ead2d2e28c84b90ea52d263598752968f1de44678756968b0b341f04b438056009c5a0c4e509f92cfe38487e311a2228259ec57308ee155259dc41b0a092ce634c8070966f187459ac3470e612cce16683de966322c4597c8c511852cb638a8b1c96572bfc3f14b298a6e1cca593c5610ead2c963b78872964715842974ae795ce1fba590c2cd07c51fb656882fa8eef1ddc3f64b1f868e0b341184b1d8a761cba58dc8390ede2c66458872087470e8c0384b178e4622c446287e505fd2c563ba883e90d713f441ec86b113a20f2589c83f162321843f54b0f918a20e2586c3410e692c2e54787e8961314bc2b48902960f1ab4582c72516071d54580c8af15ff23444674afd8cd2241a57dc5e715f32b244574af7953e1c8a57ac6e315e722cc45a889895e310d42f34aef8b1a1702576c81f113a22da575cae7119d2ba645687cc8ff71de43fd4ae78ef22b96457872295c70b54570c029004e0bfa56cc07d15b21e3a56fc6150e5d20863ba882095bb1a0c3a34adb8876146425d85e695b31d843da813c95af211c56ac8b511a92b4e19e873095a31c8c54eca9d0fc92b3e1d083e2959b0b541bf82fa9597165c2758708959323444384ac788221702562c58d0b7d2b0e337867100bd2b0629b852e957f176c2ec84a30d2201c255ec5db0bb2128c2114aa9899a2aa255dc2530ca92ae62c786590c692ade103861d0c192ad6364809095671b0c32a4ab18e2e0ff42628448955f1c4c3884aad8b1e197c3194aab918221f6468887c95530ac40484aa7893a09dc0384aa5893a1d12551c3630a9d2a862d68710953f219c54ec8c511612a6e0828103152d2a6644e8876952f07fc1008a5b94b6003254ac2fb03be1772549c1510a9d2a4645b85bd151f1dcc4354a8d82020c9a545c76f0fca0bf2544c5a90e212a1e31185d694df00340f18a6e950b0e6c5314a8385d60bb40104a818c9e1954141849d00e129fe3c78a7d80be29ee3b0878294f308241594a778d5217a253ac75b001929ce2d784790ca529c60068a6f80be1d6c536c8bd0f0129ae46887ee94cb29943c64a698ef2299e457871c94cb22f44184a638d161a240384a6185ca0e2c1b84a5f87721d5252ec4730801296e03e875f117e1e3a52cc78f00f9295e39e8a558ee2231a529c8a111a222ba528c3fb07f21932527c1f70bb5293652581f7065e0c34525c3331361) (q (ReplayFast.packedGroup 6 0xdb43884c118822304427c476f8dbe1dbc44b4ced916a21a2671cce311ad33ae29d89768ef319a43bc8b7c99d3028c05086570dfa1c043618613130e197c4bf4ce781ca0c3a3fcc80b0ff1339646a875499c72a642f34ce198321d5266fc3b707bd3376325837699b71ab435589830b52261a66cc1f70451335e05f815299ab1c5c00e8445021e14ca669c58d0cd23092668c6a70c9d333e2088500999b0d141ec4ccb876e1d52664c5190bce212654c8848998f2c043a94cc585de1c425b9c71316e5330e4c186b7130d33066388752997f081c3044cbd85ca2c2265dcc630e4932e644e889a97771c745dd84f8996f0ba43884cb58d1a028c050861f0e012c462d081f70c2e176a41fc83f16220bf2659c43716f532c63568437195f2ebc3a94acf8142027c19e8ace995b29ac41b4cab864617ba654c32715360c92653c79100f932960808ca3886e147257dcafb0e39328630985d6993f1a9c37e4c9d8cb61cf264dc6590b7d2aae5558634949b0cbc1ec8a4c993303dc1934c978cd216f264ac5410e65324e1bf87408edf1dbc461873c8ef321c43bc88c10e792ca638a8b2894af1c7c3348a5699232b2446048cf8dbe233c647c8d11129323636b864c99172ec43a94c8994ae1c7a643c6ad190b2f3c3a94c8386c21c42640c6a90b2a179a63fc64906ed31f630a86d698f7195c2de4a8395061c4263cc1df18ef034c17f4b25964a228a63ac32511aa31ce45a87f298e32354637c8b510e931b60698c0d981a1c8a635c39112d531a60af8325114623143f848a18ef222843844c67908a23144514c4d989a22ba632c3790e81318e5d588ae98bb317417e4c618196261c2c780a3013e151c2a0895f12de25cc2728ac710ca1de44218c2d1709317e27284f898bb2eac3f14c5b93163166355875298af1a9c3a94c5590ca31363bc8843170b040428d47718196261c2c780c30ee2257c2a18973189a14fc4bb896f09ca10445c24c4d931e261c065877112be150c4b9858f12de30765ef8ac68ee3030c0658771189a30744c74c5386821cc2628c4e509f530764c3858f01963072626c9870b1e31265ef85be988b1c9454f85be987b1394529c70914a61c8a60ec53b188a25da53fc58f0b7d1dc63b88657130e197c3a389928ee3261c3b8865f1326307461e898f06f2030c0658a7e8ee330f44c783790186032c3b88a7f92c60cdc56883028ee30de44c3858f0b7e21a43b888c714fd30f608a808300ca01844728c4912ee14dc61e4c4986f231246268c4f8cae1d122d9c01b003a16cc3884c4d8186032c4c3858f1889312e35b85e69893032c4c3858f1326197c53688c70ee221a42df4c458a8225bc4b984e5082221ac2e140cb819625aa5e9ca5514d9032e5e9898f068e261c0ef858f01961dbc4398bd3188a263a623c54712bd3116050809d045208cc0fe86250c3a262c53b898294ab29544344bd397a6032a621c40f0b793106203842f08b530fe60e896294ff307453f8986987b03c400e80b708fa154c4bd4c3b8cae1d32618c4e709d229c260ec3a112d519862c78661082616f260acc150b092b563f788d10f5529fe4c98a6d8cbe1cfa0afc2db0e11032e0ef80a1013a032c4c1815f131e1874119834712d5204e19285eb95aa1fca0afc0cb1306057c4c388670fea262c2f5858f0b7a028c05086570e011fd62c787758cb216f22f5c58f0c3616f432c898a82bf032c4c385eb02be262a3b4c51d08a6046a3afc8bf0ebd1d7653f807c82bf1c7445c87750f5e22cc3b88899115e1de442187ef0b7621fc433858f123e23844b78c25081e101c4b985430a6a257c4bb83350202057c194870705a614743ae845104ca1b920afc101123e238404981b90ed2147422884530dca1b7c08d811d04ca0a3c0af820300be29b43e44769923e238438384ed064e003414b876704061da43e745eb83be032c4c180a1013a186c116823303fa0cbc39288af0ef21fbc2f5841112dd1d86080851c8ebb06f416d82df03ca1f043ae875b0fa200341f48633183a18e22f5c973065e150c29a895f12ee040419482d31861032e4c3858f0bd6262c32c86a910ce077c48f88e10142027404985bd1876263c38e88af116622e43bc87710eea21c444c87af0bd2179c36f86e103fa06e41f3848b08a212ac132822901960cbc4b181e5067e1f043e187c712be1d743b087690fea1d6c3be8813001a012c20a80c7023530ee4b78411107315044b940cb90721f9448f88e101420274049871d115e22cc3bc877110e222642f485e70dbe1b840fe83e709161144114832f18761d843af87831022003402f841505b2032c27482fd02ce13ea61dc28b01261f7415b4c3985a60c9a61bc63b0c6a122423145eb930e17ac32b865f186b1d144c94b4189ca25da3b9c0d3168117ae43381df130e163c2da80a1013a16f44b7841112e617ac4c78773065e08a40fe8c350bd229a65348870986b0cbc05180a1013e019403186a70dfa1a8c199896b159e258a3b9c9870b1e077c4b7841112e617ac4c780a1013a1c8c457877910e21dcc11481fd18671adc2f44773930e163c0ef896f082225cc2f5898f0e4622e43ba87af115e1de443887ef080e1adc2f385e9086e114c21a89770a72257c3fa87731863258c19c896a8feb247c470809301f203f454b477385a6247c4708093064e) (ReplayFast.packedGroup 6 0x1c402682d306661c7c27088b1116e231444e88c30fca21dc39f82fb0f9a195c0ef86210c361bf41148a0714121a9c0fe85b70bd110664238a0f13e225c447d89391a9e26d4199871f116222dc45988c5113a22d446187e51136235420c86dd056a1b8c37084d50cae359c19982d30eaa0efc1e0807d0f1e22fc3c18d8315851e260b287408dbb10644238a0f1a9e26d4199871f116e227443b889b116223143f288c305a624ec4b888fb12e623f41ed83e106f20e440d98a11009a34ec3e6873f140e1e2430b8d51141110664b988fd0d56282c20c8a1107220f743a581b114c510666a789b515020b1c16082b50d5a282435986b5108e283c199871f117221843d788af11a2210c3f788b3116a235445b889d103e226c45888c50fca230c43382d313e225c447d89390f221b74334866f140e185c6418a031a3a01f43c7878d117e22f43c188110ef6362402484188f231ab450486ab141616a4353893b12e623f4372873f06f20f740cf81b1035606cc0388091133a11ac3c8864d0d0a281a540c6ad14121aac50585a90d4e211c50783330e3e22bc46887ef116223143f283db1aaa280c38b8a809a9f211c50789f1127625cc47e838b1a820f6c1ee8a07056a0b04163819f036206ac0d9809100e226746a7871d116222dc45788b9118a2274468886110ce230c44d87ef10861ebc6c787910dc234ec32b8d528f23282426e84a712e224e435386b50d561b74505879108d6280c2b7844709a133fe67f807c9b1f24ec4b988fd07160f6c1ee82b505820b1c37186e514c21a9c35686ab0cae062c0b48a091416024403885a908d619326c6c27704ad362e21b8d2c9b1336145614d5585a624ec4b988fd07b60f841bc81b305f6267402681df02023554114441988ba117c1f384189b0f0a6c14c832494f70f041df810112e224e435686b30d56282403e8a0b0b52357c3c986171122281c3de866903421e423c0c755077e0f0453d86711b0a2b0c3c08783117a22fc3c687dd00fa0adc26a86e29b0b033c1c382fc950724ec47e86a70d5a1aac6418a091416086c38b85a9150618426c1c3870e8236060b282fc8ecb1d9403e4d7f8a9a2812641c93b12e623f435386ad0d56282450587170b52181c3048447088a08241038091004215c40d5814b021a06723c4c6710e820bec17e81e702ca1f1c3c48ac294f71cfc36f8c83070e0e1426b8a7a9a7b017c3c4c85d0f111e460808335023a1e4428f851b08a634de38185bc96cb2f3444c48718cb61cfa423c97311fa0d1c5b28d77142234f44388a0d059a0f6c1f0837907160e3c1c689b500e20b346bd86a705a6280c1a389f1166a1c4c39b8d81141235fc46a8437116a17bc42387e703fa0c6c69b4d819af61a9c3a98561140a15f42a6849d0e0135fe43988c511861cfc32b8d7d8afa1c026bdc6f909421bfa69fcd41136921c64b88b65140623f44b983471aee28446bd871314121ab469e873713e210dc3858547133a040442388b511aa1d4c2b189390eaa0efc68e807d0f1a22f43ed878f117e1e0c5028561118e226449d804d11f621c45038d41136a320c32b865b15861764505815703ea35240384c838dc21cfc1c282b6908f211c43a8d2c90e31ab4334858d16fa34fc438889d11a223246414d7b868e1cc469ec3471aee28445b28a0313e2188c30e8625140e2824506843716fa21cc43888c511a2230c641c8951a792a064b988fd071e320c5404d7985ca1c425b2c34716c935de1c88748974f1c545d34d279a4e1b7a5d8cc5917623272541c445150535d60d883de9ae71634503475f8ebe00326b8c2b714f7017c53d87dc97332e641b74d6f851a0a2c1924d6d86f20dba6a1c37901860bf23e6c3db1a8608ca3c8c5650ea201f419583270f220b7445687cd040535ae45f88109ad3195c3348d67942235961c8874a9ac70bb43884d618cb2282a6afc6a70ea2147c216860a9abb07540e9836e9ab72b5c5c24d5997621cfa6abc8c511861cfa6aac1fd0651354e3a38a109aa307fc2cc85e89a9f267419a86ad0e3e22c445b88c5113a230c44d8d3b14220e441ed8d4d856a30ec3704d4b8d6e1d4a6a4c4710a992996532807c9a8f094c1b74d4585ca0dba6a1c37903be0bea6a0c1f710b534fe44d88770dc217a415a81fd046134f63568d3b8cd21b8439f82b51a730de41ed4d3785f6077c1154d2d9a5a179a69ac85b136934ce31287309a63188c3984d2f86f21cfa647cc8f10e134b6381851c9a5723543a94d298dc2349e39f8b2f112d2e361bb836f02da2a0234ec69117191a6e34d806f0d39349616d83b906ad348e036806b0d3d34863a483c98a9e1534141816d154a01c21e3c3c901160f1a68fc4370e3a318c28f4d1d8782346e2b287569a33233c52f4d1780da01bc1d54d158cb61b7a689c71f15f217b2688c311061a05cc0784d0f8b2a1c2255ecabd0066176a686c8a30e11342e0f685d896eb010c5ba4d09805e00cc2854d0792860242682c5370a11340e0cb8532998b007400f8cc49a0316342c78a3698cf05b42a9415f82be319c5c24b25886e1c2459285e699ff22f43c64cfd87f211f25d2c5e7174a16f267dc02f02e62d8267cc70918ce146267bc02f00661432447c8bd111d33d616a82fa99e7197c39e4c978b1a325a678c8d110861472608c669182120ee45a883a99df))) (q (ReplayFast.packedGroup 6 0x7223c5c8d10f151e5640587948fb3202c40047b190161ec23c9c8610f251efe430884a892f227424b470991561c223cfc8a90e111e7645287088f37229c384459f90c6167a24bc82f092d0fd640783f48f3320341fa429d8fb20a720e4c7bf039102ce3cd80b28f2b1e7c05947938f3a02ca3c5c799016501f63ca807c8f0f1e4c03e405f8f16017a3c2c78500bd1dae3c3805e801b1dac00647678ece00323b1c76300192aee2d88aba972716345d24a9b80722a6a558c04515612a5e01d8a968b6702fc2d94b5b803233523adc0290eb52cde2c68d128f07168c3c14b358d522e7a565c59516b52ade3118b34956b16b45fb41078072041a559c5a915650ae604c82b88343025c0d040d9804e036215bc099056d079601481e483cf00a40f342038076080a21ec03d087910fe01e843e882f00ac20b44158056105226cc09b09b12aa62d68ab68093009402444db8136136a025c0250095035e01380d691670cf442d487586723502434c045172502f602080bc88930114224444d808a1132227c045089d112e022844a884f00cc21344e38146138a077c02f01dd03ce01780f281e300bc07841b5813e06d2026c03f0099219e0228aa8821f0104087411180820442089c0410225108e019842281eb00bc07a42cf81420b3a106c043041910960198424885700cc21541fb806207ea3f9c49b19f90ebe01983ae8fdf188c39a475b8b1a165c2cc800d03ce1d6c45e87c08833106443382cd127625cc1e183c5012222cc20c87f3141e21a419c89b5068a26741978867127625cc1e183c50122129c1db84df0fdd21a643382cd083224ec4b983c3078a024443488b3141121a63f98a0f1906219e3f98a0f141a106449d897307860f1404883b70e3a2d6446a87570eaa15843558a051502282a40fc3b717911fce40f8419127625cc1e188fd068e1c4c3f982cd0c4a1cdc2a3804d046208cc0e5820c8fe7207c3898a0908322834356871514060d1c49d897307860f1404884a7076e25c447d89390eaa235445a88690fe621d44528867136a0b4c5658ca9066226742a389f10e6e10dc3118b7d140d219e40f871314120d1c6a0885b140e077c2c68d690b7d207e20c893b12e60f0c1e28091103e219c16688b3956a186c26f86fe90cf283443388b29507111c30848b3941e10641db8bc908321aac5058a0f127625cc1e183c501220edc38e88b3116a2a0a582c5850afe06cc2a44867966e207e40f8a09083224ec4b983c3078a024425383b709be30ec5078d3319060d1419c899d136a1fbe58282d3059a28244b888fb12721a9c37f86fd0e3e27c43108657116222cc4578a07118a22d4468858d10ce23543f785bd0eae0c941938407030e03e454b4c839a6624ec4b9841907860f1404884df059a0edc6418ce5160934ce1998335136a2674687c38b0366215a672c97311fa1a9c35b86fd0e96282a641c38f03620f8a61dc3471a651d1e33e8746978f06b41f148c3899e130437f489b8df2130c380481f9412283444d8a0f08320edc40f832f160d207e5048a0d1136283c20c86ad076e207c503858d1ad2339445a8869116616fc38f81df066634d240fc419076e207c461489b93e20d1c6988a071ad2163420c86ad076e1d5446a88d7116a22744348875113616f45be8ac388a21b7a541c8d50eae15845028a8188ee153253dc48d0dbd29e623b85a90d9a1932461ca09160e2832451c3311519220e44e88828f031e04390487f8ac2160243bc3bf0ea9211e38b8bc69087191c2a9481f865e0ccc69f47e7916a1f9a408c7170e211f960fa85d88f9b22c43d7c8c510fd1e3e3898b368f071a14326849b0bad1e066ab88b08dbb06541b844198f061b745068847141e10641a2899d067226d461088b3116a23544b988fd0ea615843c0838f07ae0e34038878d89c216123c0c9f1108e283c20c832f068a267419c89b50dba28341668783184222cc45a88d50eaa0f043a988b910c21ebc45b889d10ee22c446288a310fe24ec4b988fd07be067c0d881ab0f9a1e343c78a090cae25cc47e87810fca282a3e6c2d3127625c447d893912e61f345058ab51412165468785e90bce0fc41918435152e031408c47e58ac2165431984611afd1f3636386c501211e3e37e86f909c2137c11180710122090c14247838f061a9c36e8a0d059a211c5078419068a267419c89b5184222c446288c312e623f43c78379071e0e3439f80710f23195c27086fc8f1f1a9c36e8a0d059a24ec4b988fd07be06c40d5878d14121adc3c08a0a8f1b186c37f8d7b0df2137c038809104ee29e23c0c74b0dfa2e64270824b00e11d2e33f868100e11b764238a0f13e210641a2899d067226d461088af11a21fbc45988b511aa22dc44e889b116223143f2832f12e223ec49c897311fa1b743c08a1107221e34505874b036235341ef478d92e224e462c8755031230ec16986e10dbe35bc26a807d0f1a22f43ed82b704ce099417d4781984222cc45a88d5116e227444d88b1118a1f9446182d30f011b7636e87839aee28423a5ca630e951b764238a0f13e210641a2899d067226d461088b910c21ebc45788d110861fbc45888c50fca219c169832f1b0a1b745418a028dbb0404193832903fa29ea20cc847141e24ec4b988fd0832283416683db07c20de41c58391071e0e340d989b51422) (q (ReplayFast.packedGroup 6 0x2fc400789051cfa153c0d581529d0700f401c851c9d031aac3aa4e7f8b2a200273ec5690b052fce56e83a517e537b64f6871f1bda22ba73dcb21096e117273cc4370bce1c0c28c4e7787061d0273ac3811ce719c439f4e7184da1cfa737c3810e7d39b6333873e9cd70ee45834e698a0a399e1fc8e6589361092731c3791a49398671f850c9ca3394422a4e55885e395270dc5390a11071e0e38e1a9cbf05747154e5d9b0a38aa72dc2b70dc9396621185dc96ff2dfc6494e5796fe0bf2671c6bd086a338c5c44e5589d61462729c0990dc539465d5881a9c9f37fc4004e4d81520d72725c4c508f93906720854c9c9319ec2eb4e4782f20c9a722ca410b1e28ca32ec4d70cba1b7a721c5b10e2139060ca85529c7f05ac05b80ee9c7b0b5471e4ad985aa0bf41ab8355019a060c56c4e3d86fa360271dc42d08b938e634185dc9c6f0e0439f826306a938d60bf8d249c670ef41dd8a589b3f0b6c6cf4e3181c605d2717c963002a006400b88629c5b1c84514417f82fe02b409e4e2b8ab61dac42a4e2982ca389e56882fc9c4b005c4524e2394aa1cfa053c0a709da146a710c5a30bb9387e35b8a3a9c3b030c2844e1b8c5e08fa012c027004a015408d4e1988be25b270bc41f0a0938563dc813c9c2718c411f4e11819a04f2707c4e9019a13ea706ca990f352d2e2b18b4a975f158c5d78b889b8f1d143a48dc70791382e38986109c13163c4df4e0793821ab44de4e05937e1aac4e04e038822116a700c5930b221d7a6ffc4e709d21d7a6fec5a30bb137ee0e98254964703dc5914df9882213f21f6c3ed100137de39088b1161e30346fac5011b72104c61747a9864e361c3d481069be7033427e4df1826e153a6f7c4110b8937b657f8aa89bd71ab44f34de993d231644f54de794621aac5174de593d21aac4f54de38b1e28625d3c349174d3786273859b0f39377e2d882490c9d3776272851a9bb713943ce4dd985aa0df406a82fc9baf063c1ef4dd58032005402144898c6a122431d4dd3815204f26e5c5a10cf6372a6e8c3df056a1b926e7c5a30d0e17726e6c5a11b97184c2ec4c5b8d061a3462d89869b8f0e941d18aa50946154c6e3850c9a43291c3568a3c95b30a5456c43c98e920f243a24c678e921d141418cf71a42319c341869700e205b40b985530a1a372626387f298cf1d243a2828319ee3484633817300e22a942a98dc7816e255a633c28319ee1434251842500e20fe46334dc58b32296a6e1c6bb0ea9370636186069b7f1aac52f4dbd880613f227ac2ff0e0613d42e04dbb8d5a297a585cb0b05fd36e627384e914e936de4f2861513cd36d633c805f111936ce29b87150e5d36c64c089490eb92fee5fd88ae9b5f1adc5b44dad91aa2d646d5c71d145136a63558a269b4f1a0c3a24da5885230ba6d1c595199310dc6644da186921cda6cfc3b9064d36762ca86b71002366e46987529b3313342244d978b42185438986069b2b107c2004d938e4236464578aff1285363e2d085d69b130ef41dd875c9b0718643984d7f85b620626b3c5451acd341e24a8c2e92f725ec6834d6985aa20026b3c3490e65355e3a28749074a298a3d4c7a9194d206640088d2887f128c3a2400d807a12c421f800d1031355646989429aa7104c27c4d4f8ec620a26a6c2db0649350612286509a7f30cc1ff85309a77094c5c64d3581da0e7c1874d338202147a689c2ab055e0772686c20b0c2133f6129874b0c9d33963a5864c99ab195445e82549907132c263840098670114020853097ef06640884ba58b2a30ca554c943138d256e354863292af06540a949539a02253e32f85bc9297227442889478b1e16f2495c92b147e197c518494387721d5a49fc5b112770b9c38849378b5e1c42499c199022524be2d5860683a30b9c38881d1061924ae32d8669145d249e0a98552924704044d0427184e2193a490c3f90836234248ecb7f0e7d2396036815291bb00c4017831491b30114021861091a3193445e86a4918b11e423884250a0922fe23c8400917b193413b86548043245401048ad920222b2455c8fd115522a647a88a8914f247445348a59232229244ec9111139224647c889090c723b4431486191d2218242ec90d10b921464848850909723c4425482f920a20ba45ac71315510246472809090572394415482791c6209a01fc02d007d00d646d80349013008c404404d805a0132024c0950091012e04a804a809300dc024404b806e012a048c8dd0121006600c8090802f005c0484015802a0242010c953004122b649f8020915724ec01048a992660082453c95b004122964ab8020913b253c0104891926e0082431c92b00412186493802090bb252c0104851928e0082425c92f004120be4a180209057248c010482792420082043c087004102160428020808b011401040438086008201fc03f004100d601a802090132364010408981120082020c0410041017e404805e801b2024006407d90ba01f23b3c85d0ecd203e42e882a8f0f22443c3476b91221daa2cfc8ad0b3d1d8e45687628f8b22b43e247a9915a1ea23d1c8ad0f451dfe456877e901b22fc428480b917e209a3e9c8bf0fa51f0e45f87c28fa322f43e847c9917a1f223cec8b50f3920064628d0c87eb23141fa40b3918a02ca3fec8c50ff91e664688798853b234414e41c991a2) (ReplayFast.packedGroup 6 0x4c22586cf1ecb08247a6c2c1056523767b28f23065e3d344588b2f0e7e0de41bf88dc9ed30dfc3c04f6791261cfa7b2c0130022003c7ab88b1165e3c8c39e8cf711fa155c39f8167115e29ac57f87fd1bee008416888e311b6008c1dc8e3712863a445a9832714fa061c52c4f23802600440078df700421c3c01980311e45237646e88ec9ec7361c52c4f61877e361c3aa4f5d91c6004c0088023001e1a9c36187550ea621741df8eeb16f53d46128864e9e372d4c3b24df791ea3d4419780130022003c79988a505a21c3c47188db0066008c0188cf711fa3c6c4538721116222bc5878b2f16d63d742ee890906720d14431886108a2034c6c282ff1eb607842ab8df69ebf24245978b630026004400789110cbe163c39e894b09e220027aec70f006600c47ae89090c42176a7aec0130022003c79988a5114e0cbc32b87810e4222c4597873d02ce155c4578b6b161e0b447adc32f11c6236c00980110046003c19c834510c6218422880d3185e0bfc0f08db9114216e427e4f5989ee0bfa7abc0130022003c799872111493d460098011001e00cc0178f510a1a22aa7aaccf711553d4e0d983e09ea30044007801311ea3d3445b8a9911622d8c387802d00623d4431082cd0c36242411488f910ba07f4208858d174a17a42de889d0d4e195c32782a704193d467a388f49e9f06cc1f14f47805a00c47a34f4d802600440078f330e3a22927a5c19b032a0dca7a4c7b502fd3d1e16682329e8b36e43e081e49e8716442c98a749e8308bc11982a1059d3a6e2088ac705fe1c0c74d483f907e14025a8cb5105f93cfe1a587329e7b1c0c27e4f3b8b22164c5384f338e1a004c008800f1e76242479989150c4a1cc41a388a89e771c3c01980311e73188c2ed4f378ac2067c2c2491d923a0bf2799c00f0022004c79988a91e6b1e3c4864f33801e004c0088f1d07ce229a798c7bf0ec13cbe311861d12120f9c42e4c5d89ca034c62e8b849e5b21145c24f2b83261552794c66900413c9e2098f25881629c2791c6570cd217744844f219142230278dcf1b0e913c7e26385529e3b1d2447a8f1b8022003c78cc3a107220bba78bc5350a1129fe0f18a7e9e2b1a1c34280709e2703ac1874f1180da01ac3514f0f8a3a21242f64f0d887210ec52d43a7874e0ea40384f0b8ff21c22784cc670e923c1e3a283990736128c0384f058292154a656c329195a13f2781c8c70e7d3c0627280d3107e13f277fc8c719da16f277ec4b308c93bee1938a8b95161fc277cc70d06e20ddc13a83b49def0dc413a83769deb1b7c779caf30e3d3bc614881c104793bbe5a7837505523632776c1f70bb13ba62468e2a9d2733b43f38dc18b7e35ae38282fa918b142471f88c50aa50f5e3a2874905062b0c03884a10afe16241eb818f831e06d2561c1730a1129be74985bc912b07dc3438685061a0c440b98070902f078453747798b523702228c3850cea1cfa21ec59305ae20021f3c6690b1a1ab444a87551dd20f9c2f38b930ef221cc637802b09222d8c5978899158a1cfc72986e102ce09ac6b843e78d5a22543aa87530b1a19a401e8451096e2b0c44c889719da31bc5978ac50b7a2bbc5bb873d07ce35ac40b843d0a263bb26b5c491037235ac3af841509d23bb618e879c9dd700f47754ac38d5a22543a984b708a200f43aa8ee9031216343348e530dbe33fc4188ac30b7a2a3c464873d091a1362561c4b70916136244ac6ad0b1a19a446a88d311ae33b46378b2f19722b142de8aef16ee1cf439f8e530dc209ac248828b02ce35c2228c6ad0b1a19a4228875311aa235c6768cb9158616f2228c437085a1ab42b084511ca625d444c8ced16b2334c4b8871d131a1c5429b852a88a3158421b86ad0cd2225436f845109a62bbc47f8a8f116e1c7448b853b0afd225601e86ad0b1a19a444c8897112a33b45978aff158a16f4577873d0e7e1d54135840f02ce3ba4775ca7d1dc1114601e86ad0b1a19a436f86e109ae11442de8865151e2bfc46487550e7a1cfc7748ee102ce099c53e4ee98d5a19a414b828d16ee323c3704b1385fa2c4c27d4ee78676216a772c191021d3b8e2d585ad11393b8625b8edf8312296276ec327052e0ca2217c4eb085e147276dc0c505b20bf253bc59514ed3b662e885d3094933563878cd49daf005c00c80409dab06cc09a4ed38d861822768c4951c553b3e29884cb10d13b3620185049d9710846504e198136025470c4ec989c21622763c0b501dd3b160618e269d870b2c37e4ec183660f7254ec0d318422a7417e4ebf8376097c11f4caf8d6610cc6574e11860238441ad4ebd837e079a65dc4e51976146a24bc4d7092d3ade3ff88d51d6d3aee33486e49d7319a436f4eb786aa18b43aa4eb58fb2233270ece1d05f93ace27e8eb1962a1e7a757c1b30b053ab625e84e29d570a0c1d54ea987ee1092753cea514b137e627280d31bf13a9670088a095bf1c4c56f4ea390321d52750c3fd098a112274fc5830b1213042714e7998de2eb473c4e9d89ca2e1274dcb1309f93a6641884d89d2f1fd474acb8718b13a4e547879a9ca7026c7294e9187763a3e35a875496731a5c59c4e8d88221fd2745c1b30a86160a744cbf312222fa2743c16f0b112fce5f985a30d0600c401985dc9d0b00bc019850f11f939f604f80a30b112fc638b852a920b)))) (q (q (ReplayFast.packedGroup 6 0x1f8c535832901ee0404456882f0a762d9a033c3e7122a0d1c3128f46805f23c4034802f0062019c476838b062524163558ab891fb1ae467f429d87820c9c0c387568393124439e40918a86141a033ccf7120a07244788ad915be24241998721115e29ac45887af16d60b4c38d806911c6004c0088023001e23f42ab8559105e019c430854916a22a74069856906f20e1439d82ff0a9a153c617878508c2053c3e281e7037206fc0dd8325114218e41db829d113a0dbc253809080cf23c40348067006600bc0168011001e00c41a281b30a7a04bc48081131266065c272808b029e20041bb85510b16095c32385dc95bf0ccc39088af14d62bfc45b8bcb11622dac5978b0f16c623e416988e311b600bc016802308a22b7c47e85570ab210447ad8a7d19221df44748049036614f422f812f12022c8407b8d1d1dba296256fc8f906661c844578a6b116e2a64169802d0026004400780310a6a150c480886102022fb41948327122a07f4166822d0c3621742c684371a3e1d442f34ad991f20ccc16980130022003c56f88610e4222c45b18b0f165e2dac6c28b17122a0b3456c890908a23ddc648c8e311b6008c2ab80d31d36104461781e11b7213f256cc3330e4222bc53582d300d2019c01680110062188456c867b045a195c0fe8781064a0de41db836f054e095a58bc2d306661c844578a6b16a222c45b58d8515fe22dc65c8b2f11c6236c0118c631a1223f42ab8a9d14fa1cec58b86b31ec5318e1c28e7297db0b4c1998721115e29ac5a888b116d6361457f88b719722cbc47188db004619a42288b170d66361c52c8cff14fa1f6c2468e5a96a30f0407e8326962f238c46d80230ea61d5436f8189077e135426b875c95bf0d1476a49118e420906631851c83932414478834f002600440078241059a07244484241866600cc0098011001e00c40108a5712121c7c4588b2f193a1cf444e86571c410726019802d002600440078031039224243108ad917da08b432b867b10ba07f439e891119222e920e4c33305a6238c00980110046003c38f88b1116e22bc5b18b2f16d62f2c54c8aff14d61d0439e8451070e195c339865f185e29f444e8f5d0dfa1be4269861b10ba163440081c905fe07842dd845511c6236c0118435086229d405783271dba3daa0e4c58d0fa229ac16988db004602ac17c85c1080e29d40ff81c9064a0a4c1204ad9806600c45a8490591e2003c0088013114e0e44482429d94d6238c46d80231b7233fc0dc81bb077e35bc6c3829c920b003c00880130e92229a478c8f115b2241456f88e90026004400788a5114e3ccc431833315ce06cc008800f00263ccc431833307720b6c017802d064e03dc1a2812e95bf004c008800f1eaa003c0088013114e229419a8f3310c60ee416d80330062034c573832515be2c5c484868d16a318842ef4adf8026004400788a5066a218c1dc8033006200845838adf121a242430b8bec962f2c5c0fe88e311b600b400980110046003c01881b903c60b34116861b0e4623e442e88b1082216345b18b0f16d613f428085bd1bb236e46834adf81a60cd41dc82db11c6236c0118c21116222bc5b58aff14d60bfc4a1875516a60c9c19281b9030e361c07c8a591c02393a482c00f0022004c56c88a70022003c0098f3310c623c41dc82db1eea3de44828adf0a76151c48088610202034c3a4832706f22a2a56fc011001e004c79988631ef23dd47be886101a62b7c45087e316a12b7e008800f00262b7c44e8da71212163479a4adf8b1e16544848adf12193df61a48ed4920b3de40098011001e1394456882f0a7615a44824f79802600440078e85915615047424ad991e22b647bc88ec9ef7155c39e4f7980d200bc0188f2f86720c4256cc0130022003c7ba8f2f15b222927bbcd0911552b661bf83b905b6238c46d80230f021c8445888af165e2dac3fe8aff192638dc3aa894316a638f424a8ad91c553cbe7ba837f07720b6c0098011001e3cbc29d85410a8e240447e88610202034c77d4f2f868e1cdc31280130022003c79780209dab00bc0168ed49eeb00bc016832f06620ccc47489191ee7151c76a43e987d2118a048c25101213dc63b5880707113dbe22585329edb053c2a74f5f914222ba7abc3790f013cce034802f00620e841894a679142299a791c38b06dd3c7619b8a9c80d33c740344df78916123462f48dd82ce058c6284069801e004c00888a711ba212c17288631e6622941998cf711fa37dc0108f57115e2bfc4588b2f1e46238c46d80230e7a1cfc0b38557070a29f40348f5f0ac21d4c3ab86b50d663dae1e08a589ebf003c009801111ba212c79988a51bee3c8c172886306663d5c4588b2f115233dc47e873d105e238c39f83850046059c2ab8a7d115e2bfc2a7854d029e3dac0d984771ed901a60098011001e3ccc4528df7114e237442582e510c60ccc7ab88b105a21c3c033803300d200c435085dd1ebd3db647c80130022003c01088e311b601a404884e3050e160429e890109ca347452c8caf8ac632ba7b5c00f0026004446e884b05ca218c79988a5066633dc47e8f231eae22c4597873d105e153c0a7836d06d2153439f838502ce155c45488af175629ac38682d100d221847728f6d115a14cc262847d1ed602427b6c8e3004613940808b85064e3b74775851c9ed7) (q (ReplayFast.packedGroup 6 0x1c744588b630b5e16c4415870f0b16330c664831103be1704201850d12e6336e563896e99931914040807f010602dc7d34cc38b5216c403181fb19851e265b58b2f070e1e241814cc3814202740408c9b841a08a2630c97b0a1a02dc2a74c0992fe03d44c7858b1935191607a898f0b163024630897f0c8a16a464dc9870196197c624464581ea263c630897f0ac2028c050898307ce1c744c588b1115e2d8c5978aff0ea61d5c5c486a70d6e261c37e83b70e1e162c48f809311c2195c322873d0e7e16f42df837902ce09ac248836f1b12259a630c0f5131e15846618c84981330244c5896f0ac2162c05180a118c222c44578b6315fe1d4c3538c9b0a0a25cc661897f184a195c37e4cc38b42168c6614c9b814602840328fb30b92172c37d4c6181ea311e38e898e981303d44c78561179e336a5a0c56912f52b3e07a8bcd131d18f63348c0881eb25bc07a897f0b42260c2d189870c7a262c3548e7d0b16150456789728c7b03d44bf85a30b42028c05080810106187c36c86fe81eb03d44c586250c792b3e051809f0a7616144bb856110db1394664463d81ea262c73e80a3014221b44bb8c61159e18f43804acf8146028437f40f5959e03d44c983e7130503d607a88399072258a567c86d12ee39f42d48c6090db14ec73e4839959e25aa07ace7d0b1603d443685a9107121b64c380cb193520e64c180f50b6a39f4032896f1f6621b43a2899319a620e2436c2f11cfa162c040807f0106195c32185bd082225cc2a2850d1c7e3c2207ac96f1cfa311c0328e7d0b6a03d429f8973082221b458a80d309fa1394675453f9f66143207ac86d162a39f42a0806105e225bc061897301ea104429f8b4109f9336e66d87529f6f05442a94fb5882230227d9c3fb08493ec61fd8f549f5f20043f88a8c9f5b2bfc5a44ea594b2247c4708103063e3a925e1cbc308913eae20185d68c1f1c2c3074fa9826604d405a81129f4f153c4bd4fa58a9a25ea7d1c5c10e0a0bfa7d0c2cd0df13dd630b8f749f3f0e945314f9d8cb218ca732ca511cc93e6e00e80f09f33094c3294f9186220c340b98f909f2f0b94186839587260e540384f9585ce169c7c9c311061a17642ed817309463e4614180709f1f09441b782b10c9d3e361ba854b0ca53a3e1468e8e9f171874586488d8e7a1d043378383185d19de13682f500be30bc400888d0b6e06fc33b859b14e93e2615883cd011a1b527c3c5370a093e163a4874507362d827c1ca6307521d227c0c50d0baa0c4a7bfc61b1efb08243044c438ce6310a7bcc2cd0e0122163ec88849eef0ba42d4870d05ce23641728cd5093a0fe41fe860716223dd630d86a49ec700ac01485c49ebb017c44686769eb71c7c54f87f497830ee452f83250d4e2f0278fcf1f0a9d3d5e4af8017003200544304f4782e603ba784c55312f5003e0078f089e0f003c78343a7801e0e9a76bc00f1dad2ce60078b389e2b003c78a4895801e22521ebc00f07ad0f2600783c89bab003c6ea4dc7801e371a67ec00f19f934ee0078d3a810f003c0434ce5801e3392042c00f0109010600780408113003c0444043801e010a619c00f18650116007804491b3003c46c4d3f801e34fa34ec00f0d392e360078b8c8e97003c3a54d11801e34425b0c00f16c12fa60078be88747003c1d14beb801e2faa553c00f154d2afe0078abe80e3003c0384a63801e298a542c00f15093c665348b34860f1d247ab8f471e32150c7aa850d02e60c1a7abcf471e3214147aac4a308493d1e7a38f550a8222927a3c00f1e3220ac59c8f470a113d5600788911e321a340108683113a1c343878043008a1c7445b8a991eaa14342e7860d10ba2cd478b88ac9eab003c78c882b16723d1e0b987489e7b10942864307860e03ba79cc49b08f53c663a68f1911513cde0b681529e6b2f3c52f4f3384e6095274dc00f1d353c6e2d488109dbf0ccc16987ec99b30ce466c4ed5895a3b7a74dc6a70d5a236442e4d57801e355a742c1c10405205e209840b102d350e3a68d430a1939ce2d486c30c15393e28e84b70a3505f607f851b02fa046271cc51b1e6e04626fac1e105ae0bfa6ecc101023135be312873696ff2dfc5664d098b521b3c7a84d078dd2161267bc563171132b61f3802099231adc3aa4c8f880e16442e04bed89be1bda58bc77b00912b7e272851c95b3153456ac4cf0c9924ce0bd817d0ead246664786e2922b06ac2c0490d8b4638e2484c2df09d22002255c4ab09b524067ab831291f3104479e8c2491eb195c3c048f1872e0c4a007c00f11e91e56066879491db14e428548e98f0a238e3e281e691b712dc2f3476995d2080a034c2b10795019e2b184330a3100ce3b588550abd00be30e8734805b3c6c3ab402381a6139478082fd0fc61fac5d58b5f0ed1004e311872e8023313c2de400f8026004400788f1004635dc45340238022003c009802f12323a140178919004600b4484403182362b54194402d956e00cc018870b1e71008e0178919004623a42a38f7c804700440078013006223c401789191166218c033890d0e26034c19882d311c6236c01680130022008c0078031068e18741178f4703fa0084334891d070e0e1403482ff03c223b439e88c7107637d427d48ed91c6236c0118557185e36e439b853b120223e40808411195901a60098011001e) (ReplayFast.packedGroup 6 0x30462728c10987f0dfc39f88c716b230aa61ac50101860c5260fc2530c9d30661bc8f6692bf2c3c5b1895e982b0b4c194499384061f243ed82b6931f164c0dc85be81eb163c07a498b8d7e1d5414b8920930709ac3ae497f82a6153a4bbc8930e8125ce458858d16c616f2451c2d3114525be6b38b6d01dd25ae00e80ee92bf34dc27c49218b1a17a248fc37903be0c32470c66d185d19de46a8bad1bb905f61fe844a82c319f43a240a38d5a02864a18e7911a9027e0808d8a8127107c49040818dae193a03fc01b02a5018603f897300c2264c05180a1013e39f42c285410ac2263c040898b12d61c7445888af165e2bfc3a987570d4e0edc37e83df0107195c697408192d601844c980a3013e161403f89731cfa14d44bb8541131e15842a1895f0e3a22bc57f8757076e22e45af88b1165e028404988e118320f841ef832f06f21cfc33786711c5605940b08dd880ff247c0be80a3013e020403f808309ca19da48fc17d1cfa151c4c7871d11622c3c0be8e7d0a8e263c29e897700c2264c4b5896f182a307c2ac8983123e262a4b3c75712c7061428d491f8e3a22bc2ae8aff11622cbc5b1891f0126238468e898714b229f463186711cea258c39f896704d637bc43a897e930701844c9896b02fa39f42a3898f12de1c744578bab15fe14f44bb84ef0146028404f8b050ac21d5c60983b713060f7c1f08ce906f20cbc3c04c1f82fa39f42a3898f0a7a25dc4b580611326307c2b18565186a262c38e80a30142027c45888af165e2bfc39e87410cae0de437e83df0d4e332a61ac17d0a8e263c29e8977182a01844c9891f0126238438e88b1115e2cbc57f873d0e8209bc46e8c2f130e33fa60fce7d02fa151c4c7896b00c2264c38e8c198142027c45888af165e2bfc3a08c190ead305603089930aae305439e88c7107605f4051809f010201fc0418c1f0cef25dc29e8676983f01844c984e5180625ba60ac0611326155c0be84931cfa151c29e898f172a25da604c5590e81300e2ab840d09f12e562728bba9697175c11185dc959f10445dd4a9f8c2a1cc20bec17d09ca257c05180a1013e2a7c4c585850ac22b3c3a986a70dfe18946268c46959f05f4051809f0b0a15842728d5b12bd2a7e0be8a9f09de39f42888548953f01844c9817d09ca257c05180a1013e16144b785611962260c389896b153e0cf439883e307c218541bc83b712fe1d5c3348d58953f1394050809f010201fc0418e2f02022e141698331109a008c3fc837919be2a3254ec4d90dc9261e35a887690a7034c181482b8ce21cfc322c2670dc115765d58aff1695125e0f8831288cf19a4601417d92ee028c04f8c14819f03c418940cb895a12ec36f409d88f21532030c0a3013e39f42c285610e8a01844c780cb065e0cd44af853d0a8625dc4b789730e3a195c04f809d116222bc5b18b0f15fe2eac6ee80f7025e030c47c8c5b12fd032e051809f0b0a020403f8083019e032c32240cf80c2263c3a280a3013e16142b0868d0d06262c4c38aeb18b1032e3a48c3f00c2263c4bf80a3013e16143a483790e8a195c2b08e7d15ca20ac4b9854312be25bc39188b1116e22e45b18b6b16be370476d8bab1caa2bfc32b8739123e024c47080cb03c2078c314867d0ebe1d8c4c588291f5a119c06782fd0e0e1d4c0be86b514b1033e42989730126238406180cf0a1a1e142ae8403092d20ae030898f0e42028c04f85850ac239f43a2865711622d8c4b784110b8a20ac065867d131520e6025811e905713945d5851b15fe247c04987530eae1ad435981851d49018673e854112e614ec4bb84e50a8e257c4b787450cae028c04f85850ac2028404e874906f201844bf8411107220ac2de85c50b1a077c4c1861d046520e6197882b0b7a1c1478088389057139462a477195fe315a030c96f12ee01840408083196a1a0c4c586d5130e1aac3b88da31306365c389860908921cc41fb82110bb51dc630a8da3130519de5a085808c8b2d044bb40f58cb23122032c337153a034c5ca40618c8a25fc07a898f00ca25cc03089930b161c744588b6312de313c61243ff87fe112a321c71d153e1702032c0650c8a3ecc03f8081010625ec03089930c8a14344bf85050ee216c42d7882b01be257c07a898f0106020403f80e51c5e0cdc38e88b116d602dc2a986431a861d3416a8c6b12cd191656788d500c2264c32286771316019404185a30b4a11f44c38c1f18b119de05180a10d1a1c02322c5c700c230d229fc15106e90186322809f014601842c040638cbe16fa030c645010201fc041806500c2168c2d2847d1f49018632280f5131e020403f808312fe30242d485b10b5e20ac38e80a511622cbc5b58cc3065e0184717806312e619dc29f897718a2257c069897b1526259c16a837f05f9314638581091edd19de2ab86730e7914fe07a898f0e3a22c45878b6b165e114429f80d509ca247c04988e10cee205c66d467781aa2d8c2c5891f012623842de85c10cd219da29fc4e5123e024c4708df518a213f42ac85571e49018e041808100fe30242d880630b5e20ac3228c6080c701947d94061981216bc2d8882b00ca332429f85af0b6220ac4bf8cc312e6332432287390e1e020403f806300c2020c19c8cdb03be0c4c1d88a9312f5336e07a898f0e3a22c45b1858b19b5330e4bf80f5131e))) (q (ReplayFast.packedGroup 6 0x11a421250a1893e108a74dce9b0d5a1aac771885ca13f021c04280891c4a1b6c36a86a70e3a22bc57f87530ac215342388fd2a13b1c5c298509b8dc21b7c39f873d09ae059c84cc2671c55363611a8827101202240438d8d04ae227412d806f04ea1aac23e874d0a9a3e9c2b0865b0ea6234c59787af0c6e1cfc39e8167090e38aa84bca97064932b6656885099cb01c42388ce49fd70e547f55095855a0f2a849c43709ca1154410879ea12301b403783b2a107420c490508f83ee0ce418a508d8f5e21ca1ffc5a10a6214bc26583fea117127c2c44fb18b2a3ec2844c2cd0c3608c2478c2e511e1421e78f87f30aa53b16762850ca10b3c7c2a987f30a193f360f58fcca1072be439150818c423e4a83fc2e3114141f638882e705d2011283dc70f062141e62d086170c0d41de2d0861720eb07b455e507388062c42838c539175141be0f9831491db03ac476506d8b42185c304506b86fe314475a8356a0d30dfc4385067809a08a2832c2c10451418e23c864c923b034c48e5061888a011282fcdd50c1941762228610a0b7138c2c4505985461bf282bc7c50f09415623c900ca0a7111422380150089414600c8015002e22b2025c77b00953fd67fa85848957116c255845ea09f01c42108504a09b01b40b7904b89c61602824c5ad0b560102823c4bf089141162a185089f2307e47c885dc9ffb15b47fe4be1868a2f82821c1d5039e08b2820c4e519f123f6328864d03b6095235dc6bb11f93de630d8f7884831394120871ca07f0e7c1ce8070a07b153c2a6814908e201c2654cc730f3a165c6544a71866a26620c7c589031e15fa1acc35d06b20b841718383070229c281dc6b719822e9281cc1eb061940de3a487450d260e9a6ccc6091b3218321a9c8d511a61ebc3ce83530c6940d61278016a0671654529503188921842817c38f071a01c2816c2d31cfd40ae3a6902987360e640384aab8b1e29b432f8aaa904b1d545a98824a04f091c1b74f9f8d8a1b1c00a406180c23e7a7c8c0611f213e5e0308f969f0b01847c24f9580c23e52007c061001d3c1e0308f06874f01841d34b3980c22ce2744c0611d113c560308f1497e701845f9489580c222521ebc06107ad0f2603083c898cf01846334dc780c2371a67ec06119f934ee0308d3a99cb0184672401780c2005a00ac0610029006603080188d3b018434e4b8d80c22e323a5c0610e9533ee0308cfa96c301845b04be980c22fa21d1c06107452fae0308bea954f01845534abf80c22afa026c0610099219e030886680e301840384a6380c2298a542c061150940961378f70a047139c2748a96a043018469f80150032005c022860a82731e1409c8ca680c7163c031501f84fe07ea80ec5a50b4e229280dc2810625389603080191c494066251850c9f2701840fb8f92872b01841ca501785060a0418a501580c2298c327501388da1532808c0b5021d1b760cd86dca01f0ee44f788b313b53946728851ca01b194c32682ab04a9402e0308017002a006442550098c9a19442d89007855209527c1c0611f061d126abc0611aad400e1a3802f137a401438a89b7200626ca802c3470e6500be389802ea00735bc4e084370d5a400c2f38061068e35bc4e0887316c61cdc31189bb07ce27146ab89bf1d1a26d428287450e92128c1d15003868e16344dd90018c461cda6b7c3471add212621b8b351092147a7ffc01f08ea095a7fec06108e201c47fdc1430a9d3fe6389861d0c113fde17682eb10c53ee60c88fb89feb05bc0da4ff383363f8a7f8c6130c113fbe20884549fdb163c536865f19e616fc621816704d638aa7f5c14906e93fa6125864e9fcf3a5c4df4fe58d6e26fa7f1c1930a9d3f862ca86329fbf06cc2c34fdd83361612086c10d01093f6e32b84d30ded3f664698a5e9faf0ee416d832c9fab06ac7174fd389c615fa7e8c3e713813f3e030857b03621d2c37e4fcd840e08ba7e5c53b0a553f262088b929f8f200446987589917322c6794fc58aca1d5c0c285209f8710dc35b8b92929f163c4a74fc188223efe21b8b929f7b0b6c4d74f219e421cf27ddc9d70cd227427dcc0bb02a5334e4e089b5137a334c4d94ed780c2005476b4fb58b1a16f27d8ce0d190138e616984e50202034c1988a8d0fee2d7c3df8e3895172a2c5464fa780c2005c00c8015114d3e9632b864d125537561578d3f80c237525e0c2db178131761698c5c92a718a44a94a7f8cc629fa369c70b1a7d183e030816b00e1182e307860a8da31b4404786d29f3b16347da48178052205a786c03d1e1931761988c5c81270fec0494db1921636c27ccc58f1f393b2e3478eca801b0fbc0064c4b8b2a312a7bfc6cb1efd3b5604d8ed49dc300f47704d0d8b5a3432799c5b11f31071e13181c69b2b16946ca4dfb854e37ea0bec4c502f9172e2e58fb09e4b07347994ee581763b92771c5a91dc53c260308017002a006442e4ea580c2005c00a8019115139f603080150032005c46c4b7580c22dd26eac0171ba937062b089429b47100c2ef4d5b877235326a1c01b03e2344269bc2eb0e2134be19982fc99d7031417f4ce983be3b7a66fc7f30a99336e5b286de99970c243884cc9803603ba661ca7d1da932d61bf891c98d7034c19882fc98c30cc463b4c5b883e143262ac33f062131461bf873e989b07dc623c3390619) (q (ReplayFast.packedGroup 6 0x3edc2a691292256133c85b512b8ca20dac2a95129856229440434d419a823fcc18285c921ca0f32888c0150a4531f630f8c7ca0132a0400a4e65a23240242114d419a823fcc1e64d41860a0ac47328d40a17b28cc52490bd1475433619a89a2a01301bc8064d418562350480445238ac2449a182c3050c46148a5dacc711921148e49383050ba6148c8888bb5076e44942b09123219a449e3ab8bcf114944965498cdf0a99444604782a905461fcc7db8553010e0d7c0a4841d2221448e00a84c71f6d41a64ec8a411492291483489c2a24332444e982d506fe3adc6284523860a188c291510fa1b21394887511f85aa41aa291cbb5079a023c3f983050a46153430b87758ad21c62291cbb5079a0ab4158808f060a249c1db87750ac2148c2b4911e8a47172430883f70a4611242948b669b23364438e47758b921dd288fcbd12219447636a8e7ca237153488cc49b07f2108a88bc9d913860b541ab5111850a01c2887c65b1431443652089ff143a28ec648843721e331c462550d3804a239a861ca0b140627c4504899d109228327f3d0d5139a2e144cb4e0b93d227844ee89e7166a27aa5dac08d0fe63caa40cc59510323242571cae311dd25be4f48c9113cd1dd6388854f0a9a02fc66f4305924e0edc20187751fe60c14843815106be05243a68cdf0a9a158470583c31fce15ac2a080191f4e14244b7889d10a21c4c4a98f0910ca1adc5da4fe78ac23f9a705c775060a249c843815119be15342b0835f0e9a05241b58ff3076e100c1e58069212a0a8c04383f708360fec03882850ad2430c70581df21a5433e35b8758a18715840f990b5168d42e629b8c329fcf100c8674cdf8fe60fe404443058e8a1dd47f98927076e0f1c88783cd055a0a8c66f910d0806158487490ad217244447f391170a06150c2bc90c3009a0f8c18282289fcf42b43ab88d3165e23546768b4721e243b417b8fe71375445e5d48509009a03940768229010e07cc20d8070a22b23546768c6f0b7a4342885d10b0aa13f967f289bca21f1dd47f983cd0562337c151910e9f8728cc5208a4913fe287451d865f1f85433e3ab88d519da2d64867510d8a824432889c9d7196a2702888c32f168d443e884910da10e442e87a8508a21315dc37e5107a1ea421a66fc08f19bd430e19c830f06220de40ef892b21da231c6768b590b8a430a882c3f70891440e52186b7147944064fb8a2f145a285442489a2a1ff0cfc18750f79cce1532866c56b0031429e00a80208eeb1dd41d78f2b214e15ac85bc019084d1dd687b83af124e0edc15882ad07860a8c2a9854d02a20d7c043874d0ee942d652589ec9f4b31cc61c477587f642dc7d284030ac21bf43ba8e0b21691dd63ba875711aa2d6438e8e44968f2d1c3ab88d516b21c7c86650f7a1ee0ebc79583cca1fb10dc82050fb9e6e1d323bac75711aa33b45ac871d146629043ba8a44a1f305b47dc50f781160ebc4728552a1eb02dc87050f38fb21c22877ca3514861dd452350ed92561cfa85ec3e714892396213842b003a239285bc49f0855428e24f86fc876301b403783b09f4b0fdc2134927a1463fcc00b8927216e43bc7d250b78b4e174c8764fa5924e428c7f98017210e0d7c3a687f30a9a158417583c3076e100c7d290c1216b340431290b5146a290c52387570cb242da85ac92b0eae235467685bd13c93e96493908706be1d3485187f30a9a3fcc00b83c3076e3e944f784030ac242f27d2c92721463fcc00b85ad21da421c1af874d0fe615342b083c305460ac400f83b70806109424f86fd03be42b43ab8fa511aa33b42e289e4924f428c4938ff3002e0aa415890b50b4e174c32790f30fe615343118b75002e0aa42d381dd0e1a0ac400f85231a1a193c15183b70ac215a42a185770dfa2f445228a3b13fe290450e89ab1093040442445238a461122879c01b0a12438484350e9925643a451a50f19256171439f89d106fe26ea85ad0b521df16c487250b58116007c00d908702a601b42124927a146007c49390b50b4e174c8768017029e066c2a887f308e2108a876c2eb055a43ae12681dca1d3290c32c8a46a1cf29c438f50e585620aa43274b47968e2192871c2db14dd249e00f842300da126c4938f2b83363caa493c01b124d43860b58152a147023485190df811e0f323faca350fea291a5cdc2d517351fd63fa8a42a1bb26f44db89bf166a26ca86dc5950bd1436650684e51435435e1d1874ca1ab273427289caa1a7434c6808ced18de170486850d391aa1d5a868ca2f142a28b44fb84371895433e38e90cd948228cc4a78a48a1970cec78950c9948228cc51d8a4919222e1c4a94e1f9c3e2902863ca2f0d6e28b2862c71d1475430e38e8a32a17b1d5c46a8ced16b21c7452089531465428e85e8623214543062d68aaea17f28e421b89fc9a0334045178595145942f6175808d2146169c2e990bd1e3e10841b5835f029207740389095058e0a1285ed0a30ba6169c17590bd0ae6131c85985a705d61c442a985fd06d6077285ec01f0a9a11a421150a3803e428c85dc56b0a9942e651f8a310b1e1d5c85bcb870b7942d600f842681eb290c07a8a34a1671c6438850b1861a0c4c19f80f0a15f163c32150ad948e290c74b8a34a157281c5058e97141942a650a8a1b0fea2862853c3af0a9942961698324a147) (ReplayFast.packedGroup 6 0x46ce8d4871c813f1d1404f4dc194961c6438f8711115e465457f8dc10a9d16ce6f58752813f16cc310809ea35f04046cf51918d6e2be45ce51078a862ea2291c9e90d6e279a04fc523013e16cc8c891af220e3c5a8d7d1af232146c64e98c51137946be88c91ad8ad215328d5c65b0dc146a64578aff234f297c4e351a5a07e311a8d1c561179e054e4a1815313a946760618312a323185c8c88fa4a1f3434c87c50998cb621c464e86ab0dc21b7c0b3848d2131464e05d8040913f208444f4523813e148a8c8d147231b1c7445b88af15322bfc52f89d51392274c8c889d69ccb06647324fa593b20ee48864e65832215424a7d17b0ea5148e04687f31c81054e62c89d6813f16cc310809e817f15b42a7915703161bb42c2409f8b66185c04f40a38ac22aa2050c56d0aa2062c2c2409f814616cc2e985c9060a054c2108ad9231a253c04f854f0ad21c643888e650ad21c64388856115b202fc177915b002e1a9c152919b00e206c41ec832f16d227644ff8a3b0142287205fc93f0a45027e56c90f51e2e3cac28487190a861c4402680bf05de07548ad80170d4e0a94114832f013e27644e18a1d13560ee452f81011f4a235204fc71d116e22bc54c8aff1756297c04f518d929e42ec271919d0ad21c643889193231a399605c80150a1215e4732518d85de3a940ec81d522b60a94142918d234301c48cfc0e92089467672f85430afd2b6623b8ad8a33709148ccc2bd0509148e42583b90a45465e81a8e86a2cf45fc7524ad588ee2b526f5cdeb13d539968bf854b02ea01c412282bb0509397e2a7844b8b0a05a48b340a38b66185c051425584f60eca051c2550b661724182840302a6108481f84ef2176253c2258e650e321c448ca854f0ac2397c05c80150a120b042bc83e1065e465c4ec89ff147628740518a44a32f3ef41bc871d116222dc4578b2f16d62f2c57f91871c322da4353864f04ea01c40ab91971286276a8cbc73f0e821254715867104da3b7c4e04e5fa32a153c2b090bb09de0de4177915b0d4e465c48b898d13b227fc5248a450ea60ee45ff88d311ae2cbc3fe8cb91cea426c88b84951cbd465e2b08c84a1f338f47154e658ad214d487c4153a232108c732864d0ca645fc036801b02a6023436b519582da335a6f6c5c90e2109562d985d30b920ec41d6825514f2108c8c987110bea193c13a807101da05b4188854f065e15846f651938e1a0b9c1748d41232509561d885b30ba6172421183ad076242ec4a7825505ce0ba48c9c0871d49095638882550e32039478b50f98a9e43e4296494fa17615b44a7854ea17711dc85d42559d0e40d413a82549d0f193c6ea8e870dad464659a89cca31f0d540c0813ca31b01341a6822884d31b8c13486dea3170d6c1ab8293047d027e4e489d3139a027c4cb518998fa271a70ac76b1c29461e57088ea84ab021c12a518581a62f5a8c1d05703c939f65eb81651775343616d880091b339f468688d8a303399c8ac40b5816a01022d9c7450b65054e0a99035099e15428bfc64d0556194a8beca5f13a145ee8bc86ad1286275a8bcc94313a532b600a8fa71e12005c656517797be325a8bac20503b9325e00a8fa71e12005c4288c97004145ce50f8a11138a1dcc4d6516d83d207724a7c08b0dae455a2d9c5b3129e45b43135171829a02128b7c66918a145b653c85a91cce109487b864d0aa601b436781952295253e2d9840321ee15844a7516b877227528b4c1f30619459e2c2818b036945961f389ea929f42b45c3894f0e392d3616083da929f22c44a78b4ca2c71394537516184ea0c4a8afce671c8145761bf835aa2b716c481a864e8b6716cc89d806d00de126c21390f70aa64564720895700363e7c32882550a120b0c8845157828605348ab8070a2b315348a98552a2af377c0425155943e28f46098a009f7b0b4c7de5153832a43d22d9d0f71cce1094213855300da255c05b85090c3616cc2928718a29b1b2c8a64b8793b228cc5208a490cbe250c5c38946968f2d1c38f91511162253e5b1894ea2a30ee44ed494f877227444a789d4a29f15442c0818b2215453616286fca29700540a9514993ca33cc4f45147a28e1ab43558a36a28f28e435b8a3ea28b15ac26851438c3e10928a0c9e90cb627aa89fc5f50e2144f619989baa277188421251398e2e1c4417682eb1865378e6f18a14a26f3b942965135943e271445189aca1730b9485c513383360f32898c9d91926270a897ca1109ca287a895c9c1193a26fa871cfe514bd437e04690dea1bb27340808996a0b343744e04ff39486280450f8a3d166a291a795d03f211d3a1e0ee808696372c6c62f4d41996e24fc0424c7d86fe26c2493d03f061d1bbe158905886cf13948714305876e249c1828d411e5617242e990e518fa107c7f984210dde448c04491110c3e185427186d70c9e092c1b3807116121c9c74385088ddf4394549903d0a9e0224125835f06d2193c1428b090dde17d436b4c7da236066c6a083051e5617248728927076e446489584cf003231f4888512d8d5a2f2285cc39506253cae7958d4121ee44b418289271fe6448c2b083b71cce44ac2a986a7099e0dac00c8653112244442c5870b0b523c243ac88d518de2e7485c9050a25b350418282b11cce44aa894c9eb216f19a44f24f2b9a820c1449383af1e56))))) (q (q (q (ReplayFast.packedGroup 6 0x325a5e2ce971aba1924182809f07323a1c66e8403178a3edc3a7900e978b0e6474b8d5d0c920c1404f8e8719ba100c2a5874d06e20bb48074649860a027c1cc8e8719ba158405086492276126c7db8553114a218c1b28333178a194266ecf330a96076a62bc70f0a963372324ce870ac20e6404f80a1060a351c89d806d00de126c24f8fb7114a218c199871f115e2bfc62b870f06de19244548ce5859a1bf262bcc5719c9351e1758d469abb3a1c1cc8e970142027c18285c90ba62b643108d5d23a3475424d8ff7a3aa152c0ed8ad90ac20d841bb824b04a201c40b98ff723a2448a7fbc8a510c6217401083330d5a2da21b0c2ed06c2020604380809abb357474dc561239a152c1b8870d05da3fdc452802106663a6a6aec2eb04a635740ee51d58aa60d9432941db85d6076a8e8c19901813a1e1cc8e97013e02841828403152615342a7903d2322126c23b814f0496474489d8e8706de0bac7fb88a5010e0ccc8ea4e878496053c5498aa304fe3a1c2d891c8a3ab2bdc64b51d18732027c81e824b15260c142e485d323a20dbc14282eb058e22a28e8c54d08ee153c0a7903d0496193c6ea8a9315460e348b688a88733474474b91d50ac20e645f591e193da477e38e88af15fe47762918752a3b708141594daf9caa2a6a1ccc09f23aa37247208daf05d60c141cc91d986de09342b580168733474489d849f00de0e64050809f23aa37242a981490ac23a5c2018379076a0b348de91d78dfa1a9c64251d5873243da8e9d1470ea547461cc8e970c4d46f65208a4917a628ca1ccc621013e17246d782eb0e223a5c0508305237a1d341cc877519bd46f62e482eb0e22174c1238cdf1b9239048de856b21d546f610287190ae634fa66fc54d0a9e126c0a48070848f0bac123910106de07f41bc838d19be292c38f88b71532451c4f390db13d1337e5208a4519be29226d7ce97013e028489285611b923edc452886310ba22741998dae9d2f027c1828e9714f234248de82eb04a6005c0a78376a323027c8c8903ca37b3a5c30b809f0b52028473390f71f6e19342b088a510c61a9c1998b689d373a6c5b44e978c363a5a89fc3850eb93a5e30b809f060a421c0a781511d2e43dc10385ad05d615ac00b844d049a088489f4e97880644942b08e96889b16b42264e9790a2008474b889ca3230e643a65101848e0772865c70d05d61cb2213c615084d427e10982b29b1b0b4c400472d810e0224042911c8e532ef447d43af8f5e18d20edc25306ed033e8808a308143027c05080cf05ca150428480e503b61c4c8608b6d1151076e05080cf0a82142407280ed060a441c04f81db1722399c21290f71c82127c2b583af0c4a47221d7c2e5002e09341b7838b031d076e17285c90ba6108438887291f2d075e172838b2195033e05080cf013e140c6c690f70ac2399c7208fb7080615ac0eb861b03b50b3e16789e483b71cb4452885100421c7474b8cc7113a3b8c353864c83af0c14050809f019e140c6c682e50a6a441c7338fb721ee15ac2b08e410c4e1c6438883af03d6005c0eb81db06223cbc161832f13da2f1415943af8ac20eba6c6c5d31a27108485c42cf8cbe27a2067c0a1013e0c14167861b060a027c05082cf0a12033c07284031cce43dc72085610ad61cb44288021213e3a5c44e8ee30c991cb617285ad03d6113610390ea859f142406780e517520b3c733804d21ee39048d685610ad60c2c1d7c8a51122218442e88ad0202347a185c2e503d6005c126820505860dbc1858228859f189c067c0e501da13bc17285d308423e5c1ca8071065e0dbc5a7824b048e053c452889d224a15846c68b6900421adc309885c8143109c30b80a1084e174c04f8305075e3edc17280cf0e5a151c68840cf860a027c1d791ad1f6e0284213842300da174c03785c921420b3c067844d114a224442e88ad1a262272226c2e50bfa11342a65167862604b41865145949228f450f8a431402344e38e8595232111362b58d12819f17f47db80cf1e6602248b342cfa35a15242268fb7019e0b9419f8c5502560b3c8a288a51122217401088ad1e3222728a2c5fd0da2451400b820521d50b3e799917f00860b3c11440a18142109a8bbcb2f21d944fe89f82b297a72f4c4a94d13802e43ac68982a10df9403e4528087011202148bb4ff393161d722fec14f0ada1542050c09f060a0ebc7db82e50b6a17242e980a10c3e185472c806d237a0de44598fb717220b948d691cf0aa60d948e8914713d217f43aa89eb201e21c46db88c718de29da2fec8d511a631bc5978ff3174a21c451c40a18ba6027c18283af1f6e0b948e9842300da127c06785d30b92027c7db857f014215ac38885fd115243ae8758016a3a7027c1728305075e42ce2e491ad216547460fe81dd1151033e172838b1dce033a8e7cf3301124736326917f0dad337e43888c718de29dc4f343af85ca126c1d783950ba60dbc5a790b902a2183c125824719bd472e8ac8508a393021c04480851959470e1f389d0813f027c8e485410a12470c8c051c9a386109a63ac3b918ea297a8e3d159210e1fcc8e2c08d21e9442e271808d0982442a646d17f15b232328e1c623013d47062a38b6ca37f46ec38851bd86260c341a180f0a377154c7208cd6a37346243a051a98e3a1aac8d451b797d627b28dacd5713d9) (q (ReplayFast.packedGroup 6 0x1b745a79123076e449a6a7c3610b4618846a78ad5239a11e471083b721ca066c00b91109c432b548e684790a9611c40ed8ff71d35353e04f862106c238842d18a931a9e07bc81e4d4f813e120c04480870dae193c125903c890711e4200864d099a47321b0c621228e42a42c58fc30ac2474c46a88d311ae31bc3d78cb906c2245c4aa8a3b148a2924520901d1e6e40ec32d80a50c6618d436f84a909060fbc23181c11a9d2ece5d98754a2772a4c45450a9a152027c0fb85dca153188485490ef1f873f0c549901c9f872a4c2d385a50e163f0c044885d113a01140428087112200842999142a15318848a390ef21520edc3aa88d511a62d643d7871d147629145248a410b2a196c88a8632a1df15848e988d518de2d6438e8a3b13fe29145208b350ad228721b0c56106c142a6310809f21de0bac17685dd03ea088410991550a9e0bb4175870d0da205240a7836d00e20acc80990a8a1df027c877913b0bba07b45499155914a44fe2a7854d029211b403850efa27643bc0ef81ed227e0ddc1b7815102920de403890131dbe218a89fca93227e153a854c8910112008442e889d2152450e78c9050a27f052403882572026021a640ca431902291a89dc09f03ea177288ac4610a9943ee4c4891313fa28e451f80210b2a2e9462583e5121210d454b50ef813e1772859cb2f10e142b689791549c4b005471250ab89ca328a7a8c6c71ea13f7e29e8fdea153006476b8f6ea14711dc362864c978b0f0c5e24e6d870a39b284fcb4f06ea0aa412b509b9dca14ca813c53d1d5d3b0e7618070a01f09fc1da4fcb82a229827e1c5a50b4e010279bca3b1896290274bc9e90b1e279274ac019029e15525adcbf10a7a2d6a705cc6f1c153a1e38a8fca8eeb42e417282730ee93a0e02280410a5937b6165902f05093576817837299df279439e866913d5337609383d88143270c52489d906fe46f204fc09f07f21d14050854c8ae715cc2ba8018998715ac2b6801895b3283450d8c5d13510966172838b067a2e1a050c09f07f20fec05082590ad22b642b084030c4618748748d01222a474a62bc9e713ca45944f74b8786de0a7c1ed4b47930a38aa56cc62504b3027c1fc82590a990aee74782671985096604f83f9003a0aec12c85531c8243ea4abca0f09ca2872182c3b913a5096604f83f90aa60aec1fd80a11c820c1412c8b8712ae100c2b090e915b1255e00e895702d23cdc20185610ad6006416083d9065e2d1a5c3c305013e0aec1fc8e4107f602842a9801d1e6e255c0b48b870c3633725c3c56b07be0b1400c4b47968e2e1a12cc01f003a0fe42a9895700d609640b48e411e6e188430b86d10ad6006462b8cdd8ac2478262bc2c107b2086c1594bc5858a0f7a15dc745057517d60808c14857f0d8c38842bb813e0fe41fd80a10aa639042b08403057e0aec30b90e90bea2b666f48bcf15b11dd61ca836e8beb15ac00c83fb060a1dd41b183650e22082416085f505651dd620181490c2e2f142b58019050e158485590e9060a1dd40388481058215a456c8c57192f0ce41ed4c57a15a43a438e88b1116e22bc5b18b0f165e2f2c57f8bab21521cfc3a98b4309ca23742ae8d1d1c0a3864741913e978b185c20d84030ac242b48748bc506f240bc4a5c73f129623025e2c149083601c430b840321d20c143ba856115862b665208a33148a3a544a34ac38ac21c74551c8af12972bfc6f44775858e15ac00c877504460f6a3bac24323310aee15f809f07f20fec0508561057642f41b0cbcd11aa474a15dc09f07f20fec05082bf0da2154c0a48e41060a10742b5807100320aec1b08363216519264f089df1d3a2662291d0c719090e662728c1286c3090c84f8284857f186c04f83f90aa639041fd80a1057e05241b082e50ac20c14201856b00320b0c1cc836f06f20e548de849f23ad109e26084cf0df90d8604f83f90aa6390415f85610ad615a400c809f07f20fec050855302920c1420182c306c20e641b78379237a109c8eb849f205d109e8de8a4b0a462da21ccc2430556428c03843618586100c1b1836d06c20a14038849f23ae3f0a1b0c21304460acc1ed86a713da292c5b442bf8292174c309841d00e215ac00c8243057e0a141b187751bd902867208ad922fe006204fc399013e188c87b409f8e8a027c1cc8361014237242a9836306f2109c8608561080619243118d01228e1d4c46a88d319da2cbc87690ee914f286462e89a68b93150428444278c4a109a1b0c0a10732027c182874d06c2449466f82eb204d113621b86a717250d866e48e410c4a0d84213cdc91f6e100c44e8809104e229c01086ab0cb6188c8e4894b084e2a3c5b1889109de232444b909a86c30bac8ec40a18732027c5e280a1152615342a7903d23222a8c0a7836504fe126c8a18477013e0d842d8844d232d0d8624d914308ee021c62b864f0b922b0a050c7450c922f14182809f19ba02841b08fb723aa2b0e2d491c886c3399c050c305013e33741cc80a10b92185456c91d522320d8424d854b161240bc3938ac31df12f163a68bc498af1b5c30a8e66978b1924182809f1a8e0e645e28e671f6e154c8e487130b5233bc3294bc58c460e62324c62507330e6474b809f01420c142018e871aba33743248bc523a2315c7db8e41114a218c043808906661c7c4588b630e8a) (ReplayFast.packedGroup 6 0xe4c16490629fc70b948d1839520c601c40a4837505523f8c1e55063849607cc1424c719476290435b898d122e322c3a98c711e6d2cf669d88a50b5e418a2bac15105da2a4c59e83770aea094400a4d3b8b620bac69d51d59e66351c238902ea3a31af421d85e6a2af3f8403850e18a9e02741b0850d22ae43828dec3a70e9946d65c48d890ead46ce6c48e778ab239da7b5ca7d1ed53b0e3a58ec2a3470e54172919786e20dbc0a49196917f16bc45f5199892a16f28cbc24b00e1464633f8471094907265978b630ce607247da5187807a00ec2f6517b8b1a22c45b18413115e2bfc45b8a9913162bbc5978b0f0ea2062449085e7007612dc8888764a2cb1afc43b515589261cf28a1c7b314ea04fc3ca4c09870e3022893c40318f6027a888c56514b229f4859c55911ba1d02209c4130ce616f2403c76b100e1d4c3ab86b91b120e226d2c4b307d1322e3a988d30f5e2cbc46a8ced1916018c4a98a6d155a12441358167096236941f450a9916222dc4578b63165e2a6457f806312a633cc5368c4b13163244135849102ce3baa0c5c18b02d206d26c6cc4b096e2e9438f88b1115e2d8c5b58aff14fe19846488189052e3bac52c80d51bea37fc6c64dc18f5e44545564b838a6a14121a9c8d306a642ca1d4c9d30d6e27521b0c0e50a1902f605e83a9236a210c05e83a90d06168c2ee836103ee07b40fa900d08e22b7486b847100e205b47fe854f0ad237044e343a9817a0ea45f489ec875342a41b080bd108644440fb8b8316721a5c1d491271e5605ac8d1854e970707dc2ee870f22860ce45c15143a28e46ca80ed01d0e3d449e8a391a711aa2d6438f90e7065e4262888d0a9228e0d8405e8be92221448e52f89d6a223292c886caeb234d43ee2b6854e86c302f41b08b3907361d22877c88311ad42a605e8fa58d1a1d1264dcbcd11012c0e2ac8557185d02f65818a3b0c42291435680bd13b229244c6891710860ee452f88d511a6235c6378b2f0ffa32e46a889ff215207dc7d285a30bba195c78a8d190dc2055c26b82b51cea1cfc69e89ed06f21f8419c908f056e2254073828705ce013464d4fa593b228ec3568a5f11a61ebc5248a411f4a165432d863308c246b2854c9d9149229144c6891720d2270c8988e750c52168c6288b9b1e96125432b815d046a193c3298d3d08ee1f5c36b8287047d22560fb85a3112a177284cc0e7062940ee2cb85e69abb032c25b889918de312a581cb03017a188442181f72076168c2ee8657213207dc6e785a30bba1c7434288af15fe297c8bd8deb0ac235747955099925a25944e489d313ae1ab438e88b7115e32e454c8aff17561b7c3aa8753130e13541e08cab0ec940ee81d871d13aa276c4eb865b13a627244b288ef228e22c445b88af165e32e454c8aff193a21c432e90990dc2312c8e984ad130e15645a5c2671dd52c0e3108b03017a2d2c7de85a30e3a0ee44578aff0eaa381c69088b1165e2d641bf8c510cae33425a5c0bd1f7a18844e489d313ae26bc35683330e3e22dc4578a9915fe2eac3aa8b4b195710dc6558d8a9a73183c2864b4b93a618844eb86ad135e0ccc38f88af15fe1d544e383b714d60a744c388b719722da44b2892d16062d2c32b80cb0ec92d2e2d18843169617740ef82211a723b7a581c0bd0c422c0c81dc71d203b451c5fd4ff7866626ca78cc33313692c0e8a3892d12ca276c4e489d313ae27544d78f190cb60ccc38f8ef516d22c0c26a83c1077e1d927faccb710b93f86076850c9f87051c2a74f9181ee367a245c76d106a122a668c7ff11aa0d543aa823519a13d2e1bf82d506a9122e22d845d0916136a74dc5650eb13576307854e958712040384aa3901638ca421c5cf013d14961bf8bfe817b0d8405e86851e2a14940a485c785ca0e5442183748a4b0d8405e8f150d0e1a1431081490a4a27b4817903d0aa6191c23b8d5d1e960f0c712452582921494817903d0aa6191c23b84791aba0dd47a583b707860bac888452594961c7c4578aff0b66158481e40bd817a18841b085d10b9e171c43a85250d4212744f68ac30a99149643a82e500de01ac7c8839304ee42e419f853f06de0dd4078814f07961c44047871909c63fd42928504895b451c3aa40bd8c4243bc3108361017a1a84123c49d0a9902f63108aa306c2195c037838d04ee091c51d8a410b2a291435480bd076e443464891ad11a611843d78632817b28ec2ca8a450d5227fc6ae814f0a9a11840be8633017a220450e8c6f1669091e551838d06c209dc29f806b0b9e091c28685050a8603ba123c62115460d8432b8419048e246c4c88a3d14862714523914706660b4c77a871d16d22c1c81984ad116e06248118a9914ed091e1b08277154618842e885c70cae10641c6853f04b6451c74d871d116e2c0c54c83b720b2091c1699147116222dc5818b2f16d632e454c83c1077e1cfc39e905921f6059c2ab83331ca61b848c38d709d37451c2a6854f02fa053c40f80bd86de1c34299852b0a7a02f2710ce0b11a92a8e1b086210cae38842b089ed14962a8c38f4e2193da15342308a4b0e3e22c43d7914713d23f844f34d4f8292153a56ac2c505651b765008437143d0d863a283608a7f0bb429f4483872a0dc21b0c3610b46188404f8d4f05ca17740fc81f1090640f42b08ad5239a11c42a583951f1e))) (q (ReplayFast.packedGroup 6 0x30d64588b63201234044fd8c1d184a077c1368c3482c7053405e8d010db61c7445888b7115e058c5b18a9915fe246c4ac8991147a290c5008a1123b22e946258c91183a104433086631ff5058e45888b716c62c3c5978bcb2012058c032cd391f3e27ec4df8c2508a201920b1d00905e222c45b1834f02c615646c68f9f8cbe3d8c612896d215227e26c6c8b116c6104c2b08a93130a243c4fd8c1d184a09b43c287c503ca06dc89f889c844b340436d825b044a363448d8959132228f45218a011422276c60e84110e3a22c445b88af16c62a6457f8661174a312c6488db5852e06e425b8eeb1f3e38ca6c6c25b1a021b6c82a871d116222dc6da8b63161e2cbc69c8bcb153201942df8f6318a21cfc17b89d5139624b44b28d8d13a5415612d81f30e3a30d61788d01116230d463290099412282c4b888fb215131964588b6318ca3d8c612896d13f242a44fd4c658ab222c45b18413115e2bfc45b8a990ffa197c39d8985121e28dc4fd89d5185e1e148bd898b158e1f443e28ebf03ca0b841aa4c35965e2c3c6798c65229227ec5058339082230d27fdc29703723bac7708f9f9bfe39f2112c22512b2264451e8a430e3a451445b88af0a222a6457f8ba518963d1e6488297096e398e0c48764844b096c68082250e3a22c445b8b63161e2cbc69c8bcb1b6a019439f85bf1ec616f40b382f30922200427889711c55019632f86730e76261448789fb141610442ac806514fa377e3be8833009212aa6dac8af15fe26f44df89b512c245ec6484d3996c62c3c5978cf30e8227ec50589bf158e104417c8500844b01ac2b082e5072607cc54990b082c70bc45878b2f19e61cf43a08985121e27ec505867302c5069637981a50e9505360a6874b0de60892431ce670a1908962b081a58b0a05a42a7414d834a08940a68561017a0f1c04f8fe300e225fc7e18850834b053404f82250c52158436d8863034a246c4ac8a3d140228444ed858d183a1c7445888af16c647641368d3905e20b540f08889114236e424a88870cf134e638e88b116c647645088a01147a163460e826d1322246c31486db1fc64794038849502ae36d2431c54f0a9a11c469c41a5834a1c7242ec1af00e10696112814d034a2172430c451185d21761e3809f0ac23f8c0388fc302ae15846ef897f11622c3c2b088ab10c6224442e88a908220dfc813806510c1377e4578aff116e2a644588b2f139626bc477892d12ca274c42584510392262c1d68c2f22f605dc5a98cfe834b05340d2497f9ff60eb62d890a3075a005a456ce7d1a790f1e00f85af20a9058e208850102c640920d2c09f0ac23f8c0388fc30ac2027404f8fe300e20f1c42e81a50dda15fc2c281af0a9106962d890a305ce07ac8ad81a50b0615240738c5490bb22bc57f88b7153222c45978b0f16c622ac42e80351122209c40488ad082216340e4898b0ac6190c7da826d22210f1e04e91ad2176153c7fe816d02d2215c4548ea5075b1b1c8ad414d844a158405e814d146a27444be890704b618a436d80bf140e1c744588b2f075a26ec6498c511812155c7ae43ad817e257c4f2414d844a158405e80bf0299084e7a3850c817f01bc2a7809d017e43d479e414d844a158410988930299084e12d86290db6246c4ac8a3d140228444ed858d183a1c7445888af16c647641098889138a125416a81e10cf2228410dcdb9110d084e4af89ee829b089438e821b059201ac2b088b1115e22e45b18b6b0ffa2d7c804897f0a9e153485d81371f7205348a5817d1f3e0914327858b0e1614cc1098fbd11424354731825b233647a40ef85c10b7e124c2788971136a3c6487c4213875a0a1410983c692ff158404e82c900d645b44bf85b11bbe428c37686c70b0a06ac00b497f810a25fa8b6c3ad03d222a2804c09d059201ac8dc874106f207a48f3854f0a9a42ec7dc814d02fa00547cf82452336193c7de81df0b161c2c450853321aa324c4d98c1d136907a60f482490509086e2b0895f04361c724afc1f3059201ac0378339207e478c8f4919b062a4024078421b916e2a642b0809d043622a42d8824905ce377c8b686a703fa24844f3421b83e60b242a790bb016e053400a8f9f048a193c83d821b078f0f1c15948899236256451e8a01142227142c68411183a1c745dd81e1116222dc27484e70ec636e4587895f179622243bd85010cf2034c8eb51eb8092117a8f4c3451e9d479e4258c9310c5479648d8959132228f45008a1113b616342088c1d0e3a2e545dd88b1116e1c1c3fe8a991e8a06e40dd89210ea212ec35f835d03061d928f1c1ab10ad08962b082250d0240f28ecca3d140228442088fb49bdb05c42c24225817a08942b08feb1526153c85d8851029e4762112c0bd044a15847f5854f21762a4c81e8149029e476445490630592092c04f8fe3071a37b411183e3036603bc79e51e1876e0dda8c8ca4b08e2194a7f5c5af08f2428c7a88e9494970b947f58070844b027c2b08225207a3f8c1258a73152621740f48ded13cd089604f8561044a40f42c68fe30ac2092c1648a7323222a4c45485b103d20bac6ef81dd0d4e07f45259082a3b316c47a88016a32340bc8c88418a3af0124247845ea3230a1429f81df03d230744484225813e3f8c831839500e208940d888569fc713848c842259fc608841128f96a0c7) (q (ReplayFast.packedGroup 6 0x324c61a87571c6636243e9816502ba0c040f0918a8cc716346718411183a1c7401488b1116e22bc5b18b0f165e07245e58a9915fe309470c91870eae19d445291b3135d12e647b893512da27244f889b30e3a22c44578b2f03922bfc61a8c09236912be4c0890b13f228b45048a3d137a1c7445888b7115e2d8c5878b2f17962bfc2288c090ea61d5c14d8573185e223c36084b9095e3fba2b9cc430e06300a050c0a113ee281c38e88af15fe2eac3a987570d4e0edc69d8399142a15d442885af08f222f432a82510ae640f2050c6290db61634050891b12b226445008a1102c627142088c1d03c6078444484950cf2221c4458db9115902862c680bf0e3a22c445b88af17962a6457f898b17121d4c3ab8663230e1a9c05083b716c62bbc0e48b2f161e16342088c1d184a38641368657114a26c4166902f0dfa2e641ef84df04a23f52452cc0903c230bc6dc88a10f330bd427e466393e226cc4b6893511ee2cbc0e4845118123daa077c06501de1c744578aff0eae0edc0f489ee81df019405e866301de1c744578aff0eae0edc0f489e68cc71c744578aff0eae0edc4f281e9817e0c2a077c66301de019405f81e900e2055c5e7858d19c61d5c1db830b13be16342088c1d0e3a00a445888b716c607245e58a99184a38648c386751b12271a0f4cbcf04b616346718757076e07a44e389df126225a4479871d11622cbc0e491b283d30b240f4466380ca141e05f8bcf0eae27741db830b859a0ce481f83da83d30ce41ce83da81df019438e88af15fe1d5c1db91a3017f19fc04f8fe2814310644ef4065817a01944aa898d147628cc4ff8a490b1a02fc520865f0d6e03bc50781e913860c2c4ec80a118a2103c20388c711922304637888315fe3cdc3198755096e0f1e5518462861729041d68a3b0d6e16344ff898d12aa245c1a7850710e6234c79b8ba50eaa12dc14b818900fa33fc3eb830a875b29fc52a84508617197c7788aab0c6a0e1c4408c2f19da310a0f4ca3b0d6e29242b081e913b237047ec41e994761adc52489ff0ac2141c43988d3173e1d5450e83b7152607a42a7913f19be1534286814f114a23b4307804d08d20c2a0f4c2e500de07cc8d289ec81df28ec52086b71466292432f898d12aa10447e490c912a63efc25b818910ca1d945648297174902fe0328a490ac203bc1e389c303d2276416a80bf0a9e02742a6813708e211dc0388143028e389445286c70586093c8ed83ad076e195c83540bf817a158405f41e98ac240f434081e8878f03bc2b080bd078e153487b847122ad0f1e2b080ef078e02f405fc681017d0f1e112903c81df019452480bd146628ec2c689ff141e104433183c7138603bc22886751dfd03be48b8955131a276416a858d01de231c676883b0f3a310c56384e909ce07843b187850ab2035466740ef93b20b541bf84110b1a1d042ab80ef0b82219443788a10eee13cc18040ef931a302448b8c2f0fa21ecc16a837f082218a42c6895501de078441b8db90f3a1ffc8c581831be604f21e3c561034a019433185610f3205361e3809f02991e6603285610deb257c4f6466380ca15840d2903d03d33fac16481e9071a27b21b0c50109f2035461842258d02418a0f4c24b0a7e07a4452414d9fc601c44bf8fc3114903be208858d181207846178db90852228416c8a7508623bf43cc4065817a0534680806512fa28b486389f7145e28d438e88b1116e22bc3d78a9915fe2e946258c91052e12dc77084310fa6202c61b83b9062e3bc433382610f0101960a680bd1a0201944c88a3d14862804881871d116222dc4578b630f5e2a6457f8ba51896324414b84b71dc210c43e9880b186e0ee4778866304be16fa032c065029a02f438e8d010ac222c45b19127044a1bd407782470d4503be4588b2f0cae1cfc632850701de26fc1bf89d4844b22c45b19127165e08946c683611a72197c8d888b116c6197c7b18b2f14da22bc57f87af0d6e42a4648863506a2259269cc8b1165e275461a8db51a710d864588fe100e2141c1b08db5859a27a261ac6751cdd0d861b08561186a07ac809889c9b1b22c45b19127044a22bc57f87af165e2d6412d82c918ca34e432f806314da077c1bc8285046a18d47f28751224134e651b89d5137e22c45978c9305aa0dfc0e4890f130a1ff45b584ef1c5627a471e815d065e0cdc1ab89a7076e3d4a632c8b103e6141c61ac9fb146e22dc54c9107009a141429a8a19086e2de40fe8c34844b22c42b08507146e27ec112854f1526153489f8149029e2274038849908d2005c16188b71532158437e857f0d4e14d45ce8a18986b08a419c89e8844b22c428382c9044a03ba283cb2f16c613bc2b0865f1b823d8c35b89811fda27e2077c8af14d622dc54c8a3713f626fc164806b0ac22a4c4f4838d23d203bc4d385070a6a28646598bdf8ea2228a112c06f11621ebc2b0839303e60b9414291a5046a27a432f91150c7101960a680bd00ca25f44a28a2d218e27dc517871d116e22bc54c8aff174a312c5cf8f4682c72f7c8ec4065817a0534680822502c61c7445888b7115e01945b18a9915fe246c4ac8991147a290c5008a1113b647645d28c4b1922307420886610cc636d2032cd010db622c445b900916c62c3c5978bcb00ca0bc44588b2f16c640246808c3500c629b4679826b18c9) (ReplayFast.packedGroup 6 0x12f47dfc49909c5350e1738d4294cb01947f58a6484f709e413d831294cb29945088a1f146a3fbc523899112361ab45008c5f89ca10446598fbf10e619b43358c5e94cb29945038a1509ca27444be8fef1462251448386ad13ee10dc657917d07720b6c46a8ca9975a31bc654851d063617ba686c9d71436436485f89a90ec234344224a658b1a3fbc7fd83e7143625444c48a0d21b227f485f8411175e343416d884510e6234c537909319663f1433984db0d7e299266fc01519bd3fee8e189d69f3f2bfc8bc4ba98a8a2ea262fcb0f1f3e317a7f7c62500c93fb61dc89ca9f3f3e7c27e4feb8e2a3f8e29d852b02fa15327f0c6b714313f5635b89fa9f971adc50543679a02274c51b836714793f0e13c827f07bd3e7e0b2803286cf28b45048a1713f2197c20883669ed707d41424f5398e62a3240bc0d5102d3bee08180cd1df5376e6ed8a1c9e8f07e42ee4f3793be26c463b89989e53132423e4eff942a286c7cc8a170d52286a77ec27f1d8705b40384e6f875639560b6854e9baf08d46eb4df3892246626f6c9bb0b1a26f205dc0bb0a9d375e09b835c912b0ce444a495b8b2a256a6e3c9651ee136d623b88d0826706340cb81329b5f005400b8f2910a1366e19c81eb0629364608288ac924f0ce44934d0da1b234326c6c2c707b103d607a8a469a73284450f8c2713890dae4c0836b12d9337e00b801910a1330666089f6864317b419088a0998328b450383991429322e4f889f3136613942834c7183621612632cc7d0e7d30e687b854f21ea1432618c70d061d308e38680e721fd304e23c88a8976f04240204817819a205a5c1cd771b8d2cf63a48745072e0e9c251849d15df4564286431d863a2002551c58d15452aae542874895472b1440b85bc94ab38fc843497f8e3a22bc57f8a5f135d074e15381d30419257e6b48d9a92b3163462448f78e9a43fc0738a6291db0bd42e040bd990e28f2032c065017a189a456c3331871229619a89a8911f094c0ee488b82de05c41874889941a0f9c508488794360f9c50f480799f61d1237ac0ab01b11b066dc907f14e919e617591008cc70bac1ba45c78de637b45b045758336375a291c2a906e1141e16a88a089eb0b143638fce8973090c1b744af8e9205843a28b6119f605b48424465a05e0f0c1ef43f596c62dac27a88008793006c07842c99842034c5db88b081430ce40f9822880cb01948db80a100ca0b242b08beb23bd0c8e4fc8d4b13f50b261e4806482c71df48f540ef85ea2f5a050c16100cb02f403280a101de28cc6388a4881df02f403280a101de45140b190c7198243420b1cd01059226044a4890b13f228dc50b865f0e3a312445888af16c62cbc57f8bab1886058c6798a6d1caa059c4038c2f03c20bcc53a84ed11410b2668082c919c6069421b8d1f0e3a22c445b88af16c62f2c54c8bab15de0dac6d78b78834b286447f897503490b2647b896d13f6069635b8753191643c2077c0a100ca02f407780bd07e9058e33a8c49029b09ac39f40ef8a46053468080ef13f228dc504865f184505368818c8481df2f3c68087530eae2e2435386b7076e26144a6890f13f6282c38e88b116c6053461289bf235a195c4f482cd0616126437e40a181de27fc0328a3b017a28cc2c68ce3131a245c05083f5143a10dc0b189d90592250a0b1c0ef13fe28ec05e80a107ea287421b80bf00ca28cc2c68ce3131a245c0d28163059323545d68c6f16f23954112ca9b0a3d058e3a987570d4e0edc282816313d903be05e80ef00ca02844fb8a2d12fa241c1fa8a15086e347c38e88b7115e2a6457f8bab1712304c72a8703153617b2077cbcf044a01943ab80ef014202f438e83f522f2454445b8a99179622c45b180bf0eae1d4c35386290b1a2bbc8c3836b1712449c16484650d82273421b8d1f06462de2232c943135d0b26282850d01da1d2c03890e1059244221fad1ad1cce2e0a112c0ef0142019405e8bcf034a02fc3a987570d4e0edc28285350a861c744578bab02c608944f3436b813602544ba843708b908964cc89e1043710dc69941a5813e399c782874a81df019450080ef0a0e2f3c4d989c913f225b449a88f70c522e2444340ef8142019407789f90b1a02fc7fb871f116222bc5b18aff224e06920f4d02f232d06963a987570d4e0edc28289dd02c70b3481783df0afa06c476140ef844a02fc8d18a4b00e20dac7f085c7013d02863148065017a028448b8955131a28ec51989ff1492283c2c68ce301de270c0a6884511a61d4c3ab86a702c6250c4ec4163876e283c4ff8399143a15d42b481a516790536208858d16c62cbc563841308a230240f08c2f0f0a10a46dc846510020b643b1843107e903be50780ef13b23554507858d13fe10445b185bd0cae058c46a8bad073228742b486f50299058e3ab83b703d227b2077c9ff01de211446987530eae1a9c1db91a30cfe2cf41cc8575143903be11289ff0b1a10445b185bd0cae03bc46a8bad073228742b4903c81df1d4c3ab86a7076e2cf47e589ec814318a403280bd0db603bc25780a102c636444e841638c5212bc2c684b9123625645008a1102c6276c4e28c1d04da0b5438e81e1111222c424a8801043619e225cc58d0c5212e46718663127225c447d89cb136a221e38e86c185aa0dfc45888af165e2dac3fe81c915fe)))) (q (q (ReplayFast.packedGroup 6 0x1e527fdc6db1ff53eb619381050206425a5d7c5631f590f5e2a083d6887710ec5d74dc791de371a7a2c0291e892d6e2228b5aa1971c3c8654b8787862e1a84fc2e5213d32b600c8cac9ddf0b947774daf803236ba12cc3c304b11dd60378774a12713bc887507785d643aa7ffc01f20ed32d616a8cb48f2b13a43ca40a1858e02827fdc5e1228d369616a915c87ff1c2c1ff4cfd8b6233f2242c4851b493fae17890b49f2b023c7ff43e9890a0fa2765c5a11d953ce61b191949dfb0fe479c4e6f809627b26f8c6af14b132962c68a6698fb02a48c54c279a022002473c49d0d3d012e0258247848e1d243a2828314ca39ba025cfeb00950d9e3d681f7046608bc160820c80970d9c2e38c7d00960cf46d08ad30e161c34473903f0a9a446424e85d691cf0c3c078854e8f5b07c47ca404b98fa0d9c2e38fbd1b42012c4ed891b1322284450f89c5135a0cc408091511b3e2a2c3f8837b06fa2c3c6139173092200ca025c5c71b423ef402587ad142e280c4e68a1b136e267c1bf80d306620bf43f1884d95fe36ea3d6c04b0b8e36847de85eb0f5a23bc4b289d3125a26bc4eb89971392008e08083310d5a1394658843700462c942b28761070a0e1c2cb8599108a21348a18b0f180630ba3d6c5c71b4217ac27287ad137a26547038a5f11aa26cc5d68ca48f5b171c6d085eb1f7a0dfc3d6837f09ca0ee454589a512ba239c5ff45eb941226d45068fed133a1ab42f588a28f5b3fec4d4404b8b8e36847de8f3b0096280c4e689b7133e0ee41bf80d306620bf43f187fb1be1012e2e38da11f7a3bf44b289d3139624b486a89af13aa265c73f80d3066204043d687f1108a046c5a88edd0a3a393c67f843700953bf62e38da11f7a343477e89bd134a0dfc7fdc3b915153bf62e38da11a1a13947de8efd137e265473f8101108a147421b89b29dfb0dfc27285c71b420ee454589a70b2a1c243ec8df19be22e6a545c0d306622a2a686cfbd141223ec4b88939136a3fb45058fcb133a0dfc45183310fe231cc5b587fd1cfe235476d8acd1e9613ac3ac81bb0472158c2b28a5a97ff1ab41dc875511a61ff459788d506fe2ffc2ac85571df931f64f789c70b8e0d9c63e8ffb13ce277c4f08deb09ca0b6c52f88d31cfe34344f44ffb8b8e3fd67fa804d03ee0d047ca8233045e0b0c1064ff58a8e0d0c39b4efd98c63bf46284c7d8b8e27847de8e0d138e277c4cc89dd136231f4080833100453fbe34e911b0bad34362d18d0c9fb7168c33d85d70bb244640fc81f120193cee2d1867b0bae3ac62ec911903ea07b48064e55a232175a686c1f7013a2af2654d119191745fc7928652965b0d2c39843678b8e2cb41b38a35142228f44ed85c7143e280485482db076313942c68c8a86cf3fac1d88367145a28c44e882db19510d9e1d88eb11a1a282472a89f90822171c6d08f3b06cd36862a38da09e77285c50485c7134a3c044de8ad30e1a35242a780f1124d3c0616d837f06623c0272ace5513c93bf63b58d3d0f721f5c63982db1a4a1e741aa817f038e08047eb4eb19ff6274a72ac9e71a1b0ec42e38d0d1c1b151c6e04d0d8b1a0f9c6864dc186961cda31ec3e721b10ec61d883470b8e2cb44e389e713ca0ec44f0858d1c1a171c2728dc106863ef440088730c7a27726e0c32f0b8e37041dc82db09ca16347d74e0d868e277a1d8c5c70e6e151c02683b1055a271a1d8ce0d076135f616682310466072c80f81fb07c60a046be4e0d8b8e1cdc2a3804d055b0b3411882330396083415782ad0dfe15f41f04dc185b616344cd899f09ca322e706863c876327942e389df13ce1cdc2a38c8b0e621c341d8854e99171cdc2a3853b1f7a26c46458d1186622662645cc7d0b1a266406982fd0fd21f8c54c8c8b0c7a2782444c889140d2f4e6cf89ae876303c4187831107623bf231ec4e50b1a1e6c54784111966424c2de86a71fb503c605b816b01e113e62c6841109f1171e31e85c70e921d1472a8b388cbb1d245fa83a68b8f18f432e87490e8a171c1418a651a2e0eac34f816d02e215442c2847709c529963a483a3154a153227cceb109f1197631e82478e921d1412383a68c7b019431e906b1fde18f4032854120aa399c04f84a32216453a31eca65141218f44de8a6500ca19743118a2c8cbb299451e89d31fde28e44c08949121601943348c51118e33b441d89f91fd610446f78a170b7a078c2728c11180613f42ac80cd1e7518f6032862314ca274c7f78a39147a344451b91470cb628244c08949121628b468089f91b82104444b88d317a618f432e86df02ce0e0426a8fd39b121d52688c0650c4629940328d111fd6285a688ca65141228b47f789d3147a27e42088a390cd20b6c2728a6f0b16279c04e806514ca3fbc68887271a9242ec7e94d1186823fd48e0801b05ce07ac6884a6580ca188c53250f18a8e3aba870c5951649227e44f845c9873449c82a4a6594ca019482a915f1871432644383e7111227f485f8fc899533fec1f38a0713ee285484284e5077210dc4be8945120e45f446a8caf195142c62088a6ea153246c4c88a47146a280450f90a318bd429e156820ca1471ab452350858d5a28c283fc9eb07ce2792669ccd3137534e669c89aca0d7210c82a493b8b4e24ea831c09f20ab15042825013802e429a445d03f11160f72804c57f1f8b) (q (ReplayFast.packedGroup 6 0x1d245fa90288cbb00f401c803b1e1d13d623c865487e31d5c3a983b70d4e34ea112c04b0ada15ac19e861f0e6e3f6c2bc8577044a0b141f082b10dfd089636c83cd11150696025856d0ad62e2c19e8561034a32b41128a09142e28b451e8a3909ca19a48bc88d511a62eb45978b850e7e26941bc81b307c60a8c1ee4225971608941e3c8871429089644484e515b60f1a0d2c04b0ada15ac19e8561034a282450b8f0909ca02fc6808aa2834b012c112804b0ad62e2c19e856d0ac20fc450f8a1520a2069405fc2c50d8e13d41f1903f017e35ea1f8c04b0ac20fc42c689f707322b5c4a1463d8e961bf2112ca0713e2280c2b084370b1a23ec4b88943078e338c46a84eb175a31bc1128b7882bf012c2b089bd136e26d40af863d1c0e1d4c46a8bad073226ca31ec521136a26dc4de804b0ac243f47378fbd137e165431e415f809626d44db89bd12c223ac29085611376057c4e08e0707ce317c4d9415f9bda26d44db84e521fa057c4ca4521938e26c4596865d13ce35a467c804b13be27844f783b90ac216cc46987fd165e23545d68c730e0a38dc2cc859711e624c44b489eb0a42040c53a8763111a155c2ac87848a431c0c29085e31fad35a6025856113be0fc44f04d0d8c463bb267cc61f1fe92cb64f389e1165a277c025856107e133460fb87ad198308cc11782a104192cae2d18e489547274c6bf91789117187c19e8ad30dee1c34347888b0d390fc627283c79afe250a09dc13b0022283c50e8917131a28ec4ec84e50ada15ac7128065078e0fc42c68595146629047448a490bd62ffc52245eb858a19ec36386f887e3287451d856109ca35a4422839913fd0f1e4f680118276158400883c7139a274c4e5858d0b2a27444ea8e6f13ae1ab43a988d5175a0e644e443c78b1615ac2b083c719a217ac51e837f07e228e4551873f10e2195c3348a37239a28b488c8a8695473e7c46043f1942e28242b083f08bd733442c582f10b2a17ac5518adb1982287c8518a0107322eb446a8b2a99830dfc3118da115b23844356875311a62cbc39f86571caa473256dc58d0e062b6c50a4aa3a1fa2a8c30f8f3b1c212a8e02682f121ed257e0d985471f510f1e2b083c70e8a2a8c4f387030b2a2784660868312be28fa660c58d0e062b6e5188cb113ed2a8e7d281611a010f1e4f3856113be1c0c2c5856b0b1a16541e385b313ca23543118bad1546330450f4aa38b66234c59782f118ca195c2eb9119239a28fc50c895f996227ea1e3c9e50c3e3cec4f44011827615840088a09142e274c27282d5114221944f383c7147a2fa46ab8beb145a28dc56d8a38878f282450b84e513a60dfc1e383f1a1fa31744d243c793a60dfc16a88a1118235a446989811216252451c8c5112be1d046048c630eae12543598d88864718946e040118276158400889cb139a0bc44e484371f7a4102008c13b0ad615b42b082d506461d143a4865721d62fa46ab8beb07461b4424084a1154600444ba893d13e6286c50a8fe114323a342088fc910ca29bc1f8843515fe21f43ac83c71dfd004627280110f3e1e6c4008ffb0f7e2a6444188d3073227ec44889f715721d645bb8235076e07f47a64aa394063f2c551854721852a8e2c48fed03661d644ce88d506623d4a191c2d50276158417890eb0bd60c8c5518a1e99830e645004b2ba2a21d6231ec4e50f3e33e43df84371bba04044cd432385e215b42b5856121d617ac191863d19822cac3118a14998315846d083470e6e15e40268b2b20a20b041f08b7504612cae16a84e519f2432c85f463d85aa18f445088011182234c6498c0918a211442ab866912a2244c4c491b486470dfc17890eb0bd60b5487e8d0d165613943cf87bf07320c8c30f89f696570b544cf8943165631aa191c4e50f3e200467c87bf11a610dc6608f3b0645343631285b505e201346be45eb9422280c68688890c4636842f54d0d940643e4503861f1e76368468650f9a1f243f63128da0a1f316d402690f78c4a35f61a38d7d1add43ae4ef89e109ca0b543cf87bf073227722e3c2c30b8d39be30f8f3a9c23290c1bf88a699a32fa46ab8d00965b16344f24adb9d1a27e2448c0150032005c4484011946227f42088399108a2d8c0084aa3a1fa2802532c62516590bbe00e801f05dd171e31286f88277012c2e38a3b1cde04ec5328a4513b2163451985951d12292450e8a0f09ca263448b8bfe94cb163451985951e76290209dce6f009604ec5198be9009604ec51989d905aa287450784e5147629241bf88a10e121e7446087e30fb2299456d85a30e7e195c5514adb85e241a2532c04b141e276416a8a1d09ca1c243ec88a10fc623043ce813b146628ec53285a30cf62a8e46a89d906fe0b544aa898d122e0bc439f9131181233dc66885571b1238cc1de826d04c61ed47084a658096283c4ec82d5143a13943ce88d51142230451d8955131a245c520837f0e7e30246488cf70cce19946c4413b9cde012c4ec85c714ca04ea336c8830f3504ee16a8a1d141e139451d8955131a245c524837f11421c243cd880110ca23043fc87d9153221148758a450cd2104c33687430ab229f45518adb1c66040c1968201173604ec52c50eb941e28741d889fea1971ab44af466d8cda078c56243538cb60d4a446ce7511192a2e1698a8aa12f0bb4865479585b2) (ReplayFast.packedGroup 6 0x1cbc2bb86ff0e023754151822d05d60a040fd42598586189438682a30b8e35ec1e8870d1df20ddc1288f10849b008c3128e0d009a0964161824d068208c4119820503e62a4c1af424d80460964161808b0c4a383402680131f0a093403490950b8e35ec1168281207a1a8a126c02304b20b0c3128e0d009a004c7c2844f0e620cbc2a78149031612e43a583b51a0e09341b782b305a207f44ef8d0113c2139440087f1065204044cc44b98586022c04786251c1a01342e386c71baa0a8c11682d103be34044f089df09ca22843f18f36889f0b0c312870d0546171c6bd854f07a3052403883b509710a8e045808f055637541bb836f045a052480742598046189470690eb1d4a137c72f41b585a626544d989bd1376040421b84111ca1033e15186fe802706d42b6856b0046187c706804d1ea63a941618b81019e052400983790a461c34176872f01e615e40ba401380463e140da856d0ad6187c706804d1ea63a9412c82c30ac2004c03490950b8e08c432b83d08027008c7c281b50ac2187c706804d1ea615b42b58ea504b20b0c5c080cf0292004c32b844f0e1a0ddc153823107a30cbc1e889df05a626544de89b70cee26fa227c5611c1a3e1475282c30e5e1cc42bb832f0dfe0aac1bb82d107a327bc4ef83d1136e24744cf43d1933231744d840138586187c38085c70aee0aac009870d06ed096633d85a31ea106d601181b509be096472f41b580463db40da424d95260934121835fa27e021a12cc61f0a8e1cbc385854f02923fba0dac61f1c1a013475282c31702353c067c2c30c3e1a7403885c703ea375411640238e36008c00885210102033c0d28b8b02bf27444e989d707ce276a067c71b0022148404085b3009a3d4a040c15f135d008e011856b0ada020422785611aee06d465688890786096485483c709ca0d7c0ed8b85108a2d8c5878b6b19a61dcc16980d318ba0cc4201880105fe0de42dc80cf04a222fc6a3853f10a10d7e6d083490366151c7d4822707c106d60408d77004615840da85b30cba09641e1835f07a20d1c5a6465d8ada15ac2b08cc3002a005c82888911e123d5c0108849113916ce3118da087a30de420c86231b42474c46a88d318de2cbc1e890588a970d244af41b58102008c0da8d69205e168c3868ef72232152c5438374836b2adc040c0230ac206d404080230ada15ac2b08aab195a222412890a90b660f1c44588d509ca0b945d68b8503b60d0c459870b0cba0e545258f9705023e3232ec2e500de11c48c886550cae01a46b6865c9167008c2b0808115562224854888b078e13942d988d5175a2e140ed88a78a8e2ee2445c8890b660f1c46a84e519da334c169879d15b6279a040c0230ac206d4040870d0e16222c011856d0ac23bdc88c854b21f20f2c87285230cae0de432ec5b311aa234c5d68b2f0e7e42b21e8cad910e2229a040c0230ac202040dace2123b902065848e431dee0bb4609402387362c9444490a9010206d41a783d10a9e43c4078802307160cf461843d1836a2c94705839b111242a4040834f068e008c17288b3071607cc18781eb1afd008e1e384e51a0243a40118a2d137a27e416990b080470f1c0ed84e5228e340487490c907a219744fb890712fa28c416980229c17151c79f4b259c162c9271cc04d0465382e385854f0a9a052488c8c6b0e4e4022635d0f70bae12740384b25956e06d255dd08d0c650f4682c89b3132a26dc43c84371e610d7e4e282d3147a290c8818595164902061cd8081111242a40da8a93013a472417585b118d60edc1e283c3195a11dc8e785511576195c1af86a7098616140d983d101e2076c18783c71c7226cc4dd8fc113790f1e1e38a1698d72a4c04e91c905d6222485481e923aa351c250865706f20e2c2bf854703b63c0c67687e719a6108e1698c6a83b726944d483e7134502060da85a31ad2027421181db08ee138c2c2857f010206c439390f700e1076e04e8a930b46473c7378550836b0e6c87d839b1eda06d4385870d03b6153423089ef228e279c4f589e90b2a196c3198e0b1101076e0ed83cb21ca3966343903c83b735a454991972346027445481db02923c548078e58836b0e6c0da90fb911242a483fd07f13cd2c9650f8a111402139459241b59a6e153c0a4854d15263db4454847308da138c2c281b50a8e15fa87cc5a306ee2a1e3238a868103027454985a32176153c81e8d3716120db43438080a1ef176c14085d6a1d7053c87d50a9a15228f22fec34b0fdd0e6e3a487451aee0e6c81484a1154a16142bf85fd0a8e06d27e8c9bd138a3f444dd50cb80da01ac3524fcb855e19524a6cfcb14111d76487894d130a1d72861c907128a25f43ae5041808a0104299503ba03e0dba7fdc9c505a6271463089ac9a6f169c69b45238a460dd27fac65f137d3f6e16182309c870bac7214f9f83f63302787cf0f11a93d4e311834119a12ed65da8c4a9e1f1f9c79b43b585060ed277fc4a308552aae55587449def168c6468e6f0aa5395e72b87409d1311dc2a94677820219dc6a54e6f82923c52724c2df0ec522264448a089b47195c6d14e1180da01ac3504dc180d607e455f4d7f81e2427a6b4c5a30d0a11c46464cf98c460d047c94ce385ca0e547cb830f03f2039c0384c5f8bba027c2ec4b2d9dee095a21cc43920752a8e0818c149117))) (q (ReplayFast.packedGroup 6 0x399c8e5510983aa1c34387844f0c121b3c31f91019c82005a87fc9d9196a270a723c5a1102105ee0bd8e46a1fb166c4004d9187823642809d00f141d3c2e4f2899905b63c2a138c68104e21be26fbc0192025124e6fb8ef50926125458d50fb8c2e3bb287cc997084626ba44ec019002a005c44e4f7b8cde3dea83ec5a120f943be3858c5ea1cb187462950c987fa1122785c9e113d22a342c78f0aa1831efc28e46918d221bea581ca11141a119c503486d802a21b2446ce7516062232856c9e113ce277c27289e5138e329616d8ca4a1530ccc4db509786662702846c58f20370ccc80d500b8f0a30bc3b1900b02063b7282fc13d06b541060fb833f06192b7e01e803915be24f2805ccff14ea040c7274f7d807a00e4120893c99bf414400a8019002e402c66f8e2f09ca3df444e503b8b5a081c227503188222f5a80dc2d31879403e4ff841114653fc62d08ff09fdf3a344f24fe38fe631aa7eacabf03ea01c27dbc7c303c93e362d0903082e30f6c1f0902f207e0a0c0b883b29efb163c2834d6393fa30945184b358e92358c3a24a03940628344f88b35141138c60a38e309edb04744ae4b7b946a2dec51e45f5943e26b44e283370be93d4e51e89bd1ed2274a79fc333066a265279cc2e9061d3cde0fa822a9e63291c4e0837f13ad3be68de83a720353bde521858f14693aae2d585ad010d39be4df89c110e2271272fc9c913a232cc4e64e519e4a4582710c5bb08a9373e0fc8dce95771654354865b15762cd26bfc5850a86062a6bec04d045935b62d381ef0bb135a6075831492e725cc38e425587ba09541f04d639a463aaa6acd1771161353e783874899a7168425c87f30bae38446354cad8b5616b40424c5d8b5622d400c42bd871a0af41ec4c13870e38aa5f7c5a1083e34dc38882ed12bd2ee60d38ccc971f2904519865f14912d36104906c967b40bc1b74b2d8412182a592c3fd125d17f62a285fc95b715043974ad99cce19442e5ce670b96195255ac6570ddd003e007850484272cf43a4800f04252a063678f7c9297112429048a989720ff429045c78d9e19521cdc0450086021c4af860b0b521b52151cd4d13ad02fe224860a804706941cd82a30b5616b42d48023029e066c2bc4023834a22a43898c3b034a1c4c1cd88a90c322a4c2b580bf0b8e0054011829f17dd171e0d285c7054522a645488b38f1e0692454c39b0ad60694151870f0b8e054400a85230736069415185a10b5215841bc88a921d222ca454d02910cf2a947db45c78b5a16ac45442a3854615b41cd45798116021417684c4857f2ad400b42a38546069415f86190e260e6c3968579002e2b622bcc6cb058a2fbc6bd857b08c90afe1cd856d057e0e6c0d287130c3a15ac43385210b8e15ac56d8ad8857f069430e81a511160694389839b0e5a219c88e82a700460a9429082a3008a0ff415f83df0af21cba15fc1a50e260afc2a942a38736069438982a30c321cb44a58ab50ada005a4a5c1a505460e6c2b687130c321cb4433894b12be0054153802292971c4c30c872d00321b2c1528a930dfd1cb626584cf0c0d0a8e0d2888b05460e6c2b68aab034a1c4c6b187110e5a1d248148f3908da154a151c1a51116069430e82a29167252c4f744c5965a0dda151c1a5098a22cc1cd87130ada14844338ad915b60a9c1518023008a1c441fb82d10bb6077c2b08b250a8e2a043984b258fde17f4540c32f15012b6e36782510caa008c23c804495b315b4661801512bd0a9615282a10c112a4e2bb872e854f0a9c155860885470e6c0d2856d0e2622cc88e8867098a15841048ff9054a0a8c16887311c1a0cbc026822d03be2a067878de885470aac81d82a291670e6c0d287130996133c30e8606873706943c781a5073616b42d5913a8737069438988b307361864549453f9376285445189a287a314fc506439b834a22cc540839b0e262b6430a869b013e22d41e84ad9834a22cc3898a938972153248ec24b0d02193a459c8b312391dce0318772923b069430e81a50e262a4c48e42a3854a0a8c115834b00992a1e4fe86ab13f5219e2908b7510ce182252ec6ab0cb2163c525c63321de1d524afc043008a183248ec54d0a9e053c29083fd008922d62218a5c91670bac86081a491170bac860486d8032005c820484993ca27a432c89ea8ee737bc4fd467785a626ea32ec60d0c0e0abc36a45c79a761b3c00b45b3a0be236229fc6ab141514863068dd50c0d0ed630e8713089222d41da44c585ca2aba25cc4c9098a181a227c609099a18321e8d0970e210ed622480430c19076e0ed81e8855b3f544fc42258c4a38320edc06f2079069600887150ad23f8a067c1db135902fe03480cf079502062ca86348097148c29f82eb010d008e1768b8e80271ab440940118e36008c00980110096148404085610ad615b419e8225034a27344e989cb1392402c4e8858d017e0ea443640138046004c87e804d0c4a0ab21d8c4df0ad61bfc1e9858486bf35d434e42b38c4a35f4706804c855b0d1c1568d6e84b30de4126cd590ead06d6386870b04a22e32009c0230c4a3834026824d0ad615b475282c300260d0439b82310aee0abc37f401380461894706824d0ad615b475282c3009a004c12c80690dfe134c4ef89e109ca06d44f389dd0762279212cc2c30ada15ac3128f8504b2) (q (ReplayFast.packedGroup 6 0xba417381a301da03ac038804d014207f42ff8043117e141429a82e514521c744578a6b1426248c7eb89ce8b97068c18482e70e1a03b453180eb01ca16a419c895f12f6172c474497b894623a6038804d17b5172e38685a9150201bc24e8f770802180c026822e834716a447486890e1a2a040d190190b951a2680c89268b970ce480b8f2b124e1a943618f76834723a419c85a90d06298c030868917ca0c546188d9b1f2e0ba41838f250a1a0fdc2e5860d0d9a083c6ea81a302ea064c1ec48e99aae185c30d8339202e406435248d98d8616a433f86fb09321932455c67f09c21bda44ed02f078a0f7a448c54716e521b636586c90029214e2a4858290a338cc74d8a5890970e8c1ee482f8b523b4a413caff14d6250c28a8d9e90132c8c6cf46d3807200ec60a429b8ea60a6c3ab45b3868a2d122a5cd570e920de421187eb162a1fa454780d313ba104427e87450e0631ea262c41113350e6e28285090946183a0f4cd61140d076e2ab86650e7901162a18504807f03ec3af403597121af425b85ee8043185c2d0860c8033213c24a8c2f0ab609b442940159d4a005c00c8015004241440228e830a6a22ac1cd8e25007e00d46fb82cd0e3a22c45b58edd0a9501160108b4120a100fe01a8df7059a0084828801700320054022803f1dae34fc30d90890e2e1b4c2d9822d067216840fd886d050215dc38040358042414401a8f0916821c5c436403580424144448839b1c4a1c744578aff116e2a644588b6b165e1ab42f086db0032005c00a88271012321c3aa85611d0614f429a8f5711560cd46a88a5f109600d47d391c907ce3dec43a8e2f05a6361463b8c6311d100d600c8015002e0e6c712871d077e0cd445b8a9911622dac5878b63104e20245c58e2f17d20b4c63b80d31e3a21440f18ccf0b1a2df40b38df31dd50086288839b1c4a005c00c8015008a34fc448897b105e30cc45888b7115e2d8c5978cb915fe337c7d381e90ac215942b180210c2e1684305860d0d4e1c348cc875514be38bc1db884b03b61312010cb6b165e2c3c5b18017003200540228827007e202469f88510042186c16690891306152c19c889d182638ba010c39b1c4a36bc39f8019002e0054428802108ce059c4138035130e296467f880d0fb623642ad805d09ae396a46cc39b1c4a36bc39f8019002e0054428802108ce059c2728c0311b1260e30d8e7291b3006400b801510a2209c4048035004236bc4c3873f130637ba0f4c39b1c4a2bfc00a8017003220bc0228827101200d469f87530eae2a6c353829b076e2274771860b11b2186c30b870d004221446d789431a3a2ebc233873f109629640b381e9101a12042ad8a7d04d637ba66fc019002e00545c58d57170635dc5f48cdf115530ce1cd871d1c492a6e00b8019002a011462c90150c3637da4bdc97b11223c2421b839b1c4a006400b8015007e34fc032871d116e22bc54c8aff14d62eac54d8df7059a08c419c83451c5e3d5c699810111461d446c54a9b99ee10dc4138809006a1ab46438d8b0872159454d454b8032005c00a803f1a7e08c4116832f06720d140ef8e2f1eae0b4c63b439b9d4a0e6c2a583470e6d152e1cd90051866005c00a8019007e1c4c2a58017002a00648d991a5105e084c83591c887370e6c30e91b4873746cc00c8017002a46d4389839aa36b15048d24c338a76006438a8015002e30ca8d9cea51a7e006400b8015007e2c7a8d8c54103492c7e3128b1ea117422c82d51a5834a25ea369c6d30e2e183280acd3f1a961d4c78486a70c153fa66d08e3f067a1cda76ec06512f53646035824b202922ee385878b8d0e3fa2262d051115e2bfc26285630ea5131682888af14d6364457f889d05a622c487e8333002a005c00c8827101200d42628329064a040c1df8a590ebe167440085150ea5131682888af14d6364457f889d05a622c487e88bb06661c3400a80170032209c40480351dba1c0c2ce91a514b21d7c08188ad1b3e0edc42584c5026e1e2c3ca80c3018a22ac8228f56a34b2bfc43b4edda1fa20048d28a59077e3b7428a8758a1fb13ac87e51a590161ebc4008c3709da07043af4dc5987627ba54dc103153617bc2f686b11b8914a62a18e168083042c08482bf0081066638b8529033214828d1c707066e0bf28ccc70d0e160ce47c94f818e1a03b47c044838e1a120a8cac4a307453c0e7498f02a32308e41aa502193ea10445104cad8b5a32b47558089204145f6389861918a53c2e78589c6a2f71d844d0406986ea0dbc0c980689e1727842728f0aa2ef234c8d3516d8772271a8b4cd4d21ba0caa8a1ca211456197c5124ecf9402104451a4869a286281229bc53710d202348084ac1996a271a470d16900e114de29b87151d9e2b02335c66b11c14586218843514b5457e2ce8800a2bb1c4c30e8730a2b70ff48abc4b908f93f2e6fd8fcaa29f1c3c2004af98e3a2be45bc514b9456288c510914987ce289a8a2c0a100e1450e2728a12a27f40fc6c68070a27708241608230a26340fc837807099e700740894ceb866e0b646754c1396c629fc597858f19e629b46f98c12a24f077c645858b0b8144863a2911d894216222c3c4c3099e161a88dc52f021621b27cbc2e5061e3e5c0769115850201c24c9c1b9051609944c951118e26168430a844f1f19443e0d289cea217) (ReplayFast.packedGroup 6 0x2c943898023237e2c9469ac55302da1d22691c5ab0b5a0212656c06d1a4646f2592c745048e219c0d28713093a22a430a869f05061d22454c8a9164a32b48ab4d03888a24ba454c4c90daa3ca40458eab1151219e63382138046003c3a485452052219c1094cfb8a76284a66ec623100d3316312872e98f7270463d89ba97bb070461b48078b4e41d2395cd11136112be0d28a0487af15041eb8732848f2fac4f182470c3212bc0d246958e92201c284467d8b5622a2123ce0d0e8a19f47c28247206e3ef47d286950e9233ec39587131a021c5400888690e121ddc5b083a506f2277c4dc842313311cae38985090a1a1cac2a2804d1eaa007c7cf4a6581820212123ca650e5e3e1429d854110d2091c2b681a50ad62a4c4368bdd002929963a28b610e920e947c2867d0e620cbc532903706f2055c32b8fa5198a3a5c66e4cdf8b1e27a266ec9e519ba17848b68fbd0f3a1c243ff87770ff23344193832506ae0d540e0829104063d243e54cdd9f7a069450290b113b933163a287491f0a40dc67d86931f4a14347aa8fb31989334687c89ca999738244dd4ca18772433a150c2af05421be263dc9b31d1a26d2407c23d0fae203c2424c69883e17720e1c5991002070c2f644c5898a2672630c6ab1a312d161738b4498bb0cfc84c4c4789923bf2619c71321c909f62d0834103ee43ec119827d03ee3d025f2c44520f92f6e3118c529773168465042e985ce0ba404240e181c202125c1c70b0e1a33e25a2c2e505d240341fc808483b30134668404b8096148c0ec82ed85da02123cfd0c10f3d2d0600f85ad1b312c8e36286c700292c567fe8e4095371c4c6c144098ebe102453e4a9185ca0dd24bdc6c70d8a25ec00a4a89869635f2541c2db18d125ee0c6819b1a0d257e3668a82922b066c00a472d93fa28044fb83e713f11a261ba836f03260f2a331c541209e142470b80e30109180e1698c608c03094c33145ff8d7e0eec3aa45f78ae22452293c5ab088a06665f8856f213a06645f845218bb2175c0fc847f884201c2184c0ed0a110c1e3968520843f185c2ff421d916e22bc65c8aff0d1108668308447002a0e2c1e2814b169d04be09781338c3a3682097c043207e12741c58379010e2e2c4748f150cae04cc8dd812e83233d8c483412f8cae04bc0c8821d22b2086210eca49146a3b3c293871d0e062a420c8c657025e030c10c8a49140228d438e88b116c6064210cc657025e1cfc4638ced16b21c7451989ff032337bc0ef8f2e82670de4183412f941e3d9c5084043867204bc06e8043010a0b9c81c4043808604bc0618087171623a478a8eff0b5211141fe81330612064454487130caa257c720915904a231720c8c5a90c021c42099c04308860ff40978b8b11d23c5419c844f02661a9c36785f70c060054117822b034e04ac1638b0d0d4a1284720887f1b5a1d4a099c339089e010c09785a90266182418683fd0886007c2d48b8b06720b9432a88bd19aa2a6c23f82c119b904ce02183fd003e082462382e519a9010e09780dd010e2e2c4748f151dfe16a419c81330d9a087c2278611040e010c23a914f061904ce09780dd0186021c5c588e91e2a3bfc2d483390322087c22786070c2218741048207043a010c10c8015026622fc29e895f940a21a4514902117ad149e5248a111d9e2f5a227c70d0619087e14081eb0d4a021424e8400832304bc06e8087171623a478a8eff0b520ce431f86cf002a06443868401061a07ac04241918b520ce40c8830d229e35020c8c5a9199504d636686cf002904be0d98339171623a4898849d062a3c5480b8c31010e3bfc2d4897b05820884107821f0c121834227812f026a1a9c320842d002a03dc7328527032e06441b98f7312be2c547f6497b86723ce44bd4b1594520904509497b86720f646cd897b061d2a6e80382a913370f1400a497b810a0edc2d482e52376453c80386550d4e17dc6d0895f9b5a1d52474c06d00d60e7c073908f0d490866104821917720052470c071058e47a2344c6e1224518160cd8d028bff16847c940879716021a2fdc1ab1fba0f722fcc6ab1489022630d82cd0455021e043838b06f202240d1849d0d12172c32b9159060d172e389861d15a50c1e514871d11622cbc39f8a2a810f02240d184a3093a0ce4187830d01ca07ac04285ab08020c1c2fd8710810b02140434307811216ac55780890346128c58883391e2612742d5830f01ca0c340f5840120c2013489d8443002a478c0bb842d03be195c38886051c8208c415a8a290bc21c7445b88af19722eac1838a130b961b8451345cb9246357a183c8af15fe22dc65c875516a6289c35a86e5013628845358c490e061c142c98307127a267c03e83350f9e080c1924307975645ea0d1c3391a6a40fc470408986721c3c38682e705d202244af85cb1716068c20f84a31e2244c4075830912f5068e5c580890b960ce4588869b059a143407583091c7102260448b8b0c2e128c212861b0d363dd404981a30bf203ac02680a08113185c30d82e905ce1c34387830700de127428680eb061201345c5869b08fe453c6a080878112021c00a447f8c2e186c34d83390bfe17dc11482c11eed0c1e30b861b05d20b941738339207e23a434d8d230d3e0c1c89882c701d6013405085ff229e266c5c1847e9337437c1ed48e98c3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c54025801704b2467c09d804d00ca195c0b78085028e038c2a7850d0ac217540e7832f1981073e6438f5282df1a1c00990bb162a00540ec8f1501e6005c8cf806502de073c105416f8b4605bc388420b809a2f641a682c120850766025801304b202fc07980170b46076404287191275076638c8cb68277195c5238a4513ae1c744588b2f18a21cfc4f589c106f206c47c08e3112760212009c0f30d0619ec0258f150cae004c09d8a47148a275c0ec8c3f1381076619a89eb11d226a209dc013065e02fc079801700ca1a0c33d804b1e2a082c09d89c313da23a40ec420b817e03cc00b868300963c540ab820b13a6282451e8a17218a242c4c08949116222bc5978aff14aa1742105c20b1efa24e2105c6ad1126082c79a89da84171ab40ab86570e7e082c477896513961c747bd88b7115e321c65c8aff0dbe1b8415d87548417195c39e86ad1cea082c2468cda84171ab40ab865705de2f54105849396ca394a177c6ad02ae195c47f8975041729f438e88b7115e32e457f86df1d221d4c76a8754802702fc07980170d0619ec0258f1502ae195c009803b05de082c2498a1f11fe25d450e8a17139a1c7c35688b1116e22bc5b48b2f19722bfc0658f7b1cea3f4a105ca0f1396284447d897104162822249c6570cf61a0c78a8157009603cc00b80bf002600ec17784e50926292448b898d13b228ec35682010c8e1d4c46a88d311ae2eb45978cb907323dec73a8a7d10661b7c21d84d88c8f263448b85650ac633fc5fe888c89271c844588b0f168622bc57f8b2f09ca00ec2ae849313a628f44c085d19d223dec73a8db11b12346a249c721115e13942ae88b1161e2eac45b8a99197200ec3568b07190e394c24986df03120a5c67f883119561362177c91305dd004e05f80f3002e1a0c33d804b1e2a055c32b801312262544177c989148e28345228a3913ae2d5c39f873d0702155c617871f115e2bfc2ff8a1b14aa362468d8cfe817f3c548d68569017e153c23c821d828e0212009c01701e6004c51d8a0916ae005c3418a3d0096274c0798a3b1e2a055c7bd8e7515ca242c4c0894915fe29ac52f86b31b123532009c68301e6012c78a81570cae004c50789cb142223ec4b8820b8e3e1ab44588ef5165e1cf473a8ee88027195c33d86831e2a055c02580f304160b6c1dc8012841723bc4b289d913b61c7c35688b1116e22bc5b4821d165e2a6457f8e8f0e7e3dec2f78b4b0ea905be05f80f3002e1c6205fc0f3002e019434386850ad2153c3078f17017d03060f69174817f007c40340178b4603040b784770c8e18fc1778017017e1c5c5a640bf802e082c00f8f8d0e1a07742e880be85df05bc3438ffc82df03042d1816f217644020b7c24f0b8d0306343804b1e2a168c0b7919f21760964042814701c6154c2a7850d1e2e3ff4421894b17ee1c34060425988f2107c577416f81e61a1c0258f150b460964042809d08f2330c2b085690aa63f2c367816d02d205bc45f88430c1505be1fb8b1100961a1c2d184790b8e401c341865705de05bc14f8a4d0e4222bc57f8bab1b262aa46668fe682df05bc52442598d0e42ec78a81470aa618fc34186851eea051c2a7856d002a15a400e8449165905be4e189d907720dfc12640f38d0e3c542d180f3003600740a3854f2176198c2b4856d034a1c4c30a894a81e71a1c2d180f3010a027423c8cc30cc606943898615054e171a079cf1502de03cc12c81a501da172212cc2e70b462aba0b7c6870d0a168c30785c9034a1c4c30a91090e2103ce3438f150aa6153c85d8ffd0c7e15a400a816f034a467c07985c882df007c105911081e73c540b790bb0d0a19ec079854120b5012e72c856d0ad63c540a480150aa611e4342804b205e1a0c2b089ef0cae11e432382ed06ee0dd41db825894ab13942ae42ed85d60bb239ac7030e7a13c42de444d810e43ea049c13314aa27ac67385450692024c39a8c331835024e6d0871514362d9c673840313fa04cc51c8a27013e210c32b8a310d3611340494ce78a8a1412619c843144d2fd67338bf496cf15145b34c1b8a8a06cc51388e520aa42ec8454093813e024c7aa4bf581263d543264b67801e289a099c13313d52a7e3898a9e821304248244a55834a289a152c8e50c4a0a92472c0bb10ce1a6c83182a5817623941a583410549239605d88b58a821cda454ce230b891b563878ce71a450ed6436860a854b172452a9054842b15141a5802e8177069405d834b0a8e00ba05dc1a50e2602ec61d81a5042a18743898b1c842b2fd401189b122da277c6888f0a821f182410a86fe817702ec459886721d22fd44d889e513be26644ee841113c2034c2728cdf183502ee08781a50e2614ec2b480bb16cd043e0d287130c3a043c4548d23054a3fe41048cc30a990a960d2810f00462fd47de8d230c3a1c4c35383b504120a940268231045a0cbc1a381df1e1e469a1dac1a50e2618744548d230046330c36a808d116a23942a8410f834a348c30e8713010a40ec10386090daa022c0d28713076a14ec0878b66876b069430e87131a46021481d83b4915311b44544bf598660692324c5610c912cd674089e8964b1c4c7c54867964a007443381a50e261d1459a86150b422fd459c91571a692cd61238867034a1c4c69f802321ca2cd269fc86711652c9643381a51a46) (q (ReplayFast.packedGroup 6 0x2396042830e81272394049892b148d024e68883d111ca35047028a3f1a36024c19882d301a61ce445f8f31222633741dc87e71d6d350647291470e2633a456989ea9a37008c67348e58d56451c3898a251bca2adc4724d11a28e1c4c6748ada9a0b16ac2d680849257219c67343d78a821ccc6a7874912560f5a674c61d228d339e6d48a2496db15045b64cdd86fe108a66dc411128d330e30a8d8e98fb1b0c3274205811e081483b4c5b8d563e6258ac3851ce235aa4a5c94b06210a3e36f86e504ca0a3c6b8495f81b2001c63e494b98b60ba22f9c5a7129515c63878c6905d114de0fe895e8a63330c29d87150a6e3a1c29885712022341229bcd050e2a36cc58a8cc31f0e0fdc754853700da17cc66d4905948e24145214cdb999202e43884b1599861c5458a4ccd87ce288a661c7151c1532de2b085828d631ac46f84bbf885a3ec25a3c6570e8a43a2501c1ab002924ae814850f025244823b8ca03141516ce3c789e28af726840698a04818f33b441d85bd09fa031c7a142998bda0a642f3418f80da13840c742cf859e0a8639c82a1199a2e3a150c92b059a0a842b0871d115e2bfc3ab83b70ea61a9c49586570dfa13842bd830b07be0f84661832f0ee1109e3338d4b19223bac62542a18b6624ac1668739084e32dc38d8d810cae0a84197833707b6330c81f84e119cd0a865a381ab1256109c6a08d811a022efc68884e109be0c2c66e804d002a330c3928287116222dc4578a9915fe29ac8c388db1ac228bc150838717b2346a150cd810e721c6c4958cdb059a195c1508ce90459358632f8d4b0d6e32444be8b9d1cc535066c08d609a2324ac16687390e36360432b8ce799b61c025a3c92b059a16cc1ef83e111be0cbc66185850ee3109c65b837905a63c745df8d99125613848178da70e4a0ee46148edf1c4e2d6475b826d02ca2d1a2d9c5b30e3e0edc49587390e36360432b88af15fe1d543538cdb1f4116ce2138335196d109e3b88ce71d16195c49581b30ac20b342d9842723d20edc0cd8757002a23543778b5909c21c7c81f833319851dc6688873922861584495871b1b02195c032856d0ad60054162871d0df21dc44574d11836624ac38d8d810cae1c744578aff1a820194688806f05961b6437c84650d4e297c6d34d119b021c744578bab15fe22dc54c88b1177e24ac2c2858309c214f40388d111efa43440ab84e514aa259c68d4b3f85a62cfc2114d818e7236b45c78daf117e24ac5a48d809b5f24ac39c8dad171e0ee46d78891196d36be39c8dad171e24ac8be8cc306fe2d2467386190e262a2c58e8d109b5b36b41674c338e2e30ca6d6c92b1bee36bc6d6865703563834166870109c21c84197833307c640fc6614e0d835624ac35388af15fe297c3a98da70ac238262c286f183561bc4270889c9bef36b449586571f4136be32b892b17da36b630d892a9b4f275432f89d09b3319cc3328a2e9b1315bc2b880149b0721b45ba860a8db31be444d86d89ac328b432f8a36999b360c39c8ccd127624aa5f6c86d17da35826c1c92b22fa0aca6c0c023228535864368015058a1be26a0c739228534d616e915e860f07ac04441098e2e4274295810b02120c1a020c445088e1c5c0204d2398e201c268dc65f0cea26142e88a3692cf15944b34d119432197c50a4ce79416197c5034cdd93f6197c4fb4cdb80ca450a666c1a52285330e7fa89ba996f269c32f89a2996b40fc1ee83db036230fe1658070986714d4223852a983730bc33581e30b89236e5c486bd11b5058e02e8495091a10240b14bfd88221c0c3218c2503c607846dc877b185e1254247850108be034c0244933926606825fbc61700c92cc638e8b3118112f6619982d305392e0e35e8af096e70b4c19983871b0230a25b3c61b1f412d960d985b296af16e47ac4b4b979638ea5a4c54116e52c562a08b6d1f0e0c240c781cf893e073a577c54512d52abe1748710917f271c3c788be949b158c5a448bf917e443a397c61f0e5d22fe45f8347138d22fe45f86231169252e2d28084927715046b748bfa21e15044e788438a12460482a48338a8214143a491950e89178e38285e306510fd60f083f50879201e2ac80d11819191e39088b1165e155c8aa8b1a8ba307247f943f58e061c1c1fa44099c0216fc2de81e1081115e60c18189222d13666288eb51e9512fe0d5858485df021c77642bb85b61d8c3af8ca71c66464212cc50901d2385c59c904f1ada037a105c5430a12076670b80de839f138c25f856f0a5505be1698efa82ab2394032401f803e33720a8c14b0af103966d38866810b03940424145828a02120a5c14b0109036e06d808481bf037c04240dd81ba0212089c151010902e605c8084816f02dc04240a5814a021200ec01d02a9006e00d8112828f0bb4584413b9ff6284205fcf15233e00fc00986871e2a1a14341867b0cae04ec2a086630a120e6c06181730c021cac05f8a2a8127024c4d4413b8a82038e0d88e9e817f26e465a89ce809732dc49b8084807f004c4f18b830c462b4a00bd0a31791004e341804b0d0e3c5433d865701e6005c05f8013233e096485d813b03b22c5400a828701c6270c5248955122e26344ec8a3b143a27fc4d58c510d5a10dc46388c1175a31bc57f8baf087217bc5ce8d8b10a2071401f40e3802603cc34181d90cf6) (ReplayFast.packedGroup 6 0x1d0419b8f1d1b0a09b476843e582661b144d583310d8a04cc4d58b6b06fe0b5417e80d31db636142a884cd015600a42db87fd165e34941dc8f4b04be1e943a18e2b06fe0b5409980ab099a15443628b6b1356361476d82fd01a6283c3fe8d2507723d2c0dd825f01860b340ef82f1069e12041f287b70faa04f40bb80790af22d4400a8ebf18e623546508a3b041235f21f2c95500521f143b181e707ca16d479e47a5859a077c32b8fa1009a08b46ea81770f4a19cc3328a331bfa29023d2c0291c291b165b58b2f06fe1d041998e3d05aa16dc0558029165e0dfc3a08c51092a0fb4400826d16d631f417e45518aa204cc3628da713411b161bf82d51e3a1b122a8c1330f49133609984cd0aa21e966d38a288aa304cc5978c510aa22182362c0ab165e3144136837f0e82125401485b716d60b5419b8e5c8aa3195c6d4806514f20b3a266c4df011a02ac0ef8133165e0d3c3d28c510cae226c37b82cb0d8a133c26484cd059e31c43f785df00e2107458288610aa243bc03f91930a6521860558b2f18a209b41bf8741092a00a42db8b6b05aa268419b8f1d1cb91e9609987fd06fe349409b87a5059a2f9c2a88a288fdf137c3f7889b0bbe0b2c2108d228fdf31c434e47a58ad628a21ddc1b309be226c37f88c31a0d02ae5b582d506fe0c0401381c70b6e1ff45978c510e8212540b283bb0b6a02ac3d2876b1eba1ee4400862f12751e9616a8b2f0ffa0ee471b40ab96d60b541bf8301165e1d040b28c5119ea16dc3fe84f301561e941318e3706b6060409e87b70f4622423d2c0ab09e6059424a80270ed61e9444843bb96d60b541bf8301165e1d040b2802719ea0eec27980ab11222cbc1bf874118a212542db87fd05aa1e843d287b30ed6098c71b87d186b60ef409e43bb96d60b541bf8301165e1d040b28c51092a009c67a81330b6e20041dd8337018a25545198f4310c10eee16a8b2f18a20b3c3148b6b06fe0c0467a813305e20eec89e8a3287772cbc1bf874102ca314424a80270b6e1ff416a8451087a1dac69e87b90f4a1f5c4af87ef2315071e1dd834f05e21ce459781330db6314432b866906fe1d040e384ef092a318c43885b70ffa2dac16a8917145241a451985a317ee17640ef8cf5060205943b58d3d0f4a1f5c5d341c7965e16dc09983bb122e283c44687d10f6630241bf874118a21ff45b582d51986071c18043bb965e31443348c6306fe21c43a087fd0776330c0ae8da5192606ec47187d4998700a45978c510cd20dfc3a0849518c621c42db87fd05aa1dac69e83ed0f721f1c3eb880103ce324c05881bb231d1fbe5978c0906fe1d0462887fd05aa13cc0668801027a06043f743bb965e0dfc3a08c51092a318c43885b70ffa2dac16a8cf506020cdc01381650ed634f43dc87a50fae257c0e3c4f3019a20043f783bb077a071c82f47ef9e962e6c3f781c699533afc7a54c9386fe0b541ab8da505263afa63ec4f31c55317e21189a0978715dc5e14a5b92aa245c52d4c478c423e821f6c26d20ae0fb2605d10b0a0924ee1aa835b0302374a099cb6b06fe0b5409985411c3a04cc49d85410ffa2cbc1bf832f0e6e1ccc3858c0b07723d2c11a8c5121da195c329864f20aa418c6234c0b8a820cbc800493b826624ec5b5837f05aa150417882250e56387249dc93b02652e9e198895e953f330c6548c5e91230cc406c4133826622cc54f4133953e06945b58b2f161e0dfc16a82f113be22448b789eb0c322e9c39b832f05fa034c0998998974f14ec2a389dd13c237e44cc489193be06942f08b6b165e0dfc16a834f13ca36dc2d0889113d6314443886571a9e27a2448ca9b11220cbc6058998953f278c5d38b6b165e31f41a48da1153e1864510916f144d31f61bf82d50af60bf4197915c974f16dc5b58c7d140a288451189e3174e33744d04ba7920628146d08ba70c3e21a45ff8a2698fb288c16a83e70b1a200443489e3144e14ec6b74acd8b5231f23f7c079027916de4b485b712e2324c4c6893b0fde030c4c485b712e2324c4c68b6b165e0dfc62888710cae19a44c2897d0b4634bc56681df18be25e2697c33112ba151428447ef8b6e25c4649898d00ee01d40398053009e01445b58b2f06fe0b5417e8301065e077c49d8989066225742a282151b620f9c4be8c510c461fbc32b870b0bb1324e5b5837f05aa324c0618d2e9b7b19a46cc4c938b6e25c4286840306661c84632c8b7179638622dbcb2f19262dac4bc85b71b7a2632099c61d044a3684099866918c936f627781a519ba257430e8da112d116de5b5837f05aa16dc2798d2e8b6f0b541bf8b2f18a2195c38d897916d62c3c4008df7019a0c040ef85b712fa2fdc6de85de9bef0b544008b2f18a201d4039804f0ffa37dc3db87d5027a071c6d24df785aa20040288b6b06fe1f141f6833319e90fb62db8ebc87d70fac1f64df19f86177a6d9c465002936be68480149b5b44946e485529b53184c0324da78c3601926ccc71d15e72bcc3724d8f8b260b8617088a09b031f1c0f34a958e1e0b4454a450b81be142a213c665084d09fe13f817300e133360d28ccc980f19cc6038412999b28ac51381a5144206946664d6185da1c420f7c1ef00e1353e7588cc29a8306ac44e4d1b8c9e194c264847a801f003c0d24d1186821fba07fc0ff01f6296a495c08f2209))) (q (ReplayFast.packedGroup 6 0x1a9c0e9809913121c7c4578a6b07ca0edc853832519fa0b4c1c78961152205ac6cd43e592d202644c4849307ca2642249c3910e8d0f96028805300e601d403b804f05f6430c097811d03fa0e846d890830d4e34ec106808b12d2074c04c8989092640bc33f865107ca25e2249c05100a601cc03a8077009e0bec861812f023a07f41d08db121061a9c2c681d30132262438f88b1165e2d8c1b9836f17321c3c16882ed0cae19fc340865510020fe430787350a1a25c21d0c099131204bc38f88af14d625a408e81fd025e0e8422ccd5b12c90e8630d82cd11b21b0c2d4811d0412247403881b10dfe227429c4099825e0144029807300ea01dc02782fb21861c7c45b8cb90132026c37286590cd21edc4c242fb823a04bc17d89890742116424989850b461c7c45b8cb91ca61a9c0e9864e89270bec4c4807300ea014403b804f00a611646d8811d03fa026404d86a9123229da22cc12f0b420e8438f88b71796185c7d58e188743195c17d8989025e026404d889085f725a431082cd1702047c4c8811d03fa04bc17d86570d3a06c43908781115e0de4535885707be25841db90a486d722c44578b2f15fe338439f42fb859a04740fe812f1f42226c38086a71baa1bc44b282db18e9047e34690d6823b04bc04c807700ea01cc029804f013601442858969023a186c30b89892186124c38f86ab116e261465c8d570fa104761d088b71796142c1b58975023a257429e8109085a047c4b6809501363b3422c411f8a1625b417d812f012a026c2f2411d8a1625b417d812f012a025c04d811d12e2047c390411d86d625d417d812f012a025c29a83a111722d7c08e80f70b75047e5d388b7117225f45e58b5f0042047c21680d308ae41cc4b045e592e22e9c390897d116e2d2c01045bb8bca14ba29cc4df0029142e039807500a201dc02780531b62142c4ab8989025e1c9445b8bcb11722d7c4578aff06d625d403b807500e6014c027805112d216ec1db8c91130a17943aa86a71f4219ec29c90c28bcb15a44bc45bb825e1c9445b8bcb1c32100c04a88b916be0dac4ba809716ca0b344ae804d023e08c4061833912c2034c4b885350a1d142e38d8c6486d725b428882fb025e026404a807700ea01cc029804f013601442f290c317ee1c8445b88b917962d7c70c836b08ba16ec201842d12ba150c285861b1312124c6cc86a70cb218442d489848a172d0430685ab0a1517964b682fb025e025404d8721116e2f2c22e842d086e00844c0453992ea25b417d812f012a025c04d8ba708ba25c4216852b0a722ad429943b18cb23bd217dc2fb12ca0ec44b6807300ea014403b804f00a636c41dc812f0e3e22dc4578bcb15fe29ac52f8d4d0bca2b321d8c2fb12ca25b41d888af07410ec638b897512be23541dc812f0eae025404d8a6b1b3e145c3d283a085f70bec1db896907860f1400a871b15e61c644af889911aa25e453c83b1131129e604c809b0dca3a0432b8a7913090ec630d886d07612bce4b4812f00ee01d40398053009e014438b8db112ae1c944c488af059a2bfc6488985164615bc26f86fd18e21d2a4afcb590741255e0978af285f70bec5af895685f70bec4abc8b9074124ee1b88145828a01c22ddc12f012a025c49d42fb92d22084097807700ea01cc029804f00a235dc4c8872111622cbc5b5895f06f20e2c39f89610cae0b4c17d81df12ae430c2dd8e1892af1c2c4ab85dc9953150c8228c9381d2413a4afc70d06e225a46bb8991195226244af897d10ea324c65ac3451d81324e4b0812f012a025c4ae8e3f023a324c08f4ca9825e025404b82cd16ca0f6c4ae8339023a047c4b08e3f1927040406989751e2e25c255ac0f71ed9237e0038b1887431c84097c333066a25844ae8969036604bc1668b650aa20edc1bc903f07420e2c27089910b0a15840cd824d156a0f32097c98900ee01d40398053009e014424986ab0d5a26144c08d57025e16a44c890fb12be430a150c2cd116222bc5978aff0eaa0edc46f8cb507b606ac1bc8b230e7e0a8463ec62117013196032897897ef25c44b68ba78e3a10446324af38d5a3bcc7294aed834a25e2566c095013611724afc099013636f24abc4031c3124ee080811c91232bcc38f48618cf62b3242dc98d12d21fbe69f89788f6f1edc4c847d19d7626423dbcd5712d11e96576845c8e871d543a981890e8625044bc8a588e87158c50946c59d1e0ada331c50d0806449a325c73f158a1cd41c183811b1e460a2ecc0df208916de17481a28af32c8c37e455186763d3a266c1130aa50f9623b83e51ea200520bcc11b02f2047a1f6c33910b50f962d785b102261c3c3258471205e0dd212ac2c700e104f62ec81ed03ea198a055d19f0d39001e597837f026604f43a08b6b000e3fac71e4007965e31441bf8741092a02ac13680290b6e1ff416a876b07da1ee400341818a8614f44ab413d87ca02ac3fe8b2f06fe1d040c083b91e9606ec5978c5106fe1d0424a80ab005216dc16a83ed027a20020c0c7fd16d60dfc39c82d505e20d3c0ab815d1c7a0d5c19781b3076e0952003c801027a001c0dd87d106a904f60558b2f18a209b41bf8741092a16dc0148d3d0fae1e143e2876b0f721ff416a81e714da462c058813d00f2060465443e5815600a40e381330b6e2dac597837f05aa0f9452289a918a2) (q (ReplayFast.packedGroup 6 0x1b023b3c23101e5045e08b8541001e35bc4f14117822e1cde00789e2822f0d1c08b464b8e26003c51141178a821cdc00788330e26188c8a540318062045a04dc0310135013e027864a8ecb013c52d47638062013c5fe40c78062031a0b1c031009e058a3afc04f1dd103fe018804f01fd0a3e027828e884f013c213475d809e306a016c031009e00b2358c031009e1ac215dc031009e0aea204c04f006210222e8c04f00621742335c04f0cd51d6e027803110a11d1e018804f22c11b5e018804f1e4d006602780188da7013c60946c1809e460a35dc031009e402a354c04f111919460278fac8c3f013c6b84611809e2ffa307c0310d8118360278031102d00ce02780328bcb013c7b845c980623d122e0c04f00621d92245c04f0062122a1b0c04f00620d822ddc04f006220921acc04f00620d622b7c0311e851516018804f0d7504e60278031027114e602790248a17013c81144bb80623b52249c04f1dc1116e0278f0c884b013c77543ef806237fa1f2c0311b710e860188e008737013c715432380621d9a18fc0310ebd0bee0188762853f00c453a429b8062013c52c42538062013c6534231809e00c467f42258062013c3b641dd8062013c3c3407d8062013c03e41a7809e1daa0c7c04f1a79017e027805e82a3013c3c2412f809e29f2079c04f185d02de018875a8023013c54b400f8e2a1c4c008870d0e16172482a8541001e421c8e3814f01e60e6c141828104ee0dbc152906b1c2e3fa405b909503b903ce38a87130022415400790870a82172483182a502d6385c8278d6d016d003e38a871300224154385812f01e6003c7338c8c801f03cc09787130e2a42ec008854120aa003c38684a30d4a0a0c0a886d70c7e0ac48cb91ca82a304bc389800f01e61c5400890550e162fd2079c7130e2a004438580f2825f1c5438980110e1604bc079c0f320d604f2097c7150e2600442a082250c4a22d41a088c4823b31bc5d6821b1966268a08dc063146a284477b8ecf0b81042e282818f084902be16d89d8815b069c0858130807b013c01887fd05b6297c4a183b91b3e3d8414e84bb0f5201f405780ad0fae2004692835d04c2384a01bc04f168600da01dc35506ba056c0bf40399a8a0a7c1ec403791ba4092018c9350062255401d8037007200f438e88b711722f2c5af845b080604742a189250a1a030c19a811a823b141401d40658ade30ca01dc11d126224e445b8bcb115e24d4032894514d600ea032c037007a380a01dc03900763f5c496806510ea04ba08ec03102a101960188955007600e47eb8333125a21d44944031926200c43c78948806300c449e80650e2a00ec01e811d0b1a251411885ef0d5a254430f8b1c823b0a6c8c38231128a21ec3fc88791042047449a8031127a019401b803d04a50a6e8c38231128a21e44108031127a019401b803d12520d0449a82539652380c49c4231806224f4032871504622f6c494423190f61fe4018893d00ca1c54369832f1a61047619786d280cb255408e806512a104762f0803b007a08c419989291262049c08e4231807a00ec59b89450bc200e45738c15125224c4093c1f706720b3431087ad046608ac10c908f214e0134093879684330ce431081f7059a08cc3d6839f157e169483d80dd0099054638e8954806300c44a0412f8da624a2018c03112aa24d401d8039007a1c7445b88af15322eac2f687031945047657c894480cb00ec01e86ad14d217ba018c0650bc200c2007c1a50a82003a018c0311b4224c2018c1a5116a0cbc2e480c3007600dc01c803d124a00c408d870719e21eaa032c03b007a01944aa812f128a16345bc887310f22d8c3df811d127230e44a0412f80ca255430f8951007600f435685ef10f21efc08e893920d6250208ec51115bd01962f0871b00ca250208bc2dd1c91026e0278bab1bba040c57f8a550eae0a6c18f8ea681331adc5da83ef1495025e129824b029605042378070812b289c1238a2880ef16a43038db52192234203ac2310466081c80f407393c6008c8d340538bb60fdc55e40518aae354a027c96d12f202644c6811d034a415420185c901860544097897500e601d40288077009e014c6d88095012e026c21b845710461ec4080811682a3047404c898d12ba2bb404c898d0a8a0d2c10c899100e601d40288077009e014c08e8db10e6e0c8c31181508433026442d412f92d202644c6871500e601d40288077009e014c08e8db1025e264429d8ab71ade054686183e7131104be04c87ef1319047604c898d0c3a1c4c3988099131a0d1c4b44099823a07f4097805100a601cc03a8077009e1c7c45b8a9907421d745d28981040e082404c898912d20b344578a6b07ca2bfc0a883b7064a0cac3ab82d301ee15844b0838b043225d4080855112b9086638b82190a650546097871f12d222bc53583e502a235dc4c84151823a07f4097805100a601cc03a8077009e0bec861871f116e2a641d0875d174a2604103820912d222c44578a6b013226241f28aff0f5e2cbc24986a70d9221b43a98aad02a215842308e9512f1124e028805300e601d403b804f05f6430c53683790c36047410482cd08b30f7c37f81ab0a710f9608e81fd025e11621d0c12f0e3e22bc535811d03fa11644b4805100a601cc03a8077009e0bec861812f023a07f41d08db12106) (ReplayFast.packedGroup 6 0x1ac2147c8af14d62dac04a8a29066e2814069890309fa140438384e709d2468c2ab855905fe0de439d838513c6054417d81b90696289c50285570ab2240c09787dd01e622bc5358aff116e32e404a8a29051e135436286e10d6a0fe65ec823086972dac069809514520cdc17f81df12060d7c5108115009a0b343108b81045a0c941a583b709be0f7c05d81ab1ba90d7e19b84110e4622c4587835f09f90d9e26f84e1061640fc42b818d03622dd48a2435f999e156419b8723116222dc5b18bcb0ec50d2e16680d3000e273c5b58b0f16c60254514834b06be288420888f909fa1cec8d1435f859a1884380869d036231c444e8465118600521a5c09514520cdc06987af16d62c3c4818ccf0a02383c27d8a21081a10143818707234618846c282ff070a1c0437f81510cae19ec35382fb144a06ec31a41c79162071c4dc43439342273c19a91af07720b6c168cb51005908be43a81f723323bb47c985db09460b441748f2b083e0fe41fb80f1009a0d9c1178553125e07f435385cb145226844e783b9066a204a123c7b720f5084e0b38032827b01f43f0413385a60faa087c0e70f6e2afa063c345178d02fe16691e881771884166835f1f4101de2768010805f00bc2a082f1001e1ce404989eb18ae17f403b872b13d2196c448850900e6030c56040778c4602fc2d1813c80e7150400790550f0a385c69b8112805f004c2574023937e034c4d3401f89724322009c095002613bc4594013802613bc00f853b012a2c940d2401f802613bc00f85470686025401781a4803f025400f82a509de008c45f810f003e27944cc89dd11e627843348247082213942b0807700e6235446980c7165e1aa203bc01f09de069405d87390d4e003c30e8d4900ed043e05d89ea803f004c2778739003e02ee00984ef0425027612891e08027004c277878f1239004e277800f0176004c662853b012a06942d4861915361b0c3bc810f152602748234013802602ec4d881330a8e1ce4277834b005e3332099c4ef0e5602540d280230b5222fc7de916d02661fc4469832514be1a9c0fe8ff88177004c27780bb0129084663d89be8127003c6624013812a003c55b84ef004622fc0d280131536024c35388668127168430a800f20da365c1088052802713bc011800f156e462445f8013012645dc39c8b2f026639ba433c07311a604cc4d8485183fa356a399c851082d152e89d8014802706942d0801286931ed414d424792862b5c74e40138046004c54f4213a2fa2472072c53101ca084c04a40e58a62039469f809481cb091c4cc809501ca219c63389e51f06277c2a589b0848f025400785470e660d24453824710ce084c3a487451a2e298c0d785830b1215ac271487985f61f520a5c14b06e114c6298878f13dd14c648e88b50a62003c30e8ada8a63025443c8a35147a3484496853120aa1b742018b9320aa1504007865721d2027c58688c4925b003c6b389ee90f321e44f7492980460252492c00f20d62b6a48ec1a5012924660078adb20d6025245ac00f1b89125e2d283f90bad0b9e173849690d710444358dee913f1f4c14d4895853e1f02446c0cd01aa1db238dc33b1ad1074e10681d30d8e193a312c0951b5516ce334874914550d0637e84df09c2350400a42b3801e390a095c6b3053502564f182b3048e1c6c04a812b140a2244510800f068e1ccc3988d5722ba28946748a2313ea19647e08cfa85670acc2d98a22856728ac4488a2107ce289c007862518a60acc4f1427d8092227a095c541001e1ccc1a389e2807f0ff4446401f801e188c00f834103ee344413e804d0256315483d831505d234342ed8283083a00fc350427d83ee188c1a0827d1981224643c89e2911b11048e64879801e2ada434c2e51e450c863838ac917560c8242dc8950842068a428c05f102910a621480f290670b9c5504825867e41ba411c0850a11208620f82ec902f202c14d40eb81d60cfc0fb894a8f6310843d8472f801e150439746918a5e4134763427980d61a4413c8abe8fdf03b42f98f4700e112c61188e98875f14d450f4005800a0a2e2ca86ad1aba1d4c46a88d318de1ebc2f384b112b500165e78c5919360a2c8968189044a20b414d86ad12b6020400288c718de2d645d283170e3d001639f873d02ce0984243812f000a118a145c5950d5a0a2c46b8e811d1e0a4c1d791aa85171ab465c8a990dc20a2c5d247ed9d1e1b823e8c1131b5917e604985f88f6f16942d380dc8f631a3c2ef47ad83d60fb23d5c3950a451ea613587a582ce0e6a3cbca41066626fa3c3c2cf0e7917e62fc8a408f0b107c0a390868e6f0ccc3f64727815e228238ac6670cca03ca1d7c3af112d1c4e416838300bd192e5db852e8a3b07c4773433d915e2eac45b8a9906430c8428e41179ae62822007c7130e6e0cf45f48d571a02091c0498715001e045c43487491aee2e2c1bc88bf1f7a309c1dc87091f8e21cc3bb8561140a41648788c5e867b003c08b8a050c960cf439b8715001e045c4348713142628ac4dc834713ea10dc393801f0c46368402689a119821d840ef884516d6180a393ca210566452219ec70b0e1a33e439b800f0e260cf46b7914a867b1c2c3868cf90e6e003c38987270a8e01348a5833d059a2c7c11981cb214e083418582af1af51db614f80f28ed7104456385bd04da)))) (q (q (ReplayFast.packedGroup 6 0x23441928253005a145c2da851514ce11540e283eb0b3d0d0e04a8a29076e012c4dc871f115e2bfc53587550eae15842c282d3053a22b46c381b3124600b20acc159012a28a41a1874886930254514806d0e9e298c5128aeb1d010d0e1db83cf068505661db80951452012c4dc855105a616cc4e7874906f20e8c2708a271c4e1c7c45888af0ffa2bfc5358d25053a3a445a988ad02b20d240bf478389421d3a2d9c3c31335154626e83a30e9114ee51082b5012a28a4513871f116e32e42d986e48a6f273c0e3872086872bac6168756867b237c4e7432b867a1c8a059c58f012a28a4027871f11622d8c5108c43165e240c51282cf0f0e29b429b80628097208c027809514522bac0258a2701661a9c3aa83b714be273c1c581a1859a325a059c1a10096289c411804f012a28a438f88b1165e0cac29d8551016601341b340b3812a28a4411804f0e3e22bc0258a2711622cbc29d855106860b941a789a10dfe1bf432b8c890e7e22440b38b6305e2240c3c181df04d617941c48df310061c0c38285930b221ecc14f813f01f246740594783958a186c511453b86f240fc3c8873e8657012c1668a268343025451488230096289c1e08757030e1d543538d1d142605dc027871f115e29ac14e8d9f06561c144e781fd0a76068400a83c304a22b5229dc0951452013c38f88b1165e2d8c3aa86a7120628946488a230e2e3fc44fa8a21059e1e1c0318df314da14de61287a88343208c0258a2707821d5c0478187009e367c4e7838b0eaa1a9c1668857068203f60d8874a8097208c02782f1012a28a40d08a230e3e22bc57f8a6b114e273c433804b0b520edc1e183c50eae005407e8d1d030e14da07ec82303420bc4453886700960edc4e783c3078a00544598a0501fa26840d9833b012a28a4027871f115e2bfc3ab85610eaa1a9c1c582e5130e22dc65c88b1165e2c3c481802d09ca42cc25a86710e7e099c13586e50a76134c510858119c6459c3c1846b1db103f604a8a29009e288c38f88af15fe2d4c4c38a6b01fa00b403e8a8d02021f3c16e8203065503f62d48d1d01fa14de509832b0e2e14da459c0951452208c02781a114461c7c4578aff114e012c1db87570ac2273c1e183c5002a075c4d088b31a3a30cc50948b3812a28a4027871f115e2bfc5a98987175629ac481802d04a62a340808031085e27d2453c0951452208c027871f115e29ac57f88b1165e240c1a783b905b6367c1a18b53053a03dc19d81b317c60a84502404b812a28a4411804f0342288c38f88af15fe261c4588b2f05e2273c02587171426293468e82311006213c4538c890e7e059c1c4805d04d6156c29d8890914f208c334889190ea2882025c9cf05e2208c0d08a2310ce16a41c58d4705ca012a433c0951452013c38f88b7197222c459786db12062894673865b10e232748d58ef502ce099c24685e4909b032c2e041a1812a28a4411804f0e3e22bc57f83e7144236ec43a89ce82f705ec0d04823971628aa410cae50687273c5358aff012a28a41a182db1ec1013e395804f140a02545148335220e26823c2cb3b10450be60d985431d9240fc42b404f8e560254514833513c626840d982f9144e215c10c903f1442138402742f9812a28a44fa871d11622d8c3c28a21082219a417c85c48f0b1b6c04a8a2913c60cd44d0872b065e1ce40fb82470f0a288c58890fb11d2128c81f88e08f0b1e1404a8a290e3a273c42688ae85433a4411886a8809f0b343c289cf0e560bc419780951452240c38e88b1115e2d8c5878b2f05421bfc37e89f50c36195c2b9804f14450a8635382a08f0b1cac3c28a2110ea278a3c2c09514521e1439580951452278c4fa81b30716215c38e8a27116219a417c8b631bdd1ede0978dde8f0b0cd44d047338b1a236c2e8472b812a28a419989b88d630bdc39f4625939e001c45886248c470b347a746198ed2094a30ac98f05ba0c922fec1bb0479172e4c782028a8f025471642f98cd202545148b63165e1cd4587890318061cfc20888f9184a09ac73e82f90b261b0229dc09514521c744588b630cd237bc4fa44fb97d228aa06bc4fd1cfa035a25ac721115e15743238766851f0b4c39088af14d62bfc7b088b116d62cbc4008b1518120c9c147899f0c8e24442128cba851f1c8445882d301a60a3c60642eb85d6223a257c73f11822bfc3a985f91e7e1e02153c86d1fe1095e1538256845f0ce411742ef8b420bbc0758a70831b0b341ed88571f420634436445385d2012a004c8211529000600480010e650d7e04a878114510d2e5d186de851f15642ab8b6b161e13f417f82fd16ae06fc1c288e302a104ce5028b6b0c0602545148a0501a62c3c48184fd0266034c58784fb0ab2155c597833716d6318c0a887c501e60a3c17e8edb037a0a7a147c0d3066e2dac58784fb09fa0bcc4008b571d7905e63d78b6b1206281404a8a2901a60d7c51083370e061c1c27384e92346361417f838502f2289c147862106950a3e587809514520cdc14787208697077c4818403081a177c0a8805f0cae19ec17d882d144a06ec31a8639096a0fa20bccb6b140a034c04a8a29066e1c1c17f81df23460e146c284e909ce1c0c5978b0f12060d7c510871d1ef622dc45c828f025e054454c8b5f080613c417d873d0372195c2ef8617144617b42f4845302f2) (q (ReplayFast.packedGroup 6 0x26e4004801d144e013c32d8a250cd2288412a828d0cde19c448189a1017228142bd8c2111622c3c5978b6b026605e460484e72346017c39d8815082e140205cc0951452012c4dc8ad101710a3604a8a29076e16cc58386cd144502e62d18d4701720a3420f8d1b05da092c49d428d8bba14340ef80c31c7e2d7417f40b980da1084286896b1c7e02e41b8412580960024353801d044628ac51380b30cd2288432d8a250b46095411089b9205e0e3c14688b1116e22bc65c8aff0eaa0edc4fa82f309a6130c24c849f0dc6194c8bf82b506ca00540d5858307c206740928ec7134214340bc42f3844628ac025801d144e02cc3348a210cb628942d18255205e0a3445889f513720de459787410cde19c40278221120616140d989a102f213bc210839b0bba077c3c4428d84460d0c5154255809e289c04a85371451088e3a28221812a28a438e8657016628ac00e8a2700121a9c02589b9116222dc457822116c632e457f81b114c62ce45128a2118b23a0453f86e101960624146813d0d89088632b801d144e002435388b719720d2a0a2c3b71d0102ce00e8a2700121a9c02589b9009e02545148c890e3e22c445b88af165e32e457f8c630e7e0e1c1d8401d80120254514804b1372240c00e86570dd20514515804f016608842c28c7103561d2c34e886d0e3e28945108d010f02312451188b103920eb44b987a505e613c453342218ac2002400e81451456013c353809516d228a20a2c6e90dd61a4c5b083a303620f7c2c282b10336133c00a40b3809e007432b8095191228a200ec9f5003a02cc515814514420884511858d012a28a400486a7009626e43a783790722273c11182d516ca268461088b1116e2dac54c82fd173a030c2bd8f171425088e00e80b314561d3c1c880090562088c8998164844700740598a2b079e1d3a110c01d016628ac86b84e11ef105963c690d6816702545148a2100121a9c027871f16d222dc4578a9915fe059451186c3016505963aa81890b1a32cc4c588db0b81007600e84fa81770b3463e401d8176289400486a7012a28a402589b9009e0594511861317da06ac00e41c785a63d820b2c04f012a28a438f8595009e00243538095145222dc4578a9915fe2e7c86d85e7086a2da43aa815983120a5c2e040bb80121a9c04a8a29009626e45f98b23145606ac027801d8e3e2da44588561000e38244e7400982b2002451381c7017600745158a2113ea0594059c0b31449059602589b9003a28ac0ac8009144e0d0c4588007139e071c0b28b9904a20b341a0416582b2002451381c702ca1d2a0e3c01d14560024513804b1372071c270902f0c49071e1bc81c70cae0074515804f06bd071e0048ce5144d007600e8009144e05643a78b6102cb06c4599401d8012289c1d184e10d263392004c009145635dc00e814580961caa04bc095066628a200ec01d009626e44e782d5012e0024515815904aa05940a2837907720d220b2c00909f505165128095145228842c786591eb6389c62284030c1a3b1450240978012355c515401d812a28a419783451041002602589b907aa0d0c45881c7165e2dac4e7800918c60072004c04f02ae0e1c3a0873f1812059432b8669140a0c0c510800903be168c58485dd117611fa00ec3d5003a056402589b9068622c445b88af038e2cbc65c8aff14d6273c69d83db0cae19a451085a30c9a193c128842908f61d041bc809706e20bb424b847514a200542ee81ab044608841ec409784a2092c04b801508d63e540a2447b920619bc0978b6b0e760e6c4c3804b13720a6c25386b3002a1d0c2fb84230a7a2682214c09517b228a21edcb2f012a28a402589b90e7a0ec435986b507b612345ec807d0fc2396a1edc0951452012c4dc890307f203ca1d8c0951452013c48187530eaa29ec3f683b087ab0254514804f0db6012c4dc8903144a196c1a18ce7116222dc4578b2f0f5e32e457f8c6310e232747408c59070e0cf41498a7b076304bc25d8ef4867b18d431b859b090e12cc2148462803b0cf4515801d068505e60bc8132803b0cf451584d30db622dc65c801d144a339c68a401d8762288c19e8a2b0096071c4e788b1165e05642d483d50e7e0de41ed81b10356007426e84a11b5d007603888bd049612f423d801d06e50f6e19e8a2b11622cbc39f8379116e32e426981591ba10f562d486db0cae3f1432643b1867a28ac02581c7139e22dc65c84d302b20f9c3568a210dbe1b8c32b865b056a28942d1864d0c9e1264125902f1aea01c21a1c04f0a8d0cf602589b9012a28a4199815906860cf41d8839110410ec604a8a2909a61b6c3c183df036201c43a7868b0d32289467383b114410cf636d84d3012a28a402589b906660cf45f4853a867b0b041a189a107460f5419e4343812a28a402589b9066605640d9834507c209541ee82c1058e128424c8391139e23f4512871f160236fa12ac3a310960f6c0d88254867b0254514804b13720cdc26986db02b201bc26e84a109321e0c00a8391035623f41f0872519ce0ad457a4159812a28a402589b90666012c4dc80951452056451583430a2e289c26f85b30679145e1a184d3012a28a40ac8a2b076e012c4dc86db160e288c2a388b1116e22bc0e38bcb15fe29ac4e787551d021d5c5a985b319ce1ad425e84dd0b520b4c14e88ad13ea) (ReplayFast.packedGroup 6 0x1c40d881750ba615d40a18bec8627226c37c87010fe615dc2be83df056200540c9853a84ff1cbc32b827f062615d42e6c0bf0c420b34623804d0db20abc11645758842174c2e682cd188e1b1c36c82b11ae90c4e3098bed0356160c166857484ff1cbc32b8421023e0f5c81f8347205e0f3c00388d307c2142413f8dcd054a32842b0857f1d16137c71f87f30a7508360fb831281130b3410680888a8f053c29d42c38c2e168436582090586182c37d85470bad0dbe31085a68557188438086d90df20ac4155837306de05243878bf90d8d1e3e0ff8fd68f1b001c7ec45a78b4e342a0a3c293028d1e262d2841f0bad1e0e2d086170fc90d7e31081f717420d7c2ef4765879629923a1c3c905cd1cc623085408e5f313c24b45c99aa21722395c54122a60022394cdc90fe647142a747278b5a44e232cc3e107b6196410a471987c2196c1ed46c596ca3cfa1f1c34507c605cc09842a796ea0a9a247c6e1091e1b8a34ac1af0b01058e2a1869482971c0c0a5405780ae058a15cc6c50571046e314811a831b186c0c643218e0a0c8201fc445007d1bae3828b5685df185c177465380de3be2002c65b0009154e38b86528013154c004454f8a9e00222b6d1710011087610e800888e711cc0044143828600220a4c1490011053e0a7800888db11b4004456b8ada00222b4c56b001111e62b4800888ef11dc004446988d20022238c47900110c0e238800882971c140a541638922058a00cc3030031046e2da811a802f005c1eb415582aa0f5a0e3c333038d063619c818c807f16bc01f44099ec61022070c2e901c113062608bc281c701b407146e796060da22fac5f507ad03d607a83d68daf1c5c5f246c78c423f5207fc0271119015602a80fe8d830ce489f469380561b5a344c0290d8111362d0844c8ca716ac82e420581160812060c5a7018119063878b448c4f0ce489842bd87860af2312c5a91501171e2d485c68c3b1c5c681460d97aa105a303c5a121f516e685483768b3f3fdc1ea457b8e52105a2aad13d0429154678c83688a9b2dc420b4549977a105a2a3c3f7214115062a680088a77155400440bd948e02f41eb4537866a2692070c07101c2249a007c00f1c3d14c600787968a2f003c85a44fb801e1c9a057c00f015d13d600787648303003c0c044cf801e3912266c00f10a5131e00790fe8987003c80944b1801e403a24bc00f171d11fe0078dda88f7003c5824475801e42f2235c00f222d116e00790688853003c6004417801e245a1fdc00f13d90f860078a40869b003c1a643db801e29121ebc00f14910f5600789fe86ef003c50e436d801e15221b4c00f141d0d1e00789c28657003c4d542b3801e1c62152c00f147508f60078626842b003c519420d845a0d1402641a583d645d20b5d1970011007e00f860682ab28f46528a34829716442c986ba821710dc19540e5801e29c44f6409f976e14ca049c00f1492290c51a8a4714223b3c7ad407385da052a017c00f1bd62f244f64013801e2e1450e400f801e00bc0398b6d01ca004c39c800f005e01cc569861d156e30ec4444073805e1e3c00481a501261cbc03991b1001101ce00481a500e6302a049c09300120694017800f124a359c2a088c4812700240d2800f124a055456d402f81ca004c4ef80930a8201cc007802f1a22027a017c919005e002410a8541118a0a9204fc843001100be0728739005e3f42049c541012501ce039809f001e0394017801308320d1c64a407381ca004c0b589b113be2ea400480e5002605ac4ef854113620b9439c809f001e4154039871107f6042c62b416b81ca004c0b589b50a82400a0b5c0e50026003c5b68418828f227c11e41138062054204fc00912522d2400783d702264154039888b224a1f4434d856b0b560fdc04f865c822724a40078e4302260f2c0a34113801e044c72182b28227003c49b82e5028e044c286850502d62bba089c00f126e0b9420f820d14c61d2c2a0850912d6359c2988113001243ac85d80150d9e41fa106c1130c7e07ee7828008828f003c7218113028e0da449b82e506da190431f837305062a141bb841b083e1a940fd8ab30d8e1bac373820d15121cc21bbc50d0a0a05cc577436d801e390c0a3811306d20ace00482b314e50da61768c7f1ac1044e0a3800f1a76044c00482b384a2092c875903d002a131c78f84cd06da24da089c1471a76003c00481130e1e13d41764113926e044c1bb4147801e051c1b482b3126e0f2e0898008828f002487583d50796051c1548a91072a11c42a943d59d1216ca0a3c00f155614c42a98479028e35842d48541005e024c7e842eb8b620baa181c02700520c0a06cc0d906010f3e45f89d887633e3c34443ad8b62307a059c45b05b202ca1afc5f30b9a344a1a5c7030b722f5a1a4c5a518d10d0e16c82fa8683001c6aa42f39d0a00ea146c38b05ca0ce418742558cce0e043c042238a8a297a110cbcf1d01002600489e282f310443b1918517ae2eec0668163006504ce2588d98824b3c946e640b9886e025e1188b170915025657f8d4a809709442d18b8c803b0b0c32b86f8801302545148009003a1584353804b13721d4c46a8b59012e1c7a059c4ed1001013e037806d0a86413a00ec04b0012007451382231456013c059865b144a09541468221024a32d404a8a290096))) (q (ReplayFast.packedGroup 6 0x5b41e783b909b21d5c7488dbb16a61584129819d15d203dc742832c815b0e9432b83d701160de439f88c115fe0a0c1ed85310d42316424e82e081170f6c1d2808b1e2a14c405688d3165e0c9c22d40ad9b7e083a045c517065e0d1c198832b036601ac1ed83a507ae17ec1ec808b1c220fc446981410a7a362482680ac8283050452f820e87e30fc41a341418d5a0a940a088d307e3001c107c327079d050630b86a70b461f641dc8751079e05041f8837100e61c34497906d220a083c2ed47d98eae1584368c1430a9d17ee0bb82d30cae0edc2d983cf000e0dfc628911f09b2234c4638e8116a63a443f383e103ba0a6c78a87b90fa6055c75f8dd306010e961a38331065601ac28b832f16721a5c1d291e90582005427185fa89bb3a842a041458942138a047c2c7050647a2035c7d90a2e0cbc0358f3f212e06cc0478543233e3c54298904f0e3a0b1c14188af07b22bfc0a2408f811e1bec29844d18e3a22c445b88af165e32e457f873f1ef61344370408f8aa201ac199851717d2271479f81b30fb2425c47586290d563844047807109021c7460288b1116e22bc2ac8b2f19722bfc43891ab09a3261c133861e811f1aac28b832f058e0a0c40f83d880d71f6428b832f07b60d1c1698331065606cc0358f150a6217e404786d1054a15a43f4807109ba12742c084d103022efa3f4c5950cae01bc16387b30e62292a047c7d91e2a17e42988b3907ae145c1a38331065606cc16983db011e023432b832f0c2e1fac03782c71e6e0a0c3d981fd040e0f643aa8bb3079a23544698c73165e0cb443883870416185c1a383310656105c2a885690aae1fa41bb866708c91fae038849d0ddd1fa627282d302060c643aa88d511a637845978d35053e1f4663180f28edb13941698c59176223544698559175a37845978d351bba318c081876c80d7145c3ec806d00d62fa43f44611882e18442b484770fa1031e1d280c68fd31bec35047e588ee15023ecc517059a18843ec834706620eec19547d98a2e0b341dd8f3e8fa314ec0a483ce8f670edc1dc83d9205e0f3a3cbc6310f391e4603887618292153a39dc01f0a811cbe30b853d0c3a1c5c83682070c951c2e2a186d68df711dc377c5690a811b5e82780e91e2d1b2e1c6838f209d199e29e85268ccb1c5c6c480652235196609e82b88c770c0c2a0416587460e941c88b6109c2437c377891502c918be3348f668c5b11dc326462b9472196c51e460f9e7e0d1c198832a8ba7169c232c3cb0a9d0d762b584cc85c315842a0427f85c2183a111c5ab088a10020cfc56b0ad2005208fc56b17d902a605483fb0e5e21d41a382d307f602a43978be907ae09fc1f086670e320d3c08f8369082e195c0cf84650656108c3f48a9911060c9c11181b10c422fb41528595167e13941bb84790a9e15041ae8ee5159610b4299870b09ff44646354223864e125c1118015205e0b1463e44658366125c1e283d503660b1423284e11d9245340c0853d054a43841bb449789be15a42c2419f833e0f041df834707f602a43978be907ae1c6408f83e1082e195c1bc83870e2a08c42538222878b0054193c14f0ad6153a111c32704460052193c2c505860aaa0cfc65701520fec3978be907ae1c6424b834705a609fc1f08667023e0da420b83c5033e0de41c3875510261c5446a8c731bc20c9c05f832b0c0603e40dc829e892f0d1c1988621059a0cac44d85b316c9067e1698be907ae19943338657078a108c17e832b0366067c24b84e503020ddc24dc4790b05125e1698ea2833f166c0cf43c5869e105c3f487e311062bfc5358759064a0c9c2b080f706ba22842ca82a50c262fb40a781ab078a06721aec70309d2139c2a084610c763bc40e0887885972f1400a427f8e320b3c1f084170cae1a9c007861317da1be437b8177059613842a2807102ae1c52111c621059a06ac5c0889c82b70edc5b240a9989e0f5c24b827f07f602bc1e7811f07c2195c24d85d30c262fb4111859b0b3a18ac31785a10c260ee452f8369082e195c46a88d310761ff41ae835502b61cec2eb871508060a7c05484fe844705dc20b87090f3a1f6446a862d07720d741aa815b04461c52316c79d11aa18b452f45d389360f3c1dc83e1015e206415245cda07e13847ef4575828614ea24dc11f06d213941bb84790e060f3c1dc8c4f07ae125c13f83fb015e0f8420b86570aea1c2c38b800f0a82153c230813709361b1c0ab871507ca08ec1ae88850c75126e24d86210bad15d6272837708f2153c272837708f215d403681b10b06150429e83fd213515d61e783b90aea3ee41a385330dae049a2bec5330a5614f407b832b06620c9a1fec3fd1c9515d61e781371f722e6c29787ff0a7a1f9c66e832a84ff0fec32c871917d20f5a0cfc59d01fd047e1fd8657023e1c643a283d6823f047c13f8504823f195c397827f17720f541f085350a860ddc195811f0aea02ec0cf4575854a10dc3b08845024e40b41a343138b2a10dc3cf419f8e0e1434061819f0fde0d1a0cfc33106261f8c3f58a6b16be2a346ec83b7033e2cca189c2ff03be15d208fc0bb0a860cac29a8377023e40bc81f857d07ad09fe39786570842047c1eb827f0a6a150c1bb832b062640bc81f857d879e0d1c00383310fe246ba189c3130aeb37342e643138a0610842e983130596) (q (ReplayFast.packedGroup 6 0x6c29e837707ae0f54788838f02da25ec1e78007108a153c2b0857707321bfc30d82a480370b347a7808f16ca06cc76485830b1201c40cd84df0de60f8c5ba822b203e11e400d42218366150c76491a0841f1c5c08480410a5d06b6219851e818f0b340638b6081b32d8c06c419d91aa234c67680d9965e1ac42e240618b02150425e8144808b0184035804501b2145a0cbc19d002903660d9853d026203640cb419da06a171a06cc68b01b1065e23a871708f214ac2c0844702890326082810309e9018628b804500d615541a3837701920f5416983db082e195c03081ad033a0f042b28d1d020a235446b8ced0fce31cc5d68c6f19720cb44c7820f0d5a080c3e587c9032e1f6c37282b71326099c2df8301014e0e82107c51700d6155402283db07aa0d1c06480610cae32cc36f8203032e1f2a0d6c4d50d66233c52640618cae1ad44c388d311ae1ebc65c86e1056a0a2455c91e900c20f820cec517008a01ac2aa834706ee032416983db082e045432b823105361e843ed8197033a06b427284eb09da0c7c0f085bf10ca21bc5b18aff0eee225c37282b904ce016437a8300835b1e6c3ce8a8f197223542df86e503c60ae20cecd57099d065e28b804500d60f541a382d307b6105c2aa865709ae06cc04780d90a8606042a884c314de133c1d08a63019a055c43581e3025d03261ea82d307b6105c32b83d707ce065c57f8a6b1756347452689870462094c14d87db15d2032417b81e103c61cfc10182b9118e34a40ce879d09d613b427a419d8e060e84081832d0ea2146a064c3db149a08c43ed829b07ae0f5420b8657019222a42e28385070e2d8c15c812f112e135c37240c98462213c1eb83d50cae100c26184b1081e101c06480590ab60672064c231082e03cc1c3873f118e33b43f385bf0602164c20b823109ea0324079419d8cae0f5c39e88c70fce0e141808091818602420cbc8651182114439e873f05ee17140bacdef081e1e920a0c795063d04c60d9808f223a1a7a06dc1490c0205d406d80b188e20022022c0450b3e0ccc84b85170366023c06c80b101c7355c70240d98b12038c250807081630ccc475806b0aaa195c2a1853d0e3a15444db88b1116e22bc20884e516c632e457f8b950b8a39f436f86e104ca1234747861e808b0ccc475806b212e155432b89c5008a02c42a184670aa2156426840b1865e145c0358333036601145e787530eaa297c2b083b7135e160425086a5205e3632022c59f0e3a425c19986b5138a23ac03585550cae22c445b88af16c62cbc65c8aff0e7a1cfc0b3808b0dca195c1999097138a01ac4588b2f0e7e1cf45b186b30a2e155486580b104b609ac0388def094601142a840b1891a134c0b388af15fe06cc47581a70bca21541dc89430ab615840a085808117099c30f82b91886103c3ee85931f6e1712035c08b1e7e036478a919f01160ccc06c8683138a145c79f8f15035a195c197855100d61c744588b2f0e7e0de41ee406b8cae01ac04580d90cf61a1478a8683066602c409890970d66145c79f83b70b6626bc0a0c9c511d61c745e888b1115e14f45978aff136e159415041319e7e138c09883b717a2158434a41318666271428b8f3f035a0cbc271871d11622cbc39f83790d2a0f642b582c100290366058808b06663cfc0358517065e38147f2869d01b21b140d686210b6605041538d830e2e2ac42248cf30e5604c20a0c1930336153a06cc32f0a2e01ac0458f3f066602c470280ab0aa214c406c86c50a2d036634682cd0b663ef44d78f4f076e271432b83790e7e231c460853d0ff626dc1aa84e50f2d02c6058855101163cfc055808b0666036429880b10aa23cfc0358517065e425c0d9854302821a5c82d41418a8606cc4e28e11000a26f430b85a1209e0b1c1418f3721ee0f64103841f16ea065c06f813081b302c42a8808b1e7e467c78a40b181160ccc4758657016219ec78a8683212e055c26889c4816302c40458333065e145c79f83b7077226bc0a09097077e0c6432b80d90e3a26dc6428241116222dc2498b0f165e32e45f488051cde1b8446e82670711050634e81ad071e0f7206cc08b1e7e195c28b90970e3a22dc45781b30a7a32e457f86df0ea6134c43f40b181160ccc2988f3f0a2e0cbc0588221212d02c632b82cd0d1a27143aa88d3165e1cfc1bc8f4e811701ac2da8517065e0d1c16983310656022c166868d0d3a1a3c33d83d7035a1ecc29881570656105c32b8b650b660f3c003837f18a2447c26c88d3049a231c0c18237047608e43aa8b530fce08c414d86310f421f043ce81e707de02c406c408b874a0f5c1ed834706620cac03586570a2e0cbc0d9808b002a0b040ce88d3041e0f641db8140841f0cbc28b8657068e0e941eb8331065606cc035808b002a0b040ce88d307b6083c1e783b90281083e1d2865707ae0de439f88cb1182231c1978517068e0cc419581b300d6022c00a82c1033a234c14383db05a60e3c8178f15094212742988e8118b20c641e085610b02150c29e81810aa20ddc2ae879d1bc2167429d84f5026e03343c9419d965e001c39f83cf06f20f0c1ec41418eae1d542b086a70d5a0a9430b872f041202b626e860a81170d1c198832b0a2e06cc1d283d707b60b4c035865702ee17ec04583790e7e231c4608c7315fe02b43428f15205e) (ReplayFast.packedGroup 6 0x1d6400a85610326160c74585850a760604376846122320adc2c584290bae085215bc6a7006e145c100832f0c1e188c0d98b6502ca0f5c1a3806b205e0f3c003887307aa0a541bb82d30f3a220415b82a50d8614c40548632856f10dc3cf831b0be101ae0359090852b145c3078289836614f424d427d88e216bc32642658b5a32fa12ec303239908d638785af07960dd2100c2950121065e0228303201a00242a08195032d067623b85b282eb35440ba859705f505d66a885e90bce08043a34091806e0f6c1a3801b0c1e145c04886a70bf21ab415281750aaa0f5c2d483db0cd2193c11a8217079e0ee426c41758b52185c326817501c644620bac5a90bad038e2a185090f06324a06cc5a101c639542a040918122183c28b81b3006e0f5c1ea83db068e0b4c20b801b065e03640ba838518c619c469488c71182349c13287e7175a2bfc269831706021d4c3aa8a5f0ac20c641e785810a86060429e85510f3a0ddc066842f050e0c7c2ce853082eb183c28b803707ae0d1c00d832f02ea234c46b800719720f3c12e819d0dbd097601b83d7068e05d44698007079e235c65c87af11aa183c28b801b065e135426b825d006e105c02f882d07ae0d1c169801b0c1e145c1978287073614c40548de12356118c30f82890c6d09761c3819d056d05d63078517036600dc1eb8347082e006c19789870ea61d5452f8561076e0f3c13e817509a60c5c2c0812f0a8615642a84175876e09f420b811504ba05d213ec1b30902155c81783691b1a32a212ec3871a4e067614380a882eb187c212812f0dc61df413e40d98122183c28b81b3006e0f5c1ea83db068e105c2aa8669033a349c36f82f7070a226444b8ced02ea03620cec3d70cd20f5420b84d309aa135c12e82b7070e04bc18b819d09621d7a18bc9870ea612ec3aa42b78e7e34a44608aff130e1d5415c83c1027909761eb8669070a318c0f188c111522bfc26187530a8621fa048c03707ae0f541ed834705a6105c307831709aa135c12e85550cd21cf45d988c711920efc1e08ced0fce32e403e82310dc21f8415b8059070a09943ae830108060244261425d806e0f6c26a8037068e0f5c29283cf0c1e145c00d832f050e14c40548c9d17622ecc4648561077e0f0465c888300fa1f848d582b704ba1cc431b4317806e0d1c1eb860f0a2e0f6c00d832f062d08ae0f6820704550bae0f6820705d50cb629e8d890cce1c5c32543178a4a0f3c3b780a90cd20a1c10a42a7858e0e341258f6a850f168c0d986fb0b660a1c1c68d8c850f06cc1138303205e036c0384227a2fe00542b5854084431f7442c82b700f201ec2b342179a1216a41d6864d08ee11c418185b3002a40bc039412b8d6a04aa022c5a90d9a18b201bc333050e26bc110804506f2183c28b832f0366188c01b85510a860a9c1ec82c1042e19942dc4217865e145c307804506f2188c01b855103660ccc1108287135e0a9c1ec82c1064e00542888543011a161c7d48227042e182c75084cb0a810a9e1db85b30e3a2f44457856115fe1d542a084771c0900de307851703660ccc14382a7138a0884022801b212e00dc2dc853d08f22fc42a08581088e3efa01bc71d11622cbc7bd8b0f135e0de447588dd006e1794268825b0d4e38142d480db009f013c3264287850e0b6c19983b90442006c5e7875512861a9c70285610b522f343ff854f1bae193a153c04506f2006c3a7429580361d12110c0450666006c14382211fa20de43a6422186660a1c70389bd0c1e0a9c110859f0e3a22dc4578a9915fe2eac3aa8cab0e1616e2110c333052a2714153822100e2055c14390971c0e26f402288eb0aa21c7445888b7115e2cbc65c8aff1ef636ec29c86450bc90a5614a8531008a0de456e422186660a1c70389bd062e088429843178b460ccc14390971c0e26f4022837911d61c7445b88af15322bfc6a88dbb22ca1d544d783b7062e0f046a385e90bde00d41298597085a0bec052841d08de1002153c333050e381c02283790036145c16381f5050a0a54298824b12fd0a5619982871c0e26f4110c71d116e22bc54c8aff0442436a143c04506f20cbc30786230a2d088618b8754809f0c0c0384045808a183c28b804f0366150c36283b7196e2f42027c2210aaa013c1998517212e38146ab862f138909066c4911a8443013c19982210c42185c7034221808a006c30787890b4e1762071c7890ba5013e022860f0a86145c0d9871d115e2bfc45b8cb90666006c1978a5f135e35944e287530eaa15841db85810d8a134c84b86e31d720ad42aa83d9009e40ba022c71d115e2bfc1998221138a01143078517065e06cc071875514be0edc4d7839107b908862a889770ab2155c3078517066606cc39c8045212e23ac38e88b1115e2cbc57f873f1cde261c338812f018e16e429e84790b0215041818eac818f2bfc52a8d1d053501163078517065e0b347a78551066623ac30785170d8a06cc1db8165138a224c39f8741092a156424b85b31f7a26bc38e8bd1116222bc3fe8aff1a4a0d5471b875516a6060c14a87668037183c28b832f0cae011416680c700360ccc4e28c191e9d023e2de85c50b2609ac344401b8a2e183c02280c7065e0b340d98b651e9e023c00d83b300d7125c2d9401b8c1e0cbc28b806b008a0d1c16680c716ca3d3c04782210aa2))))) (q (q (q (ReplayFast.packedGroup 6 0x294a180c30109bb355c02744d99b262f042b084dc86030e8c00d8723115e2bfc26c81530ac20c0226ccd77009d132e38b80650a6a1a421d1cb8b009d0a0e0278d771aae1d145f487490506239c1d1872b203112c63368634863b1b0c18e44a195fe29ac0b1445b83fa0c7638b8ff085eb0ba406e831080532d8c0148a7f161e163c1fa83e510020b6434984fd05ea42ba015c50b063900a6330845a804f00ac01380291f4623aa23ec54d11d511a65a188fe88b729fc079404f809e0fea0b1cf610b75013e027816188f20c02027c16302c2013a0b1c04f1f4a058a1f8ca0b0b1e281a1cbc5850316153a0b1c163072e0f264ef89e913ca278484689b0872f40dc0274375941226f478e89a486cb28344e08f1d13510d5e23e853a85470ef42e0427388f214aa0e6c9d712260a8c16d829d0a162002060c1c50405026e289845a809f013c1fd406196c62c3c4008799158d013e03089dd0136013c8b6806113ba0d9404d404f8b461a0c0b1871d115e2bfc3aa87570d4e1584326864f2232243413981cd009d026e4f280c122da279406089eb0e3a22bc57f88b715320efc1e0809b0ea615841ab85610b820e5c1ba89e686af32cc1cb89e681370f040b189df11e61a9c6f587510b52364404d83c913c1026e272809a818327ac38e88af14d62bfc45887fd01821d5435a83f1138e0b6c3ab89e1005a07a40c18bd9053a11c41ab89b101ca0de423443f18e3a22bc57f87550182278435383f11bd503060b189df082227ac38e88af17562bfc45887fd16c623cc31484e5175e40c473e87550eae259c6f586b50256158411887d3072e19ac06089c6893b15ac00a404f8b461a0c13e804f093708742a743978b52126c6c8839689371b3c3668015029e14ec181863f205511a617488f687e316a41f8445f88222b3c22f8e7d09ae157a214c565020a32ea027ca63009d0fc66c883c988f20e5e2a0830308e240a40388465029218021b2c5a30d061bec3a68227060640a21b1c70505a60b746f9876a80c301844f4428185b60a7401640f98742299a060cdef184a3afc3828e4d074101861fd8061235227aa030c0f9018201840b1836907b60f8405480f9096208544a3886510fa316c12cc46103d311e42a0406193d203e403080c188f210a43a685410a9e40a41b18365029e11a4236801501821192030c163069e27ac03081e90d5603e423c854108c209644fb85171f321f3438f42598e3a22c45b18fee83d307a450389b50b1e145c38f8c45116222dc45781e303c21ebc65c8aff07e10186172839701f2058c23c8b910a82153c24e82590d3e194c14080f1061a14f403042118312170207cc3fb13d227840b1871d115e2bfc4f5860d01f231642b084290e9a0de410889df14d622c452684e518b23a040c48b6b003626c416981c71a6a43f41e482fc88531d8459c43c98536033418f421187f603e4108871d115e2bfc1cb84ad076e2d3c12cc2591721084607c8163072e2e4434c8b3902923ffc84f40f9869e058c1fd80f907f6279438e88b116c6084466f871d115e2bfc45b8cb911621ebc5b188490b7e078c0f083c907e227ec6128a0a87e3316474086ab019606241f843c99ac62832096c3c901e23bba07cc9e519be058c38e88af15fe27941cb874d0cae22c45b182e50b7e077c18688f101f210a4030ccad072e1d340b1812d02520182096cf9b0792119207cc12d06d9031606280f902310d0e16b8342892b0784321445b887a02ca1d3c71717e214bc2228727176d028e051854087330c0c0048037806e053c59143318c3609d6103860a84b3052459c42498a1a399c004416384ea058c1fd82750a860e9c22d825907322b7468b86830b4614a42a1801b208a0cc406f82490c9e11be353910c88b70e6400d871f115e2bfc1d382750a862aac5548561087f39a42a043a784ea150c21f83a704b3141412c84210b9e40aa21fc39900361c7c4578aff04ea150c2828e670a8210a62b08de886330bb4291427584ea3e141fd916d0732006c39088af15fe0c6213ac27507f50eae26b8ef484eb0e6400d8721115e2bfc21f845b15ba168c34184291552469c2b086a70a9e193c0b682750755116e1cc801b0e4222bc57f874908522aa42b0854f0a8238fc431443395fe10ca0b9c17302da0f8c286443f8732439c4578aff0e9210a48b68433966a27aa214d029154a3c1c730800887e3051c55c42e385c60c7a1ecc71710650e9e1ec850887331d241d38399087e14321f7caf70b890f8e0048dc90a9d0f6639587290a090f4e23986ee8767316c2b08730874b1e1403843998e922a941cb872a835b158c0d64391801e32cc152438d8366150c76443758b1a1abc57843738312258a198c0710a1205cc3a6431b80122a9c1b94319964e0c063a28749050615042a78aa51d850bde0d883d30c790ade174903901090a5638785b10b5e2392100cc8b0e560c520cac1f70ae2216a0c0c0090a82065466b41658716011468485b3002a053c5a74037829209f467e83ca803700dc28b8201065e183c31181b316ca05941eb834700d640bc1e7800710e6211440e801b07aa0a541bb86db022a06045b38c47054a155421b8b790b1a0a6418d8b83012e159428f4181806e145c100832f0c1e188c0d98b6502ca0f5c1a3806b205e0f3c00388d321be0edc00d86a70562) (q (ReplayFast.packedGroup 6 0x461407d8405053e01540798b150531016e36d800d00460a3c02d871d0b1a22c45b18b9701de006c1fa405b921627e4208871d00b622c438185930b222d8c5878b2f206215cc22880fe851f013c36d891b14023b3c51e858d00b71c7460e88b1116e07840f18b63161e01845e587070ec60f9402d877b10620d8425581671e3a0122137cbd90ba1053639188b107ea03be38e88b1165e11445b18b31082603cc1f28a6705b21a4c0778642804700344dd89bd0046053429e84791d5e26c20a6c04f137a26cc6f689c50e3a22dc54c8b83115e29ac57f88b1161e26ec2088973183a09b44758995003601d43838b510ba215640688cce80eb1c744588b63159e200440383628047013c4e288eb136e144c38e843b116222dc4578b0f165e2a6457f8bab2166259c2e88675029a2562006c00d051e008a02bcb0b158d008e011800d00ae0f54261801b07f6013c30d834705a61b0c1eb81b3059a0d145b280bf11560eec3d986ff0b6601d426983cf008e001c3f8881d064a115c0fe842d1305015e00d804f0046133c054836906ee13941a38215001a130c16983fb03660b341a28b65017e01ac3d9902f0b5e0f3a011c04f004628444da801b0505008e011800d00ae035e38b86c30c361894132832c80af035c00d805704de2854323901b08521c8445888af161e2cbc5b58aff14d629548598b15038e430a137c05701ae006c01186c3001a11f439088b1165e302422888af04de02fc5b3837911e90afe39088af17562bfc4b384b484df27845d58a6b15fe13943238a5512ce04bc0e3829a80af013c06b801b001a045450f8a35225e0b4c5008ecf0e422c6c45888b716c62c3c5b5843d10022f2c27e859101aa033402b80ff03c635ac13785c481af26ec006871d116222bc53580d70e2e14f423c80fd074e03dc00d8bd281af013c5d58a6b15fe23ac08a89c5165e2c3c5b189b70a2642cc4b38051003626cc20880d70cea052e047873e81af2c3c0a8814b0f46242406b4023801a006c011828f8a7a1c5c30d81090083010407ec4790a5d008e011800d059e1e041bc80bf0791008e0278023143e3bdc80d40238e3a22c45b180fc801b013c006871700460f5c1a383690656034c14785a90d86006c1fd861b16ce187432b8d61098d0a3e027802306560da40548347001a0f5c06983fb00361c5c2638479059a186c2a0854f064e2f9c33e82bf0795008e027801b05ba008c14742238a8211c42324023801a00a4011421388e2088a014c6c30e2e186c31282650ef218746c490530ada153a011c04f05ba006c0118907146a28bc4d182cf0e423da43c088b1115e0e141c38b2f16d61ebc57f8a6b0f0e076c3018bd9038e063c07985450fae1d4c2fe833c80470b7400d8213059e11f4390878111620e1c5b18b0f0052008a109c04f1236290c4d680d31402084c39042dd8036003438b89b50e4222c44578b6314d603f42d486c30c36187441781fd1ac2356c4d740fd9366013c4dd89c5059e332c612400d809e006c00683d7068e0da4195837707f603f436182cd0c362d9c37f874b0986137c0d881471e020f3a0a3c38f0b7103f6169836906ee1394195821501520f84267814710023ebc3a88f2c801b013c00d80fd001a0a3e50882838e42277c45880070832272a006c04f01fa006c0068907051e28d2006c0fd0bc2003400d828308fa1c8445888af165e2dac5358bab1812114416f80d305ba0b4c30189e1069630f216fc99f0c8e10a40a5901a85bb006c39088b1165e114460488af175629ac57f8b0f16c611f43618b670cae23e439e89f30aae406c5ec814a8507013c897804f135a034c0279031140103f62f0800d003626d44ca89b702021c8465d88af0ac229ac8d789af13621b0c10b80fd09990036027801b001a0a0c5038a0b1422197c7b489cb08320f22141c01b05ba0b3c00d878108fa1c841c2838711622cbc3c3855701e60a0c147c9a3142a1394080828e85070a0c4d3908d133d0a0e39088b116d62c3c0698df507ca13f4375828285bb013c77b912f0a150036027801b138a23ac4dd8ccb137e26d44ca89b70a260b3c0808647100e1e043908c3d122222c416d82df05ba2d8c3d785e5184a098400686388507294c40382d705b21a4a098c5b3002a06ac1ee404f8b9e04c45f4804e82c33f041ea413185060c041d1834705a605841bb84dd0152133c1b9854302610dce10a83690986458a141c3010746006c1a3821502c2137405483e1099e17e4141814786ee0cac08082d306d2034c27288010e123ebc25888450eee0dcc1dc8e4f1bea0bf413081468b9f2fac027421391622d8c5878b6b0cc229fc6678213084516e62d983de8b5b186c41b884114d61ddc6ad860303fa16b22d7c61b0f362a0c54781fd0b8616b60ef80888b4f1034280459f883e39822c4cd890ae1161e68288108a6f36ec29b42f39b76356c6cf82db07720bca2bbc4710a7515c63f2854f029e0052011ca2f13f6008c47c455f84a6263c3b4455588e200fc20045518a82153c0be91368a9b0e842de4131809e04c43a245318a6213f2060c0c11ab514e620890310a631d74066856e8a57062425b802a8a4b282c7f68e808a3f0b4c7af8c2a87670ecc62c4513936a13944db40f98e4222bc57f8e9114d60a741dc8d9314be367c016812b0206145407c450b85a6) (ReplayFast.packedGroup 6 0x43629a810c836f0b3c3c04185809e029c4f7417588f214d421f41218242160a0b1c6c3008a09f468483ad093a1192053c05d014e28c430d800d02c6013c0068a35020e19dc166861b120e13bc50a87210f023da445888af06f20e144e88b2f14d647a439e89a30a7e1e9408083b709020ca419383df03fa2fb40d891150111029e053805c818b0ee46ad8b530c2a1862053c0c5014e0034277871f116222bc57f8a6b05a63d845ec804f165e1144489800713ae05d439e873f0f4a12041bc8b630bc21b4c0308a3f0b76162c0a683b721961a941938d47063609dc09a83cb02f311c432a40c5814e003430d8107018a058e38b847900ca14d4086852701fa083c2bf8ee509c20d5a062c2cd0c3613bc38f8c89116222bc5b18b2f15fe29ac7b184510e7e1b4c1bc80610f4a1c0c382849107de077c04481fd0412058c0e380c482c7286419286c3076e1162062c71f11622d8c7b188af175629ac57f89670aba0a6c551854c814f013c0068a470c36031432b871f116222bc5b18b6b15fe29ac5d581c717b2029c38b84790a6a0434293820f0a5e3c447aa8162814f013c50082d30c36246c2f08a1f02b607f44c780890406077c3e587cf191e0bfc18f807d0ac6029a0adc04f0bea056c19241758cae053416741639d8e143a0a6c2171a1204d42b5857082971b4c4f4410d8c36149c38b86c30ef2189413290531b12043429741078c36195c16786c31f41031602782cd0c363e8438086a710da1bc438f8bfb13b502462b586d080bb26ec00684ef018a013c4e28a570e3e22c459786690e7e23ac4578aff130e29ac45b8cb90ffa2d8c0b3866900c21c142c78593053a02443da87d3100a20342ad805d047e0e241dc803b1b3d03164d8871f115e031402789c513761c7c4588b2f0e7e0de464489c1115e29ac57f8b6311d6178400684ef00c21c14665858f053a3d8436185bb077226bc10b83270e961bec00a81b11789031602789c114d62bfc4dd89c50bc2195c167865f0d86085c4d78fbd01270ee414e816280c3059c2df8df304d60e6a013c2c50029003600d8027042a0da400683db00c21fc444b88d3009e0f5c3348347082e0b4c14e89870532024404988c719da20ec062812f081213a402840c5870a078c749409388a23dec0974091853604ac5908eb880c3013c013821507ae00341ed8369068e105c5978f7b0cd21cf46048b630e6a2dac58781b90dd614c2013c027136a0ccc0278a11050626d202bc04f18ad009e027800d020e009c02b8907146a27dc5188a2d0e3a42146438b31116222dc45788b9165e2f2c54c8aff16be318c7bd875502a2017c0d3812f03121dfc42f87bd1266018424984bb02ea11740248333018901863aa818900f60a5c2f784370acd015e0278027020e00340488057009e1c7c4588b63172e22bc57f88b71532348451e90830eaa2dec3a9858d0a55009e027800d0122013c0068027146a041c4fb8b3114621c744578aff11622cbc63189071ef604bc53588b719720184288898717b2430c09584d50ea608843714061809e28d40068b3114621c744588b2f18c6241c4578aff142a13944c382be804f013c0068091001a041c38f88b116c62dac013806100ae013c38b8093148e16a416980f908f21c444ed82ed08e2151c5ad4061809e003438f88b116c62dac01388b717962c3c02b8a011d9e291c8978e7d00c205e402e8538820f013c00689c51376270433489b30e3a104423388b10aae15645b18b2f029503fe38f88af15fe261c4588b2f0e7e22dc65c842914aa0afc118826710622a7202bc72111622c3c5b58b2f08a2015c5b180270299015e382805681ab013c4f740578e06164c2c8805101fe0d2c17f402399322f82006c023042a00341b4834707aa130c169801b009e0a942c683d7082e1b6c0db84e909ce035402b81e105f6041c0f182c90aae0542083c3870ab220fa06ac04f0db6105c1eb81b709ca139c27484f31f3a034c06a86750ce604bc07f87a707ea07fc3f88c15064a061408341b78b1a018427c826f114229bc759881d10e6155c4328675019a2e0c56381e1036d0b2627483e50d2603cc280883d08250a7e2ab8c0685330e1c2ac80d51cad0a3e1c281e31e0509be1c3855901aa2c4a0dccb63161e2cbc1fa880108a2302416c869311da13f20dbc05f01e620d414f84db080e10c422a41178e3a22dc54c88af15fe262c46d88b1165e11445e584370a3e1c1c07785d10462122c02d877b066e0122077c56517a2061468f4023804626d400681171e32281c504804f142223ec38e88b1116e22bc5978a9915fe29ac22888db0a3e1c1c02d826e80ab13ac276805480b70e1c7148c2880ab017c0798815053e105424a4023801a008c02d805501de268c29e84791d5e2792077c04f146a27dc38e88b1000e274445b8a9916d62cc4516890708f201ac07780191a0203ee2a7803782921d2c01b40ef809e034c19b8a35120e1c1c8d18c77070a03cc1f281b703722e941118a2e80d7155c20682c880330cdc38e88b116d62c3c5988c03181e4614533840505ae0b641a1829f02a20e1400c878080ab27dc5168a1513ca013c4838a3509ca10ec38e88b1116e2a6421b81c300aa268c00389d103662d9405f806b205d015638e88b1161e139460188af175642ac21b88b715322dac5978b31066e))) (q (ReplayFast.packedGroup 6 0x1c4e541b58e4222bc5d58aff12ce22c45978c0916d6459480d8b150969041e1f281ff159503161c28780801b01541fd8055068e08541648417001a13bc2038377018a02a41f0828f0da6225c469810707b617e462c8a4d0dc215947478658830b219443e83b2820f00342778055068e105c10a82c907c21b4c43987f10152133c08381b5079e0c9c4368055068e00340db82cd0c362d9c1958d7b030a228c8178277076e3d9422c41b5868e0b2416a8c51118e2304413879c820f0e441ea40c580aa101c0838325018a04e62d483270df604d400a85b3036a0fe2062c055059208541a38407020e0f6c33483e7079e0b548b78007118e1fc44698ced1d220a740624107827201541a38215059201741e7800706fe1fc40838f0303be186c4288088820f041c16441398c5201541bb8347042a0a94204813900ba0f3a09cc2c9051e163420b82d5000e0dfc628887311a63c0c46388c123a2262c0f08ced0f3a1fec2de84eb09da0f5420782fb0faa04e48c5440980aa0a941bb8055042a0b241a3800d00ba0f3c003887311a6262c2c691d1103a19cc33a865709de0b341ea8cb3086e1a9c2f686fd09a610247108b7e88130b241a383cf06fe0b5420b839b1c7a05743f187fb1142369423584eb09da07041de84f4880f05d400643f984a2171c2388d6087eb1acc32c43ef84121b3c1e182511e990f762a288770461013e027862a817b013c05e415f809e057a0aac04f02a90f5e02790ca8793013c36e411b809e046a1e3c04f12090eee0278d20819f013c0674017809e005a09dc04f02750ebe027872c875b013c47443a3809e3b3a1d0c04f225d0e6602783c6871b013c6404171809e05c21c4c04f0dcd0dc6027913486c7013c2fa40f5809e03d21b0c04f19a50d5e0278d388687013c4444333809e221a196c04f22050c9602784748637013c3fa4301809e454217fc04f22e50b7e0278f1085bb013c35042d9809e246a16bc04f14850b2602783d6858b013c4e24283809e26b2110c04f1421078e0278a468373013c51e419d809e287a0c2c04f0d45042e0278a348163013c34d409b809e276a02ac0551376007404d89e5009e28b45189085146a1c7c4578aff0ea615840028a2f160e0edc458800713a202762a0857108e20c0c128809c813701544f28055003a26ec006813d009e28d438f88b1116e001c54c89d121a2017601b805d00ef0674004405d80ba00dc817837101620bb202ec67f07310156027801d001a026c02e8fd120fe013c03b84ef0e3e22c45b18b970da6001c0af83e7147e0154077c4790b12150412883c308e20c0c04ec2ed16790156027871f11622d8c5cb858d078e015402d87070a3d01561f3871f11620724597845100a901de02784ef0e3e22c45b18b970da6001c0af8b2f08a222bc57f88b7197228e451b866914ae41fc39f8167073601843af84810b163ae437286a7057223443ed847108ee15bc2d98d3b0149017604d801d001a017438f88b116c62e5c38f88af15fe22c427789b1000e1b4c4e389e9064e00dc2a780090ac215a42388757002a0bb404e405d83c6061416686db01360074006871f11622d8c5cb813d00ee001c0dc858d00ba273203bc58d0e3e22c44578aff116e2a6446d898b1796072436d89b3136e10dc59b80ef046220c426d8455080e01dc08542178cea1cfc13585be83c70614166809b003a26f438f88b1000e274c0dcc327006e2c8c2a780091f9e15a41818db2836f02fc1c6902e830b026c167801d1a020034277818519121c7c4588b63165e2e5c5628df30f521cfa0c2c09b003a0034277890b137a28dc38f86d3116104f629a84791d16154204dc04f003a27140068175009e28f42c6871f115e2bfc45b8a99131622c448d8a1f027a291c6908b7d160e2da40c4809a827b013c50f8a3d0b1a1c7c4578aff116e2a6446d898b17961b6c36e8a0116f603bc04b8117975629ac5ef8d3280ab163408b80550a3d009e59186f70df2137c013405d822e272200ec1b9120e06dc0068185003a0174277871f116222dc4578b2f000e32e457f8a6b18c62744193814b0cae322439f83870ebe19dc09e8ef48373061400e805d001a13bc3348a570e3e22c445b88af16c62cbc65c8aff14d60644631873f070e1d7c75c86e50d6a1acc15c83f90fb506de0c2801d0db6017400684ef036e241c6f3804f0db643a438f8c891dea22c42468b2f18c61e9487641b7809e1b6c8748a570e3e22c445b88af16c62cbc65c8aff14d6064463190ed00c21e94382848d1d7204f637286b50d660ae414e813c830b007438f88af15fe01740068163036e29340c241b7809e287c1d78479087d061602789ef009e28d438f88b116c61ebc4578aff030a29ac45b8bcb123617841698987053a03e403e829b0462276c3e7877b029a195c2e58c150202040c02483a1188a0784620831e830b013c51a86db14861fd44828c5b18b23a0414984b3090a062440b4163809e2802053ca6b15fe0ee44048756803b029c4f280a7003a27aa0a5c0451b5d0076053801d03090436390801f9162001c4e3401d8c36003402e801d064e21b40a585a902c604343a581fb08ee007c75080151b0606d20a5c00d09de1c8423e814b1161007630d800d00ba46240db86c322da3ef40dc85610ad615a4126801d002906e62a08e671d89) (q (ReplayFast.packedGroup 6 0x3660f38ceb05f502ee03c866f109902b61c2873f04da1cda055c1d91c3501e6097861f062e1b8a020c01b003e26f44e08e6b135d007e00d801e80670c041b8401f801a007c019804101760fea020c01f00660b241a383cf000e1fc4020832b015601e48d7837680f315ac1648347079e001c3f8837f05aa003430985a10e2e01e429a836901a60bf41fd87e301f606ac3fd85851a4a13841dc81370afa456c29d40799f2203f2020c033003e02ac1fd800d0b42184c02081a900f215ac1648347079e001c3f8847b09c2356c0fe80ad0dd2153c2a08143032644646f88070815b184c05640ab80660f3c00f886d00660b241a380070fe20034055832b235e356c22d8376815700cc00f82c9068e001c42287f1001a184c2d0804100f20ddc1b484e51ab607f41da842d1d420b8428c4033801a007c01983270156013443680bb0c26036400a834d01d104162a7854102923f8a074c2091fb5036630985a109be15a406c854f1d96052413c807081570c9c03c80aa81b316842a78541029213fa055c0ab0c26036400a820905860ed434e8ea103f503662b4861301b2153c0a4869c81770c9c309886d017606c407440bb8c2621b405d80e98d3a1bdc37c84e1187d02ee1c78497059502ae30985a1108e1c5c7bf83c481131c5c29a8bef0a0900ce00f8033011226c44db89af001a03ec4df80ab132a02d605d8724815726dc16288eb001a047c4da85130e42095445888af161e2cbc57f8bab2166259c25a83b91b85022600686130b42144402089950e4222bc57f8a6b00f726bc7de83b91ec20b4203ccecb0a8602ac2848dcd041603a40f74033803e00cc06a801f00660432020c7170a7a0102019c00d01f602d403c82d9033a026c03d822102c6022414183010b5a2a2c1ab82ff06fa0dec2068032811301e400680b501f6026c03d82210742058c04d82d5001a03ec16b819d05b2184c2da80bf06020de40b781250fe221140ad8d9f00ce07f4082808903be33d43f187fb0a0e166c2ce82ba824b0b545b587fd21fa34d467a83550646097c6c0407b833a003430985a11d9601ec14186c7036246bc24b87f70f7e04942b0856b1a6621b400a842d1659049676585a10d8e06c424b82cd0c2605cc2a7854107be050c1fe8d82817722bc53591ae80f7184c0d98e8b015614a410584970ad6373422481cb076901e658c80bb016a003407d8b0f165e001c0db84691812275486a89cd03b639b439080f3057e22bc03c807b15fe0f7205dcb19001a02d45b5800715c61c847de80ba823f184c74580ab023d02ee4578aff139a34745d58a6b139203ec4ea8ecb0c26168416686c703c2055c0d8899721ba228c19481ad03fa0f746af871506d502d605d809b15a2003430980b504421c8416a88af14d608b46ad41078e4222bc57f8a6b17b2071c01640bb81762c62020c041033102ee0068613016a16842888b6b000e1c844578aff14d62f640e3802d076e02ec16686c716ca06c460b8cd0816b11e438b8e8b0a6a3c5c29380fd0b0602d40d88cc881f7184c430867b0bd6049200fc01f02fe0fea013c7af0e6218ca00fc027003e051c4d8402782fe279c0bf80d501f605fc01389df0e4222bc57f91dd11622cbc6048a6b116e2a6447989e912de0b4c0e381db1cda39fc212810701e503ee006801f0cf61bec2d18f51002a15ac07d417f803e051e0a3800c82430f74079401f804e007c1648417068e0a941b483cf05aa001c422887311a60fec1ea812106ee139421b806704de05fc1f080a9001e165456584b111420a4411b88370eb6300c097417f801a19ec1a382c9000e234c1dc87550d4e311a090c511068e0f3c1648091800e234c3f882d507721e3414e8d870059007e0138091003e00340908723116e22bc54c8aff04ee0dba090c6db0e4222c445b88af161e2cbc3fe8bcb15322bfc5d5812111d626d44de89af136e144c4d990b30bfe191c21b843b12ce328c0ee829b044a0afc0e187b9106a0e040bf84db0f021154131840505c60d6a090c7211162001c86a89d311de27340da89ca812302444d88091021a0352048c511024202444de89af13663f944df859515f61c7421a88af15fe0a8a048c00d0242009c04881b90442026c19682d70b2a0b5439188b1116e2dac54c85e9045b07f423c8621059a409c026828318f208b2151cb690eaa17fc15140918242009c00682cd0556195c34e81b101221c82155c2cd001a18847d086d905620abc5b2804d0e4208b445881df16d606dc0038fbd18ee265a090c027024109de33d86211f421a9c1808754824300343108f3a804f009c1fd8027001a09dc090871f115e2bfc15582b323ba34dc2b0820b0a9e167c232436f8372058c0ce832d173e0b5a155c121064e168c33d8b23056609f46b041218a6a3c5c23c828f0a8205f4090852c851f14d423c855084ef009c00fc71f1362007c06a41e181560dbc1054027801a04f40a381e1079e0b241a382a506ee001c3f888d3004e0f8465091af0ac23a2c19541e1801a04f40f081b907921c8c45b8a991896009c16b414780ba051a0f0c13d001a009c3908147115e2bfc0f090e3135d051e16680bb205e0aac34e81b1092e051a0f0c8b1116e001c54c89d3139227341d48b9f13a902467b483a906d5009e31080bb0b46009c04886c6804f19ec01341b78442) (ReplayFast.packedGroup 6 0x1cc00c8001003a185c05680d302721c844578aff130e29ac5ec88b1165e318c45b8cb916d611f45b9807901a219bc26b86df07ea3662068c12f01a101e64c3801f13f62a1c32d8c9d01f601e2069c72111622cbc63188af175629ac57f88b719722dac46f847d003a16847de8997139a43747b0829d11462ebc6c28c1500fa0a6c0fe87e1025e357c15c848e815b000400e86170b42178400f8913143626a439088df116222bc4eb8b2f16d61ebc57f8a6b17560b4c0808bd91146071c6c280ad182a07f46af87530ac6094c03e829b15d21f5c09782031de207142448139147d01ce00f80731382000400c801d136626dc38e88af15fe261c5d78d1d03ba1ee41298ae914d622dc65c88b10ffa2cbc58788eb018a0bcc28989b5135e300c85980db1c0a03da039c01900e6000400e80c501a503465ec8987021903161a28617041608ac1638ca880e7007c000801d0e4222bc57f8a6b11be275c0e388b1165e2c3c50d891301b628fc7368073141a436403dd0b3057d01ce2d0854304161414071820703da19e421082dc8033006c00f8001003a03140278721115e29ac57f851101b2265403d801911622cbc4da8f7b130e22dc65c8b0f08fa168407e8b690eaa03dc0c483b702ae156406885c1225630a428084a705d60fbc78a8379080600542aa807281fb000438b801f0d4e38145a6858881ef261c415807881b30004062804f0032034e23e87211162001c4578a6b15fe22dc65c8b6b165e034c20c8c0900832f644c3804081a7272c5ec898716e60102062c53d0002007438b827301fa11142238bb704820d1430b82c10455006600f89c105a6244c000801d0e2e144423c809113fa275c05589a9009e28341b28721020e034c14c8385116222dc45788b9077e0f045878b6b17962bfc5af8603018a069c09787bd053624cc59081190c2e03dc299842d003103162ab85a68033077c5b58b2f0b6a115420183eb081a177c06c8657037e1cf427880188167185c38b907904ca2d3430e807320a502ae23c853d074d013e23c801f09963c5a025cd3701550106631816e8003000402582830082067400f81b9058a0cdc38f88af175629ac57f88b7153222c416c83bb002e2da40c48101038e354469685e30165010600f800103720b140258283066e1c7c4578a6b15fe22dc54c8cb911622dac28883bb038e35441478755058a0a0c19b8b69031201542da801f03c6088409d842304d617040f38b210f8a1f7c020404b8096013c00f800103c606e416282d9077603140ce801b0e3e2c1c5b482d3116e06241df85631532094c06d84391aa20bec16b84ed20650316000801f0776012c02781e30372144400d871f160e2da445b8189077e2a6406d85c1096e0e32027c001003e078c0dc801b06022c1a025c01b00a9010613482b90dc5000600d804b137a000400f8e0700822c1c1db8005137e2da42b0809c8097000402a817f05a6016c0278a170082007c0258b690aca158c08b818f1b6219c4062418f8cde0eac4fc411795d6261a025c2d3142e451c35a86b301b6269461088b1115e2cbc5b58aff14d6045c6318d851a3a2a342168db1076e191c0258a0905da11c46ca404b8d4e451c02580b682ff000438f88b1165e318c4578aff116e32e45b586ad05a645945b98ae100f219bc7bd8c8902f71d7c36f41258a6a06cc1a28d8d0dad013e09282d312161444000804f051e26941ba8a09070e0e146108107116222dc45783c1077e2cbc65c8aff02df3dec05d810d825601e2027c12505a6242c02080550002007c1a2853d01b604348a38a371412013c14c84d082b71c7c4588b2f18c622bc57f88b719722dac0ad41258002010402a871f11622cbc63188af15fe22dc65c8b6b024a0a3c20c815b9ef630241698ae1028d04960028c63068a14f406d810d121e10645b98f7b028d02ee6318f7b181204ba020c041000204947de871f0176016c45888b7115e2cbc5b58cb915fe29ac6318ae319ee0a740a386ad130e196424741478d5a261c03c40bb9f7a007c38f805b116222dc4578b2f16d632e457f8a6b18c62b8c4c3894f17b21ab405d412591be274a05bc3270df60052035c20b056634da000c01b003e270451c87211162001c4eb8125028e106400f89c112261c844588b2f181226a44578a6b15fe22dc54c8b6b00aa16d4169916517b202b4000806b02de1d9a000c72111622dac30188af15fe29ac5ec916505a62cbc60480d311722d7c45b8a9902b62e2435e84b700021c0c27484e70be207fc44a81e680031c844588b2f1812034c5878c6d09fa20042ab8001016d05be35e88db1aa21c0c2cb80d90aae31b20adc1dd04a61ef43bf817b1071051e00f812513521c844578bab116e2a644e088b1000e051c50d801f13ae28e44fe90bf189628fc37d85b3013a158410d4147851e049600f89c10e4222c400389d700aa28e409282d301b628fc73f90d9003e28e402a89c10e4222c400389d71226049420c80db147e16548a388af15fe45945978c09116e2a6423c8427004d036e1a281b3050e3c541c780da824b045400f89c10e4222c400389d7115e29ac57f88b71796015451c89fd22ca2f640928a1b19ee42fc04b41258a860d14086411f8aca0ef43ab410d88f206cc36b83270b02150415e84bd002903660c781510f8e036207dc48d1de9)))) (q (q (ReplayFast.packedGroup 6 0x22dc54c89cd13a6272401989d70d5a32ac58340358002004c38f88af15fe22dc54c8bcb197214444e9803313ae1ab45838753031227248b285c1164200d473d86e303fa011c15a8cd88067049c000401d8d5a20aa009c01d01aa007400989e4803b007401981b90136042c0ce858d00970b6c38f88b1115e209c4004033800200740098a2d13a228541dc8b0714620b3405a89a305f247a481f8d9309c2158423d401380660074009890b13a6285c504842905b60ee43908c3d01f222bc2c784a0802700cc00e858d0e3e22c445b88af16c62c3c59787fd15322bfc5cb82171316236c00989cd21aa01ec4e5403380020074883803313a6285c05a89a48067163438f88b1116e22bc5b18b2f0ffa2a6457f8b97042e236c01980138036047c2e8838300261d02019c001220e00744cb90dd139a2eac53589c91cbe086c21b842f0ea20c84328403180020c0c395866306210076019801d138e144401840338a2200c404d401d8a2200744e880318e3e22bc00dc3b905b62bfc535801b12850076288801d0e4222bc4e983b905b62bfc535917900373d845a9801a803b05d4288858d07ce1c7c45888b7115e072454c8aff14d6262c46d8031006600741dc81cc803b1c7c4588b63172e072400e847905120134020c001059a0d9c25f801e80673fb41404031800e2d8c2c68b2f042e2e5c0ba815f139600c4644873f0ab21792018c001000e195c2c689c9183a0a244cb804d00ea0b341b38c9f0b91007e32b8579059d007638f88b116c616345978217115e322439f8fb507061e9420580f30e6a09fa00dc29d0b81006600081f303d60e92009c15d1a4900360008339052a0034386844f03460c0c645400d80020ce414a82cd0e2224fc17481d308e2322c38d9066800f0bc4000c00700020fea003c0130032000428b801f0e3e22c459789eb11e6001c4ef88af14d62bfc45b8cb905a6016c02040078002145c02a800d003e1c7c4588007138e27ac5978c63115e29ac57f82d300b623cc4c38bd900960c9c4f08a4d00360a6c6f2812f029602dc3378f150f0205240fd837908e20c62006c001001a0fea00dc01f00021d4c2b085410a9e3f146bf857e801b004c00c801b001a000428b89e702b6277a00dc01b0002145c00f89e713c237ac017871f116e22bc4ee8a99175632aa00dc5350002145c00f8deb16d2158480485408033000406a4013800226c2006c001003e27aa000c01b000200cc1bb801d001a007c01885f900320d3c1f082c90e320f6c1a3841705a6004c1b484e505320f54657804f0aca01cc4c383bf11aa234c5d98c73175a37845978d350aae318c35d407389ca0b4c20b82c905361ed405d813f118e23346f0879d0b3a03240a0404f9762155c3b640138c2e168400084ef018a004c2b08541020a3a84264847304ea1192009c32b003e17e41f082c90e320f6c1a3841718b22ec425788d511a60e145d687af0f4a004c24387030c6500ce00e800d0002007c01885f900660062025c7170a6a012c027403388f21c5c2d086170066023481d84b916b60f2c29d40338c2e1c5c2d0865d088a153c0a783cb002a07b4102401980020062018c01d027200040188377003a178400f83db068e0b241e782d5000e1fc4469811f1d22293403e81dd0f9e1ee41a08d9f01820bcc28a90f2806300340008347059214440358091079d00760008347003e0f6c00e8369006201cc1e782a5064a0b2403c83d507b60da41bb84e51962158416480db00660db404480710362184482540898b461a1418186fb044d01e638c83e1054a16541bb84e5082e0b2416982991cfe11fc7908d9d11a6231c2ab85650ac60f743e8407386ee0a9420b82c905aa001c1bf88d3023e3a4452682a1118e1f9c23f82fd0b2e166406684f4806300c42888001003e0f6c15286ad064a0b24035871907c216541458479004e234c3a98755130e0842035c033004711e431d8790803b008c0008377003a007c19283db054a1ab416483d500d601cc2b085410a9e11840a48e3f157614341f08421006601c2039ce791a55008e0188001003e0c941ed82a50d5a0d1c1698023051d00ce34382a6804714d436581b3068a1b5c09282c703ea0af41db85b31b121d5440988d503fa31cc114802302460ffc29686790882037a018c001003b007c1ed82a50d5a00661a382c90f1a0f3a000c01b0002007400c801f03c60b1416c85e105a600c40ce803304421c8461e8429116222bc5b58aff14d629544c3829b00fa1f3c060809b00e60b5c06d813b06c606fc101407385a643f42ce831f04062a8a019c01f0032078c0ce800102c61c744578baf058a29ac57f8bd9130e01f43e7829b10162eac45887af0c2e16842f080c5050600cc1b18371020204e40fe82031abe10bc16b81c517b900c600c8001003a058c0188221003e078c38f88af15fe261c1628a6b17b222dc5e58cb911622dac28882d30c2e00b41db830101560a0c09d8f1d03be0de405986a716d2170459080cb096e368c22a40318032000400e871f115e1c5c30b8535014e022404d4019803600640398079003e27044db89950e4a22bc57f8a4d175629ac45887af11d6000400e86170b4217844c38d1d020246bc03e8253044a26bc3e7882d136610bc0188a8d06520edc0fe82031abe07140e08cc7186e158404e89be80f3) (q (ReplayFast.packedGroup 6 0x1f43dc87d705b600ec0e0823f04c2016471a40138006004c00c805501a90066001809b0026042c39088af14d62bfc36d85e10036024c2c7804a8007004c00c803d01061c7c4578aff116e32e44588b2f000601144f5873d0e7e059c03989e913be1aac7408c59235620ac0c480cb1d1e170447980e280e701cc55485610a8200041818fc5223216142bf8dcf10ba0db2022c083000645040098019007a020c38f88af14d62bfc4588b2f161e000c314804500e6469c33880790d6a271c00d89df2166038a041c019007a004c00180830e421e044578a6b00020de430985a10c0e2c440fb916d0d3a446455e8053011a21b41da861d03fa31748b44083803200f400980030cae2ee488c8721115e2bfc051403d810600f400180ba8107000400c80f90cae3c54076850d083e17541748900807b000400980190c2602740148ecb00e203b4286841f0e4222c4597809103e20b9c0418dcc80071c7c4588b2f0005009608481f700a5000e06f810501c21c7c45888af11722bfc5358b5f014e000c47d8549004a00f2053c71f115e037c07c86570e7a041439f80a701c20e040b380b315fe282c4c380f281f7000430b9199189a0d840c040a7820a038407c86570e7e0e0439e816701be029c39088af15fe29ac07d40e181f2195c06f80a713ae27543908781180a22c445b8167165e32e4070410581f2029c00c801301fb000478a839f0b42185c021822e81f7244c51f8a0d2246367c0a985570d72061c09040f980020064303801281e7006c071c4e5057d01ce00084791c8e01cc2a040b382ce22bc57f88b10f5e02ca070c00713ae272c4ea81db0d5620ac6e340df800200642268012814f006400980558002184c2d08607045e07dc10c8c5d0d3900a6309809d0d8621846e58b2b1bf63c9418e892b0c15006601482cf014e01fc38f8c8902ce22c445b8b63165e32e40c8801913d203644f586ab09de20ac0bd4019814e00a400c871f11622cbc4578aff00fe2d8c02a82cf161e32240b380d394be034600382cf1bce0f44543857301a5006627780a7005201fc38f88b116c62cbc02a8381059e06441bc8c89002600643d2848100021c7c4578a6b15fe0ce40d186d50e1a136200cc0a70032004a053c029014e034458c80d9859e2d8c4f489dd13ca336c4ef40d1814e00a416787210f0222c44f48b63165e1e1c0c889e500cb13bc03240a78002004c30d833900520b3c38f88b1165e1cfc1bc862310ae068402681ab21be152a032c58f00c1015616781910f0e1cfc0b389d513a2163c6f9805480b72bf40c84019800214d4184801900ca0ce438b90710a0a01340e785f7002a082483240458026178404989d68053004c014871f115e2bfc053804500b603445548561087e1f942a78543028a112a02dc3d700021c5c2d483d90e22016c22940d1938e1c7c4588b0f00f22cbc67788af15fe2d8c89489eb0e7e39d4748816713ca277c4f08735057d0116014871f11622cbc05388af15fe2c3c5b186290026178406d804500f20344055cfbb01b1011600080450156138c8838aa90ac20e5a06dc4790a9e15047e285850afe14f40c540a7800200a438f88b1165e029c32b8b63032222bc31480130bc2021c06880d9800e1cf439f816713ae27244e589d11ef6034e208808e81a329ac57f801b023e024c52682a1140e0b6c07c40a780020ce400985a9014e01ee00082e908e201ec1cf8180819b021c00040c1800216a438b8aae817f16a4055903f00f616da014c001017e004c36185a90c3603040148721115e2bfc55485610e76031432b874b0f020de42a78c2302d21332062c6c30c3616a4326864f1d42260c1388dfa8183000436180c10e961a04076850d1eaa2b641fb8dfb1305030600080290d8616a4326864f04fa3a841748331130602141048e511bf502fe00080130672186c16688d9207e030434080bf009a42247e68dfb156611c407040c18d862d9a049c2db012502ee8b68721086622ba05ac743000102ce3558c591d020d4419e40a78b52029c0008339207e0c3403d81eb03e60382056c0010a9e150407881430606189a055c5a9014f01bc0cb409d800216846e04091843a0f8a046c56b0ae902260d5835c80ff356438f40758002423c0fb833906920ada036d0810001015600389d1006b085c2f24013802600d406a4013802600d48b6802e802700d44f3801300da01fc2bd8074802702241598035002611bc02a80008113144403a803522da004c2d1867b15d611e428891a715522d4c35386bf04fa193c32685c1060611dc0bb8015206a091424d807080ff1c7c4578aff116e2a6445887af165e2c3c036803500ea27a48ee8cf70d6e16545d28c910aca277c21c8297044a076c859882d084e118c3194075806a1c7c45b88af15322bfc8ee89e90b2a2e9464888db02b101b60008035220e004c1478721115e2bfc5b7916d13ce469c6488fe1075202d44d3403580ea004c03f8035009f01b4027407f8002004c81f8035189a3cac03f82e8806b00d403a901c80ff11c4395407b800211c4100404f8b46013c181807b1e2a473203dc08d0ad201fc29d407988d223ea03ac001024e004a039c47105d1016e238818080ab168c33d827d155d013e03785a31e2a0c0c806404780020ce40fb894b01da3c540ca4035802600d438f88af1756) (ReplayFast.packedGroup 6 0x6e41dd802d19660cca00ec001000e008400181d708320d3c38e88b1116e2d8c5878b2f19720074167878721da06442ac85570bca0344135882b0ee628c200ec0010042000c0eb871d115e2eac57f88b7179632e44588b2f161e2d8c20c8115004a08f41d78b97005a0e64272855d2166259c60180a3086e459404b801d028d00b6000833b071614f423c802303e60b1c412844f0466048c297402580020e2c0218164804300046878002801700047b3891f1891000e012800301ca0004001832f005e01f400581f7043e168430b8b1100a61c3488c80210412067c2a0400b80fa009406a8115005a009400580da805f00948b6800b005d00f608f82a0804b002c001803d007e009402480138b42004a024c007114a016403990cd0e3a19a423388b11ece15642ab8b63011e0cd42624025807e00f400581150366012c012802d0e3a026c180810b0442078c0b183a1033a22dc4578bd114aa2f2c57f856514be261c0958253101a1dfc024845e804b002c01e803f0366012c012822107461c744588b63008a0c6a025c0010b42006430b8607162207dc029870d01fa0eb425190791f121b02016c00b0e3a22c45b18b2f0156001c38e88b1161e01e44578aff116e2f2c3fe8b2f16c6012c73a8e9100ca3dec73b812f0772250c063802d13e628540c184110cd2023c6924065800e1c744578aff1d2222c45978e7516c60e244f88a070cd23d9c1c1808b0ebe3662025c9fd146228342088573186a39dc3db4025800200fc01e853d0096168430b80248097002c01f803d0e3a22c44578b63161e2cbc57f80ab0096011429290ed1cee034a025c03f00161c744588b63165e02ac4578aff161e00f45068e77008a034c876404588f218ec049403f8002001c01e800b00060cbc277808705de01f403990cd008a2294334871d116222dc45784671ece2d8c65c8aff06f20e0c1c08f631d221b541cd80650ebe120437281a3011601ec4fd403d8016000c01f803d0e3a22bc57f80450a6e2292022c045000500fe005804a807b045403a803d00161c744588b0f00f222bc5d58aff116e2a64597803f00de28e450b8a090d523a4468e8a4d046101be005871d116e2a644578aff175600fc5e585ff1b7627f489190d914361af44b380b8807f002c4e989d7139a27243568cab0ea900f60058003007a0cbc01f800b228e1c744578aff095a448c8b58005060900fe000853d03ee091c0d9803f00de1a142ee849f083a19042c082f51b12093c0d2403f800207dc81f8c4d18ba113c1748f1500e21b0401f919b0c0a0f3201dc00103ee11e4027903f1e56113c0e8803b0e5500f603a800b02be0d0c1d7804b007a1c744588b63172e2cbc73b808d0147001c38e88b1165e2d8c51c8a2d1ef61044334808f1ecd0236003871d115e2bfc52f8943077222c45978e7714d62d8c2ff9085005a16340e481870f1e1daa03ac00b00060cbc03e808d008e01348a3918d000207dc4a580ed0a6a413c03782c7073a02840d1807503aa429c0b8403d8e3a22dc54c88b1165e2c3c45790b316c62e5c57f8b2f14aa047c1508a39007a28c204fc001010e02fa049c42b04260302046c335019d012e0dc8301002d002e0008003065e002c02580e522da035430d808d043e181c58881f70e1a0ba432b869d07ee043c18a81af20f20de412685611a0d023600080030096002c8b6808d01ca035430d807d065e1c745e888b10ac22cbc06c80c50b52195c3a5873f01ce0de43618c310e750236000800301ca186c06a832f0a7a199c06b807d05d2087c06c88d315521584107404b8002012c0058003065e186c1668083009a0d9c37f870110da010404381ab06da3b22044c08910d9020e00082cd0c360be45b28623207e13846bd886d033611ea025c0010016000c197861b059a012c026836701d21bfc6c484bf10d9012e001832f00a9007e0008207060d002e0008003065e007c072916d0016020c02590ac8107000488380e48017000400180d501ca0cbc29e800b0c4207dc1238eed021e0c5455f865706f206bc65b824c8017000c07280d500fa23cc00589e680fb441c000404b8c422dbc0fb8247149e043c55f831502da0f8a005c9dd000e1c744578aff116e2a6445887fd165e2c3c5b189c713ca277c2c68ac70ae630d473b87330ed60ee400581bb17a2060c1ac401f8006007c0258073866a0a0a025c001003e026c001832f024e0be402a83a102a90106000903f0616215c86f82b11405007e000812700e6007c00182cd00960cbc026871d06ce22c445b8b63165e2a6439f837910ae06840d590df079a2dd4158906705ee077c68085bf21a1007e00082cd009a0d9c020856b003d01ce0008127059a012c001832f05f22d9431183b706f240fc270847b0ac215ac00f824c80b30cd44ce4055800214f40d986231d9240fa025c001024e000c1978479009604f40268041000201341b38127059a000c197871d116222bc5978aff0e7e0de42c281a103560edc86f83cd0eaa2dd4158906705ee077c680894d218e3074156404b800217343114045866a265a01ecc350e6500ee238817d013d006e00082e908e21c3c1668cd502f21934154867f02e100660008339043d004e0008617045d000e001801303c6026c38f88b1115e1ff457f8a6b1d220c0416d8dbf1ab6367c14e8b5303ba))) (q (q (ReplayFast.packedGroup 6 0x2ca00bc00b002b024c001400b80160354005810b00060d3c03082d7002a078c07a871d116222bc5b187af15fe0c6c1e38c5b18b23a04149825f0376203a00ac061002e00540104017801606e400b803705ae0cb400a810b003a01cc39188b1116e2d8c54c892103fa014c166906703be046a00bc00b021606e42c6801504420b640f180bd0776005c38e8afb031222c445b84b7153200ac5bb401580160354005802d000601b400f8327020e03b41e581df07a603d401c8014805b002c06a8051001600b406a402f80da007c083811907960f4c2d9402d800601b40058037065a007403a8053020e037c03c808508da15042b0807316d10086001806d003a01d430d810f00a60b3416f812d170e04c406b86c91af5007e03a8523033e153a005c01f0016008401a400b8006002c017805d003a1c740168021115e2eac3248222805f16a403a8059040e223a010c02d003e007402e871d11622d8c01088b719722cbc001834f0832018416790ed0f0e059c2ab80c704ce09ac0178735042e37bc0318de3147e269c19a80fe805f28bc6f391ab146100b601f806513ca017438e88b1165e1e1c00f90ed059e2d8c010802f0059019601f801f001616a4001807500ca3d9c1bc85890d9e082412881250a46154c1e54065811e000a01fc01f00ba1c744588b63004222dc65c8b2f161e000c1a78419007e0b3c876878702ce155c0638267019e0344370405d8016019402e801f0162000c03e803593ca007487388b1165e2d8c16780e5006a01fa03ec07500da014c08380df0226039c08f812b0a0611b4252840109821502032c00b000601d478d85a9003a0c9c05b8135022209440928179010a1d92025c57100122d5418180d8803f00dc1678f67003e007487388b1165e2d8c01b82cf006a279200fc0650096007400582cf1ece1c744588b2f0f0e059c5b18191000601b41a7861b00a6106400f8557018e096c06080f1029e0f2c062886d0b5624bc12b860908862dd4082406580a2002a02ec00300031c5c03a80cb000204bc2d583cb04910146001806d019a043a025c05d000500fe0778002801700fc68082cf0096002c00e80e521ce32244588b63161e2cbc39f89e513be059c39a8051042e312405d8a66807f00fc025c00b000610640308d01059e000c1a7871d1ece22c45b18b2f0f5e2e5c3c385590aae012a030c00300af00e405b404b818e085c1308a2d145e431c040403987860944082400b801600e40258d0109de007407290e7191222c45b18b2f172e1cfc03089e48097002c01fc03700ad002e01f800300da014c089812b00ea037c01c8d01000601d423685410ac21c7400588af145a0254517403f800601d40368053022604ac01f82b3126d00fe00e828e807300fc33486db059e195c001803913c900fe1678657000600dc4f5803980ea01b402980df022604e4095825d1f1e15c420d8c82806f0094001401d807200dc00180750096043403e80d3028200fc032860d00ca139400e871d115e2eac57f896711622cbc7bd8f67161e237452a8b6300060d3c4f280c7000e261c133841102650196032801d13c100fe03e803e81a700dc00180750096043400e90b70281033e0b38a0d146227f42ab8411000d00de09f800300ea00dc06740bb837a034a01bc13f0cae019401b800300ea012c075805b01e6048405d85dd0186100c20e91190e3a037445888b71e662c3c54c8771212613f2032c0650006050c03a80cf9832048a032c0030286195c23c853d00ea07a42a783270b0615fc0a48499097a028c0798071002a04a40328243019e0a120a1c53d000611e41d3801d006e015a047c0750cae2d1c011824b00de023a0a0c037003a27aa09fc037003a41fa047c3b10b6208d2000c5870001001e003808e825b04b4000413b86be000209cc295000104be1ec800082570adc0004127841a0002092c1a50001048e82080008243091c000411f8f0a000208cc1a10001045e1b3800082270a34000410f831a0002086c21f0001042617c8000820f1eb400040eb81d60002082c869000103e6173800081e7338c00040ed87da0002074c5f300010216042800081bb037400040e78daa0002071c52100010386303800081bf068c00040db875a000206cc4830001035e313800081a7001c34440cf84f60002065cd790001031e00385e4818b30c400040a181420002060d09f000102fe3ba80008177315400040b99e560002059d0b9000102ae81f8000814f350c00040a3872a000204dc93f0001024e43a8000811b03b4000408b94c20002043c00703c901e6187800080eb0b94000406f87260002036c38b000101960fc800080b707dc000405983d60002029c3390001012e19f800080870cec00040378002000c1728043006d012665e80008087000419f81f7048e01b201fc01d13bd00d64f480070b1e1cf40b38003069e3d8c6f98034806f00dc01cc01d01a900de0008003004a0b3c883801d1ece1c744588b63165e06443c3802d13ca00be00385571ece059c04787350ee6102c27b834b04d6044c533402d8322281c1f88060804b00041728037001202dc18187aa803b000419d800305ca0e2c00e830f0a3a03740d9832707a616cc01c80148043016c489401d8002000c0eb8419003a0e8c010871d116222dc5b18a990636058c0858025047a) (ReplayFast.packedGroup 5 0x2e473a8f7b1cee0544400859705f6014c01d8479014e03c42bb80a48013001400183da800b000c1fd800d001e013400280090c360b3408b80890dfd003e00680090086020a006c0090512013423c861b059a045c38086ff10da06ac6834005801200347658613013a01c4002850d083e003c048817301f1003e004800d004a00a2006c00307f6002400680018002033403e400d80060fec004861b059a03347d0870109c20102004c00307f600cc00183fb001200340018025001e02a41f08369042a0a94008816106ed0046001800b054a08542c684c312a6219443e82590c65003600183cf077202bc0048369054a08542c6800d07c202a4007801106ee11fc272888111aa13ec2588fc70c66219411b823b0472158c3ad87c31016021c1f485c28023000c0058015001a003c05483e100a602bc0048369054a08542c6805508f20f54261804d1f92045c5378953086a10c42748865159221f45d28d510c6607f417d80a11052118c6388ac2801b000c057800906d20a9410a858d0db600341bb847f09ca235427d8801103621144398011065604043cf843707a9004600184e5022a0f5421b80671316347404b400d80a6015423c81e90df6153c31d80ad08e23b9487a80ab018a3dba004c02f000604f41bb8109054a0f3c057800907c2003c0068ca111aa04741ea400d800600541f0832b06ee040410a82a50ac615941ea8391062621ec27584ed0ff200447eb4009827a0acc04d805300121c3c00d807b0cfe0102004c00300a60f3c10a80df060619fc004800d006204dc1bc88650ff6349200ac003082d002e00182c8800b0234074869d01c5000e001801701a9000e001800b002a0074072400380320014005800300ea391c010871f11722d7c4578aff11622cbc587801f003a434c57f800300ea277c4f4899913c22954859842907ba1c543dd873f12660de401a8dd8803f007400f8de90ac200aa00cc0050006002c03a80188043002c0028021000601d407086851e2a028c0a480490a46012a010c0050006002c0a686851e2a00dc0a48076800b1c7c4578aff0016000c010802323a600142b082b30059001601180210e3e22bc57f800b095a0edc01c89e713d200144f5403980060074036808b02920a3c07880b5017e0f2c038846d03d1008e005800300ea00e400580030b4601d4035802300de092c034878a80730acc5844037814601d40b5402b8a9e15047e2844a8043008400b803700561c7a01ac0c3024d00ae4578aff116e2a6445889e711e627a44b78595174a236c1e0802a805b032c69b85a508c9008600b89df0016007e001805b0c4204ec3d8869d011a)) (q (ReplayFast.packedGroup 4 0x2c00a800900220ddc2fc84cf00020da410a83d51d1a304414f8865151e2d8c2ac8aff1192225c07b4011800e00140018011001e00242fc84cf00020da410a847907aa009c74688d3030900060068003002e00041e74017800e002c00a80110012000c0078005099e08542fc8dbf0772234c1a98bb314ba2cbc1f9848721da30d41c1805f105a118c2548d18801f001c00183e0800f00140068003000e038407e83fa800f001c001805707f5001e00183cf015e00641b484c3001e000c00583b9042a00445d98a5f0aae156446a88d319da2cbc003873e801f0034001800f008a0dda007c0090006003c35986b506d2085400884e506e6005c2c8859319da31cc5d680c90a363f5c2b2855e8033000c1fd800d00a6027a00bc0090016005446388d500790046004800b001a000c32b866901c20852007c5e1001b000c1fd8005000600240058015054a0f5400683e10e320a2c2ca86ad064a024c1e78c611b760ee426b88d30132292c597846310e239d4389400d800a002c004801500060a941ea86ad064a024c02383cf06d202bc6dd88d511a62eb46378b2f1aa23dec3548e771cea0f940a888010b2e0bec00683770206362a006c00b002a00240018005064a024c0238369015e0a941e78dbb11a61ab446a8c6f1aa22cbc35483e5009e) (ReplayFast.packedGroup 1 0x60fec00080930006002c004800f00020f3c6df88d3165e21c41bc800d000e001400980e101b603ea000c00307f6001c0018005001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473539 : (runProg 6 (evenMask 217) (s2473539,get4 s2473539 0) p2473539).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h27 h32 h44 h45 h52 h58 h59 h61 h63 h64 h84 h91 h100 h105 h110 h112 h122 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2473539 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3596,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z916 27),(R Z4111 u100 100),(R u27 Z916 27),(R u27 Z916 27)⟩,(R Z1687 u105 105),Z2637⟩,⟨⟨(R u71 Z302 71),Z3805,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1102 70),Z1905,Z2783⟩,⟨⟨(R u27 Z484 27),Z3920,(R u27 Z484 27),(R u27 Z484 27)⟩,(R Z1294 u58 58),(R (R Z2143 u44 44) u58 58),(R Z2911 u128 128)⟩,⟨⟨(R u7 Z700 7),Z4003,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1490,(R u112 (R Z2483 u110 110) 112),Z3372⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3658,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z990 84),(R Z4133 u45 45),(R u84 Z990 84),(R u84 Z990 84)⟩,Z1736,(R u84 Z2686 84)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3833,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1142 71),(R u70 Z1947 70),Z2803⟩,⟨⟨Z554,Z3941,Z554,Z554⟩,(R u27 Z1336 27),(R Z2196 u59 59),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z763 u32 32) u48 48),(R Z4023 u45 45),(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,Z1520,(R u121 Z2516 121),Z3412⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3715,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1028 u5 5),Z4159,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1783,Z2730⟩,⟨⟨(R Z417 u105 105),Z3873,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u84 Z1194 84),(R u71 Z1993 71),Z2829⟩,⟨⟨Z609,(R Z3961 u45 45),Z609,Z609⟩,(R u84 Z1416 84),(R u112 Z2261 112),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z804 1),Z4059,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u63 (R u27 Z1553 27) 63),(R (R Z2565 u52 52) u58 58),Z3488⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3763,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1065 6),Z1852,Z2759⟩,⟨⟨Z453,Z3900,Z453,Z453⟩,(R u57 Z1234 57),(R u112 Z2051 112),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u6 Z648 6),Z3983,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1459,Z2382,Z3320⟩,⟨⟨Z854,(R Z4092 u32 32),Z854,Z854⟩,(R Z1638 u128 128),Z2594,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3613,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z931 84),Z4117,(R u84 Z931 84),(R u84 Z931 84)⟩,Z1699,Z2642⟩,⟨⟨(R u71 Z310 71),Z3813,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1113 7),(R u6 Z1915 6),Z2787⟩,⟨⟨Z504,Z3926,Z504,Z504⟩,Z1303,(R (R (R Z2166 u105 105) u110 110) u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 Z706 7),Z4007,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1502 u32 32),(R (R u112 (R Z2487 u110 110) 112) u128 128),Z3378⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3665,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u84 Z998 84),(R Z4137 u45 45),(R u84 Z998 84),(R u84 Z998 84)⟩,Z1744,Z2700⟩,⟨⟨(R u1 Z373 1),Z3840,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1150 71),(R u7 Z1962 7),Z2807⟩,⟨⟨Z565,Z3947,Z565,Z565⟩,(R (R u27 Z1346 27) u59 59),Z2214,Z3087⟩,⟨⟨(R u112 Z772 112),Z4028,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1526,(R u121 Z2525 121),Z3425⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3721,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1037,Z4165,Z1037,Z1037⟩,(R Z1794 u100 100),Z2739⟩,⟨⟨Z427,Z3877,Z427,Z427⟩,(R u84 Z1202 84),(R u71 Z2000 71),Z2838⟩,⟨⟨Z616,Z3967,Z616,Z616⟩,Z1420,(R Z2273 u100 100),(R (R (R (R Z3207 u110 110) u122 122) u125 125) u128 128)⟩,⟨⟨Z814,(R Z4078 u100 100),Z814,Z814⟩,(R (R Z1583 u91 91) u127 127),Z2570,Z3498⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3778,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1073 6),Z1880,Z2764⟩,⟨⟨Z460,Z3904,Z460,Z460⟩,(R u121 Z1252 121),(R u57 Z2074 57),Z2888⟩,⟨⟨(R u70 Z661 70),(R Z3989 u32 32),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1466,(R u112 Z2409 112),Z3326⟩,⟨⟨(R u84 Z872 84),(R Z4097 u32 32),(R u84 Z872 84),(R u84 Z872 84)⟩,(R u1 Z1647 1),(R (R Z2616 u52 52) u59 59),Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z979 84),Z4121,(R u84 Z979 84),(R u84 Z979 84)⟩,Z1707,Z2646⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3823,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1122 7),(R u6 Z1923 6),Z2792⟩,⟨⟨(R Z525 u91 91),Z3930,(R Z525 u91 91),(R Z525 u91 91)⟩,(R Z1319 u122 122),Z2170,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z723 71),Z4011,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1511,(R u57 Z2496 57),Z3385⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3689,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z1002 84),Z4149,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1749,Z2713⟩,⟨⟨(R u1 Z386 1),Z3859,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1156 71),(R u7 Z1971 7),Z2813⟩,⟨⟨Z576,(R Z3953 u32 32),Z576,Z576⟩,(R u27 Z1378 27),(R Z2220 u105 105),(R (R Z3100 u122 122) u128 128)⟩,⟨⟨(R u112 Z781 112),(R Z4050 u32 32),(R u112 Z781 112),(R u112 Z781 112)⟩,Z1531,(R u121 Z2532 121),Z3439⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3743,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1045,Z1800,(R Z2750 u125 125)⟩,⟨⟨Z434,Z3881,Z434,Z434⟩,Z1216,Z2005,(R Z2853 u127 127)⟩,⟨⟨Z625,Z3971,Z625,Z625⟩,Z1430,(R (R Z2326 u110 110) u125 125),(R u63 Z3231 63)⟩,⟨⟨(R u65 Z828 65),Z4083,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1619,Z2580,Z3517⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3784,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1086 70),Z1886,Z2768⟩,⟨⟨Z469,Z3912,Z469,Z469⟩,Z1269,Z2122,Z2895⟩,⟨⟨(R u70 Z673 70),Z3993,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1477 u125 125),(R u112 Z2415 112),Z3333⟩,⟨⟨Z880,(R Z4102 u100 100),Z880,Z880⟩,(R u1 Z1655 1),(R Z2620 u59 59),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3651,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z984 84),Z4127,(R u84 Z984 84),(R u84 Z984 84)⟩,Z1718,Z2678⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3828,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1129 7),(R u70 Z1935 70),Z2797⟩,⟨⟨(R Z550 u44 44),Z3934,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u27 Z1328 27),(R (R Z2191 u44 44) u59 59),(R (R Z3050 u91 91) u127 127)⟩,⟨⟨(R u71 Z730 71),(R Z4019 u32 32),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1516,(R u57 Z2503 57),Z3401⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3708,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1019,Z4154,Z1019,Z1019⟩,Z1760,(R Z2725 u61 61)⟩,⟨⟨(R u65 Z402 65),Z3863,(R u65 Z402 65),(R u65 Z402 65)⟩,(R (R Z1189 u20 20) u32 32),(R u7 Z1977 7),(R u63 Z2820 63)⟩,⟨⟨Z583,Z3957,Z583,Z583⟩,(R u84 Z1412 84),Z2253,Z3158⟩,⟨⟨(R u1 Z795 1),(R Z4054 u45 45),(R u1 Z795 1),(R u1 Z795 1)⟩,(R u63 (R u27 Z1547 27) 63),Z2551,Z3446⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3752,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1055 u69 69),(R Z1822 u52 52),Z2754⟩,⟨⟨Z443,Z3896,Z443,Z443⟩,(R u57 Z1226 57),(R Z2033 u48 48),(R Z2858 u127 127)⟩,⟨⟨(R u6 Z638 6),Z3975,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1452 u61 61),Z2348,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨(R u65 Z835 65),Z4087,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1634,(R Z2589 u122 122),Z3536⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3791,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1095 70),Z1895,Z2777⟩,⟨⟨(R u27 Z477 27),(R Z3916 u100 100),(R u27 Z477 27),(R u27 Z477 27)⟩,Z1286,(R (R Z2138 u44 44) u58 58),(R Z2907 u128 128)⟩,⟨⟨(R u7 Z691 7),(R Z3997 u45 45),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1481,(R u112 Z2468 112),Z3341⟩,⟨⟨Z889,(R Z4107 u100 100),Z889,Z889⟩,(R u65 Z1673 65),Z2627,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3598,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z921 u20 20),Z4113,(R Z921 u20 20),(R Z921 u20 20)⟩,Z1693,Z2639⟩,⟨⟨(R u71 Z303 71),Z3806,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1103 70),(R u6 Z1909 6),Z2784⟩,⟨⟨(R u27 Z490 27),(R Z3921 u45 45),(R u27 Z490 27),(R u27 Z490 27)⟩,(R Z1295 u58 58),Z2158,(R u57 Z2926 57)⟩,⟨⟨(R u7 Z701 7),Z4004,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1491,(R (R u112 (R Z2484 u110 110) 112) u128 128),Z3373⟩⟩,⟨⟨⟨Z35,Z3660,Z35,Z35⟩,⟨(R u84 Z992 84),(R Z4134 u45 45),(R u84 Z992 84),(R u84 Z992 84)⟩,(R Z1741 u100 100),(R u84 Z2688 84)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3835,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1144 71),(R u70 Z1950 70),Z2804⟩,⟨⟨Z555,Z3942,Z555,Z555⟩,(R u27 Z1339 27),Z2201,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z768,Z4025,Z768,Z768⟩,Z1522,(R u121 Z2519 121),Z3415⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3716,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1032,Z4160,Z1032,Z1032⟩,Z1784,Z2732⟩,⟨⟨Z421,Z3874,Z421,Z421⟩,(R u84 Z1196 84),(R u71 Z1994 71),Z2833⟩,⟨⟨Z610,(R Z3962 u45 45),Z610,Z610⟩,Z1417,(R u112 Z2262 112),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u1 Z806 1),Z4060,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1562,(R Z2566 u58 58),Z3489⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3769,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1067 6),(R (R Z1874 u5 5) u45 45),Z2760⟩,⟨⟨Z454,Z3901,Z454,Z454⟩,(R u57 Z1235 57),(R Z2060 u100 100),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u6 Z650 6),Z3984,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1460,(R u63 Z2399 63),Z3321⟩,⟨⟨Z863,(R (R Z4093 u32 32) u45 45),Z863,Z863⟩,(R Z1639 u128 128),Z2610,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3620,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z937,Z4118,Z937,Z937⟩,Z1701,Z2643⟩,⟨⟨(R u71 Z311 71),Z3816,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1116 7),(R u6 Z1918 6),Z2788⟩,⟨⟨Z507,Z3927,Z507,Z507⟩,Z1307,(R (R Z2167 u105 105) u122 122),(R u121 Z2936 121)⟩,⟨⟨(R u71 Z714 71),Z4008,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1508,Z2488,Z3380⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3668,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u84 Z999 84),(R Z4138 u45 45),(R u84 Z999 84),(R u84 Z999 84)⟩,(R Z1745 u100 100),Z2701⟩,⟨⟨(R u1 Z377 1),Z3841,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1152 71),(R u7 Z1965 7),(R u63 Z2808 63)⟩,⟨⟨Z568,Z3948,Z568,Z568⟩,(R (R u27 Z1347 27) u59 59),(R Z2217 u105 105),Z3088⟩,⟨⟨(R u112 Z775 112),Z4029,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1528,(R u121 Z2528 121),Z3432⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3722,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1039,(R Z1795 u100 100),Z2745⟩,⟨⟨Z428,Z3878,Z428,Z428⟩,Z1204,(R u71 Z2002 71),Z2839⟩,⟨⟨Z618,Z3968,Z618,Z618⟩,(R u84 Z1421 84),Z2317,(R (R (R Z3208 u110 110) u125 125) u128 128)⟩,⟨⟨(R u65 Z821 65),Z4079,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1585 u91 91) u127 127),Z2573,Z3500⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3780,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1074 6),Z1881,Z2765⟩,⟨⟨Z463,Z3907,Z463,Z463⟩,(R u121 Z1260 121),(R u57 Z2078 57),Z2889⟩,⟨⟨(R u70 Z664 70),(R Z3990 u32 32),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1468,(R u112 Z2410 112),Z3327⟩,⟨⟨(R u84 Z873 84),(R Z4098 u32 32),(R u84 Z873 84),(R u84 Z873 84)⟩,(R u1 Z1649 1),(R Z2617 u52 52),Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z981 84),(R Z4123 u45 45),(R u84 Z981 84),(R u84 Z981 84)⟩,Z1710,Z2674⟩,⟨⟨Z315,Z3824,Z315,Z315⟩,(R u7 Z1124 7),(R u6 Z1924 6),Z2793⟩,⟨⟨(R Z526 u91 91),Z3931,(R Z526 u91 91),(R Z526 u91 91)⟩,(R Z1320 u122 122),Z2181,(R u121 Z3027 121)⟩,⟨⟨(R u71 Z726 71),Z4012,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1512,(R u57 Z2497 57),Z3386⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3690,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u84 Z1003 84),Z4150,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1751,(R Z2721 u61 61)⟩,⟨⟨Z391,Z3860,Z391,Z391⟩,Z1158,(R u7 Z1973 7),(R u63 Z2814 63)⟩,⟨⟨Z578,(R Z3954 u32 32),Z578,Z578⟩,(R u27 Z1379 27),(R Z2222 u105 105),(R (R Z3101 u122 122) u128 128)⟩,⟨⟨(R u112 Z784 112),(R Z4051 u100 100),(R u112 Z784 112),(R u112 Z784 112)⟩,Z1532,Z2537,Z3441⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3745,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1048,Z1803,(R Z2751 u125 125)⟩,⟨⟨Z437,Z3882,Z437,Z437⟩,(R u57 (R u27 Z1220 27) 57),Z2011,(R Z2854 u127 127)⟩,⟨⟨(R Z627 u69 69),Z3972,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1433,(R (R (R Z2327 u105 105) u110 110) u125 125),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z830 65),Z4084,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1621,Z2583,Z3519⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3786,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1089 70),Z1889,Z2770⟩,⟨⟨Z471,(R Z3913 u32 32),Z471,Z471⟩,Z1274,Z2124,Z2897⟩,⟨⟨(R u70 Z676 70),Z3994,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1478 u125 125),Z2419,Z3335⟩,⟨⟨(R u84 Z882 84),(R Z4103 u100 100),(R u84 Z882 84),(R u84 Z882 84)⟩,(R u1 Z1658 1),Z2623,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3652,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z986 84),Z4128,(R u84 Z986 84),(R u84 Z986 84)⟩,Z1724,(R u84 Z2680 84)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3829,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1130 7),(R u70 Z1938 70),Z2800⟩,⟨⟨(R Z551 u44 44),Z3935,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u27 Z1330 27),(R (R Z2193 u44 44) u59 59),Z3052⟩,⟨⟨(R u71 Z732 71),(R Z4020 u100 100),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1517,(R u57 Z2505 57),Z3403⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3710,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1022,Z4155,Z1022,Z1022⟩,Z1763,(R Z2726 u61 61)⟩,⟨⟨(R u65 Z405 65),Z3864,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u84 Z1190 84),(R u7 Z1978 7),(R u63 Z2821 63)⟩,⟨⟨Z592,Z3958,Z592,Z592⟩,Z1413,(R u112 Z2255 112),Z3178⟩,⟨⟨(R u1 Z798 1),Z4056,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u63 Z1549 63),Z2560,Z3469⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3754,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1057,(R (R Z1823 u44 44) u52 52),Z2755⟩,⟨⟨Z448,Z3897,Z448,Z448⟩,(R u57 (R u27 Z1229 27) 57),(R Z2035 u48 48),Z2859⟩,⟨⟨(R u6 Z641 6),Z3976,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1453 u61 61),(R (R Z2351 u45 45) u48 48),Z3317⟩,⟨⟨(R u65 Z837 65),Z4088,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1635 u128 128),(R Z2591 u122 122),Z3545⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3792,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1097 70),(R Z1900 u69 69),Z2780⟩,⟨⟨Z478,Z3917,Z478,Z478⟩,(R Z1291 u58 58),(R (R Z2140 u44 44) u58 58),Z2908⟩,⟨⟨(R u7 Z694 7),(R Z3998 u45 45),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1486,(R u112 Z2470 112),Z3351⟩,⟨⟨Z896,(R Z4108 u100 100),Z896,Z896⟩,(R u65 Z1676 65),Z2628,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3599,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z925 84),(R Z4114 u45 45),(R u84 Z925 84),(R u84 Z925 84)⟩,Z1695,Z2640⟩,⟨⟨(R u71 Z308 71),Z3809,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1105,(R u6 Z1912 6),Z2785⟩,⟨⟨(R u27 Z493 27),(R Z3922 u45 45),(R u27 Z493 27),(R u27 Z493 27)⟩,Z1300,(R (R (R Z2164 u105 105) u110 110) u122 122),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z703 7),Z4005,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1499,(R (R u112 (R Z2485 u110 110) 112) u128 128),Z3375⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3661,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u84 Z995 84),(R Z4135 u45 45),(R u84 Z995 84),(R u84 Z995 84)⟩,(R Z1742 u100 100),(R u84 Z2691 84)⟩,⟨⟨Z368,Z3837,Z368,Z368⟩,(R u71 Z1146 71),(R Z1952 u110 110),Z2805⟩,⟨⟨Z563,Z3943,Z563,Z563⟩,(R (R u27 Z1344 27) u59 59),Z2202,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u112 Z769 112),Z4026,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1523,(R u121 Z2522 121),Z3417⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3718,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1034,Z4162,Z1034,Z1034⟩,Z1786,Z2733⟩,⟨⟨Z424,Z3875,Z424,Z424⟩,Z1198,(R u71 Z1997 71),Z2835⟩,⟨⟨Z612,Z3965,Z612,Z612⟩,(R u84 Z1418 84),Z2265,(R (R (R (R Z3205 u110 110) u122 122) u125 125) u128 128)⟩,⟨⟨(R u1 Z808 1),Z4061,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1563,(R (R Z2567 u52 52) u58 58),Z3491⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3775,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1069 6),(R (R Z1876 u5 5) u45 45),Z2761⟩,⟨⟨Z457,Z3902,Z457,Z457⟩,(R u121 Z1249 121),(R u57 Z2067 57),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u6 Z651 6),Z3987,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1462,(R u63 Z2401 63),Z3324⟩,⟨⟨(R Z866 u20 20),(R Z4095 u32 32),(R Z866 u20 20),(R Z866 u20 20)⟩,Z1640,Z2613,Z3564⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3621,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z950 u91 91),Z4119,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1704,Z2644⟩,⟨⟨(R u71 Z312 71),Z3817,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1118 7),(R u6 Z1920 6),Z2790⟩,⟨⟨Z513,Z3928,Z513,Z513⟩,(R Z1317 u122 122),(R (R (R Z2168 u105 105) u110 110) u122 122),(R u121 Z2938 121)⟩,⟨⟨(R u71 Z720 71),Z4009,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1509,(R u57 Z2490 57),Z3382⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3670,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u84 Z1000 84),Z4147,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1746,Z2704⟩,⟨⟨(R u1 Z379 1),Z3854,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1153 71),(R u7 Z1967 7),(R u63 Z2811 63)⟩,⟨⟨Z569,Z3951,Z569,Z569⟩,(R (R u27 Z1348 27) u59 59),(R Z2218 u105 105),Z3098⟩,⟨⟨Z777,Z4030,Z777,Z777⟩,Z1529,(R u121 Z2529 121),Z3433⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3724,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1041,(R Z1796 u100 100),(R Z2747 u125 125)⟩,⟨⟨Z431,Z3879,Z431,Z431⟩,(R u84 Z1207 84),(R u71 Z2003 71),Z2844⟩,⟨⟨Z619,Z3969,Z619,Z619⟩,(R Z1424 u91 91),(R (R (R Z2323 u105 105) u110 110) u125 125),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨(R u65 Z824 65),Z4080,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1586 u91 91) u127 127),Z2577,Z3501⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3782,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1076 6),Z1883,Z2766⟩,⟨⟨Z466,Z3908,Z466,Z466⟩,(R u121 Z1261 121),(R u57 Z2080 57),Z2891⟩,⟨⟨(R u70 Z667 70),(R Z3991 u100 100),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1471,(R u112 Z2412 112),Z3328⟩,⟨⟨(R u84 Z875 84),(R Z4099 u32 32),(R u84 Z875 84),(R u84 Z875 84)⟩,(R u1 Z1650 1),(R (R Z2618 u52 52) u59 59),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z982 84),Z4125,(R u84 Z982 84),(R u84 Z982 84)⟩,Z1715,Z2675⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3826,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1126 7),(R u6 Z1925 6),Z2794⟩,⟨⟨Z527,Z3932,Z527,Z527⟩,(R Z1321 u122 122),Z2183,(R u121 Z3028 121)⟩,⟨⟨(R u71 Z727 71),Z4016,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1513,(R u57 Z2499 57),Z3388⟩⟩,⟨⟨⟨Z88,Z3696,Z88,Z88⟩,⟨Z1004,Z4151,Z1004,Z1004⟩,Z1752,(R Z2722 u61 61)⟩,⟨⟨(R u65 Z396 65),Z3861,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1163,(R u7 Z1974 7),(R u63 Z2815 63)⟩,⟨⟨Z579,(R Z3955 u100 100),Z579,Z579⟩,(R u27 Z1385 27),(R u112 Z2250 112),(R Z3102 u122 122)⟩,⟨⟨Z786,Z4052,Z786,Z786⟩,Z1533,Z2541,Z3443⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3746,(R u6 Z258 6),(R u6 Z258 6)⟩,(R Z1051 u69 69),(R (R Z1820 u44 44) u52 52),(R Z2752 u125 125)⟩,⟨⟨Z440,Z3883,Z440,Z440⟩,(R u57 Z1223 57),Z2017,(R Z2856 u127 127)⟩,⟨⟨(R Z628 u69 69),Z3973,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1450 u61 61),(R (R Z2328 u105 105) u125 125),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z832 65),Z4085,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1624,Z2586,Z3521⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3787,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1091 70),Z1890,Z2771⟩,⟨⟨Z473,(R Z3914 u32 32),Z473,Z473⟩,Z1277,Z2126,Z2898⟩,⟨⟨(R Z682 u110 110),Z3995,(R Z682 u110 110),(R Z682 u110 110)⟩,(R Z1479 u125 125),Z2421,Z3337⟩,⟨⟨(R u84 Z884 84),(R (R Z4104 u45 45) u100 100),(R u84 Z884 84),(R u84 Z884 84)⟩,Z1661,Z2625,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3653,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z987 84),Z4129,(R u84 Z987 84),(R u84 Z987 84)⟩,Z1725,(R u84 Z2682 84)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3830,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1132,(R u70 Z1941 70),Z2801⟩,⟨⟨(R Z552 u44 44),Z3936,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u27 Z1333 27),(R (R Z2194 u44 44) u59 59),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z735,Z4021,Z735,Z735⟩,Z1518,(R u57 Z2506 57),Z3408⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3712,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1025 u5 5),Z4156,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1768,Z2727⟩,⟨⟨(R u65 Z408 65),Z3866,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1191,(R u71 Z1988 71),(R u63 Z2823 63)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3959,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1414,(R u112 Z2256 112),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z800 1),Z4057,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u63 Z1550 63),(R (R Z2562 u52 52) u58 58),Z3472⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3756,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1060 6),(R (R Z1824 u44 44) u52 52),Z2756⟩,⟨⟨Z450,Z3898,Z450,Z450⟩,(R u57 (R u27 Z1231 27) 57),(R u112 Z2039 112),Z2862⟩,⟨⟨(R u6 Z642 6),Z3979,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1454 u61 61),(R (R Z2352 u45 45) u48 48),Z3318⟩,⟨⟨Z840,(R (R Z4090 u32 32) u100 100),Z840,Z840⟩,(R Z1636 u128 128),(R Z2592 u122 122),Z3546⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3801,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1099 70),(R Z1901 u69 69),Z2781⟩,⟨⟨(R u27 Z480 27),Z3918,(R u27 Z480 27),(R u27 Z480 27)⟩,(R Z1292 u58 58),(R (R Z2141 u44 44) u58 58),(R Z2909 u128 128)⟩,⟨⟨(R u7 Z695 7),Z4001,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1487,(R u112 Z2479 112),Z3352⟩,⟨⟨Z898,(R Z4109 u100 100),Z898,Z898⟩,(R u65 Z1679 65),Z2629,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3602,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z928 84),Z4116,(R u84 Z928 84),(R u84 Z928 84)⟩,Z1696,Z2641⟩,⟨⟨(R u71 Z309 71),Z3810,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1110,(R u6 Z1914 6),Z2786⟩,⟨⟨Z496,Z3925,Z496,Z496⟩,Z1301,(R (R Z2165 u105 105) u110 110),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z704 7),Z4006,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1500,(R (R u112 Z2486 112) u128 128),Z3376⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3663,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u84 Z996 84),(R Z4136 u45 45),(R u84 Z996 84),(R u84 Z996 84)⟩,(R Z1743 u100 100),(R Z2694 u100 100)⟩,⟨⟨(R u1 Z370 1),Z3839,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1148 71),Z1958,Z2806⟩,⟨⟨Z564,Z3944,Z564,Z564⟩,(R (R u27 Z1345 27) u59 59),Z2205,Z3086⟩,⟨⟨Z771,Z4027,Z771,Z771⟩,Z1525,(R u121 Z2523 121),Z3424⟩⟩,⟨⟨⟨Z141,Z3719,Z141,Z141⟩,⟨Z1035,Z4163,Z1035,Z1035⟩,Z1789,Z2736⟩,⟨⟨Z425,Z3876,Z425,Z425⟩,(R u84 Z1200 84),(R u71 Z1999 71),Z2836⟩,⟨⟨Z613,Z3966,Z613,Z613⟩,(R u84 Z1419 84),(R u112 Z2268 112),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u1 Z811 1),(R Z4077 u32 32),(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1582 u91 91) u127 127),Z2568,Z3495⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3776,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1071 6),(R (R Z1878 u5 5) u45 45),Z2762⟩,⟨⟨Z459,Z3903,Z459,Z459⟩,(R u121 Z1251 121),(R u57 Z2072 57),Z2886⟩,⟨⟨(R u6 Z653 6),Z3988,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1465,(R (R Z2404 u45 45) u48 48),Z3325⟩,⟨⟨(R Z868 u20 20),(R Z4096 u32 32),(R Z868 u20 20),(R Z868 u20 20)⟩,(R u1 Z1644 1),(R (R Z2615 u52 52) u59 59),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3623,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z978 84),Z4120,(R u84 Z978 84),(R u84 Z978 84)⟩,Z1705,Z2645⟩,⟨⟨(R u71 Z313 71),Z3818,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1120 7),(R u6 Z1921 6),Z2791⟩,⟨⟨(R Z521 u91 91),Z3929,(R Z521 u91 91),(R Z521 u91 91)⟩,(R Z1318 u122 122),(R (R Z2169 u110 110) u122 122),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z721 71),Z4010,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1510,(R u57 Z2493 57),Z3384⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3675,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z1001 84),Z4148,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1748,Z2707⟩,⟨⟨(R u1 Z383 1),Z3858,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1155 71),(R u7 Z1968 7),Z2812⟩,⟨⟨Z574,Z3952,Z574,Z574⟩,Z1375,(R Z2219 u105 105),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R u112 Z778 112),Z4049,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1530,(R u121 Z2531 121),Z3437⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3742,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1043,(R Z1797 u100 100),(R Z2748 u125 125)⟩,⟨⟨Z433,Z3880,Z433,Z433⟩,Z1213,(R u71 Z2004 71),Z2845⟩,⟨⟨Z622,Z3970,Z622,Z622⟩,Z1428,(R (R (R Z2325 u105 105) u110 110) u125 125),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨(R u65 Z826 65),(R Z4081 u45 45),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1616,Z2579,Z3505⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3783,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1077 6),Z1884,Z2767⟩,⟨⟨Z468,Z3911,Z468,Z468⟩,(R Z1263 u91 91),Z2117,Z2892⟩,⟨⟨(R u70 Z670 70),(R Z3992 u100 100),(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1476 u125 125),(R u112 Z2413 112),Z3331⟩,⟨⟨Z878,(R Z4100 u32 32),Z878,Z878⟩,(R u1 Z1653 1),(R (R Z2619 u52 52) u59 59),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3644,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z983 84),Z4126,(R u84 Z983 84),(R u84 Z983 84)⟩,Z1716,(R u84 Z2677 84)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3827,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1127 7),Z1926,Z2796⟩,⟨⟨(R Z549 u44 44),Z3933,(R Z549 u44 44),(R Z549 u44 44)⟩,(R u27 Z1327 27),Z2188,(R u121 Z3039 121)⟩,⟨⟨(R u71 Z729 71),Z4018,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1514,(R u57 Z2502 57),Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3707,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1013,Z4153,Z1013,Z1013⟩,Z1754,(R Z2724 u61 61)⟩,⟨⟨(R u65 Z399 65),Z3862,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1184 u20 20) u32 32),(R u7 Z1976 7),(R u63 Z2817 63)⟩,⟨⟨Z580,(R Z3956 u100 100),Z580,Z580⟩,Z1391,Z2252,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z792,Z4053,Z792,Z792⟩,Z1534,Z2548,Z3445⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3750,(R u6 Z260 6),(R u6 Z260 6)⟩,(R Z1053 u69 69),(R Z1821 u44 44),Z2753⟩,⟨⟨Z442,Z3884,Z442,Z442⟩,(R u57 Z1225 57),Z2023,(R Z2857 u127 127)⟩,⟨⟨Z633,Z3974,Z633,Z633⟩,(R Z1451 u61 61),Z2346,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z834 65),Z4086,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1625,(R Z2588 u122 122),Z3524⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3789,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1093 70),Z1892,Z2776⟩,⟨⟨Z474,(R Z3915 u100 100),Z474,Z474⟩,Z1280,Z2135,(R Z2906 u128 128)⟩,⟨⟨Z686,Z3996,Z686,Z686⟩,(R Z1480 u125 125),(R u112 Z2466 112),Z3339⟩,⟨⟨(R u84 Z886 84),(R Z4106 u100 100),(R u84 Z886 84),(R u84 Z886 84)⟩,(R u65 Z1670 65),Z2626,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3656,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z989 84),Z4130,(R u84 Z989 84),(R u84 Z989 84)⟩,Z1727,Z2684⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3831,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1139 71),(R u70 Z1944 70),Z2802⟩,⟨⟨(R Z553 u44 44),Z3940,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u27 Z1334 27),(R (R Z2195 u44 44) u59 59),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z739,Z4022,Z739,Z739⟩,Z1519,Z2511,Z3410⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3713,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1027 u5 5),Z4158,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1769,Z2729⟩,⟨⟨(R u65 Z411 65),Z3868,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1193,(R u71 Z1991 71),(R u63 Z2824 63)⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3960,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,(R u84 Z1415 84),Z2259,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z802 1),Z4058,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u63 (R u27 Z1552 27) 63),(R (R Z2563 u52 52) u58 58),Z3477⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3757,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1063 6),(R (R Z1825 u44 44) u52 52),Z2758⟩,⟨⟨Z451,Z3899,Z451,Z451⟩,(R u57 (R u27 Z1232 27) 57),(R u112 Z2045 112),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u6 Z644 6),Z3980,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1457,(R (R Z2353 u45 45) u48 48),Z3319⟩,⟨⟨Z845,(R Z4091 u32 32),Z845,Z845⟩,(R Z1637 u128 128),(R Z2593 u122 122),Z3547⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3803,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1100 70),(R Z1902 u69 69),Z2782⟩,⟨⟨Z481,Z3919,Z481,Z481⟩,(R Z1293 u58 58),(R Z2142 u58 58),(R Z2910 u128 128)⟩,⟨⟨(R u7 Z697 7),Z4002,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1488,(R (R u112 (R Z2482 u110 110) 112) u128 128),Z3353⟩,⟨⟨(R u27 Z913 27),(R Z4110 u100 100),(R u27 Z913 27),(R u27 Z913 27)⟩,(R u65 Z1682 65),Z2630,Z3593⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473539 ok2473539)
