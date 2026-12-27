import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2471399 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3326217) (lf 548871) (lf 548871)) (node (lf 10773132750418740527108) (lf 15435874321) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 4228341791) (lf 1558297154224275482)) (node (node (lf 1695879) (lf 3408183) (lf 1695879) (lf 1695879)) (node (lf 58827831861283) (lf 136353669906516) (lf 58827831861283) (lf 58827831861283)) (lf 98531217785703672605851654) (lf 23623090208)) (node (node (lf 2080563219) (lf 3514795) (lf 2080563219) (lf 2080563219)) (lf 401453) (lf 1053962173398212802) (lf 61030076801099)) (node (node (lf 12684861595) (lf 12483338298) (lf 12684861595) (lf 12684861595)) (lf 34638710399003) (lf 14430134467) (lf 25233924200))) (node (node (node (lf 565253) (lf 3277077) (lf 565253) (lf 565253)) (node (lf 56628003282983) (lf 119856968712216) (lf 56628003282983) (lf 56628003282983)) (lf 4094042145) (lf 999920078253801626)) (node (node (lf 1812111379) (lf 3506497) (lf 1812111379) (lf 1812111379)) (node (lf 1053944579064422562) (lf 138553901154406) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8486466157489704943750) (lf 15570862244)) (node (node (lf 18143619751945) (lf 3408241) (lf 18143619751945) (lf 18143619751945)) (lf 12550840499) (lf 5436465227) (lf 1024045)) (node (node (lf 6375596059) (lf 16912523388) (lf 6375596059) (lf 6375596059)) (lf 105015911211163) (lf 121510599237781) (lf 25502392380))) (node (node (node (lf 79790579942186610048679940) (lf 3522845) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663461) (lf 139649252048936) (lf 26940786663461) (lf 26940786663461)) (lf 13624713411) (lf 6376087639)) (node (node (lf 7748434236364146507923) (lf 3490121) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685025453) (lf 119310502125705) (lf 130857454854342)) (node (node (lf 7969822190145161576584) (lf 3449251) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101716973740181) (lf 14966972615) (lf 69826438324271)) (node (node (lf 1318945) (lf 14227767303) (lf 1318945) (lf 1318945)) (lf 68723570860061) (lf 1540278906820018198) (lf 141304358756543))) (node (node (node (lf 1417373) (lf 3457321) (lf 1417373) (lf 1417373)) (node (lf 128104447402121) (lf 128655343566906) (lf 128104447402121) (lf 128104447402121)) (lf 14295802051) (lf 105785658223678075989245982)) (node (node (lf 99516339626131) (lf 3473751) (lf 99516339626131) (lf 99516339626131)) (lf 11879702695) (lf 58829979607107) (lf 16712016103)) (node (node (lf 120407194820755) (lf 3441023) (lf 120407194820755) (lf 120407194820755)) (lf 1396149972701069334) (lf 1728595) (lf 909417)) (node (node (lf 3422871587) (lf 10200743953) (lf 3422871587) (lf 3422871587)) (lf 851282596235411612) (lf 136903762043081) (lf 3252619)))) (node (node (node (node (lf 9518817198302440767492) (lf 3260685) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413499043) (lf 16643981329) (lf 99517413499043) (lf 99517413499043)) (lf 8523341871) (lf 122610379350227)) (node (node (lf 927837191354318982) (lf 3522871) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361732267) (lf 126458199326806) (lf 129204361732267) (lf 129204361732267)) (lf 127007083520195) (lf 7181492323)) (node (node (lf 87421443301523) (lf 3408231) (lf 87421443301523) (lf 87421443301523)) (lf 97318457376912) (lf 630859) (lf 131407411765419)) (node (node (lf 14832378013) (lf 14228168788) (lf 14832378013) (lf 14832378013)) (lf 11584834534455804051498) (lf 8043744303020015894674) (lf 25233924200))) (node (node (node (lf 1613957) (lf 3227927) (lf 1613957) (lf 1613957)) (node (lf 6912532515) (lf 138548666662936) (lf 6912532515) (lf 6912532515)) (lf 175925887369248) (lf 139103053766869)) (node (node (lf 3422740499) (lf 3178821) (lf 3422740499) (lf 3422740499)) (node (lf 4094009387) (lf 139653681234026) (lf 4094009387) (lf 4094009387)) (lf 40136939708425) (lf 61029808365607)) (node (node (lf 1261025489527668744) (lf 3506545) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12550824083) (lf 5302214727) (lf 8523735147)) (node (node (lf 86441664369572614550798358) (lf 1105937) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 855787295844155546) (lf 990910679573217428) (lf 140754468700348))) (node (node (node (lf 6198790635083801870468) (lf 3522851) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786647049) (lf 117659824472116) (lf 26940786647049) (lf 26940786647049)) (lf 14161633475) (lf 6376054863)) (node (node (lf 29139004465171) (lf 3260747) (lf 29139004465171) (lf 29139004465171)) (lf 3288719403) (lf 128106595131529) (lf 130857387475110)) (node (node (lf 50031738724379) (lf 3187075) (lf 50031738724379) (lf 50031738724379)) (lf 103916265447589) (lf 1712209) (lf 140203773485287)) (node (node (lf 2214830105) (lf 14630469639) (lf 2214830105) (lf 2214830105)) (lf 8389107757) (lf 119311441748167) (lf 140754602934462))) (node (node (node (lf 253969) (lf 3195179) (lf 253969) (lf 253969)) (node (lf 128105521160329) (lf 116561655005256) (lf 128105521160329) (lf 128105521160329)) (lf 14295867589) (lf 140202699612367)) (node (node (lf 117108525703317) (lf 3391835) (lf 117108525703317) (lf 117108525703317)) (lf 12819226795) (lf 120410416455883) (lf 136904835915945)) (node (node (lf 981871590655615122) (lf 1105925) (lf 981871590655615122) (lf 981871590655615122)) (lf 170428463366166) (lf 5704933395) (lf 860241)) (node (node (lf 11208532131) (lf 12080021521) (lf 11208532131) (lf 11208532131)) (lf 1135011022027194524) (lf 119311307448473) (lf 3350935)))) (node (node (node (node (lf 1335443) (lf 3211535) (lf 1335443) (lf 1335443)) (node (lf 11611218085) (lf 17046683665) (lf 11611218085) (lf 11611218085)) (lf 105015844126878) (lf 121510733439131)) (node (node (lf 401425) (lf 3522875) (lf 401425) (lf 401425)) (node (lf 102816082649251) (lf 139652339056726) (lf 102816082649251) (lf 102816082649251)) (lf 118211393151171) (lf 7181459491)) (node (node (lf 711652314142883974) (lf 3539303) (lf 711652314142883974) (lf 711652314142883974)) (lf 3959857203) (lf 14027432139) (lf 15772237994)) (node (node (lf 8117414157133615939732) (lf 14630821978) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105016045559987) (lf 1531270608053633044) (lf 136904835801273))) (node (node (node (lf 319495) (lf 3424537) (lf 319495) (lf 319495)) (node (lf 127004935774371) (lf 109962437656616) (lf 127004935774371) (lf 127004935774371)) (lf 5570601027) (lf 139103053717709)) (node (node (lf 10403094675) (lf 3162439) (lf 10403094675) (lf 10403094675)) (lf 401453) (lf 99135754491495030974873608) (lf 13208364209916567371814)) (node (node (lf 119309428007063) (lf 3424627) (lf 119309428007063) (lf 119309428007063)) (lf 33538661720085) (lf 7449862223) (lf 7449927759)) (node (node (lf 14966595743) (lf 11274616839) (lf 14966595743) (lf 14966595743)) (lf 4094124085) (lf 1761367) (lf 69826438225983))) (node (node (node (lf 368657) (lf 3309861) (lf 368657) (lf 368657)) (node (lf 89464347790445215167578120) (lf 136351522422836) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 46734412128323) (lf 8523603999)) (node (node (lf 46731190542357) (lf 3391829) (lf 46731190542357) (lf 46731190542357)) (lf 3154468903) (lf 8560226109437932765320) (lf 7047274537)) (node (node (lf 10404368998033204142098) (lf 3416479) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163571348) (lf 663631) (lf 140203773485231)) (node (node (lf 88521290514576) (lf 15704342535) (lf 88521290514576) (lf 88521290514576)) (lf 95509714816837451367415836) (lf 999917878962176198) (lf 17249059068))) (node (node (node (lf 647199) (lf 3522863) (lf 647199) (lf 647199)) (node (lf 8560118005452542083208) (lf 128656283091016) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56629748359235) (lf 1144036915530088654)) (node (node (lf 7822122132367603810436) (lf 3244383) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040583343) (lf 129207314784459) (lf 15638012073)) (node (node (lf 1946378261) (lf 1187973) (lf 1946378261) (lf 1946378261)) (lf 136901614280857) (lf 6107586627) (lf 1657385142991847472)) (node (node (lf 12013854883) (lf 13422362641) (lf 12013854883) (lf 12013854883)) (lf 4228341791) (lf 977398781112287384) (lf 3514795)))) (node (node (node (node (lf 1089541) (lf 3326223) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 102264782405656) (lf 1368103) (lf 1368103)) (lf 1144019321196232862) (lf 122610245001371)) (node (node (lf 1450129) (lf 3375425) (lf 1450129) (lf 1450129)) (node (lf 837765199746654370) (lf 138553095848026) (lf 837765199746654370) (lf 837765199746654370)) (lf 7896134315035445444742) (lf 1900708)) (node (node (lf 1253401) (lf 3342701) (lf 1253401) (lf 1253401)) (lf 417827) (lf 14832771277) (lf 876589)) (node (node (lf 4228128799) (lf 15704563818) (lf 4228128799) (lf 4228128799)) (lf 103916399648923) (lf 121510330785989) (lf 136904768684216))) (node (node (node (lf 1368199) (lf 3162395) (lf 1368199) (lf 1368199)) (node (lf 1035920284480454790) (lf 126455112319016) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 6644359235) (lf 1135028616763703452)) (node (node (lf 12013723795) (lf 3375433) (lf 12013723795) (lf 12013723795)) (lf 11879686315) (lf 119310502125765) (lf 131407277777095)) (node (node (lf 6789122479188201341064) (lf 3252619) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11363464594523139899412) (lf 16040730831) (lf 69826438324327)) (node (node (lf 12819095703) (lf 12482723847) (lf 12819095703) (lf 12819095703)) (lf 33539064504365) (lf 52232641372183) (lf 1720444884026638398))) (node (node (node (lf 9887797121271134814212) (lf 3309863) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168335525) (lf 116560715481146) (lf 101716168335525) (lf 101716168335525)) (lf 117111478853827) (lf 69825364451407)) (node (node (lf 83418980732527781374738436) (lf 3539285) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7449468967) (lf 1663051) (lf 8121032777)) (node (node (lf 102814874558611) (lf 3539325) (lf 102814874558611) (lf 102814874558611)) (lf 4228276263) (lf 663625) (lf 1144045712696983726)) (node (node (lf 2617548835) (lf 16912449543) (lf 2617548835) (lf 2617548835)) (lf 139100906021037) (lf 999917328870719638) (lf 3187075))) (node (node (node (lf 1433745) (lf 3473717) (lf 1433745) (lf 1433745)) (node (lf 58826892337187) (lf 117661971955796) (lf 58826892337187) (lf 58826892337187)) (lf 47834057990211) (lf 1144036915261587614)) (node (node (lf 47830433718291) (lf 3408225) (lf 47830433718291) (lf 47830433718291)) (lf 3288719401) (lf 129207314768067) (lf 7449960547)) (node (node (lf 4093878293) (lf 11275378728) (lf 4093878293) (lf 4093878293)) (lf 136351858458776) (lf 14698586323) (lf 203416228479026)) (node (node (lf 29139809902627) (lf 14362001425) (lf 29139809902627) (lf 29139809902627)) (lf 1040447) (lf 1794139) (lf 3211529))))) (node (node (node (node (node (lf 286739) (lf 3178765) (lf 286739) (lf 286739)) (node (lf 95119098552483) (lf 15436226662) (lf 95119098552483) (lf 95119098552483)) (lf 8523341883) (lf 1558297154224209946)) (node (node (lf 1433759) (lf 3424567) (lf 1433759) (lf 1433759)) (node (lf 10994520702001000833058) (lf 138552693194836) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 98531217821735768159698950) (lf 193520355377184)) (node (node (lf 5838659603) (lf 3539297) (lf 5838659603) (lf 5838659603)) (lf 401449) (lf 1679437) (lf 61030076801067)) (node (node (lf 14832345243) (lf 13422362629) (lf 14832345243) (lf 14832345243)) (lf 33539064487963) (lf 14430134419) (lf 25233924200))) (node (node (node (lf 1122437) (lf 3326229) (lf 1122437) (lf 1122437)) (node (lf 6912548903) (lf 126454038577176) (lf 6912548903) (lf 6912548903)) (lf 175926021685296) (lf 990912328639266970)) (node (node (lf 3422724115) (lf 3522881) (lf 3422724115) (lf 3422724115)) (node (lf 1417261) (lf 139653412798566) (lf 1417261) (lf 1417261)) (lf 1646665) (lf 1892455)) (node (node (lf 1261025489527685140) (lf 3441009) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12148170915) (lf 5436465223) (lf 1639378441197944876)) (node (node (lf 4228112407) (lf 17046683653) (lf 4228112407) (lf 4228112407)) (lf 102816351084699) (lf 119311307415701) (lf 141304224522429))) (node (node (node (lf 79791760533807327459983364) (lf 3522847) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 22542605918217) (lf 102266661453876) (lf 22542605918217) (lf 22542605918217)) (lf 14161584323) (lf 6376087631)) (node (node (lf 1220629) (lf 3539273) (lf 1220629) (lf 1220629)) (lf 12684992677) (lf 128106595147913) (lf 130857454854310)) (node (node (lf 7969822190145161560200) (lf 3473785) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103915996995749) (lf 16040714439) (lf 69826438291535)) (node (node (lf 2214846489) (lf 14228185172) (lf 2214846489) (lf 2214846489)) (lf 4094074925) (lf 1540282755446259734) (lf 140203773386943))) (node (node (node (lf 1679517) (lf 3506473) (lf 1679517) (lf 1679517)) (node (lf 101716168319113) (lf 136351925076026) (lf 101716168319113) (lf 101716168319113)) (lf 117111747322053) (lf 122610245099727)) (node (node (lf 117108525670547) (lf 3490135) (lf 117108525670547) (lf 117108525670547)) (lf 12819243183) (lf 12175256455500821782594) (lf 15638257865)) (node (node (lf 120409073901723) (lf 3473791) (lf 120409073901723) (lf 120409073901723)) (lf 170428463464486) (lf 5839167571) (lf 909393)) (node (node (lf 6644097059) (lf 10201735192) (lf 6644097059) (lf 6644097059)) (lf 1135011022429913260) (lf 119311441666201) (lf 3260675)))) (node (node (node (node (lf 1204359) (lf 3293453) (lf 1204359) (lf 1204359)) (node (lf 11611185315) (lf 16644186232) (lf 11611185315) (lf 11611185315)) (lf 8523341855) (lf 122610379350219)) (node (node (lf 1187857) (lf 3359035) (lf 1187857) (lf 1187857)) (node (lf 102815948431523) (lf 128657222615126) (lf 102815948431523) (lf 102815948431523)) (lf 118211393167559) (lf 6913024067)) (node (node (lf 118207768879251) (lf 3424615) (lf 118207768879251) (lf 118207768879251)) (lf 97318323159184) (lf 5436448837) (lf 15973834954)) (node (node (lf 12684861589) (lf 14362001413) (lf 12684861589) (lf 12684861589)) (lf 11584834534455804051482) (lf 1744981) (lf 141303956185305))) (node (node (node (lf 1105927) (lf 3277079) (lf 1105927) (lf 1105927)) (node (lf 6912598055) (lf 139648178307096) (lf 6912598055) (lf 6912598055)) (lf 1597507) (lf 121510733455517)) (node (node (lf 5570224147) (lf 3195205) (lf 5570224147) (lf 5570224147)) (node (lf 368683) (lf 138555109113976) (lf 368683) (lf 368683)) (lf 57729259986953) (lf 56631493189671)) (node (node (lf 101715094462613) (lf 3539313) (lf 101715094462613) (lf 101715094462613)) (lf 837768498751226002) (lf 6375989323) (lf 7449960527)) (node (node (lf 10805829787) (lf 1187975) (lf 10805829787) (lf 10805829787)) (lf 846779546229620890) (lf 972894631594852500) (lf 16980345020))) (node (node (node (lf 7379382255801213173892) (lf 3178789) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727649128485) (lf 119858847760436) (lf 57727649128485) (lf 57727649128485)) (lf 945866985711370435) (lf 8523604055)) (node (node (lf 46731190509587) (lf 3342667) (lf 46731190509587) (lf 46731190509587)) (lf 3288719399) (lf 128107668906121) (lf 1908841)) (node (node (lf 50031738740763) (lf 3219847) (lf 50031738740763) (lf 50031738740763)) (lf 101716973625493) (lf 5436465229) (lf 131407411994831)) (node (node (lf 2214830105) (lf 14630838362) (lf 2214830105) (lf 2214830105)) (lf 8389107741) (lf 122610110881991) (lf 1153061708313116862))) (node (node (node (lf 385041) (lf 3244331) (lf 385041) (lf 385041)) (node (lf 6789194545579406164104) (lf 117661166649416) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 7822338331541218279556) (lf 140202699612319)) (node (node (lf 117110136316053) (lf 3440987) (lf 117110136316053) (lf 117110136316053)) (lf 16040452267) (lf 129206509478091) (lf 128108608430249)) (node (node (lf 981886983818403986) (lf 1089543) (lf 981886983818403986) (lf 981886983818403986)) (lf 1396149972701069334) (lf 6107619411) (lf 860209)) (node (node (lf 11476967587) (lf 12080783412) (lf 11476967587) (lf 11476967587)) (lf 1564735) (lf 136903762026649) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 3244303) (lf 1597587) (lf 1597587)) (node (lf 12148088997) (lf 17046839422) (lf 12148088997) (lf 12148088997)) (lf 139650796044462) (lf 121510733373595)) (node (node (lf 663569) (lf 3195197) (lf 663569) (lf 663569)) (node (lf 129204361715875) (lf 126458467762266) (lf 129204361715875) (lf 129204361715875)) (lf 127007486173379) (lf 13060772241828601151522)) (node (node (lf 963853893275631750) (lf 3391851) (lf 963853893275631750) (lf 963853893275631750)) (lf 3557187619) (lf 13758980293) (lf 130857655943338)) (node (node (lf 1302559) (lf 15435874309) (lf 1302559) (lf 1302559)) (lf 105016045559979) (lf 1531270608053633044) (lf 140754200363224))) (node (node (node (lf 581639) (lf 3473689) (lf 581639) (lf 581639)) (node (lf 127005338443943) (lf 116559507521576) (lf 127005338443943) (lf 127005338443943)) (lf 6644342851) (lf 139103053717661)) (node (node (lf 12013707411) (lf 3211591) (lf 12013707411) (lf 12013707411)) (lf 4094009381) (lf 12101532526851584983048) (lf 13208337187768711561254)) (node (node (lf 101715094446217) (lf 3473779) (lf 101715094446217) (lf 101715094446217)) (lf 1387141674136125476) (lf 14027448523) (lf 7449927727)) (node (node (lf 10671579287) (lf 11275395112) (lf 10671579287) (lf 10671579287)) (lf 4094124077) (lf 52232641470535) (lf 210015244632158))) (node (node (node (lf 630801) (lf 3162407) (lf 630801) (lf 630801)) (node (lf 10920940888539839889416) (lf 138550545711156) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 46734412161093) (lf 52232909938767)) (node (node (lf 46732801155093) (lf 3424597) (lf 46732801155093) (lf 46732801155093)) (lf 4228243499) (lf 8560262138234951729288) (lf 66527500755017)) (node (node (lf 10404369013426501148690) (lf 3441021) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 828761849185206420) (lf 5436448841) (lf 140203773452495)) (node (node (lf 88521290481808) (lf 15704580202) (lf 88521290481808) (lf 88521290481808)) (lf 103916399665325) (lf 999917878962176150) (lf 17249059064))) (node (node (node (lf 647215) (lf 3375413) (lf 647215) (lf 647215)) (node (lf 8560118009301034123400) (lf 136352864600136) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 47834058006599) (lf 1004422578034032798)) (node (node (lf 7822230220957683957892) (lf 3318163) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8781505959783715651750) (lf 120410416439491) (lf 136904835670185)) (node (node (lf 4093878299) (lf 10200743941) (lf 4093878299) (lf 4093878299)) (lf 136901614182553) (lf 6107586579) (lf 811091)) (node (node (lf 12013887651) (lf 13422960712) (lf 12013887651) (lf 12013887651)) (lf 8523341883) (lf 1117012018962530456) (lf 3547567)))) (node (node (node (node (lf 73733) (lf 3178773) (lf 73733) (lf 73733)) (node (lf 2751782947) (lf 109961363914776) (lf 2751782947) (lf 2751782947)) (lf 4228358193) (lf 120410684874907)) (node (node (lf 1712273) (lf 3408193) (lf 1712273) (lf 1712273)) (node (lf 1053937981860438178) (lf 139652607492186) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8486430125394151096454) (lf 15570862244)) (node (node (lf 18143619768341) (lf 3285391) (lf 18143619768341) (lf 18143619768341)) (lf 417811) (lf 14832738501) (lf 8389484621)) (node (node (lf 6375612447) (lf 16643981317) (lf 6375612447) (lf 6375612447)) (lf 103916399583387) (lf 121510330785941) (lf 1153058409375531192))) (node (node (node (lf 1630343) (lf 3195163) (lf 1630343) (lf 1630343)) (node (lf 1035923583082487942) (lf 128654135607336) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 6644392003) (lf 1135028616763637916)) (node (node (lf 14161207443) (lf 3408201) (lf 14161207443) (lf 14161207443)) (lf 11611234469) (lf 128106595147973) (lf 131407277777063)) (node (node (lf 7969714099905612644488) (lf 3375481) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1387141674136010772) (lf 13893198023) (lf 61030076833871)) (node (node (lf 14966579351) (lf 12483354682) (lf 14966579351) (lf 14966579351)) (lf 33539064504349) (lf 1540282755446358086) (lf 1720444884026638398))) (node (node (node (lf 1286289) (lf 3375401) (lf 1286289) (lf 1286289)) (node (lf 92919941079177) (lf 117660227125306) (lf 92919941079177) (lf 92919941079177)) (lf 13490495683) (lf 69825364451359)) (node (node (lf 86321931657363) (lf 3359063) (lf 86321931657363) (lf 86321931657363)) (lf 7449600047) (lf 50032947060803) (lf 8121032745)) (node (node (lf 120407060603027) (lf 3359103) (lf 120407060603027) (lf 120407060603027)) (lf 4228276247) (lf 114912791199888) (lf 1076488969238724782)) (node (node (lf 2885984291) (lf 16912539772) (lf 2885984291) (lf 2885984291)) (lf 139100906021021) (lf 119311441764553) (lf 3195139))) (node (node (node (lf 1695889) (lf 3506485) (lf 1695889) (lf 1695889)) (node (lf 58827831877675) (lf 119860995244116) (lf 58827831877675) (lf 58827831877675)) (lf 56630687883331) (lf 6376005665)) (node (node (lf 2080579607) (lf 3440993) (lf 2080579607) (lf 2080579607)) (lf 401455) (lf 981897982156300482) (lf 7449960523)) (node (node (lf 10478020867438799962132) (lf 12080021509) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 136351858360472) (lf 14295916739) (lf 1728691)) (node (node (lf 29140078338083) (lf 14362484822) (lf 29140078338083) (lf 29140078338083)) (lf 8523341871) (lf 52232909905947) (lf 3227913))))) (node (node (node (node (node (lf 548883) (lf 3195149) (lf 548883) (lf 548883)) (node (lf 99517145063587) (lf 15704342545) (lf 99517145063587) (lf 99517145063587)) (lf 69823216705583) (lf 1558295504352788506)) (node (node (lf 1695903) (lf 3473719) (lf 1695903) (lf 1695903)) (node (lf 10994736874783114616866) (lf 139652204838996) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 113812943986883) (lf 193520355377184)) (node (node (lf 5838725143) (lf 3309923) (lf 5838725143) (lf 5838725143)) (lf 97318524526761) (lf 5436448843) (lf 58830516477995)) (node (node (lf 10805813397) (lf 13422862408) (lf 10805813397) (lf 10805813397)) (lf 34638576115739) (lf 14698569923) (lf 3080313))) (node (node (node (lf 1220741) (lf 3162391) (lf 1220741) (lf 1220741)) (node (lf 3154436131) (lf 128653061865496) (lf 3154436131) (lf 3154436131)) (lf 175926021685280) (lf 999919527894007962)) (node (node (lf 5570207763) (lf 3547567) (lf 5570207763) (lf 5570207763)) (node (lf 3288703019) (lf 136355146301546) (lf 3288703019) (lf 3288703019)) (lf 44535120453701) (lf 57731273252903)) (node (node (lf 1261021641035644936) (lf 3457393) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12148170899) (lf 6376005711) (lf 1957999)) (node (node (lf 6375596055) (lf 17046741118) (lf 6375596055) (lf 6375596055)) (lf 855787295844221098) (lf 121510330671253) (lf 17181941980))) (node (node (node (lf 79791760605864921497911300) (lf 3424547) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112241189) (lf 109963242962996) (lf 57727112241189) (lf 57727112241189)) (lf 13624729795) (lf 8523604059)) (node (node (lf 29138736029715) (lf 3162443) (lf 29138736029715) (lf 29138736029715)) (lf 846773498580123812) (lf 128107668906181) (lf 127558852591782)) (node (node (lf 1269787) (lf 3506553) (lf 1269787) (lf 1269787)) (lf 103915996995733) (lf 16040845519) (lf 69826438291503)) (node (node (lf 2214846489) (lf 14362001415) (lf 2214846489) (lf 2214846489)) (lf 4094074909) (lf 12617996332616565440534) (lf 140754603065566))) (node (node (node (lf 1679533) (lf 3522857) (lf 1679533) (lf 1679533)) (node (lf 128105521160357) (lf 138550948364346) (lf 128105521160357) (lf 128105521160357)) (lf 13758963909) (lf 140202699612375)) (node (node (lf 117110136283283) (lf 3539287) (lf 117110136283283) (lf 117110136283283)) (lf 16040468655) (lf 12175328513094859710530) (lf 15638257833)) (node (node (lf 120409073868947) (lf 3506559) (lf 120409073868947) (lf 120409073868947)) (lf 170428463464470) (lf 6107603027) (lf 909361)) (node (node (lf 6644129827) (lf 11274616849) (lf 6644129827) (lf 6644129827)) (lf 1135011022429913244) (lf 136903762043033) (lf 3293443)))) (node (node (node (node (lf 1335431) (lf 3326221) (lf 1335431) (lf 1335431)) (node (lf 12148056227) (lf 16912449553) (lf 12148056227) (lf 12148056227)) (lf 140200551866543) (lf 122610379350171)) (node (node (lf 139273) (lf 3391803) (lf 139273) (lf 139273)) (node (lf 129204227498147) (lf 136353804124246) (lf 129204227498147) (lf 129204227498147)) (lf 127007486189767) (lf 6913024035)) (node (node (lf 118208171548823) (lf 3457383) (lf 118208171548823) (lf 118208171548823)) (lf 1466419) (lf 663629) (lf 15973834922)) (node (node (lf 14832345237) (lf 14362386518) (lf 14832345237) (lf 14832345237)) (lf 11584825526706189451290) (lf 186922681647172) (lf 141303956185273))) (node (node (node (lf 73735) (lf 3375385) (lf 73735) (lf 73735)) (node (lf 88859811084653856798556166) (lf 98967321215016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4765294659) (lf 139103053766861)) (node (node (lf 3422773267) (lf 3227973) (lf 3422773267) (lf 3422773267)) (node (lf 3288703013) (lf 139654620758136) (lf 3288703013) (lf 3288703013)) (lf 12101532530700077023300) (lf 61029808136231)) (node (node (lf 101715094462601) (lf 3359091) (lf 101715094462601) (lf 101715094462601)) (lf 1482805) (lf 6375989319) (lf 7449960495)) (node (node (lf 10805829783) (lf 10200743943) (lf 10805829783) (lf 10805829783)) (lf 855786745484361882) (lf 990909030104334484) (lf 140754468700348))) (node (node (node (lf 7379454313395251101828) (lf 3195173) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10920688686960707141640) (lf 126455917625396) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1613893) (lf 6376054815)) (node (node (lf 46732801122323) (lf 3227987) (lf 46732801122323) (lf 46732801122323)) (lf 4228259887) (lf 8560262142083443769540) (lf 8121032807)) (node (node (lf 50031738707987) (lf 3375485) (lf 50031738707987) (lf 50031738707987)) (lf 103915996881045) (lf 5436465225) (lf 131407411994799)) (node (node (lf 270365) (lf 15435874311) (lf 270365) (lf 270365)) (lf 68723570810925) (lf 118211661586583) (lf 140203706269886))) (node (node (node (lf 647185) (lf 3260715) (lf 647185) (lf 647185)) (node (lf 8560118009301034123428) (lf 119860189937736) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1630279) (lf 140202699579599)) (node (node (lf 117110136348821) (lf 3490139) (lf 117110136348821) (lf 117110136348821)) (lf 12819226791) (lf 120410282221763) (lf 16712016073)) (node (node (lf 1286173) (lf 1187845) (lf 1286173) (lf 1286173)) (lf 101716973658265) (lf 5839151171) (lf 663601)) (node (node (lf 12013838499) (lf 12482723857) (lf 12013838499) (lf 12013838499)) (lf 516155) (lf 136903761928345) (lf 3449251)))) (node (node (node (node (lf 1597603) (lf 3260687) (lf 1597603) (lf 1597603)) (node (lf 12148121765) (lf 92369177608216) (lf 12148121765) (lf 12148121765)) (lf 139650796044446) (lf 122610245066955)) (node (node (lf 1187977) (lf 3277117) (lf 1187977) (lf 1187977)) (node (lf 129205167055019) (lf 128657491050586) (lf 129205167055019) (lf 129205167055019)) (lf 127008023044291) (lf 15637979301)) (node (node (lf 963857191877664902) (lf 3441003) (lf 963857191877664902) (lf 963857191877664902)) (lf 3557187603) (lf 14832738507) (lf 1024107)) (node (node (lf 2214846491) (lf 15436128358) (lf 2214846491) (lf 2214846491)) (lf 105016045559963) (lf 186922681532436) (lf 140754200363192))) (node (node (node (lf 1122439) (lf 3490073) (lf 1122439) (lf 1122439)) (node (lf 127005338427555) (lf 117659019165736) (lf 127005338427555) (lf 127005338427555)) (lf 5033746499) (lf 1135028616763703500)) (node (node (lf 14161191059) (lf 3227975) (lf 14161191059) (lf 14161191059)) (lf 368677) (lf 12101532530700077023240) (lf 13208364209916567142438)) (node (node (lf 119307280490633) (lf 3506547) (lf 119307280490633) (lf 119307280490633)) (lf 1387141674136125460) (lf 14027448519) (lf 8523735119)) (node (node (lf 12819095707) (lf 12080021511) (lf 12819095707) (lf 12819095707)) (lf 4094124061) (lf 52232641470487) (lf 210015244632126))) (node (node (node (lf 368669) (lf 3211559) (lf 368669) (lf 368669)) (node (lf 10920940892388331929608) (lf 139650057355316) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 11953832472922519257092) (lf 69825364451415)) (node (node (lf 46732801187861) (lf 3473749) (lf 46732801187861) (lf 46732801187861)) (lf 7449468971) (lf 8560262142083443769480) (lf 66527500754985)) (node (node (lf 102815008792731) (lf 3473789) (lf 102815008792731) (lf 102815008792731)) (lf 846776247694688404) (lf 5436448841) (lf 140203773452463)) (node (node (lf 88521156264080) (lf 16643981319) (lf 88521156264080) (lf 88521156264080)) (lf 103916399665309) (lf 972895731106496662) (lf 17249042680))) (node (node (node (lf 9961593105864873607174) (lf 3391797) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034107016) (lf 138551887888456) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56630151028807) (lf 1144036915530088606)) (node (node (lf 1237015) (lf 3342687) (lf 1237015) (lf 1237015)) (lf 1450033) (lf 129206509461699) (lf 1117020816129196200)) (node (node (lf 2214830101) (lf 10201636888) (lf 2214830101) (lf 2214830101)) (lf 101716906541208) (lf 102157552558725185994768402) (lf 811059)) (node (node (lf 801734203301724323) (lf 14227767313) (lf 801734203301724323) (lf 801734203301724323)) (lf 516143) (lf 1117012018962432152) (lf 3383707)))) (node (node (node (node (lf 172037) (lf 3195157) (lf 172037) (lf 172037)) (node (lf 56627600613411) (lf 116558433779736) (lf 56627600613411) (lf 56627600613411)) (lf 4228358177) (lf 999920078253867210)) (node (node (lf 1204243) (lf 3440961) (lf 1204243) (lf 1204243)) (node (lf 1053944579064430763) (lf 128658296356966) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 8486466154191170060422) (lf 15570862244)) (node (node (lf 13745439023113) (lf 3342703) (lf 13745439023113) (lf 13745439023113)) (lf 3959840803) (lf 990906280989769924) (lf 8389484589)) (node (node (lf 2080595991) (lf 16644087928) (lf 2080595991) (lf 2080595991)) (lf 105015911276715) (lf 117112149942421) (lf 1153058409375531192))) (node (node (node (lf 1122313) (lf 3244315) (lf 1122313) (lf 1122313)) (node (lf 1035923583015338118) (lf 136350717116456) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 97322144410151951708749891) (lf 1135028616360984732)) (node (node (lf 12013756563) (lf 3424585) (lf 12013756563) (lf 12013756563)) (lf 12684992683) (lf 110514274869385) (lf 128108608413863)) (node (node (lf 7969822190145161576596) (lf 3408249) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103916265447603) (lf 14966972619) (lf 61030076833839)) (node (node (lf 14966841503) (lf 13422362631) (lf 14966841503) (lf 14966841503)) (lf 68723570860085) (lf 12617996332616565440534) (lf 141304358887647))) (node (node (node (lf 1417361) (lf 3408169) (lf 1417361) (lf 1417361)) (node (lf 101716168335497) (lf 119859250413626) (lf 101716168335497) (lf 101716168335497)) (lf 117111747289283) (lf 69825364418639)) (node (node (lf 99516071190675) (lf 3408215) (lf 99516071190675) (lf 99516071190675)) (lf 91277957943850287122169894) (lf 58829979623499) (lf 7047028777)) (node (node (lf 120409073885339) (lf 3383707) (lf 120409073885339) (lf 120409073885339)) (lf 3422871575) (lf 114912791167120) (lf 1144045712696787118)) (node (node (lf 6644080675) (lf 17046683655) (lf 6644080675) (lf 6644080675)) (lf 139100905971885) (lf 136903762043093) (lf 3219847))) (node (node (node (lf 1302663) (lf 3522869) (lf 1302663) (lf 1302663)) (node (lf 58827026554915) (lf 126458065109076) (lf 58827026554915) (lf 58827026554915)) (lf 56630687948871) (lf 23623090256)) (node (node (lf 47830836387863) (lf 3473761) (lf 47830836387863) (lf 47830836387863)) (lf 3288703017) (lf 1053955576194228418) (lf 7449960491)) (node (node (lf 10805813403) (lf 12080685108) (lf 10805813403) (lf 10805813403)) (lf 1531963) (lf 14295916691) (lf 1720498)) (node (node (lf 29140078370853) (lf 14630469649) (lf 29140078370853) (lf 29140078370853)) (lf 8523341855) (lf 1558297154224275530) (lf 3260681))))) (node (node (node (node (node (lf 548899) (lf 3244301) (lf 548899) (lf 548899)) (node (lf 11342749859) (lf 15704662122) (lf 11342749859) (lf 11342749859)) (lf 69823216705567) (lf 12765570287405265141786)) (node (node (lf 1695919) (lf 3506487) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 119861129461846) (lf 102816082665643) (lf 102816082665643)) (lf 118210990497987) (lf 23622975520)) (node (node (lf 84023517438318590189256710) (lf 3359079) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 97318457409680) (lf 5167996997) (lf 13355938164155175485482)) (node (node (lf 12684894365) (lf 14227767301) (lf 12684894365) (lf 12684894365)) (lf 94902964506261946789871642) (lf 14698569875) (lf 25233924200))) (node (node (node (lf 1351813) (lf 3211543) (lf 1351813) (lf 1351813)) (node (lf 56628003266595) (lf 136349643374616) (lf 56628003266595) (lf 56628003266595)) (lf 175926021586976) (lf 121510733455565)) (node (node (lf 1812127763) (lf 3391811) (lf 1812127763) (lf 1812127763)) (node (lf 3020251173) (lf 138554169589866) (lf 3020251173) (lf 3020251173)) (lf 57729259987013) (lf 61029808365639)) (node (node (lf 1261025489527685128) (lf 3482023) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12550824099) (lf 7449747535) (lf 7449960551)) (node (node (lf 6375858207) (lf 1187847) (lf 6375858207) (lf 6375858207)) (lf 855787295844221082) (lf 990910679573217476) (lf 17181941948))) (node (node (node (lf 110512261243017) (lf 3457315) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786663433) (lf 116560312827956) (lf 26940786663433) (lf 26940786663433)) (lf 14161600707) (lf 6376087583)) (node (node (lf 46730922074131) (lf 3195211) (lf 46730922074131) (lf 46730922074131)) (lf 1433647) (lf 119310502109321) (lf 1071984270166769830)) (node (node (lf 32437673631771) (lf 3539321) (lf 32437673631771) (lf 32437673631771)) (lf 99517816152213) (lf 8781650092566125297862) (lf 110621361574202983892762670)) (node (node (lf 270367) (lf 14362402902) (lf 270367) (lf 270367)) (lf 8389107765) (lf 122610110882003) (lf 140754603065534))) (node (node (node (lf 918828892453732484) (lf 3162411) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104447385737) (lf 139650460008506) (lf 128104447385737) (lf 128104447385737)) (lf 14295834821) (lf 122610245099679)) (node (node (lf 99516339658901) (lf 3359067) (lf 99516339658901) (lf 99516339658901)) (lf 11745452199) (lf 113813212455107) (lf 136904835915977)) (node (node (lf 837756402579759250) (lf 3539327) (lf 837756402579759250) (lf 837756402579759250)) (lf 170427658059798) (lf 5704933443) (lf 7449747505)) (node (node (lf 87650737709102135901454371) (lf 11275477032) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1135011022429847708) (lf 136903762026697) (lf 3326211)))) (node (node (node (node (lf 1597575) (lf 3162383) (lf 1597575) (lf 1597575)) (node (lf 99517413531813) (lf 16912621692) (lf 99517413531813) (lf 99517413531813)) (lf 140200551866527) (lf 121510733439179)) (node (node (lf 270353) (lf 3440955) (lf 270353) (lf 270353)) (node (lf 129205167038635) (lf 138552827412566) (lf 129205167038635) (lf 129205167038635)) (lf 127008023060679) (lf 7181459523)) (node (node (lf 118208171532435) (lf 3506535) (lf 118208171532435) (lf 118208171532435)) (lf 434227) (lf 630853) (lf 130857655943338)) (node (node (lf 14832607389) (lf 14630469637) (lf 14832607389) (lf 14832607389)) (lf 11584834533905444192282) (lf 186922681647124) (lf 141303956054201))) (node (node (node (lf 188423) (lf 3408153) (lf 188423) (lf 188423)) (node (lf 96218610196643) (lf 102265856147496) (lf 96218610196643) (lf 96218610196643)) (lf 5033730115) (lf 139103053766813)) (node (node (lf 10134659219) (lf 3342661) (lf 10134659219) (lf 10134659219)) (node (lf 4094042157) (lf 139654889193596) (lf 4094042157) (lf 4094042157)) (lf 12101424440460528091144) (lf 13208364209916567371846)) (node (node (lf 119307280507017) (lf 3391859) (lf 119307280507017) (lf 119307280507017)) (lf 33538661834773) (lf 7449731143) (lf 8523735143)) (node (node (lf 12819112095) (lf 10201653272) (lf 12819112095) (lf 12819112095)) (lf 1548349) (lf 990910679573102740) (lf 2089087))) (node (node (node (lf 237585) (lf 3227941) (lf 237585) (lf 237585)) (node (lf 10920940892388331929636) (lf 128654940913716) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 46734143692867) (lf 8523604047)) (node (node (lf 29139004497941) (lf 3375445) (lf 29139004497941) (lf 29139004497941)) (lf 7449485359) (lf 7969930299079227113608) (lf 7047274569)) (node (node (lf 10404224882845128286226) (lf 3391869) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846777897163571364) (lf 5436465225) (lf 140203773485263)) (node (node (lf 270361) (lf 15436144742) (lf 270361) (lf 270361)) (lf 68723570810909) (lf 122609976533143) (lf 141304359002361))) (node (node (node (lf 385055) (lf 3309867) (lf 385055) (lf 385055)) (node (lf 8560081976655523119240) (lf 126457259802696) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 47833655337027) (lf 140202699579551)) (node (node (lf 6641530511650192507012) (lf 3211615) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16040452263) (lf 129206375243971) (lf 16712016041)) (node (node (lf 2214830107) (lf 1089553) (lf 2214830107) (lf 2214830107)) (lf 136901614280873) (lf 5839151123) (lf 7047094321)) (node (node (lf 11476983971) (lf 12483436602) (lf 11476983971) (lf 11476983971)) (lf 4228341807) (lf 1117012018962530504) (lf 3482023)))) (node (node (node (node (lf 873787397950718084) (lf 3293455) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6641602578041397330052) (lf 98966247473176) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139650795946142) (lf 122610245066907)) (node (node (lf 1319057) (lf 3350935) (lf 1319057) (lf 1319057)) (node (lf 129205167022243) (lf 136354072559706) (lf 129205167022243) (lf 129205167022243)) (lf 127008023109831) (lf 1900740)) (node (node (lf 963857191810515078) (lf 3309933) (lf 963857191810515078) (lf 963857191810515078)) (lf 483379) (lf 14027432133) (lf 876621)) (node (node (lf 2214846487) (lf 15704342533) (lf 2214846487) (lf 2214846487)) (lf 103916399648939) (lf 119311307530437) (lf 140754200232120))) (node (node (node (lf 1237127) (lf 3522841) (lf 1237127) (lf 1237127)) (node (lf 783718705347707014) (lf 119858042454056) (lf 783718705347707014) (lf 783718705347707014)) (lf 5570617411) (lf 995415378645057692)) (node (node (lf 10403111059) (lf 3342663) (lf 10403111059) (lf 10403111059)) (lf 499757) (lf 12101532530700077006856) (lf 13208364209366475784230)) (node (node (lf 119309428007061) (lf 3539315) (lf 119309428007061) (lf 119309428007061)) (lf 1387137825643986964) (lf 14966989007) (lf 8523735087)) (node (node (lf 14966579355) (lf 12080701492) (lf 14966579355) (lf 14966579355)) (lf 8389107771) (lf 47834326425623) (lf 210015244501054))) (node (node (node (lf 630829) (lf 3227943) (lf 630829) (lf 630829)) (node (lf 10920940892388331913224) (lf 109963645616186) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 11953868503918561476612) (lf 52232909938719)) (node (node (lf 83417800140907063963435012) (lf 3490133) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4228243495) (lf 8560262142083443753096) (lf 57731273269289)) (node (node (lf 120407194837147) (lf 3506557) (lf 120407194837147) (lf 120407194837147)) (lf 846777897163456660) (lf 663629) (lf 1144045712696983758)) (node (node (lf 1335331) (lf 16644104312) (lf 1335331) (lf 1335331)) (lf 139100906021045) (lf 999917878962077846) (lf 3162371))) (node (node (node (lf 1302673) (lf 3424565) (lf 1302673) (lf 1302673)) (node (lf 1400875) (lf 139651399532616) (lf 1400875) (lf 1400875)) (lf 56630687899719) (lf 1144036915530023070)) (node (node (lf 1677910035) (lf 3375457) (lf 1677910035) (lf 1677910035)) (lf 3288719401) (lf 129207314800843) (lf 1925227)) (node (node (lf 4093911069) (lf 11274616837) (lf 4093911069) (lf 4093911069)) (lf 136351858458792) (lf 14430150867) (lf 679987)) (node (node (lf 1351717) (lf 14228267092) (lf 1351717) (lf 1351717)) (lf 516127) (lf 1117012018828214424) (lf 3178761)))) (node (node (node (node (lf 303109) (lf 3227925) (lf 303109) (lf 303109)) (node (lf 3154452519) (lf 117657945423896) (lf 3154452519) (lf 3154452519)) (lf 4228259873) (lf 999920078253867162)) (node (node (lf 1543675923) (lf 3473729) (lf 1543675923) (lf 1543675923)) (node (lf 1053944578930204834) (lf 136354877866086) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 8486466157489772093574) (lf 1605796)) (node (node (lf 18143619768329) (lf 3375473) (lf 18143619768329) (lf 18143619768329)) (lf 3959840787) (lf 1695823) (lf 1024077)) (node (node (lf 4228112411) (lf 16912449541) (lf 4228112411) (lf 4228112411)) (lf 105015911276699) (lf 121510599237829) (lf 2072701))) (node (node (node (lf 40134926082057) (lf 3277083) (lf 40134926082057) (lf 40134926082057)) (node (lf 1384489) (lf 138549740404776) (lf 1384489) (lf 1384489)) (lf 13356277955) (lf 1826911)) (node (node (lf 14161240211) (lf 3457353) (lf 14161240211) (lf 14161240211)) (lf 11879686309) (lf 128107668906183) (lf 131407143297191)) (node (node (lf 7969822186296669536392) (lf 3424633) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101716973740197) (lf 16040714443) (lf 69826438324303)) (node (node (lf 8191210140627843104918) (lf 13422878792) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860077) (lf 1540282755446358038) (lf 141304358887615))) (node (node (node (lf 1679505) (lf 3424553) (lf 1679505) (lf 1679505)) (node (lf 128105521160359) (lf 126456320278586) (lf 128105521160359) (lf 128105521160359)) (lf 13758931139) (lf 69825364418591)) (node (node (lf 117108257235091) (lf 3424599) (lf 117108257235091) (lf 117108257235091)) (lf 11879702699) (lf 58829979639883) (lf 66527500509225)) (node (node (lf 102815008776339) (lf 3408255) (lf 102815008776339) (lf 102815008776339)) (lf 4228177943) (lf 114912656949392) (lf 1144045712428351662)) (node (node (lf 2886000675) (lf 17046757502) (lf 2886000675) (lf 2886000675)) (lf 139100905971869) (lf 119311441764505) (lf 3227907))) (node (node (node (lf 1433735) (lf 3359031) (lf 1433735) (lf 1433735)) (node (lf 58827831894059) (lf 128657088397396) (lf 58827831894059) (lf 58827831894059)) (lf 98530627489893313900199942) (lf 193520355377184)) (node (node (lf 5838675991) (lf 3490145) (lf 5838675991) (lf 5838675991)) (lf 3288703017) (lf 1053962173398221003) (lf 7181459531)) (node (node (lf 10537361557) (lf 12482723845) (lf 10537361557) (lf 10537361557)) (lf 34638710399019) (lf 14698602707) (lf 2039929)) (node (node (lf 10773096719422698307588) (lf 14630920282) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 4228341807) (lf 12765570287405265141786) (lf 3293449))))))
set_option maxRecDepth 524288 in
private def p2471399 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x322642f8c890f161b2c40c897306e203d44b68969003e006c00c86ef12ee0c0c12b885d0fd623445fb898701d604fc376804c991320644b983710042006c3cc85eb0bda261c4c18bf70ab223443f588bb11f212bc2dc867c983b17ac4c38bf7160e311242fc98b103225cc1b885e50f321b2c07a896d003e006c42f89a3183a261c62c88d10fd621743778c0512ed217e4c5881912e60dc42f2885f0f3130761b885e501d615dc59f813d0b5219bc0c481d090bf0fe4365881912e6179407a896d12d2007c00d80190dde25dc181825710b6217c3fa87ed12b6227460e8427009a07040a048939296224a643c3dd0f4d321634486cd190711dc3574c8187ae31fe31487aa98fb0f1c4cf4bb9803e00741878bb8985b0edc1c545258a4a30b2633c02100361b646124c59804200742ca481998ce206241ac35f084d20664cd801d00361e144a287f1106a31623f4c0750fd22062633c0ff18cd31ee3dd84270ece1a1263cc3bd071531de2ac868498eb241c4ae88b898e715ac638c6410c0130d661a859498df23444a888f898db21d4468833718d71ddc2c84c279176309a634c43f0935319e4c580f50042007400d81cf025220bc41887eb0fda234447d8c65167e16544c34c658c7e1a02631c7430f653186187833698bf156462ec63f0d09316e3f588d10b2931660e7812898af119c2d34c5587ae1eaa629c165075921963f9886498a3250442f4c4f86762b5656a87a0989b019c625c4690d3d2b5656a887698932b5446944c7898e1a82623cbf7130d311632587b6988719b4620c7530f8930fe24786c0987b1ecc61dcb9511ed30e6614882e986f0bb40444c3591a630ce3438c318fda23ea583cb0712b530be614889a985720d43f88c2a985b149c3d94c2b928a1e12614c95110e9309e010801b0d9630962ac84b69847240441a4c218ec61a1a5cccab90e5e2e6260fcc130f0530765eb87b7132618fc60dc48f0bad306643f8c1792ba226260ac7ed127d20e64a48838982724fc4a0889c98231bcc5d14c0f8f6e14c43da4c0d875e1ea2605c321074d302603a8151102220ee4a5883a980f1b2c00f801b180b0c0c12b4c0389f2188a600c5bb0a5e1eca5ffc7350f652ff63fa895b0f6d0d261a4869897f70f5c1d34bf9869a1a7a5fbc021003a2fba5fac2130de21a625f9c94316421ac25f8c46900cd2fbe2b1859097db0edc3d04beb90f2094c430c7ef10c12fa633184f70c492f9e3fa895b0f652f8e5f1878497cb1e1c5f1c7a117c324f45efc951129d2f763f5894f0f412f6e2ee879897b317743cb4b5d804200745ae4bd78e5e1ed25eac5770ba92f4e2f0879297a3007c00e830f066e0d8c5748872979f1fac4844bcd8dde2e8a5e5c6450f6d2f2631f85d296b32d641294b87970e21825e3c6670bb12f161eb87a697870d8c5e0cb8110fd2efe1098698977b2edc199487d8fe621f25dacbb511a12eee3fa895b0f692ee619b8bb790ea2ed63f58bb3927a1e125d8c787127a254443a8336975f1fc446b4bad866e2eae46b8ba9920221ea5d3c8bb174b25444684ba386de1e625d0c3c716792e7e23386a0973b1cbc5cdc78917331ed45cbc93b172b25744ad4b9388da1b125c8c7890d5e2d1c49d4b8f8ee224fc4a08922971b19942ec4b8b88ea1aba5c4c8bf170f249c4a14b858f6a2e0e4ad8b818fea2dfe49d878490af24e442b4b7d8fea222a5bdc31116f3007c00e833696ef123c5ad4b7584ae2d665ac886096e7119c26b4b7196da218a5b7c6e10f252db63f888c096d7179c3c94b6988fa16ec29886ae96cf237c4a0896096cb123c3624b63902622d649c88b496c31a243bc4b5f8ad6194c23e85ba96bb15942c84b5b8aee176c2ea4b598fde250c3c34b578fea2d5649d878696a71e1c594cb2910e92d462b28986969f123c37386c4969b20fc436c91b10d92d2e18883bd06652d264398b4792ba241a5a2c51b00cd2d0e0c7863b0a2a1c425a0c5150f492cfe2bb85dd0ba52cf6187895b12c21fd43f688731132220c19a842502360d9259ac54316692cee3aa854301112ce614b8712966f08c437486c4966b0bc40444b3385220eb2598c6b1049e241c4ae885a965f1dec1cc861e965b0a1c1d44b2b8b1a11b4226844a9653254449e4b27820a040c56e4b2586c61ac4591c8851643249c4864b1f8186163a58ec0b90ef92c6e207866f0f992c661fa8074962f030c19b4b1582ca187a589c0ff06c92c461118362961f16fc2c78b0d960e236a585c7eb10ea0cd2584c0cd0b1d2c1e3fa88ce960b1a7c34b86ef042d2c0e3fa88db0b752c062c38585002d2bfe316806695fb0c9c194801695f71f3c3e44af983ee07d257bc811100b01643ee880495eb1c9c3584af38fae0022578c4f90e212bbe00480590fae25244014aed86c62bae49d8ae992ba21fa573c3d90f552b9627b86690c392b8e20187b495c3123c2e84485890a2b7e279844a95bb08a41158adb801201d43ed894b10212b66408807495af030c0604ad58fda254a569c92d12ba24ea568c4410e152b3e11886c4959b0ccc565c1f70d3d2b26230869e958f08341928347002e2b1623085aa9587119c34f4ac18ef615ec2be80eb002e2afe1028352957b119c34b4abb81d616aa55cc6cd0f012ade109869c956b1b345264ab38d9a29f2558c025016205fc0b3807700cd) (ReplayFast.packedGroup 6 0x1ec03b805f00b635ec33c87cf0c7935ee6bd87969b170ebc3d047f18fe2235c6a04b0d961a35026c4c03f1b0f1b2c3708a031b0b088c6c1c30304a935ee58789f713f6158c31f807b00ee017c02d86790c7a1f3c6bd89eb06e236064f18d7f81fe073c2df8d7d91b61fd447b86809af727dc04b80951aba278c09d80c31a820c3c46b87f110f6301c19a4d5d8ac635726bbc1cf0d012c3e4fb863f00f601dc4d5805f00b619e431e8d7b14161f3c5878d77022935ee4fd80f51af3158c2df8b819702236a6bbc9eb01ea27dc4fd8563012e025403b89ab022e0c3c00880af016e02e40a1837313ce35dc44387f111c616fa6bbc07900ba0d9c1b2822307d60fe41f68a03142627bc3e383ad0e920a6a587c097012a01dc4d58b0f1aee282c08a8371028535de07a89fb0ac6026c04b809500ee26ac2df88db0fea233c49d858d089a04540a1836d0f0e279c36586df09ae27ca587c0f513f6030c2b18b0e9aeb017c02d86090c6d35ce645893a9ae31b7c3c34d6f8d961a5a6b6c58d1ad7113434f4d698ac6351a6b3c07700b602fc0b44d65861e0cd26b1c4d513e5358604b809500ee26ac09d80bb022d357e02d8971016a03ca6aec0d31a82356e46780ff0fea236c2df4d4f9a9e0cd26acc07b00f201743e387a70e1a0e4c14c81f319aa1c2a6abc07900ee0f5c2084d558ac616326a9c5591aa3190433e4d4f991621ca6a6c7290f65352e23684d09a930e640b34d4781fe16fa6a2c3af0f55350e1b787949a83158c2c74ad38ef22b4c3c34d3f839e31da69ec4fd0c4934ee1f98bca9a73259c21287f38fe6228a69bc4fd0c4534d639c86ae9a67192c3d94d318fea24b46884d2f81fe278a696c31706c934ae23b86b29a531b2c3c04d278e721ac2692c3630482108a691c56d0fb134861868d1f81fe34761f683649973073c65c4d1b84461aca68cc5670ad22bba68bcaeb06c934561918325002d344e43f895d1059344618b87789a1f1f3c3d24d0d8c521e92685c3f906d134260e480cf0245341e00488551a0b252c3ed4d03839e10a2680c1cd15ef2bdc03a4cff88da170267ec0ff0b8133ee15982ad085133e607f836699ef31d42564cf5861e0d92679c739188d33c60e383f7084d33be1b7827496af2d5c4834bef81a62fba676c1cf0d0933ae1d8842499d30c441d8833299cf1bac360480390060162672c3c717c5338e5f0878499c317842f689fb13c6337e2b18af381a6163a3ecc7d915e5337623b85ba99b71e040698cd9928a2ebc2c74cd781a60cd25f4c57f17d133563be8449198e183c3d248c584f60a0430085fd0292053427084dd15dd0f964a488c487c70f9403083e299a715e430f4cd1929a333e3fa895b15c5333605c81109997145c34b4cc9846a1b12663cb4109f5331628d846a998700fc0944cc1952217745424cbf8afe189430e85d9016e18bc0b34aff8c5e2bfa65ec48d0d81327e64f887497ab177c5ea4cbb84462d6265cc3ed084932de22d869c996b081c34c4cb38fd623e43404cb192c232be60a8780995b249c45f4ac190be2b045dc897a995708643644ca996ea2fda653c6410d01329623686c89947118434b4c65841a1a62560cac110be20644b98c650f0a24f44a187eb0fde234445f8bf7130e17a46338982994308641b14c9988063112632c81912e6262c2f1898310be1e144a187ef117e319a627cba512792dd646b87830fe22512560cc4f10be20644b980f512da25a400c8785127624f449f87f50fd61fb44ad88d1129e23ec6328bf7130e03ac09f813d16ea013456085ab0b52146c0c48067041e0d5c1d783dd0f42267a5bacc4f103225cc07a885f0f0a24f43f588d112761fd44ad893f0fda23ec6328bf7130e03ac09f804716e9319607a8021003a262c63289870b222d742b0898f0ba6199431f8c951345319640c897301ea03ac2bb813d0ba607046324c6d8586019a627c85f103225cc1b68b7596ea25da623c3f90f692dd600f801b0db60c0c5ba4c2786e21e5a60ec3710f292f465ca894c90bf266c5e8885e980f0ebc3d3485f903225cc42f897b183a262c613801f003a0dcc4bb830f066e21d443d87eb0fe2217446b8c070f2617ac6234c1d903225cc2f28797103225cc2f2885f12f6007c00e837312ee0c3c19b88750fd62174603879297a3266c64c885f12f620644b9801f003a2f442f585ed130e260c5fb8c6d189e235c3f5899f0fe223e43e7887b13460cec2ac8c1d0c9610743424c7d8fea256c6224bd197a2217c4bd801f003a0c3c19b887310ea1fd43f5895b10ba226c64e89a318fa1e643778976993f254442e4bd190be25ec40c8973003e00741b9878d12ee0c3c19b887310ea1fd43f5895b10ba226c63e89a307f22f443da821904461c94361899298fb007c00d8303049a0d7c3e78c7d084532763258c949933266c64c898a98db008400f801d18d9313e1e3801f003a313a64cc81912e6179442f897b01ea007c00e830f066e21cc43b887b0fea1fb43f8895b12a6235c64c4c9b86060fe42114c998042007464c8b3f0ba6261c2b08592993318fc64a89a30f9e267c64bc3c70f4132561fc87b69927192c6228c9196ce16ea647c94111bd32363258b0d961a16ea645c95d11b53226618867c90bf217c40c897306e23224613c7950f2e17ac2f6898713062fdc46887eb184d)) (q (ReplayFast.packedGroup 6 0x24fc3f6892311f624f43f588d112761fd443f87250fba376c226845b087e16344f985630db215644fd86870ee2176420f8e0d81ea0d92703c77b1c0d37fe4d5897115fa1dec3ee805f00b618f431d8dff1c0f13e431283a315e137fe19389ab12e22bf43bd807b00f201743ad829b0752184c2308ddb8d2e1ae42254dd780ba016c3d18dd706420fa26ebc7a300be016c31e8e0f0c751f763ee8e111416381c6ed8dd713f618fc03d80771c3a1f04339860d141e37fc71188f90fd6253c7064e25812e02541b885eb1be5388e04b80950cfa1a042ac81cf13e6278c2f383711be537fe507809b012e02544f583c7061e37fc3d0894d129e254c3fa87eb0fda236c47c88770cfa1a0419a8559039e030c4f989e30bce135409d846d01ea170a70ecdd713f6384450587dd1c0e283c31f807b00ee38743c985eb1b02278c339877701fe073c306868111ee23e43fa87eb10fe253c1b28bed0f420fac4f783af078e302c4f54e1d8c7e1f746eb89fb1c0e283c7088a0b1bfe27ac71183b71c39388e6ff89eb0dde279c18187a1129e1fac44d842307da38764f783211c3a38862b0877c9bff0f1c3778dff13cd387e56a83329bff1b2c37689f30dc2280c11184771bfe16ec46d87f5129a1e826ffc7730f4237fc3594e1d9b021e4c61386ed0dde278c4f989e71a8e00fc47288651b0d36062f58d809c371564644cc8911bd34be69783649c331b8434c4e17872e1c426efcddf027538561de87a09c23338c7038a0f1bb61f7403d805f17da27bc64b87a10e2a27ac1d78a070642383c708870b09f6384e2bd877c9c230c843e1877d1ace302a707c5790ef938365f689ef1b16302a705cc8b11ed382611183669c0f375c3ee807b00ee18a43394e058e5e1eca701cc951c030f1c6f84dff968e25326fec7750d6137d603b89ab025602bc0884dd79bae376e6ed863f00f601dc33b860d1be937ee4ad8df992ba247a6facdf5141d37de3af870a9beb284c03c8077082e32544ad87f5129a1e841d783c7076e27ac60589ee9be703ac0a14df197a21e826f7c6d90f0537b665887b29bd71c545034de98d02379e3d08ddd97be23e26edc7dd00f601dc31486769baf016c02f86650c761f7431f8dd71416370c4f98ddb1bba1f742ed809b012e02540a081430b9e377e2d284ce9bb71f7431f805b00be199431d8dd71416370c4f98ddb1bbd37965038de38e4e378634486ae9bbf1f7404d80950bb62dca6edc7dd00b6017c332863b1bae282c31f86cb0f0624fc3f688fb1b5627cc2ed863f0fba016c02f86650c76375c5058ddb1bbb36344f14ddb8c7e1f7402d805f0cca18ec6eb8a0b0d961e0c49f87ed11f636ac4f9809b012a376c23384ce9bb7025c04a85cf02761bc46e74dd78f9e17743c98dd70dde279a6ebc7cf0bba1e4c31f8dd714061bb44f985590d960c0c6ac87ef924a1fbc47e867c9bb30c3c1994dd78f9e37562ee8b6e961f23e447d87eb0fda21d445e8337096e030c5874d598f9e1dc439287271ab2281a6e9c0e506a9374620e86809b9f0ddc075837a9b9b073c4f14b0f889a16aa3eec05f00b61f7458786650c6d372e2f28c269b930fe43dd4b0f8fba284c4fb863f161d371e370875e9b8b2d1c4674db1891e280a5b1c47f16c601d2587cdb1161d370e36c8dc19b5630c661887809b6336c45018dbb13e636fe6d58dbd8fc223da6ddc09b012a36e624786e70bc213526d8c72f0f66256c3fa88f7127636ac4f98db11572282c6dbc6ed1b6b17843cc4db18e5e1ecc4ad87f511ee36ac4f9893b1b6227ac6d98ab9141536ce1b88d7713c536c639787b312b61fd449d8873013202541878ab914161bb46d182190446279c1b9826f13c607dc6d7c0d3066d36b611186b09b57156433e4da9960e32526d3c7f5125a0c3c3bc4bcf84461de43588bcf125d369618782231b470fe464a8da186c6367e4b088839282220a6cec9611b2b25044854d7592ca2ebc2c64d2181a62cae5da858e96331ca43858a068fbb01ec03b87dd0cf12c3e505888b8f0a24ec3f0c7f512b632523eec05f00b61f8431e47db80121f6c3ee881190222c623f0c07700f619cc30585f913ee27ec5878d750c7e26ac4b88d951a42282c44587e1064a005c59587848fc3282c186863f135625c43c28b2b15fa1f82595c563127624f43fa87eb11b6234459585ba8fc3282c2b1863f00f201744f782990f0a24ec3f087f5125a36743888a069b3b1a44688488b93ee282c186807700f619cc2fc89fb0c7e075c193832313de1e143f0c9eb0ac6269c4b6893b127a1fd43f5888b11b623442df85bb0b1a350404f8105085a035400487df0fc220f40a889eb07da36661d8838a9a4327dc4fd8563012e025403b89ab00b625c43e78d211b3a004419180f313d6045c09c89e31b3217c26cec7cf0f2a27ec2b186cb13f601ec4d5805d12e21b843768a03093e27cc23b85590b76236c3fa88b9095a11342258017064a2c12690c7911a4230741b986991b3701744b881ed042d34864fb89fb0ac6278c2f88d9b13d60c844f78d471b2e34826cdc5631b33356c6704d9791c624044434d959aea1df26c9c137026203026c8c8dd12a224ba6bdc22313cd32ce65988d0961f27dc4fd8d7b14162c3c31f8097012a36344f1813b0186363e3c28c4f1a8136360e787850d0230c6618893e9af7) (ReplayFast.packedGroup 6 0x3872757c3eb1bfe0fb44f74cdb8fea15fc66d877d0fba1fd42bf85d901ea360403b89ab061a33342f189f30db21e0449d895d10fe3abc1b283eb1bfe3ac61fc8a129bff1f746ff4eaf8afe176407a830d1a3a27ba66dc7f50afe25c402f8cdb092a123c235877d1d421a5c34f86e51b353a8e03b805b1bcb02f40b34cdb88da1fd44fb8d810afe1f7403b805b14061b3455c8943124e24343be8cdb0026111431281671c0e379266dca030d9a11b43bf89ab00f6126c2f184bf13c63abc3b98cdb1d453abe04c80950d66086411189e704e609bc19f83789d5b2e242564eab8026125408885d89d5315fc3be4ea7878e0cd2752c7250e193a8e4f58ea192e226ac68a877c9d371e0470ec93f128225846234d818fea15fc3ee85d31d36284c6c087811276257443f80f50fea15fc1fc8e1c9d3f01dc4d58111199a3a7605b83a69d371f743fa857f1b021e0449d895d10fe174c07a8e1106ca0fac1f687c90fd627ba74cc3eb084d360636c8d8113e53a5e3978dec9d2b11dc749c5bb0d5e3a4659088e09d1f32c43db4e8d86561df2745c9611929383670685d29d1339c444f4e87884a108c0e7830313c60dcc4f348a391462294481868096331c9458c4e859b3a1eca741c13b13c53a0611886c28feb016c02f87f50c75253e4a8894f192d39fe37086c29cfb2f845f64e7b8f6611b46484e799282237c2dd4e6d8dda2dca6e0c6cb0db22dcc4f94db1889a2dd26c0c09b012a1b2c3668db109a92c5e0f6869e8feb35ec5058b171b0227fc3ee805b00be370431b87f50f9937066bd87d31af6282c58b8d8113fe1f7402d805f0c6e39b45b989f30db237025b9c09b012a2dca736c6cb1cda280c37189f31b831f1450986451b8139b63e28a130e5e39b273bc46d0b7539b604d80950c8a1ecc4b0895f12b625044a8895d121623a447b8dab13e6119c267846d0d5e1dcc34485fd140e399e26c870a9af72c5c4ff87dd1cce281c73686cb0dda1b8437789f31406279c34487270ab239dc3e286e11406284c32287b312c225044858d7a9cef1f3c50986450f6639d61818e7392c61dc4738c927124939b658b8e67140e36044ff87dd00ba016c4b889ab00be1e643c987cf142618dc32286970b3239b436186990efa09640f88ac7042d39b623389ab00f6280c63485d11a9a39b44fd4e6f8d9e320a6bdc6cb0dde35ec3584e6b889a119c73589f29cdb25842268467128227cc45e8e6b8d9e39a623b85590959399e03c805d12e201ec02f870d0e1613ec00a844108920a645828d5786421df258bcd810fba01e402e805b12e226ac03d805f162e282c73383930ebe1b8434b86991caa18dc230859909f61df43888cd595fa0a621c9c05d00b601ec3e787a70f92355c1f08393072233543884e6780f201ec3ae875b1ccb1f3c5b74e638db22dd272cc6e315792c5e6c0805f00b61f7431b8b17140627fc73186970dc61ae44f98e511cb1398e6c0805f00b61f7431b8b17140627fc4b889ab08ce11842cc89f30efa39642e885d30d7202e434c81ed002d396636c89fb0c82370258bc05b00be18dc03d80790d461d6c3668d8113fe1f744d58e5913e62c5c63485990ba227ec730c56b0c82397e23b8e5d9b56396e70585ba962f27cc3bf86970d3e1bd40fb821313d61e046e1893d0c8225444fd88750aee1df42d5830d162d396604d809500ba25c44d584670d2e1a7c26786f11caa085c72c8447158e1df272cc971135601ec25080170aee395e192877c9cab01ec02f801503d613ec3884e53928224fc3c24e518aee1742727c2130dca1a725d4c8d717520cd25bacb750b19393639784771c9732443d94589802200542c44e4995d2233a723c365061e0c5c4f58bc513dd391637286969c870d7c35a4e418eea0d8a71fc365164e0d8a409c81300e938f623b85c09c7711dc67e4be197c21e0271ccc07084936064ff805b00be18dc6c085df0bd217ac4fd89f3141638ae3208dc29b0338ac50585dd13f615ac3208d809c5f23ec4a088df1a8d36062ee8d8113f538ae4f1859f1c7238bc2ed89fb0ad6190471589411c5938e649f8e33128227ec47d85db13e638de2ac8e35839e1a1a719c93b12ba236c718c56b0c82351a717cdef13e538b647d8d769c57026c04a88df127e16ec2368d2909a138a6666877c9c4f30ec3404e239b3e0d92619c1cf186530c60e78c310d0137fe3f587c89bbf240447f47f587d61f743c2893b0fea21fc46d8dff1bbe27ec2e980f51c3b0d94708c30d0ef9377e04d8097012a15ac3208d8d0b7e16ec6e189e301ea11b46ef89f29bff166c2bb8d6113f6278c3208d8c9baf017c02d8dd70c7537ae2bb8ae09baf1fac3df8a0f135625c46eb860f16022ce46f54dd78fba26ac4b8877d15fa0e7c31284f91bd5359e00981651a791fae02f805b0fd61f3c507863b0c7a37ac2bc87dd135625c43be8e0715f92346109837a8fdb13ec38547eb9bae1fac1d387ed1ace1df23f6c6110ef91fae505832113d60ca419389ab12e22bf43bd830d0fba1f346eb807b00f201dc02f805d00b637fc468863702d20ea414d87090e92280c55c893d127e1fac3f6887511f61184225869f0d2e07dc10b83370de2030c4f9849f0b5615642ef8dcd9b9a1a1a468c327135625c457e877b061a1f7403d807900ba18a44fb8e070eb60a6c1d486130f0a))) (q (q (ReplayFast.packedGroup 6 0x1aba61bc039186d39ae01280290b55396e2bb85dd0b51391e4eb80889baf06e42ec4d918026356600a8e8c9a2b187c310844909f934466888d911a8d203e4a4880e99c3110427e495b952e179c53648ff8ef236442dd48df8faa1f1246bc46d19f922f60fe83c306260cca43fc7251b590e4e1888332823f22f443a87f5023e18a44fb856310fe280c2d8809b012a26ac03d8d1513e611dc1c98a1311ae192c72d4393823e21fc3ee807900f623041c9875a91a72c8c1b148bd823e256c3e787dd0f920fac43f8a03117a237c48548bd823e256c3e787dd0f920fac43f8a03117a234c46fc94119c122f63fa811f12b61f3c3ee87c907d621fc50188750c5227dc2b18ce11282237c45e85bb08ee27cc2f689e3039e1a0447f89011142301c5634ce1924622743e787a7075e3a1c3ca86cb0dda1bbc4f989e70ab20c0c6ac48bd8fea047c43a862913ee158c2c6844d0fea047c3ee887510fe280c31489f712b61f3c7238649117a27cc2f689e311be026c04a8ce108da1bb42684ce18fea047c43a862913ee158c67e48bd91be22f42b189a7011625b42ac84770d9e12b42e086b5089e2c9a563c1cf0849256e43a811f0fea18a44fb8ac713d6375c4b0895b1282257446988f719c2235c4f94dd790ea21fc5018a131b67192c7024ac790ea21fc501811f0fea18a44fb8a130c961cbc3d98563012e02544b0895b1282257446988df11ee163c2df86811b66030c08d80f50272278a460c7cf0f8922fe0e78dbd0d01047e43f8a030fba01e403b811f0e4a1cbc6eb8e46823f21fc50188751d8a1fd408f857912e226ac45f86970dde1df434f8ac71b3522fe4d3808b12da39b473589f3118222f445f84770d9e24044a08927121e23ec47086af0d6a36ac3b9868b0c922c9c2e04eaf84461ad274fc6af120e257473dc91f121b0c0c3b8411f9d8a21d443f8a030fba167c2f585e713c627cc2ac84770d9e047c3b98e291c8e1abc483895d11ee38d208fc87f14063b142f389f30d9e21d423b87f50ab217ac4f1859f0af21f7408f890d1c531e2c34b4dd79bae284a486c6cf08ee391c71486ae823f241c486895d124e23dc45c88e1023d38a603c807700ba25c44d58689140e1a7c34b86ef1c521df46cd8a13064210443e4411f896a170408f86868fe3034c3f889569c8f1c9439787c51425345637684d709aa116c2504cd5852e1c42558c9711356345243fc87f0dc21fd443a807900ba25c44d58e47141e18a44fb86970d32158c226858d119e25744ad8ab10e4a1d246998a1295631b0c5588cd49c8f21fc3fa88750fba01e403b805d00b625c44d5805f0f3e18f42bc8dff13e638a450987491d8d375e6eb87cc9c53192c6d588ff120225943d9872519a937fe2f38e6c9ac725344ae895b188d2f5e624858c960325044694afd89f21c2a49fc7490f89235e509864b1b5521fe3708a0710fe24fc46b4ab183d22c0249fc8750fea026c04a862913ee1e4c2b187cf14261ca432587b312c2256c4a0895d11be23dc2dd8dab08da358a43fc87f140e235e38a8a0e90ff21d43fa862913ee1b842b18a0700f201ec43f87cf14261d7432587291cf61b0243fc7f50dc21e544b889ab11ae0dc443f869d067e0834580877c90ff278c43a80ff0b621fd431485f113ee158c03c807b089a12e42c686c1119e1d744ae8eaf10fe391a46bc6e113d61e9c43a87f50c5227dc2b183af0d2e1a6422681f70b1a222646b890110f6376243ac7f50fba01dc4d589fb0afe24fc50588890bca21d471485d890eb11b43fa89fb0afe1f744b889ab0efa2ac43128ea3073e0e8c57e83211bfe125421f89eb14062bc44fd893f141622242f289e30fea3b2431489f701a615fc3be830d0bc227cc5038a130e721a2436786af1212254443a8acb066d2ac63fa89fb0afe3b2449f8a0b11121784314807900ba25c44d5807b00be111427e846b19aa17844d5807b088a126c35c8696911324fc5058ec90fea27ec2bf87dd00f201dc4b889ab0ba222243e787c908221df41cf8bd715f920c64a088309113284c3ee87f513f624fc5058ec90afe17442e98629012e025403c807700ba016c4b889ab00be105c1fc8ecd0f4622243be80b9199a050c079832106462ac400b8bd7888a1892444ca1301ea1e3474f8365111222944b38ed117ae280a768c97100be36ec24a846b0d2d3a7e187831713d627bc1b88e9e9d9b1f743fa89fb0afe24fc50585d30ba20fe43cb87930dc21b2c23680f500ee26ac5018ecd02220dc41b989eb13ce0c3c1118365110a249c486872f0d693b364d5807b00261bb424d4ec99d9224fc50589fb00b6017c2ee863c9d93283c4fd87f50afe1f742e980f51d9227ac7668ed113de0fb475c4ed18fea1f744fd857f0ba603d42e8897113562bf42228625073e37fc5098ecf87f23ae2766c7f51d5227ea765c3750f313b263fa8ec5127e282c3ee89fb0afe174c03b89ab1c4a38a2763c7cd0f8a375e6eb84109d8b016c02f863c9d730c3c75c8c969d871ddc2c74ec1928222f26f5c5db1bd53afe3928c469d7b05dc3404ebb8d121ce46d64eb992a6220c1b2493f927e27ea6c0c8a51111336e4a089610f6933563be870b0e1a13e40f98cd49867004c05b8d3c927f336c6c085db13e6156436c85df13c61e04619893e9d6f23ec71a4eb584261a7a759cab90e5e) (ReplayFast.packedGroup 6 0x19e24d0c1bb022d013604a804c933b03fc5104999802a07cc27d8712932b263431d85a6931b16ac0c685a693130c942be877c930b00ec01c86c89303229c35985b78b6e0d9a4bac70d0d3e24e60f5893892e31b6c3c1496f8c161c2a4b5c5e712d31b9c3cc495d87da108a4a8c57908c2252e27c844a9293179c4a0c6ed0f3124e615d8216926f0c5c1f6822306c624d660c842292672b4423487ec9263088c12a8d47008524b62c08eaa802f263400b4927931224d248dc9a1126524164ce89309203269449648f39332249a476c985123523a64be890491cf25d448048e3932a23ca466c97911d9225e4c088e885bf264447342b992e2238a01ac96f1199008e0118034805725ac01540198032225a044c2df05710136011804c8093008c024404b8046012a021c08d008501060468040808b02340224043805a010a020c02d008101160168044801f003c044400d801a0222005c00b0111005e4e38016926b270c00b493393b6005a498c9d7002d24b64ef8016924f274c00b491b937e005a482c9b7002d24064d7801691e7273c00b48ed9366005a474c9bb002d239e4e5801691c726ac00b48cd9352005a03fc07f002d01f603e8016807700ec00b40398072005a01ac035002d00ae0158016912f25a400b40818102005a01bc037002d016644b80588013225c0044801912e2002411c897104501d647980748fcb23cc3f247ff91e61ffa404c91b10111f9e48d87e68fc7246c3f148c9923623223fec91b0ff915d649c85748fbf24e43ef484f9272213a414c9391051207e49c881e8ff724e43fd48c79296231a434c94b10d121364a5884c903b252c40e48679292219a429c94910a520964a4882490872504421481592822052453c9511d0d10f64a8843c914b2544474488d92a22232420c95d108122464ae88e685bb229416e480d914a20320d4c8a5035105ee452817a90e322944484837914a20da424c90111d9211e48088e283cf249c0f34779926e1de2422c9350ef1210e4988778908324b43bc481792661de2349c9050d2515d64668574887b229c21e42dd90e20b720f3c84703cd205642281e6901b21240f341a9908606a20bdc84102f501d640b80749013205403a4059901a0162403c80700b11f9e404805880131f9c00447e58fca00223f1c7e300111f7e3ef8008964f00bc5934add80622b72619c58718653aae0078eaa9acf161c6b34f15803e3d92642c72719091e6e1b9879a999b0dcc78a4bfb86422fea59dc03b1675041e017810681b3007406c4201803e08020ffc01f03fd08b6018822c88ff00cc23f44838066120a240c03309011156010845488af008422b40438036010a020c01b0081011600d804481af007406b42b981320ae2634c03b18d133160148cc48abf00dc666455d81361572250c03b0941126601d8498893b00ec24e449f8076127a24dc03b0935013601a804c8ab7026c2af40ef8136156a012c02501dd03c601280f081e70094079430981320c22185c0990615074e04b81d2809300d402441d5812e0752025c03500952cd601d8b34822300dc0884115806e0452089c037022508ee01c823a846f00e411b4117806e045a235c02908d50c1e04c830683a3025c0e84239807208e211ec0390479085e01382169e37009478d4ce18a2633827b3c6ef0f3133fe1b4836504321ddc67f86c69ecb1a2c34687d7801207fc3eb894910950ae615c83069ec7063c31e83e980ca0fa27b0c4f70c393d7e27b87109ebb198c30e4b619bf61ed2497c951125e2d827adc4f70e153d6627b8f578e961c2a7aac4f70a8d3d4e2bf85d09ea310fc3624f4f88121ed25c9c21917253d365ca8d4c9e970ccc43bc94110ed3d2632a8a7a9e8f084434c491392a2244a7a2c70b1e87144c34b4f41836e0e9a79fc56b14f13cf614783a4901f203c03a4f3b88ee3baa6f0c4771bc13ce615a83329e6f12d425b842d08ad0f3e1e787a09e6b0b6c16c83629e67102c32887b6819f033c1e7833490170164479880a9e631a5c797c44d09593cb601e82f504e92496492892711f93cae18780ff06ce365c2e14f2984323c9e07a83669e4b29fc38a8a829a0b341400448ad927222b2791c2cd05960d8a790c3af07493c7e3bb8d469157252c4554f1d8de61e523cdc6f30bda1e6a78dc0b102fe03ca78cc1f103de0e9278bc4b90d2d3c5602385ed02813c4e07f8a1c9e232d9c6a34f0f85760e92786c3a9064e0a6a785c2290d1a1ac234dc2070d353c2639c87b29e0f0a3c1d44f058c8a37b2781c29707493c0624385d49dff0c841d24efd83ee0cca77dc45b0d2d3a761948e9c9df3121c2e84ef78cca1f32775ceeb0d5d3bd637787949bf31c5453f49079bf2241a779c6f31b693bc637987989ddf13d42254eed8ad629ea775c7730b813ba65ef89209dcf119434b4ee580ea203c3fb4ee385ce1c32458c9491161242e4a0890b0d61305e18b8403071510560dc81bd167d104e20a80830825236e0e78d47084a305c46d4ee18da611dc3c08d730b853b7e4a988fb1d7a1e8266dc6b519b6242a76ec30307e6108a76dc2eb05353b6659483329daf18cc31880669dab19146c64ed38c921a1429185ba9da3018c03283e09d9b0d4c1a7818b01e13b261db8a609d8f0c5c762c3ed06c53a1e49787789cdb129433e4b258d122c92469c22311a6)) (q (ReplayFast.packedGroup 6 0x1fcc3c08fe714793a7e3c18a9e9ceb0ee4735c1fd0665397645888a8961f31f42ee87930dc22c3c54c8a3f155e2a843228ffc9af70c0c6814b0f8bba1e4c37686e10d9615dc7358b0f0c7e39442368d7b142629045518a77198e156455486890e4e3a7a6bdc64513fe2a4c3978cc7152a1a243578b2112c62b8a663ccc71dae1e92587c5dd0f261bb437086cb161e29545168a4d148a271c39785591ce92c3e18885dd0f261bb437086cb0aee39ac6bd8a1314822a8c53b85590f4a3b5c33e8cc711f623f45548d951ce21a2439386b10ee209041238b0e9af70c442ee87930dda15dc73589c712c2257c4b28877114a377c72e8d7b1dae0a8c663867d1f6215645364fb1862221dc5bc8d9511061bb436585dd0aee16c47da867d1f5e3ec43b985711f9a1ce44e786af08da175407a83650a4600c420384050fd222dc2ac847e9f9b15645384cc78f4e0b0c15e869f0e1a1c44230853f198d3ec642185fd0c023f7c34585050a42052427283e510053ebe2ac8fc69cbb396c0618c0d066931f67bc8c7d1cba2a0c52989d9133e2a3c5578311138e3eb62b1896112ca2c046478faf108539767bc8e5d1f5a2ab44d189dd15222a147d88a549f5b39747bc8fcd1cba3de47d68fcb9efa29427d6cf791cba3f2c18889c70ad625844b28b01191e30544218ddf0b761e140198a8113363eb2581cb03127540566ef867ca0271c2c7f7c7a50f4e2d047f54e5d9ef239745488a850ac63fbc7fd500f911e23ac46283889cbb3de472e900f1ff5404637f85fca01f1b843768a8914d640363978c3d1b5539767bc8e5d1ff5402e22a80d7104622ba804c6c50432401e2018f76a00b0cdc801c44d200307dc34e4ffb8f4a1e9c34b851b1fd7063c31b482b8fc620aa7ddc2371f3307a434c4e5d8dda3e645238feb148a158c72e4f998dda1b847cc8a7b14da2a4c2b18e4c9f372d9c3d94f998ad60c44376877f1f323e6c2dd85bf10be15ac019847714d21cbc3d9896112ca2c044218ddf1f593e662b586e114fa3f1c6d588fb1602323c7cc858c98fb3de463e8fbb15322a3c557856b1ff6271c4b08c8f1a8e1e4c2f58a289fff1fcc4b34ffd938e100c1118ff29ff71b843768aa11ff3393453a4fbb9ef23eec5488a9b0ad6284c4d28fef0d321e943d382c31dad3fde1c98ff583ee1a627f7c6e10dda2a8c72f8a769f773de47dd8a4b1fde29227f9cd9f1eed3fbe2b583f3188a25844b28c8f1bbe16ec7f58fee9fe3088c7bb4fef8f2617ac7f6cd77142d3fae37086ed149a11dc5224fe98d123a527f3c30308453f1e37086ed14dd3eee1888f791f763f1c51a4fbb8622162c7dd83f3076231147f2c96112be259c43b888d0fe63f8e19a838b158e10940b780a1032a3f860a880d9103e20f27e0c40306c93eee188858b0ad63f044bb89b107e60ec4622896112be259c43b8c8f108622343f985bb07120e2c563843903ca3eea7efc6890e72229c4af87b29f8315ac188858b07e60ec4622896112be259c43b8c8f108622343f98393066a16ec2df838b158e007c0fc809f006610e40a48fc09fbb206c06c4fdb8a8612627ecc4670dda1a5a743c6e10d8131f67438a5514a231f45244e879ef20c447438aad134627745208a91153615ac3c2893d1276251461488a71916377c2dd85bf08720ec4674833503ee07e404f87e50d323f6434984770d3e119c53b4fd98d122a8c3718fd79b5629da743cf791d0e3f367be8a8c9d0f3de47438f7d14793a1e7bc8fcd138e258460a8fa312c230543c289670fe63a1c4468c290622162c4cd89d507e60ec4563833507160e241c98423029205340ed81fd05ee036440d88670fb21a3c1424fd58dc61a5a7e9c71910053f462bd846108953f3e38c88049f9b0c4474388a70ad63f2e7be8a969f2f3e5c49d4e8786fa24f44af87851d0d3f261888fc7938e25844b3887711061fcc1f983b11a4a0e4a7e2c2f90ee131f63c283f318fa24ea7e1c11b0d013f0606c87e310413efe4b0831710853ef60a68aee9f7705240a687d91036036419a4fb98ab212d27dbc6e70f253ed6049808f0d093ece4ff800f0016003416f4fb18622158c3c2893d127625145d288a719163ebe6ef85bb1f5b3e7433e4fab90822dfa7d4c3b1126f0c0c49b4fa788aa00244574f9d8872148c2c7858d019a12942858f9c9f4b0c444534fa38f0a2a5a7d0c7df10793e7e0cb80a702de053a7cec455115222c43ec868d09013e6e4238965138d3e662dd84a50cfa23dc7cbcb95138d3e5641488129f2700cc29484811f23002445b4f8f8c82296a7c6ca4b0c8229227c5ca7b0c8229e27c4ca8b0e922a227c3c83b15b13e1656c881d01ad3e0e56c8f81918e13927bfc56b0b7d3df65c189c69ef33de47bdc6450c962a1a7bcca910c822a6a7bbc31706c53dd6144870e9ee719b4337800e8a6f14dc2a084d49ee30fb41db84229edf155c2a88af69edb29841f6838a9ed703fc2e14f69807e095a7b2c2eb05de07d2755c2350d913a1e53189c71559349e14b870c93bf14f438549db807600dc2ea49d78a6e15724e9c5410941273e3448d26939706dc0b349c788061eda4e1ca2b148229dc4dfc559007e12d24ddca5f062e26de2018388936719c42a28677010606ec3af86b90ba926be2a2875f1357020c33c467586461df2338c675010a19c24d4c08100fa) (q (ReplayFast.packedGroup 6 0x41ce4bc902b0f6541c62f68fb6a0df178426b505f8ace1a3c421497993ce25e4833863f0c9628d43d28aff0c5e18b4188837d20be1c943d883b120d62854836c0d3158e30bc19a506b8afe17942e985d1021a042c0b386250a76111427e89db20d30a34386505f93ce25e483387a515fe0a8c32885f907e6417c3da506787e61edc4dbc9670fe6257c446896110ee0ec41f985f90726418c4db905ea0cb158c2df50638762071c21249b787720c4415389b6a0c303fc50a505f92c221dc7f2895f111a0c441f983b107160e241c983350142076c82dc151107a213c0ff50418ac6210a7f2c31107763f8606a8334823b079c7f28fe1023a2aba7bec00f001600e208ecaab147e2a0c7be863f0c962a3c8208a3f1556192c32786510c7e1e1449e8c291cea24ec5748943195a2234188905b0f6204741dd905d866a05c41c5411d8e4a2a3c6148a3f133e28344ec8a8320be0cdc1b283631e6a027c10c822315b22a8440e88051bd61b2406c8a7508da047482e505f8e4a28fc4cf8a0d13b20d8c79a82190446090c56c8aa1100a37ac3648a7508da41762a984b4a0b72aac82cc9a50f09415e28487069efb3df45555055907621a4142838d01420542828c9390e19412e01f84b6a0831b5436f8aa11bd629d27f0d04b1a1a2a0451989c113ea3f84328864f0f0a24f44a38c29111a1fcc18883f307624102827c81d01b13f960f385f91fca2a0c557904f0c7e192c5478e2d167e03d482886e120a7410c5505051862225844418fc0a09f3f8c4e3504d8e5e2a827f1c9670fe6257c446896110ee0c441f983b11fc53f967f2904b9a1a2a127f2c3110bf2343451989f513823f84328864f07e60ec48258fe50f6a227444d8877111a0cd41c58389014205c4604c2d51811412e1d8831112c2257c4b38877111a1fcc820c3350716108c5638425014205bc17b901381b2207c4094fe58f4e0ebc76e4fe1862217e41f983b11fca1eda603c0a11fc10e1629e8ce083cf079c6038a5514a641045288785148e292c2b28645127a24ec4528b950c0217f43db87b3070a1c9445390130e02293a820ca471496159432290411a7734ec525504192c225945808ddf0b1a113434b86ed1b562912813c68d15b53f26370869698fb21c44b34c0783ce31f47e48aaf150a2a6c2b29027155a1e1449e8ba518521634603903f889a2b2a813ca850aca29041888fa91456034c57988d910fa409a81ac43f0bb13ea62f287930dc23ea45514fc98622079c63e90351f923df432286510c9e29ec4c789c913fa2a643c2893d12762e946148b952082204c81f88a70b1a163c21980cd0fbe07746744e75862239d281fca7b1392263c2b385690fbe07e46744fc9a07e3f2454c504987e641161d88fe6a07f0c442d8902b138e1914328864f14f6263c4e489fd152e410456c8813101e22d48238a2101a640fc5d68af303fa233c46a88d9108232b443e83350776200c82285e114da00fc2298553096e12bc36b8439090540fe32786510c8a18fc2b087730ace15a481f50478bca41163c986e11526410e3978ae2a07f27244c78d0503f220ec4fe831101a60cdc81f887310f617845be8baf184629b42ca8cc308a6072c40281510772305a820c4050f6a1c943a09013152940fe4fe89c9131e1e4c2e985d10d961bb437080f508da29b4549803f1f621acc0928837122140f642188a50e0217f25d6c0d3175a2bca81dc1eb0d3d24362ac890ca0731b8434e50378ace15a43ec4c07980e0e4a81aca371466159432289b112ee0c442d883f307621edc4b0895f12ce220c421888d114a1fcc1c583890bfa2b1c0a6814b03ca10ec68288272067041c1b250318c7e03d459f502f8ae61f7a816c55914893f263228fc8a05725844b3887711061fcc1f983b108460e4c1208f76a05310b424150198c8a3e5a716c5dd0f25333e50089cd15ed2c3e0e7812693ff30a44c8c89b04930c0c4ae41e79c5a18fc5878c7d03ce1914328864f132228dc4ff8a4b15322a5c6638a95049237ac54986d50e721e0c4d2cccf127509264c889ff198e2a544fe89c9131e162c5368785127a250c6148e71195a1564394824888af1ce457141e79c5a18fc5878c7d134a2ab44d189dd1422284c5208aaf1536295466386430c8e2aa422b8deb15461b543c1893d03ce250a22bc311148228444ee89a314ee1b7c3c2893d128630a47388cad03ce3cdc5208a770dbe28444ee89a30b1616c42ac82490e5a203c3f488a9116e120c256871708ad3cde34782ff8ae2229a124c6df06221dc417f82f90e2e203c45488031e6e0eec124833283cf2c841888689114e15cc2b88fb10d621cf440987df050207e40f34fb18442087456d4e2d961e31f47d889a5155a284c5208aaf1536295466383111552406455186d50d121e0c49e88a70ae615c4716502787620cd2716caad14822a8c36a8783128a377c49e8c29182a0c444ee89a30b160ec46748e2d066a07e43ec881b01b240960e68680a03f203c45450199482407c80c8a771ae224f4614901f1fed408e2ef85a6a04307dc674501f8dc640766e18a769f971ce46f64fb1961e3ec27cbcf970f053ec67d88fcaa037154c33e4fb19f620fcc3db896110ee3fde1d88ff6a03337ac5bb8c3f0a8a06ec33b5017995a3cc27fec44d0d2d3ec636583f307621edc4b08967182a) (ReplayFast.packedGroup 6 0x417618883bd20b943262fc8311077a38544a9894d10ee30545be8b95072639d419a838b071231143da87b703f2028416a865102a220f441f881f10da03641428703108615d400090c30f0a2822863c78513a94306860908f86220ef4847905d879e254c4a6887716fa4172847d08f218b1edc85d895ea11f27044fa85f90622192c70a90c314f22f7c8478a1ca187193c3288311077a38544a9894d10ee2df45ca833507160e243da80c51811430654090bf8f0a42f649e90bb97be385285cc9571bbe1a0285bc09f0ade16fa85ac739153d42ce2a686849033007400d8819024942c643d8c23024942be1c98e75215b07e457750ab8ade029c2df50a988c2169a853c3111cea0cd43f380a1107e05420f3c11d03ce428c52050a583321a02851ce1512a6305443b8b01142227744d18311077a1e141c98fe51cea0cd455681f703f203340698a2b1f522a442b18d5510861134219869d0fb21bb4401845314ed079e08e840303cd14961888953129a21dc4218b7d07160e240f28703050a01540fe8151019a0ce20f3c311077a38544a68b7d172a0e243da87b705aa14940f350998e060a12292ce15129a2e543db864f0ca21ed41de831116fa0e2416a838b12ae377c4a9887716022f7c2fc8c59161214944f289b110122b6441f815101aa0ce42c781db198525f606a83388a4b2c0458487b70ca21ed416a8c4510ee0c441c98fe51cea0cd40fc80d30a4a423c4be41e78ca238544a98c1503ce1e1451e4b098ad22c220f3ce1512a62c0462c89571bbe25345ca8c1510ee0c441de878507263f9473a833513aa28240fc80cd03cd420e5908816a05b1e5c37685f098031974600452f8a5e16ea71cc72110052eee32e8c9118c525f64e289f903cd14964f089ad03cf424c3278524823b079c08e8a5514a628b484c8a5107e625f43db908312cd25f631f864b149225f450b81cf1c7222645dd87a7075e10944508ddf0d0e40b42f08fb721431cbc526506b8e52293a4bec9eb12fa15fc3d28aff0c5e18b41be85e520d6174c392831715c603d4711509f81a204a284cca5307e6426284ec1cf142d426e2f185d31a5b03d46965099945a1e144a390838fe61e9c83ec3af1fcd0eee4078ad90776330c59543bb81a2031c40184511a090ee63259064849706941b2411d83ce04741258a3f155e420c514907d1556034c4cf8a0d13b20c441dc833510e621ec5be8b95175e0eec0fc89c70ca2193c84c8ad9080a0e2416a87b4a1332bcc661c5670ad234121ddc0d3062217e483e8aab07720cd443d8c2310e62e545be8a0d13b2100c1c58389188a1edc3da81a105aa2a3c31f864f0afe2b6441d83bb1986048c53a909781ea17842e943bb8342072c0a8856917590ee61dc840307763fd284ac961160216447f9c44d0d390eee3708aa10e5e088c7f987b48773034c188833710f62ebc4398b9515d20ee41dd899f141a276420187b70f6a1944327836506c63cd407b821b2127203c40987df08a2200a83ec0d3141a276418885f90f0a24f46148337080641f2848c1ef0531420e51f85f921062aac1f983b121222a3c8158c44a12317943c986e1126e2a82847c57f0bca2f26440895f06ca1edc07a8bc8a0ef2ba45be8b9506c61edc3da8f330436193c83b508d82061f62841ca0d13b21e1449e8c2907e641f4674424b823a079c125831107da420c5159085876241b2841c3ed148242145568a1113ba268c2fc83b11f522a44841908b872607dc34c86e1126e2a8a839c5ed20e5420e1d8831110e621ec6148ae916fa2ebc44d836506c60e2c83184250846040c10d816f05fa420c0a850898ac62a42843cba91a81421650889dd13460c442fc8785127a251c5d28c29111a1fcc7f28e75076233a419a81f9019a420c1f6906302a20e2a841c83d107e1f7c22887e6a103178c24785d4a0ff02340488256a0671e1449e8ba5206541f63c2893b172a1edc32786510f6a24f46148fe5111a2e940fc801f062226dc83b85670b1a41e621988a6a0ef1f8c3ef883f1026054416a838ea067203c409880308a21f7c4dbc569019a2caa228c56708a216323f0cc15111d092e18883f3076241b42fc87e1136e092c3da90330c96193c3289079072621f44a39076a0f317e43f089b720661944327864b07e6092c3da8311076241b469290778f0a0c444ea8a0920ee21cc5748b7d06ca3e54053838aa0ef0c447f28335019a41da692c93b128e2ba43f98d24a0ef27545048f9520ee22027cac3651e6a3e540835077911a0e2c6048388a06717e412589c68a4b149433e424b92c221dc73a8fe506222de44b387f312be223460a83f30762418c211838b07120e4c19a82f70496076c066878102a2275441e883f0fbe21b482f8284936f0c442fc89e5136228f41f983b1136e1e143da87b7127a19443278c29111a3f9419a838b071203346044979819a16423f0c979206641dc3f087b10f4e0ebc83c83928fc325e483b87e0a0f717847db47e18f4e0ebc1c987e110e541de81589c70ca21e9c1d787b120ee41e6614889b1fcd41de3d383af03fa07e418885f91fca0cd406683030e521cdc211889b111a0e2c1c48b4d82a22d3414250738dda1e4a819cae320e6192c32883f312c221dc7f2895f111a220c18885f90f4e0ebc19a838b019a034c0a8883d105240ca83ac19d06c9))))) (q (q (q (ReplayFast.packedGroup 6 0xb361668254980f15e431485a89793100456c45258d3207dc5a542d58bda25020f3c31117921e7c1de852513ca26c46038e1512a625345808b7d172a100c0f3838b07121edc6228c0f0f6a068416a863f146a2b6441d8a370afe0514519861f0c4a145431e816d161205424bec0f51d7114965e483bd21da0c44603840303ce417470a8953129a25644418b7d172a1fcc1c587b7181e1ed40d090a30a4a02444ae4525862225345be838905aa0e2c4a98877223a01d44048ad910de20fc2928569198605440fc897ca0bb079c8478a7a9fc71a6434f86ed08d5301e5e483bd0622162c7f186450ca2100c891905d1c2a254c4a6887716fa0cd4603838aa247448c70a51258aee15e47bc512392b21fcc8614fe38b16100c0f38fe30f6d448623385aaa23f15b42dd511d803a007c19c511b9b56377470a51199c2a377433e511781263dba883c5c320cf322c45c502b8bba30263708798979343b4188902b13ca26c41f983b1220e28cc833863f0c8a193c3258a37146a15fc7068a150bca174c07a8bc906ca30a44468d811fca30244b387b4a0cf0ec41f989b112ee279418887b712be2234452838904ee419c51b85650bfa231426c87111475445609f8141030a0742883d0ed205628fc1be91070c7e19143258a37146a15e431485dd167e187c2d481b3016e437c0748166a20f162c81583f3136225dc3db896112be259c43b87f321d6445451b831107620fcc446838b029a05241c48da307260cd416881df054e441a88ac58b0bf23f8a889c5e50f314446236910d8ac616ea82ac6e7187d40ae188902b07e60ec41818423113a226c44c8877111a2e5419a83931cea0e2c3db87b5181e05c40fc81a10c8a1cdc39489c913fa415456c502ba05644324b4c5ed12d1443e10c8f76a21b17e41888c950ca20fcc1d883030f6a108c39b8729113a226c43b888d1cea0cd41c9838b071202840b881f91699442e0fb8e1895c3178457051098c8a325273bce770d89441e06c881b10ce1f6479b8284a20b14d407751039396188a880cdab14e943fe2f38c56a1c3438430e50fd903e036287dc69f21f324e438850f792721a6287ac0d51a8143ce2ab867ca1e3065c1b250ef922e1c8a876c7d3000143ae1f990e987622b1a873c1490c0140a625a9029209543964528606994b086465250e3807e12ca870c1b70c45437e0bf80b1004943760bf85aca1b7223444d50d9807e12d481484b69f7300cc0168fb91379435e36a82230f062bac7bb50bd8dc630fa604c311066a0e2c1c480cd0342302208ec7250239428e017803106d542162e985d9090e17da706c311210934ee08e8388848f091c35a49c7808212d208ec2770e19000608e800114aa271c7068d3a938f04744e38e0d89b6257a4e3c001023a295470690bd148e428c4a98883138e18fc3258a49167e435607a8fc1862e3f02869c3f32185428e4e390a315c53836000811d14aa42f45238e0d12c230545288a2d218a1e02706c00114a2047452a90bd148e38344e3864b1492193c328863f145a1e144a18861127a2f7c4f489b512f61e841df83c1218a100c3da9047059e1d1416c8a4d04aa37ac01f8a449c1b285c52890bd148e15e44e3863f0c9629242ef831708061e1449d8ae91c19434607a85d2a18b1b2c36f8abd14892bb636a822315da1e0a85ec9e912f642f452586450aca34ec4b0895f12ca2f7c4528ddf0f4218042fe82b70a120f041c180591086232c21d86ff09ca148433e50a38f420efc1e090a2a17b27a44da897b145a3ea4528840317da254c4a68bdf1602220c5ca8c450f6a1edc6078a490ca215fc85e8a17062e0d947bb8bc91e6a03dc10d85e115b2204c66187df148a113c2c650c3876e2b1a85ec57f0bca0c5c5e449eb93d6002c007800d11d1428e327865113d226d44bd8737208f2b647e1c71f10093ea63c289c3927a136e5ef8bec80030474000904714820ef470a894d16fa0c441f68a9b071605240a690a3150a255c6ef889112a63054760888310ee0e4c73a833503f21e1455689c309b63f0c1b244db942227744d18a2b01b23ea440d882115221f643f3856b09b617f24e1ca410c7e3de42bb8fa90bba38b42e886cb0dda11b44e150478002047420181e7217a1e1454b81e713fa272482e90471442430c862504783ce38544a68b95188a411c54350cd8aee16aa122c6cb0d31079e32290c48003079c0008a850af229042fc811d07da0914853c87d12b2385283ac7e7107e0d9481cc19d014e0542122d0bf155a417450889a306220ef41c983351c2a254c4a6895711063b045be8ddf071640e41229075214d40e605080d9103620e41b2819d02a1091606181f7150a433466085e714ee00fc2a98687023640e422684b7048a0d9a81cd0d1096a11dc81c8aa2a1a31b2c34e50cd8b5611342338a77007e154c86650cf834e192456c50cd896e1b2c3c950c1976e0cd2000c1e70bf2047420180012181432600688cca183431482e89b113ca0c441de86510c9e38544a9894d10ee2df45ca833507160e243da80a1181121b643c8703995a12b22bac00d1209000686085f906220ef482e90c91c2a254c4a6887716fa2e541c98e75066a0e2c1c48c450f6a1edc0fc80a105aa19440a8883d107e207c43680d9050a1ce438188430aea000486189f91baa2802865c88d0715) (ReplayFast.packedGroup 6 0x1f3c3d350cd8bbe4332921d131008149064a7889aa47f0bc420b523d852a10341d65239878e0fe4187896112ce21dc44187f306660d8c1209238a47719546d15239878e108a91bc30f07ee04141b250ad83fa42b27f0c3c51fc148d60e0813a99d70fb4675523385d61f1a918c7290f6948be3748798a45b1a24422522b878e489a859c64921652ea60698ba919bd48a61e3830f244f034c912c33510ee488e4a98c96a4431e5c3c986ef06e9487e0928d1306cd487623b8f2aa4370d9c90ccae911ed485e11b86c2a42b08dc364440b88160d940d287b6a42702840a75211881603ec1b2520f8f0a35ce6b985c0a41b1bc4350520b8c5248262bc85aca40f19143db860107d605141d348958fce2252902c655110e211c6a352039b020d9a8bcc56522f1429632690a4a40304142df517981a645e28ffc84112752fce1118bf312e12f3e3938689179d47f61f5863f0f9947ee1f89062a3f3109c0bb8422a3ef0bec79a8770a3eb142c6aa51f3a3e210940ba8d40a3e305e46a051ef8bc6174a8f6cd45084547ae4a28ddf128639c43b8841f0d0d47a61cb8298a3cf156434351e5819a0cd28f1c4091e6a1ed28f0c2950e19477e1fc8362a3bb06f40db83a8a3b7073c8ecc4251ca622728ebcb6d1141475637688eca3a73b0425b51d1828604fc08681d0a39f0dcc3cb51cd8606093a8e5c3032393088c12751c7810a126a8e2c4771bc5353e2b180d31a9e351a8e1c655192947060a1813f035a074272fc5631cbd46fe61d8daaa20b134c88284d6a37b1b843ca51bb8e921f1a8dcc087082146de36186c9236b1b9c24c4bab975616328d9c303119946c6420894ca35f1dec0e881ab234e187a8d6c53d0c4546ae0da8410a35344ac21251a783620742876c2230d1643b41b351a581d60d428d1c5c11d221aca8d0cc750969467e11180ff08ee1b5c01f8cfd11c2239443088371b020954093841f06d1419e23b803f19fa419c25a519d888e14d4250519b88f611f456d519987ba0f7c0334b458f4e1e941ee83df168931b63d387a50d32063c636519787d60e9a8cac56515e5464e21f84a0a32319247b5518f914e22028c6c36516172c2c440518b87da299a753c30f1d4d46261d382bd0759461e1db8936a30b0b440ef8282a3070c0c36d8770a3030f2c0e48428a2ff0d948b883f7101d45f63ba8332a2f700cc4029172a2f30ef48bbc3351756163a8bac1b3022145ce29681a715b145c61b282d706cd11be2b6846f0b812fc62d485ab031e2fc28b7c6f1008e134a57ac68915e945b623190a2a2d700340078036a2d315b468251678baa150463451658a8631a28b1c093011a12dc4f851618cb21eca8afc5650c0145760578024a2b745541c4515981a643028abcb29066945560ed82a70509454e0ee81fea2a303343ef50b1803a006c42f8b79216225ca8a7c83711c9453638a8aa49607158c581514b90e225628a4c14d029203628a3cbaf1089451617d8422a287158c5195141888a14ec24c513f9b2a323c84d513d8f6635343978a9c8fc30e243f08782a277024c0488770880b101439b87b48aab11b42aa802988a612b2013c02700521a7a89cc033005e170289ac7f7008544be3f99044a1ef034c2c8509b88ee406635787730b753dbe3908d2587761c7c40143bb87821e82000c001225e0eea5a7c8fb1dbe406c40143bb9a4a295451683bb07e60c0c5a7863f0c8a1944327864b149629242bf8f6f148a1b742ac901920ef39cc3da50198ab228b436e8a490afe0c0c4f489b514aa1c9439b87290e5e1fa452788b70e161df427c9019142e17942e980b911d240a60f9870ca0333b5401f889d1d8240a27b7c5e10ba211b42478a4d0da21cbc3da89611b2a3aba5a7c3f30f6e258c7388a2d06062d3c36e85590ee21c94394872f149e293438689391c312d3e1f987b712ce1fcc5168303084e071c21183b3076a3b544b18e7112c2323c62889e9136a25ec52290f72032291c7b786cb0da2293418b8da304321b145a7846d221a292280cca45060627a44da897b20323dbe3b885571ede20143fc8043043e095280cc6d11cb2293276ac1cf084d0eee6928a5314aa27a44da897b145a294480c8a4707761b7c3c0893b128a251c5748b951bbe1fcc1f98f97181e1ed462286511daa0c5c1b28f950ad2027c5954ed587e6073c89b8427076a0ecc17b8ad9100a154c34343bb9a4a29145288a550f0a24ec5748b950776285c20187b7188a18fc3228a49149615fc84d43bb9a4a29445299019148e1e144a387f312762e5449e8ba514aa27a44da897b145a0fcc76a81cf226e1edc6078427076a0ecc32882f70776000c003831d20ed0876346821d0d6143de39287290e5e293c52686e3218b43dc38650199a4a294452a8a2d2032291436f8785127a223452a8f970c7e19148928a4b0c52187c3d58145075e305a80cca51226a18a452590c5203144d65288b83226944de1f98ac6a26b119c8518c99149144be3cf87d0a17342e470a508b8dda2e7a692c1e71a4a290418183b1225e29041d8908aa26711dc25651318ff6201a897cc2911362572896c42922571fcc4815129a0ce12b2893c67d03361a1a891c5650b1934960f38a41155a0c441d88785127a30a467483ed1a494476237911ea1db040c3ef50a38aee176c2d3508f813e041a82ec5df0b51)) (q (ReplayFast.packedGroup 6 0x7dc1295309817a3a8c983c32705714c163bd858301e20d52981c3c908454c061fc8b12a5ff13e430e52fd8e6e2b6297dc30308514be6221877ca5ef034c4f152f5862e3472635d15901a631aa979c2b1084547b63b291eca5e318fc69f52ef8c521fd2976cb2720c92d5e5ab8c84a5d711342338d5513ed4ba60b283aa9d2b158c74a52e78f1e09ca972d25f084940160e78e269e5305943114e05847a09ba6e0c3030ab21dc44918d8f9b2a36b26b0cddf1b552c763678e948fd73c6411b40bb81762c721a5c7eb13ce1b6c3f58d61069627ba6b0c5b125ce1dfc3f5878912762ba404b8095062e0fb41b280f50276030c6e78d8f13ed0d2e2d892e70efe0ddc190877d1ac20d2c34c47eb9c0a284c03d807900ee16c4973836d13d6370479483c7141e0ec44f783af0f4e0ebc34c87ab04b21fac3df86c29e531e0c49d8ae9127a30a41878099012e025476c833503ee030c1378f290275370603d807900ee16c4973836d13d60c3c04b809525ca03d409d80c3200a37044fb50058f0a24f45d28c29200a3a0a973c097012a01dc96d52e58136025436c89f316e613544fb846d0ac6483a971c57d05714b8618c821b23bd10265ca8bfe85bb102439b82f9043e0b7296fc39b0f553a0e04b80950ac6164406180d31d054b767fe858c9c0b38144f9864b1b854b6e0a08143015e045a702ce051406026c04a86e316e613544fb846d1702158c32585ba9c0b192c96d893b172a381296dc5b10f021a8c04d809500f61b2c36992d513e54b666698fb2a5af03ac2d452d589aa464c26b52d388be1c2c2a1844a9dff0f5c77f45b78eee16da968ca671d762982967c7f3084525761f6831712ba436c1c452cd86420d3c965c3d307aa019a48ec7e912392e8e3748ba2a0332d1c6459018a5930dbc1b88048a58f21244b252c58aee17742d3502f8ae240ba961c32123494b060be8168a57f0f643d3454d84661b0a0bbd01b0cfa1a042a6817715ed4af60dd8110a5773b1453252b9a4b60c643ef4cab88062b8c1b18725195546b62bc91ad19a54ade06a902518de3502464c4e5119220fa95ac9e3001a003c00588e6a5670c3c1b152b18aae4a328cec4d7233a134a957c18b00494aa63938a4ea54f411452d52a5a5360d8c1b2822301fe288a94eca2d149a24dc521529b95123fc452d5299898a331288fc30115ed2d16216911e804f009c5a25199804e46628b5c02722d531b60138c6c97e3009c5f84f7d804e3df2626c0271899331e0138cc680ff009c03f49a9804e26a203ec02700f900de01380368103009c0404039804e00e24edc02713b500ee013803a930b009c4c24ed7804e3b5a766c0271d992bfe0138afe960b009c5824067804e019a3eec77b0c461f743125295831e060c1d44fe98e4e3fa2881c6550f651ee62f4802485bf009c3bd80370076440c48292950f0225146ef82df2536005a16fc0272206241494a87b90f0225146ef893b1916020431880ef0c520b7c01b803b004615ac3208dab0d0223b40e09299253a351c473529d8bd204ea881d1b32206005a8d9c0270ef64a9a881c0270f7218cc03e863103a20204077862905be00dc01d80230c82440c47692990bce135437988cd060604ec47381cf0d02240c3f984291daa0ebc1fc87a70f9e2402881c0270f7218a416f86410ad600e401d85591b5623ec47e8c8f1ce2337447186c50d921b2c374872523661dc23dcc0270ef600dc01d87a50f56440c16f929d0f9e2404954928f07f2176432287b9002e25844b2856b191e377c95788ed254a16ea957c02712021dec03e80370572179c2d485a703160d14231806703a223a401283d9199a079c44b52a5804e00e401b803b004611dc2ac88e30d0a1b140e081cf0f161e340a088e6a53b24143d592950f021dec95285ad220625146ef929d002e0b7c2338d5311d94ab628984faa3d30af48f452ab85820c1a94ac027007200ec36586cd25294a965db92aaa207009c03e87ab254a1e943bd82b925521f3c3de8905130a238c3668781127a30a495585ad255a0cac8cc83df0a26440a956c0270ef60f641cc83db0c46144c03352ab875e0c340618345066a23a2954c0270ef601f404087d30cf24a9e2ee89daa54b1dec30f8b2f254706040b352a18d12210a94fc2a105894a76013877b006e00ec94dc5d917aa2d6c31f88e71a7e23b294cc18d0c6e16942d084cea52f0aec14c528f804e4a3a94ac6c511c54a4e0c181689db30c3c76c8782a5231d24364528f8e4a1cbc4c288e2a51b192c33e528b8b8214b42df528981fe048a627cc4f0b21429e8538b4aa3c31d348f0528788ee4a162b592838c8216ea940c49b0bb149fe07e927e8353052c1f881a8a4ff195c83252778ad649da93ec7390f6949ee2a484d0a4f30bd421152778caa16fa93ac1cf024549ce91592718eee2bca937c6550f6d49b62b586410b7d49ae2b185c0a4d31874933c5450e1549963a786690f99498e0cc819b0f6d241e4838770a4bf2f7c44d42d785ae497a930c1e103b20cca92fc2cb084549766cb85c0a4b70c6c2b488a695df113c5774cff9106323c67f525987ae0d5292bc5650b1d49564b08c9ca4a72e5464e52518ab21dc2927c0f5246939ae1e18e6aa49b10341d24d0788f2341c116524b87860ccc156c2ad0845492611986c6a48f0f140e691d8a48b) (q (ReplayFast.packedGroup 6 0x281c7578a030ab2091c22684a300f201dc02e807b00be25b42358ab9088224f44a1871117be32b414c84ad08ee21d43d5877d141e0c8464b89ea92db0cf45038eaf14061b642ac8247089a11844b69329a68e2e364fd84771d5a1e124b6c2b9013a0cf45038eaf14061b6403d84a3048e31a42ac844d134e022c03c807700ba25b402f830d15620ca405c89eb13de0a643c283ed0e221c344a1893b128e13ec3928e71195a2c8457487f3171a47dc2568f0b20c6466c4fd4eaf848e128c03c805d00f6017c3a48ad10e161c3423584fb0af24d243be433d8e2a283c9c28a0b067a3abc3d5433d8e2a283c9c28a0b0db21c5c38c855900f201dc03d83af067a280c9b989e70dca1a645df81f726514dce4d3808b12da0c0c3c48943128e39c43f9918308521cb43958d01838e340219ec6d90ab2091c226805d00b61c9c3448c8513f61e044a18e71195a2c848c184b70d62086419e8461268e2ac49b9433d93ce1e0449e8c29174a0ebc123844d0946026404a808b00f201dc4b6807b00be27dc23584430efa4e2c186826b067a27ac6358fe12485321636c8c84a70b047c6874c85990a11dc67b5373a6e60f829a4c1f305720ca414c53478aee1df2984c57f0c394bf65d28d549d5f21d497789f70ac6091c2268e629d47031419b4e7b83ee3b623fac07900f6284c3af870d26921c2a17cc07b0afa15ec24c82b903d21b12123c69705f227ec3fa8a0b023e1b845018477048e1a7c1068d9b1cf616ec2b0856313ee16b41a3877c9cf7047c70d8d9b80f201dc03d863f0c823ecc9a38ea2848f1fd450582f913f61a7c36586ef13ce1b8450184771272091c5a391c5140e1c343928eae848f1b8450184770d961bbc4f3807b00f201dc6cd8e2100ba085c00889390ab2025c04a805b117212d401f89e3048e243c42385bb0b82190407a8fb30efa15e407981390f2204ea123c4770ab222e425a891f238a281c3868725048e1dc2697c5590c961cbc80c8e7a8feb0be436587f50dca34bc34f4dcd889213ea697c9e70ab2128c02e807b1a5e085c3c2801503d2250c24c8e710d921c948c14d2f93f6025c04a807900ee01ec1068781127625145748ddf1b5619047d993470efa0c341908325068e0cfc4f7811702720fb46974d878c9635323fac69f05f227ec3658a0308ee15643bf84a30dea084c3c08943195a12d40fb807b00f201dc4f58781128a377c49e8c290efe3b6418783af066e1fd41e38a0e8feb1eac3fa86290d0e4e1409089e29abf1dd48ef42f98d9601742ac92fd14161bbc37089e714060be447d89231abe0c0c3b887250e4e2c1434f8a0703d61c325f5c03f17d636ba6afc5591b9a025c04a83710bca050c34f820d068e4e1a17cc6cb25fa282c37786e10b6221d496282f91b2a220c6288b010b6221d496289f70dc2280c37789e70d96088c6af89e3007e2b2c1294d5f8dde279c3708a0304461b2c04b809506e217940a18141018603d41b387750eee1acc2c884a91b0d0be64418a0313ce128c04b809500f201dc02d807b13d60c3c11182f906ce278c07a85e50276357c07985d50026126a97ec6cb195e1dfc2ac85b110ea4bf450987d30f4a283c38a871f0e424c2450352fd8b6221d4365807900ee01ec97e87ab0d3e0ebc0fb938b26ba0834994538b83ee0ebc03c807700f61df41a193299db227aa97ec559124623ec3bf8a0f0faa1c5438f8a071b5616c443a86cb00f201dc03d863f0f8a1c943b892fd0c86191c34381cd26514e261d78ed8a61316c443a807900ee01ec76f863f0c8a4bf67d9857f0c3a187c27c93090ef93b7e4b08bff11f6269c045896d1dbe1a143d9880524c64bf25ffc64f17fd4e1e9ae877ca70b1a5c34f86f104ca17bc99653838b121df29c0c3b704914dfe04c809526fb081c0f8826ea6f71bbc9b8537981d64dde1b68352a6eb126456752d980f201dc03d863f0c96191443a92d8a6e70ca49834cef842633ba9b8c5eb26df0dcc3cc536d87f24aca901c1f1046d2476901891085f3088c1878559007e31444418ec104aa094c1b3904b096a0be40fc842d08ea24729b5d25f0491225644a83d0a6d33b94020536781d616b29b2c0f526c715fc5c6536187da430a9afc47d23214d762c1858105714d6e1f58368a6b30c3c1b3491d934e022c4b680fb01ee2b6a3a3c91d0e8d4d5e00a8498a6ab0c3c5895353802600929a8cdf10f694d3e614833aa69301e403b807b0c7e19147d993490c3d4d3615882b708514d2e2868686a69313e49a14d459a8a3b629a3c5870b0a0ae29a2c099012a09d40f48272a68701dc02d934300220a5c0b3534380f2017415c816505314d06222849aa67f160c3be4c7b87f2239464787f311f6258463d533d991e495299dc8f70d094ce63af870ca66f1edc0d185bea66b158c5ba533387961e82998c4530b194cbe91c8c94a65b025c04a805b0286050405780f2a6571b943625329934e022c4b6911f85f6447a71cc7d91c714c9e5da8d54a64b2b7435953238d2e1a7c13286f49ccf399c2fe53218dc63ff298bd31713d54c7e1f98f110f6d4c7620b931b83de0eb298cc5850ef94c5e06983c7061e2c2c9804f4f8e6e3d3a297c5310a5d30066458b9518012c562c38b14a62b08341aa53138dba301601f8c04a6233254987c961261b2c0496e4ea38c3e1df41908ea2a617) (ReplayFast.packedGroup 6 0x139c9694a078da62d5a501c31122f127ee4c98cce93ef10d47c949f38a8a277a4f3c6891a69278e36791c4926700cc8b945cd85ce42421a5c53b26810ae60f991e8823f07ac94b409b816e45d204cc7151539025e02d800d0016003c4714095997a01e203dc05b0ea62cec03b86c480f3016c005800f001a261203bc05b186d01760068f7c80b701744f9805b0d961bb437886e31416279c50183031572250c4308223049e07dc34f844d08ce1314509405f842e1a7a02dc05d13e6047c505805b0f0a24f45d28a0713ee017c2f1859713f5017e02f811f13c601ec03c807713d6282c3c2893d18520c3c0698daf03ee1a742268c5a80b7047c505807b00f201dc02f89eb00ba27cc04d809509ae13545b9844d13ee1e1449e8ba500b6123c4fd834b022a3a0a02dc11f00ba27cc5b9809b012a135c2268a1300f601e403b805f13d6282c3c2893d1852116c26a830f0132025c02d919312660de415c813b018603cc19b801103ee381215cc10b0b9a0ae49bf877c942701ec03c807700be27ac50589f70f0a24f41bb8c5b265a4bda08fcff5023d283e0918875906e236208fcab1141e21d403d807900ee017c4f5805d13e637fc4fb811f061e025c04a88771106376419b8daf075e030c4f185ed02761ea407a87cf1d620d9243ac07b00f201dc02f89eb00ba27cc6ff89f7061e23ec50989e301a6073c43a8bad0d0220bc2b085630c7e048c84b89fa9427017c02e89f31bfe27dc5588a0f013602542f6932d09ae13541b9844d08da279c56a8a031b762dbc4fd87cf0ac635546468a1295ab0c0c03d807900ee017c4f5830f0da2088c127938510b6284c57491de956301ec03c807700be27ac4f7c3c70d3207dc4d3cad51bb124ce02e89f30de2026404a807904e64d1411e487598522e9403d807900ee017c4f592711b5d1f7636d868917e50be61f587b480bf01744f982f9141624cc43a805f141e1f7436586f10f12279c4a387f3134d1f7649989fb00ba1f744f9405f926627ec02e89f300be1f763ee869680bf0be45058785128e1fcc49989fb00ba27cc37889e7270227bc190805e940f017455e89f2934f1eac1d783d7049227ba499c2f9141601744f98785127a250c5d2886112661b2c37886e313ce280c1818223049e07dc975869e926701744f986970b2e119c4fb42f980ba27cc08f8dff0dda27dc49989fb0ac60be416a89e30d3208346cd8d5b0b2d0be64fd837113c6073c02e89f31bfe27dc376811f0b2e2e9434c88f9041a0be24b6c0ff039e192c63d83b8926701744f986ed013602542f084d70fbb116c5588699041a4e1a02fc07b00be1b2c3c4893d0e2a2f7c5038bed13de1df49ae857f0b0213ec66a45979ffa355219ec011041a3b3217ccd9b0d01091e1e38dd88117110c2bb846a80bb091c19e84610116128c02e805b0b2e4bbc3d587a50fa61f74370869905f21df475081ed07c20ca415c42f98aee0be23eec33d0116284c2ac8247089a280c367872f0fba15dc3fa89fa8fbb022c5098a030e5e1b3c03d84a3048e31a42cb833d25de1e943e987ab08c2156422687f513f617743ee8e5a8feb192c23b84ad203222e23eec05d00b617543be8ea1015e4c1c1f0459d864e1df22cbca0f0e2a281c04587d1048e0cf42308a1300f201ec02f87f509f624cc58c875f0b3a1f74505859716dd1fd65078715140e1c8438f808b0fa2091c19e84611426156425185790fba1c94397870d14064d0c96c87f5141637bc60a8ede8feb01ec3708e871c5a12623eec08b14260cf45078715140e1f442ac859d14161f7403c807700f61ecc4b28ddf0d0a073c4f18e2526f627ac91c89e68fbb047c509864b0fea37544fd459d8116284c2ac86d91bde47ac5cd433d848e017c251846b0882110c009808b1426156403c807700f62c6419e8fb30b3a281c38a8a0f12da1df403b805b1a921f724b6c7ab0f4e047c3e9459d80ee01e403d82470ab2022c509805f094611ac2208b19067a3ecc221801500ba1c4414c877d07461f7219ec645187a19f2045c247089a128c03c807700ba01ec02f833d140e022c505811f270a283c2ce89f708d6005422184410efa1c4414c83a30642188c4f58fb3078e15945eb87a08b3b022c5059385067a281c2ac824700ba016c03d805f08c225b42bc857d09f60ae466a83e70b3925b612384610116282c9c28a0f067a281c7578a030d9e01ec2518c690ab2113403c80770efa3a8418689eb078e25b44d3913313f5269e3be811f00f6017c2ee8e5b0baa39440598df50cca0ae43cb87bd133125b608f88bb118630a44328333066a07dc06186990b521bbc2f589e71b12278a045c33d140e3abc5018559048e113436c8b8d048e269c230808b00ba016c9a385771d4225b419383e0934f0cf4503808b048e128c03c805f08d6005422184410e2247a43be408b867a281c7578a030db21dfc2ac8247089a128c4d3808b00f201dc03d805f25c600540eb846b1caa0c34558832703da27ac4f786990f0a0fb41d886f5128624ec4a38ed9047e39c46568ae90fe60ad40ff91f7095a418c426847515b1395619e8a071d5e280c36c8559048e1134994459d802a01e403b807b00be1dec2bb85790b3216744fd8fb309f639543d583550c82335450789eb223227ba971c2470946017c9a4844325c611aa9a4c6d9067a)))) (q (q (ReplayFast.packedGroup 6 0xa68fa80289ae7158c6b98780a7eb039c1a84dd18c96338c3d08785127625145ca8ddf1ba231129f9c30905894fc62b28b2aa7db4fb430f53ef8af2334c9f6c61d02ba13c40334241878e0b5c2118333249609048f4c22d23d207fa9f5c3f90d5238029f4c88310861a2c71f53e78b0a161c47153e5884630bc19953e38bba394279ec3d91e79236e5468a27152e298c1f6864111b54f863d387a50c624662700ce010f694f7e181895d076a0ecc571896312ce39c43f982dd0ee233c488b4e858e723a144e753dd841a0d4a9edc96727b31fcc9dcc3031da93f6e3618fdb0d894ece106869ea2c324f449d8bdf172a10149d993b90e6a45829dcc4071a4b1c8469253b392762e54202893d17be1c843db8c0f0cb634964078d24824315dc0908a8f2772296c9d98e7ca7af012426753b38aee15f42bd80170db628d410393b285270a4c0064b5396a633a29eacce9149104862bb93b914b615f42bd8017024208345248207146a07dc1058ed70f560ebc1c98c29127a25c28ffc68923fd048609093d4a7a707bc9e9829ca7ab1eac2cc869ea7a7021c7b293cf8d921b0c3718498989b1d543e347e18d124e8a090c5772772296c2cd8a49189a4ecc030816d075e0c442bc8a870afa15ec00b81d713f227144c5877b0b161a7c34c844d08ce29ac9e781f504ee1f8454885590f1224f44a18945185222346568ddf066a0e241c684b7095a0fbc0a6846d024211c454492910d921d5414e41218fb2341440d893301b2048434247e187e61f82626c5770b3629249dc8a5b0afa15ec00b877b189a1a6415e81f5279f0864365878912762ba41f692b2a7971e0c49d8ae92565166e2cd83dd07be31322cdc77b06aa166c3d553c9875606d40b453b98af215f42bb857b002e1e1449e8bdf27724f2454793cb0d3e11a49e793d18e2a2a2a9e7c2970e1a33543a784faa79b0c3c49753cb841a325c52453c98aee1e1449e8c290afa15ec00b93c503ee082c1068ed714921eac1d78dd8a78f1b8c04a53c58d3e11a42cc93c38f564f061ed93bf87b2019a9d9c57727654ee62bb878512762e5454893b915164ef63948c46a7671b2c36c93b2a777137457b53b98aee2a442bc878512762e542be857b002e1dec14b93b907d63a943da53b9802e0a5c1d283ad075e06040b4808519aa4ab434f869703ee08343658ed914914ede3d383d91dad4ed61a78dcf06a94ece5cf8a6aa7631d4c3e685410d914bce23b865514d90ace15b92f2855b0acc15653af82d2019c0da83d925930a2c1d2405b80b64b22966c05b2599009e02d8026a333016c8cc4c6d80b631b25f8c05b17e1313602d8c4c998f016c663400d80b60032005c05b0015003e02d800e9ee7016c7b94ed780b63b5a57fc05b15fd2cee02d8b3a8093016c024404b80b6012a59ac05b1669019e02d8066a75b0eac1d281b525253eae2b18faaa757159c2b48adca753016c02e800b001e003401d86c6a74f016c315862700cd4e960758187031246943bd85a8a7470c448ffd1ff1571051e4038147102515d602d800f0ae9391e02d86690cd6391a9d0c63f0f9122f668288bd10094e7e5a38ae925c64e763ba8366a7370fe41b253999bc62c8c1b253978b0604429cacb8324dd4b2e02d92caa727063c1f3539180b61b9c26884cd0bda01229c7cf5900f14e362e885d90bc604429c5c05b07b60f641ca806715fe13c431050c980b6003c864538784260d4a9c2c53f26ff15fc31293630c3a4dce0c18e82a6bb4d242e985770b0603c29a4c0af02214d1620683a505d61f327a0c1bd1e814d0e36286c126830bbc11b5129a2521702996c6270c450a66388870b05d60a62994c05b001a002c0078896a60f0fb471f5305903a209a97bc2e905314bbe02d862d23321e9a6d9cb2112c636ca975c64b1c994b8e11186d70d653a4623b89e31d22170a96cc53b088a13ea5b2c6eb16c94b4e1038f64a5730ca419388e8a5531d543e64e8383663a0a909c1bd24254a5e37186c2a4eb0a3c386527189161742909c1b50c3d47de61d8c44a3d3214c425519b87924bca8bcc715149d45d630285fd0342484a8b9c10f00f945ae4a98b011aa944ce0dc80c0a12f1c24312436b88060c5c1b54109821201f2848c0011485420e33589eaa0c702b40a74fb18bc20d2a7cec23104e12f465e88c949f2713e424c4f7d862e290a76fc51509f93b3652183b725393ac60dc84109d5f189430e818302cd3a86030863c9d0702dc0b34c8d80b61f2464687c49cab285c9b08a429c4b016c005916a9c0b29f45269273144537fe9548a4c8a671444312861d0306146431e45118a6614440774df5838233326ead0831bc532ce0e78cb315e536ee06992749b3707440e98185008e04fa6c4c56311fe1de423e847b1b0238fa6adc2e90e19353e20783b114c93526336874f0f8934d6178875a999f0c3c07f80d3039e2c4c689812296172c2c5894cbd80b60034007800b123532ae1718272991b06e459a4c7ba456285262dc04704e930de177805c97e748ac50f405d80b601725e7d22b14452e6e18b8caa971b1dcc7ce4b738da22f3a56ac23f15a9079e19681e696af15dc9824759861e353a3abc05b02fe019a31cc757010e1d6231ac63500c618e258cc77525712b563d7800095631b545f94a138066466a0f3c7af03cd282e0188fb089cf) (ReplayFast.packedGroup 6 0x54a6a7785a8aa4f039403f55258976548aa83d5071929548e21f8498aa430db41a8551f8dd24852a8ec39f0ef9546e1118af4aa33220c67a55178cd21874a8ac5850b0e0202a89d2a30f555436741950583021eaaa77c0b129dd540e18b856316e5539e2c2858700fd4f2e031806507cd43de9e590f72a160034a7394f18d2a540aa73d3cb21ee542c00682e905e201dc2bc801507d61a54233870d03ea5414670830d064651fc30e94f1028a060431f87ab2a1a3aaca7386ef0bd6177486d951194ea2a9c5508a8f2a1e28a286dcecd21b61c545308a3b1d9224da86dca5f29a6436c63c54e780ee003417481f505e20c8c186870d0d96539c209550f81fe3a42a86c5cb0931539e178801507d6199424c8eab2937539ca4d550b837a06d466955098fa21e5aa82c57900225412a83cfff21a554162d494ef28fd43de9e5801521ee1a54a7b9503001a058c0de862119c213c414b846b0e1a1b8c3af5503864e0bb4a80c29103e953de206840f001953d693e8d9d1d7543de9e594f509761324262844d0d961a5437186f108ca1bb4a7b8ce129f200340de94f9001a06d40dc85d70c3e43dc20954ff8f6e1ed439794b8a1ef1dec2b094f9001a06bc0dc83eb047607d4146870900ce1f143ea87ab23320ebc0c5929d027652445d28c2929fa2a0487b8a26a9fb0c3c3c48335128e1fcca6994fd01a62bb451954fd95da2852a7dca6314b2456450c54f985e2356aa7bc3eb29e253dc31f81bd213e003403b870b05d207d43bd830d0646188c0a2818102fa1eaca7c94fb0f6e258460a8789147a2b5453154fb94822a8c5768aaca9f306f41f5866506ee4b6ca668ecd293e5244a64888d18f153de3108157001a01dc17481f50ef61872a7ac01508d61a54031851329e353c4a79c1bd036a1882a78c011001a01dc0b382e90c461dec0fa54ef82fe059aa76ca4d149229546d994e49a572a445518d2b14ed53ae26285a8a9d30c4463c4c858ab23212a73d4e70f024532a73c93d1286223459094e518f2295c52d8a5f13c62982a72ca4d1492293c4f18a44a9c71b24a70c1f10ef94f2e9e594df810e021420854dd9472297c8228a4ca9b72a94a6cc7151555313e6278780a9af04fc0a0818501e5535634486b0a9a7297c52690e9144553462b18a8d217e2922a4fd14d0f0224f4453949f299f29fc3448a7ca99b2aac5538a3f1542532e39387dca993296c2b18a58a98f131425d85d0a98b19a431054c3a4fa52e43db50b5a16a2a92a60caad16ea2a12a5fcaa1153e37445444e8584463a12a5ad4b514e952f61b7834ea9772abc3258a8ea973192c54453cba79652c2a5bc47715154f6e5518a8914722a7451193db1b0d52d65578a8f154e2a846d989e2a9671c5451254b1810e021420b54af847607d2a55d4ab152152b6a568aaf15562a3c5538b978f022e5c6c354ada7a245343c0893d12762e945ca8c452957355454254a999aa18e42a354a783ea1bc411d54a58c962a32a51c7d30f4952861a7835506da03c2a4fcb7522994f2e1938087002a19a4a4f93cb0dda1a5437086ef0efa08ec2bc81f508d60e842898620a93f527427493c2a93b1884a49c3950f554f2e1938e0f0d2a19a41938087010a1f5462093cb0de208ec0fa83a1292618829e5c695064e005400883eb0d9611ac37a80630a26335430e86210ac215fc1d08395022e07d410c825f04c20d3c07993caa9372aaca4cca8f14ea2a845038aa6a79b0c3c23b8dd4a79717bc09f949729224f2c54f93cd1549525e8bc8a52a92b0c3c5b954938a7e1f12a48c881127a1e0451393551519523e1ed8066a91b020403f829b11e60af43d5948b8e2a32f2a44cadd06c5521e278870aa90b06cc05b8116a907050c7b3804ca5ff161497f4bc987fe2f22a40c2210e7a1ac2a15c00d285537563448dd4a4b30c8492c547f8af246b46708622a8fb4fdc1aa50c18b5a030c860547b9aaa16342b28a86a8f308147ce5477851a1c42a3ac7490f9951ce3be8323064a00eaa38c231265551be36086c90dca08daa36c583021e1762a35c749187d51a63728cb4a8cf113472754658426518e3728698a8c304842ef92d6a8bf083c1ab545d8ba2174c24b810d1c49490e0e681cf2485516e07590cca8b31b943614fbd82923ef2a2bc2ed046d514e337945296ef37ac5bb866f0cda3892a2ac10b0181514e336805ca8a3497c822544f937e28a2a26c71514c1512e40194499072053aa23c71913f5511638a8aa0a8871c5c4fd52718bb649c2a20c5ab131a0092a1fc1f7214d50f67068a22a877125401d5439878e1092a1bcc370d8950d645a8806a8671c5455754319bbe1a12a17c4950d9150b60c587aca857002c0078900a13f15140de82f1001907260e4909e95f309dc57c54298e9a1d2c7125427a3321eb2a12c84f100d508e38a8a3aa84313e414c52cfa59e2562a0fc71511e5507624a8497001600eaa0dc00f0016003400b5419876a445aa0bc6db147150563ea87c8983f1b6c60f93b8a8270edc861941197ba226a15fc27304e20afc183540f8e9e1f32a06c03f16b1502e38a8a70a8134f4454754078ea61d547125405809a0502a01c2150d3d50067b985810bb14ffe02685ef027d4ff609c817d03a14fee33685d8a3d32a8c5208e4f14a90a9e0ec82d1054e47a29fccc3d0d054fde19283231201)) (q (ReplayFast.packedGroup 6 0x21c17482e319c20b1431283e31312059a6e2c695072a1b2c6629299099212ec37186f11b8956a6aac80012b4b2964a648b74ab37411452854d183ea01fa8dcca59150a079c5234dc58a363f8c2268f5329a22bfc317959b018646e4ad38a81154a28f454f85951b8a546aacdc44d2b4a1584acd95a78ac21e145ba894314fe29f45198b212a355696a8583eb03a2104404382e905c633841628625075e46640a28e83253a04ec18794fb2b470e2cad0c88d2921567e5ba8a33183e2872a68c51b1fc65342acec7151d9146e6a8594ef23721892a68cf5329a1566e5318aa5147a2a7ca81c31716e5534628d83eb089a18f4a6d818d0306063ca668781127a24ec5d28bdf15d21e84a6883550ef60c8c192952d0c49534694d8d552a060ef452c549f83ea0c34191949f299253446fc55998a8a003aacbca65151e32645574f5f851a3d7c006559594ca564e529959187625632ac7c3bd1c2a452e8a58388ab07560c5328aab14a628a41d891daab07560c50c8a6314860f1c8ed5583876e1e84ac18bdf2922294286bca6515422aac86b8a3e9fe3220c60a878314c628f47f88a9eab1b29945508937147d562e3be958d131202e4ac5558d80fe045c191958b82760dd2ac4c4411ec1560e3c0893d17be1e848ed8a28aa1702140da8ce10c493a368cc8e8ca1ef1e045408d5515193d8620c8624973b2a0c5479335155510660c181b502cd0e561f586cb21ee0e5420c94f9173a11842bc950b2b063d84abc80812afa1b84abdc75f2af5560e2bc8f610f8655eeac3870c9ec315e4a8e8cd2973b0e54a7c841921ee0fac3659583173a06f4abc8f610dda116cabd4f61973a06f41ca94f92b0643dc1f586cb2abe1c2c2a2800f1b8e55f25ced583072a53e434a841921ee0fac36592ff162a3d84aaa8081120213c4aaf8fe30dc615d45ce8096ab0710641ca95830f861c2c38686152b0f0e743be55838832103c1ca94f90d2a43dc1f5844d0d964bfc58a8f61124e020401c8037007613c4aaf929126c63f8c3788097002e15d4466856315da313c186830f018627aca79d2cb06a93d8631083a10e211066a79950b072a53e47b08418aafb002cabd4f61a9e6542c1ca94f921ee113423084671ec227cc00588ed007601dc31f86cb0cca4a4400b809708ee15642568cad11fa36aa7b0c57929f21b2c6698f61028a059c44b816d00c2060497b87ab0e1a246c20c87251ec223b401b8039007600ac01a80190c3a13dc1f593632522005c04b877d08ee0c342ac84ad117622e44468b4720320e3c1c586b50c92193416882a9208d53ce1ca94f921ee113436594f3037a27cc0078c2d0dda06f4005800f0c7e0facabb957ca9e70e54a7c90f7089a1b2c97f8c2d098a12ec37695551ec200dc2eb94f29ec3161c7b0800aaaab06d403e85870c3d53ce4938905293b4cd400b4c2daabe11ac0328298872b43dc34a94f3185a0e54aaa87a50f560f641ed80670a2652743e08416aaab30b4aaa85792a3a51faabdc9010c7e55eaaaad0f70d2a30b41ca94f32aaa1bb4aaf9583082d56166ce927cab073ca4a8b9581801e55fea0f8cbcaaab43dc34a8c2d072a5552abec9051d1e2402abdc7b719622412ab9cb152a5a1872aaac6cb0d2a55cca798416872b021c17482e329ce3384794862300fe0e540ae845f2aa955e6005853d1e53161c7945573a9e6113420695730cd255de3328e47001e002ca0d9575a66a249aab9c40d29e60fac2268b152a5a545c30e8621001e32f42ba85610ef60e5449388f30f0224f449d8947189e30a457487f301860d544f5830f078e4acc4978241a4c209026e9c3251ba5438e5388a3b153a2a2c8718a24aae355943db896112be36545ef87a12adf2a9c5508ebb147d55b6ab69503149155b618781e714c2532452f8b73145d540e5218a4f148e28b4a818a4caad717642e885e5013555a64b08c152acf1e04a6d5565aa662abaab1c35729de188a968ca5f25a228baab0c75d00f141ae8358a54aabf144c220846aaabb1cbc52f555b9c4a31a42ec555994c62ab40f38a50a5374a6c51a4c2d985a104aaabca6314a20c441c55555858a019aaa9ca65155e079c529555194b6079c524554f955229dc5488aa308ee158c34487271d25438e23b90e2aa9b2ab45528a73151a2a7c93e84771b3a279aaa5c81912e530b6a7990f7185a11842bc947f0efa02f4a98c07f082130b6a79869521ee0faca98863f0f8219a43e186650f4a338403b95250d9230b437786ed2a8a1df4311830d017a0514a7789cb03020cac1ab83712a22551ca648a5b14ae297c517919f1431552653f8a7914d229f4a878a1caa8f0edc1c5887112b22fb2aa2c5850b0e550ea0f891a985b54c43e194f30cd201dc33295250d9233843e087a50c7e43dc22686cb2a7e1df431180bd028a53bc4e5818106561df4186869507d61b2c208807f08b60d5ca6d86f506da1e24a88893d127622346458c2d2a83532452d8d47143154fe2b085850b0e54f64938b75120953ce0428ce129e5432e865893c9b330c446cc553b996253faa9cca8514ce2aa45488aa314aa2ab418886891f5554de8bc81e7289954d60008a66aa671c545544b7b96f625faa98d0f72a6216142c394e700fa1042a98c61f0c3a06d48dcd1b919c154be3be861f0c3a02f4a96cce108820202a95d43b0ba9) (q (ReplayFast.packedGroup 6 0x104c1ca851b29fa1a5437086ef1fc615e49d391db2af553f61ca851b129e104c34a86ef1fc615e49d394f123b653f420b550b8af24f8ca8585d4a9fb253c1ca851b0d2a3f8c2bc95e5274d476e20695a6929f104c1ca851b129e1614220843f2a3a53c434a845b29fa2bfc1ec87a72bd2003c2ad87d323b61efc2a354fd929e118422d84130b0a5474a788441072a146c36594fcabd30ba417182c4abcf16148ed8e04a9fb16141f5863d02ba189431f91db2aca3a3ca7e55e18c4a56660c1863caa3b11042c2871129f22b441d08625037a56628edc40d0cd2003a7afc28f0e213816a8e8624929f104c1ca83eb0d96136c70285790c524e9c4a791db08ce1b94abd95e11ebe579634a841329e70b8ca7955e1a9b654ecab255cd8c962a2aa85c6631c49476e4a783951c0a4e9c2bc84db0826146c34a84670dea471c8ed91e12b4d476e8ed841729e306f4a8551db810e020ca7886791ace01fa8e3c77d06520c9c4ed4f5f9ebe471c20b4f5f882e06e40de85d6929f0e5470293a70c52169431584db0826146c1f5840d081e074434a8467295a253c372855b0faa524424e95cd1ebe3d540058e2513d632f4482802323b5573636594db0f0224f44a18bdf164256b464b94e4a92319947a98b350f89253e209839509b638142078467009a18ac0e885a50a361a54a56837702865734314857907d61b2caf08a511556253ca4855e187d61b2c3c4893b15d25784af1ca8f14a64d5451455e18d96104c3c4893d17be1df464b92b8ab9b15e433293470abe174a7aac6690e9e3d528edc3c70276476aad3c30929e7561c3be4f538cca3d4aa56c32129e538161ca84130d96331434a86e30de23814a56557ba9f20a3c386871109ee1d7aa56c44d2b4e55ec2bf85870c1e52b4a7c8cd50e1602043af54ad87d65774a56557bab9a53e494c957b09ee1c441d08624aaf753e4abd55df83723892ae6d5cd2bbb2bfc1ec95db8fa61e9aae6d5cd299953d65568aa5147a53d454f55cda29a57263c4893d17be571e64b9178ab4f146c19095b50c7a567e3e98026a57f4afc57f4e05872a331437886e309921a5426d84130a361134365958b1c0a103418495d32b4e57341bb959f0c1e3354a9f55a795fe4e2c14782c4ab3f103c20683eb0c7a05740c4862525b613dca7b800b0aea506c49385632b3d561e1ce8391058938162068309081e146c1f5844d2b0e15842c38611022e569c1bb8e0529ae2bfcacf83d9058a0a2c48255a78ef6146c22692cb2b6a0eac033828b2b4e2412ac3c40d0612103c28d83eb089a355c7028aff07b2561c1624e0586ee18f4702818925b5562e33295c69c0b5334a6d87812b3e24f43bb8ba50e2a38145768a3aa43b28bc5338a4314ae297c52d8a190446192c90e5551aaa22a4294cc60b0e1615143af44db8b3e4a62209c4db08253fc62ac87f49a9f34cc52d44db89b653e434a83950a36574cae48f611fe21b8437786ed1fc601342bc85a50b3e18a49d3877d061a562c1f584111d620f8c18481af058a04ec13b95d52bb2563c6a7958cabb328bc50c92a52baf30649dc55d59d9a294aae9c60b0f861c2aae8ca631c2a2942acdcbed2b49560ea7c84109fe30e5426d8f612b9253e47f884670b4a167c314959b2ba20fac36584111d62560c0d78269827609a409e55d189b653e41f586cb009a560c1bb8eb1027d573e7ac86e50efa1d24a9292030d91476e8ed92b4ab370e5426d8f611fe215e4a7c958bab9610427b0c5851ec13fc6ae484db0d2a0e5428d86cb198a1b8c37895cd07d611347f8889d2b1629645199045148d562e7f8889d2b161e24531959b147957361f595cd0ef6183cada870b0e2218f403387bf057a1e9aae6c77d0cea0c3419288e3120a2bb446655cb8efa19d4192807cab93136ca7c83950afe1df47b095c70b3e4e9c2e981b901723d7c01b4f61802613e47b055c7998a4a6425d8f52ab8b36ac53455c1950a29546598a2aa9fb2ab453991bf0f6d136e26d84129b8b06f43318077001e0bc436444dba9fa118422d843f002a004c6e281bd072a182431f86950a36113436586650f821f0c334877d00ee0cac36480270c7a06340c7835709b61bbc1b895492a224f446aa88d5195a1c54871558b927a24ec5d28ae91aaa4a6a26dc6cb29b61bd43c495a506da24f426d9510a9fb104c1ca94fd0c52167c2d2862b08ce37140de86090cca1f043e186690efa549403b86c92b821bbc3cb804d037a469cac58410ab8306f436595c129b61e0449e894317be2c84ad695c3ab7a5132ae0c989064654c2a7ecdc5072a1a5428d86cb198a4a647f184c90dc61bc4a7e8412ab7f2a0c2b18a8eab77182431e95b52b130c8c19289daa9fb06f430483eb089a19943e0877d2b1218bc3d38027234e0ebcadd80b901660ddc94e813929f956ee1f5811706ee4a74a6b94fda92230a4a7e95baab131994a6d95a50f0224f45d28bdf2b1256f45418d55151d56263348323064a55de03f95769b8b0e546e280130b0a5622adece1522f143de5808c1521ed56ee5408a63154a2a3454f8a510ac635543448311228d56e64a9894d182a2e543c087b5155956de5419335151d56d60c6818f06a956ce53095b18e2a2992ad7ca5b01fe2862ad6caa714ea2a3c4f18aa0ab570bc43e24dc5872a371434a93a70c5218ac2bc950b0822) (ReplayFast.packedGroup 6 0x9a43d583af0f4a1a541ca844d0d9617e45728fe90cd619943de95250efa57ec385870d2c020c34289827701120af415c919900ce173403f816d0316061c04e80b9099211ac37a858b047e456408c838d14c629cc54f8a8d0ab211dc1f684ad19720e221c6c789128632b41c680d922ae53ec524438d928632b449e888d1036208441c87fd008258d41c68389033e0542264c6cb098a132423386f102764a74b1083ed2b420e227f4c38715ca1bdc13487ab075e0e5422686cb0c3e51d430e81450302144c741806723320a8cb0382bd129e1c340c981ab02c21c9403e877d03ae0c347f486f5093608fc9b195a32ca3298c5398a9f151a156423b83ed095a22ec4469556ab471e2449d8ae9128632b4738913b2b46296c535898b151229242ac83ed1a3a593e8ab84ad06c6027c23a847115b9568e4a18cad2b46295c7348a5eab4724f44a18c29111a32b4a7d833303fe212c43382d2a9f729147348a4ca2b3012c1bc826a9fd3051436584c50992119c37894c71e364a7409d94fb07da568a71dc7f304910e1e13487a50f561a541ca844d0d9615843bd85790afe161c1c38e3b254652bc31f86690f7a5494b0f915908d61bd4768964f154a29cc54f8fe91519593e3c2893d1276322cb138c4f01864ddcaa083172c92229c344964d9512351c51156499516351c5125159875e1b2c26284c90de211948cc915914c628f449b8a9ea2b315843c489470fe6045c94e8f7d06ee535cb2491592c9728945118b73142952be3e695fd0c4138ee2bc83af0d2a0e54932949f0dc61bc471d870b0c2a1f3271dc5872c464ca404b8c25926e43221c3c2690afe15e42c3877b0ac21eac1d78695072a113436580830cd64f4c03e92ab0f9a51d4a57846b0dea557c76887110c4209dc0f78145184a298c5398a9f151a0c5c2ac847707da12b41c38cb996fa22e2612c785128624ec4a38cad19161fcc65c937706da030c1358c4f007a30945344cb99c76296c65c8a1e9c772dd45348a7d1c762872a57c0830ef61a54a5742b185621dc2b24ca1d1af628cab23d2fb14710b4e1c6838b05a60a12b22cf1522f952be3788465295e1c24146862102ae019ab21c55908ee35545d384acac83385452d563f995a39a2b1eca73153e2a342ac84772c7733dc35a426984d219ac1ca9414ac7329246aa8a46a7a719ac04180850d2a338430e877b0af215fc2c387cd00fa1d6c37186bb08d607d403293d2ac6f002c0ad960700cd3ab600b890511da238c3c0855908ee3ab2a4dc575265239f465e426984d215e4a4d8ae508ce0e5436587d52bfd58d66128a5696f32de44bd55ffa3761f243e3863f0cca1c943a8800b1c8e0034a0d809711da1e0423b90191275526e13484670af20e54a3f81450efa57fc05e86690cca0c3436587d50f8e58d43ad807f0646526ca6d878112862c84ad683ed289958d633487551c8e4ca47d48cbcac672c84971563186ee04e2b17ca5b053b0fb494d4269872a113436582690ac2161c14e92652c5a1d44afd94e6ac5b15d40068b75124d0a762bf85870ef6158434a844d0d960a7431f86692a4a536c63c8781001a24f44a18f651d562e94590962d0de253349e88d5514fe29f4a8d8a32ac5b1b2ca6d87811276322c4a18b21127a2e94ad696271aaa4f42b13ca7d14f23374534429d8b0e1dec34a87cd2bfa18840b3806300c211ac37186f12c461d6c14e94af2a2d588e3bd8f6529cd09a622686cb2c46589c1348ae5293e1bc4b164e0994fa3824519562d8826566cb14ca63147a461c54f559b8f0a24f45ef959aaaef3ea452c549faabe30b4b0a800c98f319a4abb4269872a1134b1186cb2c4e1a543ea962b0c3a188c33482691bca02f43e38063186e1d6c235807f05d61bc4a4f94cc84d3588ca6d86cb0f0224f45ef86952c5209a426284c90de231e4a66562b99c257f433487ca98f31874311951d0c7e0514a42835506ee04fc63c4269a9b61b2c3c089431642557c23585ef2b5a1bd430e86232a3a018c31f91a7028a3a0c1aa826918f158a61d793cb08d61bc43d094ccac4f1b8caaf846b0c46018cb12cde50ef931e67be8781127a24ec4a3888d19161fccaa08e5507da31e2b11c6650c3a531caaf5621a9f6290ab0fc0791d562612b0ec22b2c37040c5095157a2ae1e0a98fc563263d58660578036ac2f059c14985450c41585638582eb0e21584e4af8c94ac1f0a24b07807eac231d447ba560f845e07d2b06d5fb00fd080e10181f4ac1729945718aaeabef020c3af95f6ac13020c3af56078ea20a24386560582c201f2b00d60128e9580e8348066ac033d648dd866b0f7a4a4438682e700f157fe3e6861d2bfb14fc67055fb85261c32afbc15702c257dc03355f98002298c6f68a66aa3b1874a8e8622abef41a403e55f5839e0edc1f691d8abe753bc1aa55f191c6233444b89052bdf0fb457655ed951e2a8466e8a74abd70fb41c74f7d861e3df2af3ca8b21ae3112ad3d47f180e54760db94eea9e711ec2dd50cb87da432a22bca651542115c55351db87e6299286bc3f314c1253e0058166882729941f690d6872b1b2c1ca851b0826253c8ed858508825474a7886950dc21bbcaf395a729e6105a83bd0772bcb1cbc3948a9cab4f16141f58aff00ce05740c68625295a559431f87b729fb25844af8d9517be571cab751db929e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1df42bf86ef0b0e4f7ca9d8561298d54ee52b8a5f14b2590c52d54c7a8a216345418a7d2937461c519545191aa2c0465689532cb659729efc063279638761aa834f06e203c26e8c77b0c4643846f242698d9609a46e88629198a1b8c3788e1d27be567caac53df8c521134acf9535237200045178a5f0e5e2dd43b98ab09c3b09a46e88629198a1bc43718695089a1b2cac58e1d14c62a7c51e8a81151a59848fbd2fd1101387657f86292b4a1e0449d8ae91c3a3df4b17933514fa57bc5194e1d87ba3874061893d12762e94574859514fa59845194e1dab3a0d526e8c26909b6374437186e5198a15e4a4d8e1d14e615645568a63147a2aac1f991f727be5744a288a50a3ef2a348fb928c9c3b526c6e882690dc6331426d86950dca1b2cadd85790dca1b2c70e93dfab121df270ec5791c3a1e0449e8bdf2986362c7ac93dea9370e546e886cb0faa1f243e3866b0cd21d54005949aa96f2f445f64f9797be596a70eca65155e2a3c3258f969ba3374470e8a9f155a1cbc555947d94c6414e6688bec9c3b374413484db0d2a113436594c7198a15e42d293a728fa38743c0893d12762f7c5ca965b14ca414c5574e1daa5e56241aa82bd0f06305470e895312c21c346c587252c1551f63c0893d128624ec5ef8cad172a59746c5965b28fa54eca5b54c78d2a113436584670de257fc36594c72b771e0c49e8bdf2cb6554aa63c57f09b6146cadd94c6abff566cadb4dd1872a09a426d963908ce597c24e85a50af2146c34a844d2bfe3744546566184463b1a6e8ca9f14e611dc55586cb0dea156c2ac84ad117622e46568bdf168e23f4ae889e30d0e2a947aa81cf1ba24ddc51355ff872a09a426d963908ce597c28d86cb2bfd597e7a98ef70a86126aaffc55b0faa12743c0893d12862f7c59096571eaa1f2433595feacbb2a845478e6914e9596e3d09659876e0f1c5215657a98656b2b2aca8f1452347e18b8d1eac73146c34a844d0d9618f4ac5963915562a045468d551602254cae895b506460c944825639ab4a1e04adb893d174a2f7c70a96392b6a567619183252aea005a8b5d16b17d92f865f094c3ab3a1e8276ec07d2935326e3c0893b172a322caf38edd1936532276ecc9b14ae297c52d864b19b9326e1f994c2870f1e0c4a387f3070e079c76e8a2c870f326c517426984d2528c1c34457aade367422b4d2b94ce2aa45518a4121120c5c11186891a56205ab29ca61154e434c5125651aa9a2ab2a4fc3f314ad4d765458d5514fd4c265f28aa69ebb1edc86b87392b710e1ea4f838704d23d749ae9308ac4b38743c055678ba654de2a0849aa6bb1a54365935d0dca54bcab38e1dabca3872a97d65115594d7636596532ca254dc2bf85b128c20dec3c4893b172a325431f952f276a0d4c0c585a326b94c267ae96250d96559498495698c7e55a2984d55f261154be191952e9ebb1b2c7ae565394c62a9451e8aab155a1ca45718fff270159465338e7d155d54dea9b9552ac4b1b2c37186f12c4a5944a7aca63080653d2b28c6e30de25894af286cb0f02250c49d8b21172a2b8c96856358186048ab12caad15522a8ca658a40ac2f29840f38a4eabf302dc01b55f796da24a2695cb211a552f1e2bf8bc6a9834224a6055b987e6297aa4fc38704d2527aa68c1bb29a15296a528aacab435594ab4d569192955760d985d8aa9b298c201954ca9a306cc310549f810a3384a4f5089a1122a12a4fc6cb293e43827aecf5d2ac9527eab2857f1ebb536c3c0893b172a579c394838c9a9f53342b0857f29b61e04a6093d1127657945ca8d32871b2b8c6a7438784d21a54365838d070e1b8c3728f591eba15e49ef95532ab200046728a42a7bf37449da4f5d889a557ca4f870b0e221c9413b90e10ac2530474d899b13aa298c9ef8a3c870f09a41c68695089a1b2c1c386f5185a15e42348cb91eb94f4e0be8de49fd354644b04f5d9eba15e424d8fe90cf2383c6e893d3016602e400595a117aa074a9e9c5790656526c0f981f12bf60b94162915900ce177c07485a89fd3126c7ae857919a653bc2d48fe924d3177c04d85d89fd305143be8dd11fd2298c5558a51077a59427f4d3d329a13d760428fe92bee334c31f94d12b7132e627b9268870f119c3788269089a1b2c2099629070e15fc65c84f71eb932e613484650d96113423386f1082658a41c38fe90afe0e3434a95f10c7e32e4a9a80012aba57e265ccdd1069e0d541bd80e701ba019ca4d8289197157c62bf94c6a4cf13dc93353d3a9764f4ca9dd53b07e6192c52d55b994e62a7c5568a8d0ab21cbc3fa55a3abee53baad0d6150c3206440338289060a0b12616d55f08d630b438587112c2a018c0089617010a1d7aacbc1811bc90e3636593cb07c60e343718f5908d615e46e8877ca9f70c0c4ae54d18f1224ec5ca9597296f32549e9ce7d14cd374619183252b9637421c6c3e327961b2c1c6846b0af2383c19183252b9602046e8c07f29350e361f18269089a1b2c23386f1071a3aa418683231ba13fa62bf80852bee199c30f4dd1864a57c265cc70d186e53443af438d870e298c5558a9f155a0fcc39795b91b150e1e3c0893d174a52ac3c4893b172a53fc1f98a651ba2296a134c39504d21eac1c3838d27a613240c096248ffb2a745388fcd296e12b2264c61f0c4619a4670438d870e) (ReplayFast.packedGroup 6 0x15e436594db0f0224f45d2935d2aca2e5ca044c6b8ef652bc6358f19276254026a7c5790d7a161c371846b00c603cc372857f0ac211343658d4f120a249c4748037189e0ddc06993ff11cd353e13487ab0af21b8caaf8695072a3354a518c6b8ef653141d681f50c2e1aec3e642618b0e15e42b0844d0d9654f42bf857904c2353caaf8269089a1b2c66a962c8ffb1decb2142618af21af42c38d4f08d6018c0798561089a1b2c13089050046249c474803700fa313c06981d10276239a130cd4f0d2a15e4aaf826919aa15fc3d583af0d7a161c235806301e61dec1ca844d0d961bd4a5194af298a07441d681f50c2e086412f82610f9a050c392963d0f0224f44a18ba5195a2c84a7287fd29aa29f46358a229a9f15e41348465278609a41ca86cb0de2161c2b0844d2a7a15fc226953f298252fc7878cd51a9d3c3e226857f29821dec26c861b1e1e0e9c1d68d27075e09dca6d95e50f0224f498489130d121c1aa9fc77b282a185430b8cd5074e53141d653df920a249c4748037189e034c473837729ad4bee97d8a3a9e1f1decafe861b1be30a5c1d646bd84d20e5419086bd1be2146c2d293a725963c3ca564df184d21af46f885a327bd52363928deca7bf1a5423494aca53b276c4d44df1872a09a435e85790b520394076832108d24b2c03383a518160a3c145816329191af613483950d7a146c66292cb0dc61bb4605816527bd1af613483210d7a13147548df10dc217ba6f8c26906420e5494e86bd098a3aa4794846b00c61a5462a85ef0dde3874a9f877d075e5514ad18df0acd7281c4795643801a08bca8054af82c619aca575309a6122a9235ec269072a4a747948c5506421a5435e86e10dde1bb47f180631c3a0ebcb2196670efa37c62bf94b527a252d4ab295e51be234cab21cc550642597c3be953f2a8a568ea6295a303e953161cd8291295e5314b3555a3847607bc7b283ad0c2e1f32a9fcf2919aa1c4449388ed11c6005c1cd86210c7e397aa92cd9515e93afe5388a9d151611dcb2146bd84d20e5494e8c5506421134ad1953f06424a74b3686cb2aca55a437195651e521a54235851706421134365861d0c4215842bf954502c6536c3c0893d12762e945ca935d2a4a3afc2a386bd03ea0e6c1aa80c3189e1ca46998a78aa4b15fc34a95252cdd54fe3658cd52a7e1df2a80d501001959beb0f96232ac159b63be87d523761f1c3e48c4d2a8a1d4cb35c66b0019568e1348c55072a4a74794844d0d964f7cad196672aca5794a6d966b0afe187431f8decacd7536ca5a96698f0224f45d2871526b9599e66a80812ccb1c2cb0a875eab4709a41ca929d1e5231549ef846b0a2e1134365965f093a568cb16d4db0f0224f44a18ba5195a4d7438a965cab473d54b0a8cd52997249c00b807d0ac658b29efc69506421bc423292cb295a0e946058757051e0a2c48288cd11e6532c471529d8642144c9658695074a302ca5681650eae0a3c145952c9357021c4d54e8b8af254742d44c2da7be2aba5eec8431d1509a61f182690dc21bbc376804d17ba30b42bc86291a1a1eac234877d0f161e341d79199061a16a4ab6818b016632e403391af05be0094ad1814120d2187c07a929d2a9e1c9431f9665145e297c1118dc907f2367c959566595c625844418d1c985b2f7413486ed0dde1b8434a83e3089a1b2c7f18cc52abe018c61687ab1ba20ebc754954f2cc6297c9688db314b5598eaf28ae312c2259c3f989cf049228e24e7cec11b2a1ff44f389cf1b2a27fc11184771469553e5338aa3126e2902695d54f15092f7613486ef0dc20f8c5ee8d2b2cc555466d08ae29a5f54d4aa8800114ae28bc52f84771a5d598e37786e12baa54d40f38a2f14ca297c3979239188d590e1fc8cdaac73257cacecbdf2985564e6d68a2cab17115c557556d8af25474a3f8ce1010a53baa63ca4d2cc228b29f9ca9d126e28ea6fbd615197237da9efca671546461c5204d2b8af2262433a94c697bb09a437686e10d2a0f8c7f18cc5185a1bb4aaf8cc50d2a018c6e893cb17ba1df437086ed0dde1b2c2bf956d1a552f766e88e1d06aa161ca8e43e384d22f7437083e297bb09a43e78d0d0f4a1e9c28d8aff05863f8a4ffca712a3628c21f1c26927be15e43be86ed0dde1a541ca844d0d96562c1f189ff09b618ac2d293a72cbe436c9f98a5714ca297c5218a5b08ee15641e384ad17ba22ea9f9d5932cbe0f8caea8e1512a6255c4ac88831bbe1fcc9f954dd87da53729f9c04d2b3a0cac05e80b90c4a18fc3358669234e002c09d960727e55676026801103e651dc162830901060b9408b81d10f9a04ec31f93f3ab3a4fcc953d2a714694fce6d593551435436e30587cd2bfa1d4438493f293ff09a49ef85790dde1df41ca958b061a1bb422686cb13fe1e2c2f585dd2c721f246e886230c7e05140ad832b03e61c44a8890db2b3b0fb4a87ca5714be296c50c950f14c127fe18685792cbe16a406189ff14ae299452f8a4314b611dc2ac83c72b3927fe4ff9592ab772ba4b3049ff876e030c18695bb147229344ff8334ac731e2c3e487c72c5619ac33487512c17002c006832aab770edc061830d2baa56ecaffc937146956ee49b8a3108ee1564acec86d0669562e4c48323298f233444b88e3230e246a9efc6cb089a09a43768cc52abe1a547f180631ba2)) (q (ReplayFast.packedGroup 6 0xa7c18594beace718fcb0095f32ce3198c333800eaa17199c2ee950aac0315143ae54fd840611042c2862302ba438413094d1072a469ca7e86690cca003c2309600acdf355c8bc5601889a1b2c34a845b0dc21bbc22f877d009a019c1cc83a318ea0b1417287c70f161e3496d90e29e1f3c3c8d854fd840611042c2863f04c2534436586e10dde1df4ab2832129fa3252af9c6ef087e0054a8f9565227a25844b28ddf0d96113422d89cf1b563f1aa68c20308821614a68861caa274a8caf954d1840611042c280132c02534431190e12a2558b65ca8c8b1eba29dc5488aa321123372a68c203088216141ca86cb21c20984a6886690cca003c3ea8c4d089a116c230962c9ebb3d743d95601ac02080c22085850c46590e8d787aaa77f1eac22e93be9e073c0c538563b949e29fc6dd8a24ac03080c22082610b0a188c0ae90e129a219a4332800f087e113434a845b08c2117c03382872c021df43aa83990d92583e17082c4ac031b2cb1654d18406110413094d0aad34b2c1d254d18d9655a4ab254bf84720bca781ca7f153a2a2c65cc56319b909862c290e119725854007420384c209a478182032c8539ce73987b2a7bf2a745548a7115165794964cdb31905080e13482611e06080c1c28623235f0e643be4f038406098413483950f563c0cab99601064e4b22781c59d1e053d66af2813f0f664f7c3fa4f03870a3ca4aa1420384c209a47819643072a09a4756863f1e06080c7ac839504d23ab410182610dc232e499c877c9e07080c13082690d7a0e546a787ab1e062c5430f93ed11d200dc03f807d0046020401d891b02ba0a3c1d2870d061a17646e387c9235e1e2c3c692db004a239c2d4922b124d3c0e31f839504d2353c1018f031eb33d64332960f1f97238c7e58016a65f0e8c3884fcb889a1b2c37786ed119a23b42ac8477044612b445c8b47191658ea781c39504d2353c10182610d7a1b843778cb91bee18641d383a906520a5403e932e9d5b335430c8df09a9f0c9c781420384063f2c6a7826104d20e5422686cb0d2a32e4a5f86f12cde534428994d10c3237c4756966da9a218646f88cb90c7e4ce41d6828f052a019c0c58e972cda55e274bc90511c63a5c480533986520e5c03f9338acdf59bca628ead8cca583c75654c58c7e599430c94c5074d59be19382971e3207d2a46c329072e2414480948d0e195346311839b87361c42a5fc69504063f2c6a7826104d20e5422686cb0dea119c65c94bf2cca1864a688df1864e37c2b36c1bb018152fe335960f18f20c9ca5f560f8cd60ca40b2923d2af152fe6938f650019080e35e8fcb297e09a413093ed051e187c0b1861d09ee2c546a783950d961a5438687252cda1bc4aaf8203074a0b1419392b905ea0c14aad890511c6246c476801715720f1c23b89431276251c5908c8b0fe61ad479d835f0845080e11f861d09ee187c0b193ed051e1c3461b872505462c541d78b2f2c1e080c2ba809713d600ac47693471572005c4a1893b08ee3b645908c8b1e761abc0818f14acdb09a47e5826127da0a3c38686952cda0b141728308acdb09a41309643965e1df2b1dccdd0ee61aca7e5c26904c216747e556018c3a187c289815d00cd573e36594db0f0624ec5ca95652b475794623553f87ea203a7e5c26904c255cc1c28f29120a23cc6a788e30c7e1b2ca9f8fcb120154fe13082692ae6353c22686cb099219ac3328165002e241447188f3140e23b42338c78aa7b058c1d654bf84c209a457393eca95f0ca43be4f599eb20e54b00874909763bdc24c4d4f84c209a42ce82611a9e09a48f094af0d9652fca68c63f29a14cbe31f957913d650ac65e932f219153463be94c586522414480928f1bd952fe1308d4f04d24784a5786cb162a4fb401d8905006e240414787890e1a24ec3928b950bb234cc00b54af872a1d2477b95cea2d32b642b79168a95315042a286c8a88b08d40064d4f84c209a46a7947f02ca1df41cc83270f56550a6a7c6e304d2098422686cb2abe3ca4870861d1a9e4f363be9309864e31aa6a7c77d064e31e23fad309154509862bc82610dc2161c2bf8269089a1b2c37786ed2abe1fd466a870b11da4f9c00b88cd0e4a32a623b8559044658ea3fac2610af21a547f1851700c615fc37086ed093a557c37785870ef6158413486bd089a1b2c65487a50f9e1e2c3c68d4f279a29c454e8a8b15523f34af287f4a79b53b4079804d279a058ca68862129ae18fc7f893091a9a4f7e4e78960a79b0744a418ff12bca4c2434489cf12c21ecc31f94a92a02086457a8b21061e205a984c3f927b53fc65518a4114ee2a448cf8a2a9a9f15fc2c388ed27ce005c47989010e4e3fc2654c2610af21a547f180630dc21bb413486bd072a1b2c6548d4f26114ec6a4a8a40a61315fc2b09565296a502404c930925d74bac53853098afe1c54a5a4d4f8af2161c07986ed0dde1a542bf877b089a1b2ca578d4f0f161e340e8948318ea438e38a8ba7a1c62e9c9ae4c75acba31d4ad64f0f8d1251126a7c7c90f8e19a47b2875a9953161c2bf856111d223b49f38017279a23ca635c07f010201f4ab042618afe15e413084c50bdd2e5e654898684c3161c2bc85610d7a113436582610dca1b8c02693df04c2353c2bc86e32abe1a541348395089a33546358b96941f03fc5074b978afe) (q (ReplayFast.packedGroup 6 0x2bfc1ec82a309b61e7c34a8639053e146c1ca844d0d9617e4aaf846b0dea3d7c2158585087e18940b190970efa0c341d187cd058a1c9417a8305001e147c190837d1fe22b045c784e314122a34593963ca12f557c31281631ebe0a8c1ec879f089a17e49b18ea901ea1f34186832107461c9416282f5060a556c28f8ff186fa3fc45c7ca6f1d3e15645c74ff189c6266c4ea8a09150229cc5528a510d1215643b8892312422c0443b88831b2a546492d8fe122e23c2c1fb909289c71e0449e8943128e2e9461489131ce22c843f98b790ee244ec2868eb716ea16543b986b109c605e40ba842889c7202c02c886f122e232c8c2872309c61c1a75bc55914d11af626d8639053e080c28d8395089a1b2c75b84c50976116c7a986bd25a218f40ae818f252a0e9c3e6877b212d3ade31c89cf853e080c28d955f08d61614af044db8d2a18e414f82030a36113436584db0dde1bb47f1804d2abe161421f86250306058c0338f5f2b320f640e887a70f161e34ab592db0fea3adc4e790891fe1273e4e792549d6f1fd45488a6b143e273c2ac8eb689b7080caee8639053e080c28d8395089a1b2c964806702ba063c94a83a70ef60c9c19486252a5a13e427b829509b6276ca6552c9872a080c964845b1f961af431c829f089a1b2caf892d1a9b657245ce52c98c72557c7af95cea1c7088c5194ebfa9aa1ad423b8a70995321dc1234639853e18e41ca90e30f9a1c94101859f0af2113436586ef0dda11843be965f04d20c9c194801711da238c65488cc8c73438c1018629274e1694315859f0af20a7c28d83950d961a5437786ed08c201342ad82691f9618e430481650c26058c968849d296a5214964854700fe0a1c193950103a20e9410c813b075e1fd4ab287a12bca254ca928ebea5a316747ac52c98c7212742a3942b001a025ca0d95e511da23cc34492c8a54752b419082bb2ad14a761f68a64a1c7438c101829f072a18a4a0a50e3840618a49d3839508c209a4ae78fcb9ebe0a3c30984f71396462499c83a89eb300ec01b85d693430edc53346098c4a272c8c483292a590f8e9d387110c26272c8c483a90652523400b864b12010c2e15e8710853f0a7c37689a107c6199c3318665053e080c306860b0c1218fc28d83950d9611ac37086ef001e59941858aff165a3a5c787caa314822aa4533951b1646598274bcc9512c225944418ddf1b562d52185c6ef0dc21b2c18595650d9631e689e896112be36545ef956f192e59ba4d0c3e30cca080c3068609072a167c9d389a108b209a48c489cb06524a724d0c3e304064e9c331829f0c1a18241ca86e10efa118463482692a16272c194807e87c70a7c10186090a3631e44d08aff0f9e1e9c1ec83e3002600547464c7594e22a7472f8a7e974f295c52c8e5f14bd2686101851b072a0a7c63c8e970c7a063c0c6866b0cd2182c304863f089a1b2c34a86e10dde1bb43be8fe3002600540079615134231d4186832b06ae0dc4aa493d129862e9c2b18f0e93431b2c63a804d0312063494a82eb13421f1c3c5813b21c53a5e10193a7072a0a7c30686090c7e1b843be846104d2272c1948fca98f3080c74b8aff18f200544d58629053e18fc22686cb0d2a1b8437786ed253234acaf28f5905421ecc4b08d9506120b141d7966325a13d661018e970c520a7c370863f0dda1b2c57f8c7913564a6469586ef009a004c317860d072a11341ec8bfb0f4e03cc4d0878b0f1a3d6263cc2030c1a0e5463c4e97853e080c305863f0a361b8437689af13561c2c74b95f308d53a5e101860d072a11849d38c7984d2272c8c4832913512d5652b8a312cc229ba14fcc7916aa19941ca82030c1a4a8c57f829f2ce22cb431f845b1d2e1b94acf94d12ab153f617582e70d9153460008dc314ad3a5e3658e9714e62ab480ecdab187644f274bc78112762e5489e901c96ab080c9518aff1d2e31e414f843f0c7e0e5422686cb0d2a116c5aa86690cd6003ca5f8755189a1b243d182e72c1d52fea5f8a81151a2a7c72f8a72a97f52fc99a94c19b8629aaa5fca7f14d229e46428a7c96ab0a7c22d820325463a5c63c863f089a1b2caee87d3004e56a43728d2b2c5a2d54aa6549d8f0256ec49d4b2d87b22cb2951ce9718f218fc22686cb21ee199436595a0a1ef536cb3495b69d2f118414f4c79853e080c305844d0d962b4493396150e4a59c40078c791d2d3ab6acf95a89d2f19ac31f94c10f6643dc4b04c79853e080c305961524ce003c3358ad10e4a2bc431f86cb08b24e9c314828f2a5e32546f689651ac229ca14fc2030c1a18241ca844d0d9609a426d829f18f22bfc314877d13960ca4493890513b6527263cc51b0c1218fc22686cb1d5a11ac3be86e306520c9c74b807d18f13ab630693a713964624194954293970c9c14583ac853f080c1ca826909b6182c304844d0d963ab414f83290e2224144ed828f002e4e9caba429f8c121df2101c203002616142208399053e187222bc5eb25ad0e663d5862321c21df41cc92a2853f080c220826129a253f414f866b0b0a132400992a3028a1104332863f002a1134365869508b61b843be8c75061a0cacab183712a1e0fb4aa3429fa9fa080c220826129a20e5414f430baaca115c64a89611b2a4b4420183b72ae10a7eb3984410b0a005400986ef0dc218e431189cb00c2) (ReplayFast.packedGroup 6 0x100c378868915c629cc4b0895f1106365444682690d6211c423a8eb514c628244cd8a5119e70c5c6cc8d1d033a029c56e4b6385f257943658cb115c633ca08ec2f9023a1b2ca97411d823a2a7c39782f914c60a84571895f17be2d8c75a95d115552d8e08e82f92c522aaa3d8c5e91575047608e82f905421b2cacc84a30de22d8c3d88780934b039c1ab47b1ab3624ec5ca89a5192a1ec4392831712762ba449e888d27121a7c386870b042a083413b811f09e20e3ca73807f00ce051419280e121aa0302acfc68b0d5d2d8e52f8a2f0e5e2ac43c18775128624ec5908b9515d22d8aacdd5e50fba566c3c14abb8af22aeaacdd5e513491f7652f8a2f0fba2982accc11d05423ad437a557d8bb212fc2e94b63937227b452f8a2f0e5e2ac41118f4f08161ecc34583670d6a16e42968b62aaeb081c34f504d985255d208ed57d05f21b2c08e9598938f1fec4e3411d9efa1e04201893b172a1ed4850904d182a0ef408e4e4388ee390c79d559985f2297c39786cb1d3555f63659624aaf34f9c72b88e2aa3315e40769518aaeb2b2c5a5411d911e25841c4811d0f6955c61de8311071155be40995698d1a43b2166c2210599558e3928974aab70c5caf7554dabca1ed2aa4c3f91559551e9d38cd2a98b55e458a4ead9d5a545a95fca7508ee2a3a7e5c2c32af63f2c3d54ebba57e1e9217cc2f904061a7c75d92e984224ba29e6c3290b0e1df275dc2f904061a7c75d820b25d32bfca5152679fce28ea75dc69f0c2a085c16195da9a53088c75d830f1646477a5fecb9517fa52e493e95cc8c370ca4974461598aa085457f42f984061b2cae78d290c360be49c489010b0e4f34933861529f206f4a1553898b0a54e230dc61b24ce1854a7c81bd0ae934a61938cd5052e549427884f70e1a082c033875f02ba53e46f8461b8c3616142c389048c3754e49e6890485f3573c10186cb1a520c8434f820d0efa16142c393e72cce1e04278861b0e5e24ec9658b9505f2302a694d5cf0d9634a4933966509f218541f594f9037a0034abe4615a4ce599427c86190c2a182c2788df12cda5312694cd292b9e080c49d8b950d3e4e24a9c93cd2a8e246cb338aa1052e082c278872f27da019c3da83eb25294e262c285872cce13dc30d9389052e37c438694f90ebd4e262c285872cce186c3bd81f70d9623a4471872f0f6a0fac9c483a6aa8f080cae7869f127a2f7ca9c93cd2cce551c27884f7052e082c38693ed00ce1d7ca7c9294a79b0ca40b29485162a1894abd94f909e213dc03393cd0015551e1019539192e23a2a9cc4f908961c2c2a19664aa4b335414b81f509ee1c34177875eaa334e9c2d64afb8642059457d8b14aa17121c22554d184224e9aa65c5850c3e18740ae84ed00cd52fe6f18aa6a91b084434f548582ca2c548c483a70c4a4e9c0c785150c7912162428080a8fb1a7c14fc939053e085a9e6c1b9279915d60058574a79b063406053398ac638f2968c5d9021a17da964c34b0bb14a7e0078e2525010f361e687a0a4ab169c2d680eb0be940d619085790022059458a80e515f6189c10a94ac9fe346249d34ead89e60202750c4f3001d326e0328ea095f7189428a92cb139f302c1d583e385d20a6a1cac22317d50a7e16183a884d32a7c4f38aa484070a8437083e3053e0e5415087c904d2080c3d1862915fe51d43e695fd0ea64aa434a86e30dca331418480150c724a7a134c39505420a7c1f194750f9a57f43a986b92552080c22686cb139e09a49bf84611fe1273e371851b1ace18e466285790c4a1df40b183272afd18e62c2800f02c618921f1c20307c618a4150863904d210fc3178585053e11043128e830026059c5e3844d0d961b947564639840657741f14609a4a229da26dc21b20650f8e14f8203072a1b2c26d85790b3e4e9c2308269238e18e43098609051e0f8a31cc20309b60a8423082690af24e9c14f86251ebe05949e644db85421b8c4e74305878e2942150c29f072a136c31c8afb040618e41828269053e161426d862f0882189428d86ef0026059c0418309002a021457f86952cca0a8474682c48c730c1413484410b0a18e414f82030a36578226dc30504d2116c21f84410b0a10ac0098639053e080c1ca844d0d96136c3178625028a059c042808319364dfc3e6877d0e4a1d6c1868af104ee40d44cd8a09153e2a045398a8d2c7a11dc2ac85631cbe44a48b5c649164d40d6ad28781127a2234af54c9b860a09a4009820309b618bc2208585053e18940b3808508b618e422686cb206a59943e994bf004e529464d9538a06b080c18282690882136c3178585053e18947419034a1b7100c8c54cf394c2299c6798a5e973b0134b1844db860a09a421f84410c720a7c26d937f089a1b2c5ce959b212f2a04531916b15193fc6a6d8be117391af651a8a891516088ca6a44db860a09a42208585053e1894101863908b610fc22686cb0d7a2b4439284db173a566c5c7d47d15591af6312844d09b62e74acd965089b7060c74185d8860b1a5431c829f0406146c1ca84db060a1bb47f187c92abe16143e795e0860b136c34a8203072a1af457f83d9060a1bc45c790db1ebd2e3e1ca82030d7a2bfc308829f0c12184c5c746118ef618448c44b8f89b60c1422d829f072a18940b2877d064e1f3404084e380fe1d6a182c6bd0406)))) (q (q (ReplayFast.packedGroup 6 0x1094164819516995c56a4395c8abd357a42085713a30628eaa89c5870ef614fca8a8621041a544ab88d44d2e1f1c54b86cec927e55c2e2a1853f08960202b84c08501061d6ab83ca5f14ae296c5038a60ae070a84b81565797be570a9c2c543270953ae243938ca7af02dc61986250a2a187a012d3d7004a1b2c3c0893d2b3a53329ebc0252e0204749eb8d3528294f5eb808543023a14fc9bf86f1004a1b2c3c092d1927a250c5ef8b212cad43262f993d6804b5c04392802515424b443788a3f0d961e044a18b21043a24ec574811d0e9e1d4465e819314ca28344cf82a129d62a3c18b822315da0d9c35a83ff2c35009601292d10de25c0408e87510e9e1c9415086cb29d61e0449e894312762f7c5908ae921921a7c08f8af12d5e161c03e820d2cb55abe3be95cb03da01f410b81611936187aa85d2ff21db326ca1050c9a652025c007800d2836002c00c90c9006a00ac1dd8721043a1c7c18b8ab121da201aa75c57f2a1655f43be8e25021e2c5c01b4025a5a21bc4b80811d0ea21d3c39282a10d960094a758a8f133e27645068aa114ca32f451f8193062e088c3c4894312762c845748c8b1b5a0d9c7bb877302060ffcb8254eb823a0a84b80875125a21b2c3c0893d17be1a7c08f871109e2596c10a94ea85f3315c17c8cd2acbf4724517558985762bc2012c5792a16176cabe93470b562634ac48e25021a02e401252d1823a0a8437a96250d9608fcb8087510e9e523496896af05421bd43658781127a2f7c34f82132cb54b4608e857f253e5b04a10849b25a2597ab12c579291a5892b82c68b0d1a341450990cf0b755abe53a8aa1151e11dc2ac8a0d13b2267c54187811ae6250c49d810501fe040c6568b211916597425a96af089e01043248add0fee1acc34687d88fbb1f7452f872714c158deafd963700fd5c0eb7087ccae03237c08e56ffa74e1a7c15d870cadf35be43e456fd88fa11ec98356fb8e9e3d6ab46c47d2d195be6178857f2d8255f459a93851c494c1e18b9306adef1c3415e83e6adeb06bc0dc8140ade71d6c3e64d3daafa3d4c74184871a7934c65328a831a622a3ab78d661153d5bbe23b966116464b8aae8c40f00fa253e2c395d082fb06ac0be894eaddb08549d39254add7158c49756e98a2a1892b73ca5921c63ddab72c9eb077a4ca2b71ccd3241206d4a7756e1a9f25b7e386811f0d3d5b761948ff0adb715bc3268adcadb318fc33e56d7876e223469d498192762ba44a18b21127a088c18b8980adab2804b2889f0ada72bfc62a56d1878e0c3c8604ff18c1a3fc2b67c6b306ba2102b66ca8f2d7a28a2b5fd6bf15155b2e5348a6b148a5b262b19678ad8f297c52d8a5729923372b62c94f001e34f2b61cea109f945a66148311076247ec453926122d15b0633281b9036a5adc3124d318ac634c2b5fca252d7b073c94456bb87625ae618890c0ad6f55f496456b59a4e01fab59c5790c3e53bc2d656b18016003cb5256af954232e4541426189f20982b56cb4b1ca954660309518a9d753ac03355ebabd629d2b55c6650f89252e2c2894aad532a3c5f68a5aad4f19acaaa56a5abc2246ab51c8072d432c6471f569f881e53dc007800b124d5a760858036ad370ebc3d08cbcad331ccc3b1912715b134e669c927cad2f1ddc7f0569587ee38fab49c51101de14e43855691851e186ab47c2e703de08f2b46c47b164d5a2e31687a4ad1313e403f568781de133ab42d2ef0f4951562bc816506525152790c3eb1e4107d614b81f4a087410c5324ef99df25622b41ca1917da28a2b40c0a501b159fe2f492d6acfb0c9c1d5567b85d20e9ab3cc311108159de14383a4a69f4d3c49e5185802203c2433c867230959d657f96738c163d7ab37c3b1084559b652d8311149159a6049808f0d0d598e3b98b270d655946049808d13f211dc25a563d88ee3daaa2ac0df28a934662ca858d01aa3462b18c5790b4d083e1e9820f06420d3ab16c08109f958969d395470c3a13c43ab9208a8430054a10560f8ac2187aaf9c041096d57c65f68a5eabdf2fb452c55eb97da295aaf0cbed112d52162788cd4a2670ca4a429133001557761478afeabb70c3c42155d1865252129f7d3a727dd542e27c950aa9d74e9c2bc951901da53aaae7c08f0122109aae6c00b2191523eadb8f3d291d57268cc87aaab774b2c19095b7874e0e940ae95a0ab53193c3288ad926662012ad2c22304a956861478066ab3724f45ef9332ab3300cc01886b2a6072bfc9f6512f89e2147217ec2fd260533ce0e686868b6714b42d9843708fd0be690485e921bd09a604c8aa0823b09a45568aa3023a0a8467982f90d3e299c0fb838714aa2ae45948ce899e70a848978eb519e54e8e072920899e709a489786f114ee2a8c5548689155a27744d18a110d96295455c893d128624ec4a38c29111a2c8457487f31bc62bd4238847505f2299c67493a306220ec40ec915705ae02946828ad9080233ca897d12f023a4ba6aed91990c5a528a897c26905f254d21c3d59b2b3109a608e82a105f209a434f8387153e1cbc9748a3d14c6576c57183f32b36259c8978a50870f0a8408e869f25d20a8408e82690d3e0be436595db075e0e1cacdc2c3041a46642788298ab330854a97caff0f5553d65718a5896c72b8c5214269abca0be415086cb16c62a7c53194f5154a) (ReplayFast.packedGroup 6 0x38e2ba8c57f0c3e18741a5956aae9f1cbc5575609810a5822ba6ca2914a6476c706574b84760bbc38654dd9b2a537435e4817902e0a842bc974b24121df41a3869eae97205c1509403274d5d26ba487c8ad0f00ec04096869d9357943938aa8902f009440b8ec914c95a960c18de49d931bbc51f82a10d960c0c1119661110a2184565824e902f5d1401286ed102e5a9476457498f8a537c69a56a5804a565c3c584e29d93009437786ed2d4a1e3476456a5804a1bb436586ef0f8a1c949e8959d12123afc11189ff13c628ea40bd745004a1bb440b857f2b2e542c3be85e528e6572c2af9362902f5d14b81874f0ea21c9401282a10dde1bb43659747102e296c5178a5708ee088c483c5590606241c35a4817902e461c5184817893e252c34f820d062e5a944a98b0111063b046478d952daa58bc23b85631cbe205c324868b17ee1704b58cb270d695a96b5296b10b0e5ababa3d49b14b13b26026871514e229fc5458ec90ac611dc3d08fcd12a6255c5808c8f1bbe35042e08687018603d40e0813927f95d1601286ef0d965d14ac59745004a1bbcb88570dae1a29828d0d1a10d5d4f7e9ef8a8b0ee64baaba2c2a12e8154e62bf95972a72572c3be85e528e6157c2ec574386460cf2ba0c69f27120854106829909ee5d04a738e5700fd5d063af96deae7f36546478a790c96426ab60d5970f161f2427187c52d823524178929eae5f4fa44b057299aaa3124af8572392a62fb2b8cca35143e434cb80cc192cc1541e3259506addf1774acb56b783d200e2649c4771925450e8a18a34ab2f15fcacb85d2ac47579c39c838cabd3100c52c55978ba20d2c619557594fe1ce454254dd91063654a6e4817902e1de45908d8129bb320c5aa537394d25bbc51944e38f8a138c3e4509785861a7a271d3851a6900960129097154a138ca6c4c338c3a4dcc31244e3804a425c55282a1023a1b2ca6e823f0de229cc61984e32a264e143ad8d3505d60b943e495e915fe1e8caaac2110589544e2ac8a9f0e4e28244cd955489c755d42714c33804a425ca6e86f114e6156411f8a9f154a1c9c504899b0d96544c6199555951a378423b890f1b2a2db46ef8923096a1c5c15892430d0d544e01294dd0de229cc84b8a63154a0a8454f86cb0ac215fc75a8a8d14a211dc1888dd4aa0b1c5c40154dd804a28f484b8a63154a1b2c8c654c7862241143f98778a31b2a7cb788b232a35425e150802514c62a7c84b869f070e29441d8918d126e28f28c6c69f291a081c57f9421120a0a642c384f12e35425e0128aab2c52009484b85850b0e24141509574a12f047401282a115565c043a787510aea463454f94c7212e58a2a63c11d2d8250528c6d6252c51425e5408a8d0ac6298c1db87a112a6323c5808a0913aa266c3788a73212e11dc22784530b82350471c8eb514a138e604f8563076e1e844a6831101aa21043468e388c1f2bfc30794769a7b4bfcb02861e995f0fb470644cb820603348c64419a0822a32012c025298e0a8420c84cb2e12138c6578aff1a7a544c10696230eb534f601294c70542106426584e3195e2bfc2c2973100c65cd4a828620995f082c34f44cb8832009408e82a10f9a132c3ee85850d3e0834aaa94e708211f76a018afe8997047420c87cd07d615e401294c70afe0a843658781127a24ec4a38c290fe6132c3ee87ab075e5cbc7f396c88fbb161c2c28aff0d3e07dc105951529ce01f4b8c44cb8832047401294c70afe1b2c3e683eb05421bc4b5b84cb2e62051403194df1a29106601294c708325c243ee95970c3d1f7665786f5023a0094a6382a108325c24b9687250d962bfc316862f2e52500c3ee87891efa24f44a1893b128e30a45908ae90fe62de435e97331a7a5c8c34494dcae472ba4b3c8fab0ada0fb4b91573d99d2293a69eca4d0d1234f2b64ca3914761a245198a352d9228b2b94d7092e515c76181971cae7729645218dbb143132be01294c705421b2c378973b0c3e0514af48caeae775adc01257358a7e13f220cc025023a1064b9a5739a4125cde5fc87aaae6b187c3e692132b2f565c3be5733953a598451d57318f561a7c16183e0ae5f3f9c5174caf9d6a32bab90ca8b162628929fec1cf1449432652f8a5714c2471452d4cafae0e0fb4265c781195e250cb83888f16423664a724419804a0a8457f9403004a531c61996b70c5218bc31683770dea0a8408e87cd29be03bc26584190c4a356427e44cb823a1f3400993d709fa128431290c91e3606d49fe81d1099604f2b5bcaff05425232619cc332bd3187c30e950d2d6d30ce08e97211dee18b431795e90dea537c61955e98f8a1e8c57f82112bd15cb631496b289c7161c2c2951509c55cae69a87c8ae534e146195597ab2e1eaab93c2d722d1345e1f68d16ae4b1c9c544572394fa29e4b91957cabd32bfc77b97212bd155f653e89c113ea38fc53c4d3d948e3eac5244c33aafa34f42f18c3302215c8e23e8de2ae435b0477b571f810a004c27981670c495c76b37909d084d5c6e3d5861f2e2f0b0c0c08066a98f0094b8b82a10d3e07dc1c386cb0f12250c430965f12762ba449e8c2919d2531ab2fca5f145e0c0cb2f571993d633a49945717804a1b2c150948d0d3e2bfca1081f70426081c3d5878107c224f40c08c290c3e161c44b8ce911d12d3605082c98846)) (q (ReplayFast.packedGroup 6 0xcf634b86992abe0844103829885930cf401282c91fc954ee432892a85930b24b1180252a760edc49b8bbf146954eebbe8bec85930cf401282c91fcb295c3678ffd2a753ae65308c970d1246c2164d623067a009475c85f90dee0edcb2d8953129a2564580887711062df43f9977f14920fb45848dd91fca0ab47bb8d992ae208a4164577facb65df64a9977b9602165a75cc3b71efa4f448bc87a10ac6254c5808c8f10862fdc89c8689140a3f341f68eb8ae8f220c42186892e65588eb118025177e5d1ab11c33d2c455dc634c86972abe5d4eb0a9719823e1c42b11ca4714f229a423b8a59004a3adc36795958d3207dc5a59507a02e21e275cc3112cb6446475c89530c925d4a19ec025067a5654bb8950714ce296c32594c92621541e01295952ef6009419e95952ee2205cb1186970d322efc22d820d2a0e15842c3930f1202326400b5507aa161df49fb95072e31588e5f683172c455dc6bb8977b8bda5d92bb8d6ad14b1565619e959517a3296c533965b0c962f42acac33d004a0004aca96578bda4dbab11c953129a2e54b11908925422aa2acac87f2b2a1dcc34b844d17ad205e50f8817145521fe53c8a85148e14ce50e83f321d63ffc622433d8a6621fc19e935b86e20b5219ec0252efa296c52c94c9143203fcb2b877b0b0e161444b820d067a1a741b7805b089a28bcbbd858d04461e3c46787c915d24d6ab2bc6752cae542c3be8325112d595e012977d2e925c5c3c7805b2ef521fe2998a43078e296c52c94c9137227b44bf80252efa3df491590871432033416a85ed06e65dec517803d0da20c0c1118255126a216c1f583f507ee2d1c64587cd2e0a21faa27d1170d0d14ce012944f2ede14cc4a0977d2ef6016cbb883732baa595c2b096afa14e400c5ebcbd72cb5595e012977d2cae1df4a8580252d5e5dfc6f2815b2f035dd4195577f804a189427b965b0942254c2668b0111061134bbf56afaa160094b578698aeff3554b175657acae220438a9732aefb332c077853918495dee26a84d72326150c612d4df0f9914cebb7944f004a17b43c797710a661dec2c38585067a2efc040807f00fa3092299c0250cea14ccb8b950b2eda1df4a3983251eaa008c01c807f057e30961db8c24ae2f19d401297732ef65c5c1928de503065de430e577b8c3e189464d85150c7a4e4c0c68351064a5de6a968696aee75c243e694f10d2d5dc61f683b72ee21584bbc85850b0e5dcc7be838904ee5dec3e692650ea25df495a8e0d13d55df6012807d0d321a5c103844d2baa53746aa8c492cb55dee3df870caef33df43d0895312b221dc42187f30d12395466b8a24aee30fb4bb857778efa5dd60f68698aee35dcc7be83b707160514bb8577390e22564b2d57719efa0edc2fc861f0c4a145431e965b02da254c4a6895916022df43f9838907163954a6e8b090ac6210c344868d23360b22bb7d49b2d5a5da61b982d4ad5b0fb4bb4544f804a1f243e290732e920bc420896ad289e5db6a8595caad5b596c34c895312b207dc43b87f32d595dae6678a42a89f161c2c28c6500f9356630f86250a2a13f4a278d58aed329e450e90c32ecf306468f576586e21e62bb1c46d0a921332b80d7012771563653283b1195e28a41b9958caec329945298caf15055d7e9158a18aebb297c53e8a4d2e82288a964c57f0bc24a7c0da81b925921892820d04112c15d6e4219222ad835b0452a4fa5992a3e944af5717aeae0d441a993cb2e2d5d6616180669f7f3efc64a5757816205fc07857558bca4dba58fc30d0eee2c7c1a85745942616eaacad595155e28ac52a9741862248aaacad703062255e4aca57039492205c52956c1a45628aaaeccc4924e5565654794bb1aba28a2abcd65b12a6210c2b18bf2a63f462c84bca2b1c1a295283bd31f1451205e32594b6804b205c01290971a1e009484b88170f9e1e9c1509076a9bb296c53c8e0d143d513e00985872e6a1892977c7cf25de343a84bc817004a1bb41508d2f2b2e1e2c3d387a520ef425c57f4d2f8dde1bb436590771a5d450e80c891f0ee141de37686ef05421b2cba08f0f225e0fe451c8faf060641da897d5e527be1a24a6e8961071941367068a1a9d9b000452f4b49a28e1632565c5631925264689795c8902f009440b8aa105421bbc5658a39149a297c1de904d13212b2e40b8aa10132009440b8acb0dda5b0415097030e9e127c4a5869f041a55e2565c8172e8a293440b8aa314be009437781e6902f009440b86ef2b2a00943768acb2d82205c7be82a1169215e4377877d1d9a475c3c585eb0f920fac8a195d8a3af15e42d385ab274e02cc34f820b0655450ea1f869ea123248c3b84e398d7a2c8c94d4b49902e00943779595004a1bb456596c1102e3df437786cb1d9a38e4ba3897f13da296c4dc8a2f14ae54ec5d3822308a6113c18183c7210e033406a893507d60fd486787cd1a0a22f43928b491e1524d649a92b29c735b0436597471c2a254c58088831d8231645aa96d51f72598470a895311062c048a18a351086163c9988e391a392fae1818a29289e475c6814acb804a1bb4baa96ef102e3df401297550dde1bb415086cb000242448dc8a2f14ae565c11185e514322b2c5f55755804a1bbc37688170d9634baafbd5f709695d4e2da93e8ab23564453256c18afe5b040124e398d16) (q (ReplayFast.packedGroup 6 0x533c6f18af508fa5c9a950c2c9004a4a8452854b981aa421aa4fc1c70cf65d12a1ec64d263f071c34042278e66089c35852a187620c445408a8d0d321a5c0fb844d066621ec5d78d54a25f1cc456c49c393862ae2826d5771505343e4cd89d5153e2a045468a51155a52942b1831107620fcc64a896112be25946478843111a377c1dc868b0d1a555c812903921563e82438c73d0456535219ecce32cb50b2601282c910e234ac0128871067a343cbb85041a93e41345224f97950a4c7c5334d0f8afe17842e985d11866121c2788fe31d5202e40f6832a867b21c40129771004a0b244388d2b067a343c43880250d2e1a6423281f72d263cb4b2b85ed12721c3438887250a7e464c26a803d0002296c517864b060637245ca8ecd0da2216c12b4f2d9f2e3cb443f90a10e5e0fcca1e4f9794b2296ca648a191486192c6594f2d8d3207dc43f8ae321b625849648877191e33a4bb64f118622410219ec8710592009419e8d2b870e1a6219ecd0f10e20094a9a958b2cae0cf2438c0251e2221c42bf85e50ba617447cb959698fb0fcc5718c7d1b3126ee5488aa313ba28445548a770e4e1a24367847713c6156469591a11b2a192432689230c120c0c17d936890e3343c788950b004a21c44dd95e51e5a297c4c989cd140229f454495b929722a745718563062e25844af8965191e22346ef83b90b764ac48128105020631949f3861f028a0e2c1c783b304fe0a0440389fb08f21f7a796cf1110e24d6c0128d0f1e2221c44dd869904265c5c8974f0f86e25cfc16a8a6893770dc45488aa315521c9c34489bb12462b54109935b14ee1b3c23b85590c123cb48d04ad595463c3c3688a4093770dc46ca89e305aa29da438cd0f0bf23df4438968b0bf2343c43895e521b62b8c4b0895f10ee220c44692a1149a0ec456a92b31bb20a9c4dd52a18bf2343c43895e515c6257c44690db1efa542c9508a8b14921a246cc88a7028a583a950cf111a1e17e443890db2bca2b8c4b089670fe63df47f2856325425794571896111065cccbb492ea9fcb220c7be8a472dce5cfc68e8ceb14d203d46fa48719efa2a445428aa314ce268c4ee8a11155242248c58a550d120ec46c496790ef2192432688cf113221c48f98fe507153c46a8582c91e2215fc30f861d2a1a3ec62e98fb10bb149ee236927a9e23343cba08f1114cd5d06687950b21b65d04a7f89670fe65e1c50f92c92eba4ee41d78a3504260dbcbc457879a1e436cba094ff12c2220cba68563062e347cbc38a22af130d3c1ab877b2eae187abb6ca1701fe0ee2ba0ca91154628ac55490890d125d02788ca5b29922864530864b1e22361abaed137143d5d3653c8d1f14395d0618b918fa31e347ab45ca5f14b65324bc4550baa160b2457f80252b1b085434c558b950a54e4533504187e62b8c82092c8aa732a4451596af14a9542e1648aff1a1e00947a395352c2e00047668a43145e53763688d289f2f122c7cb4d0f859200943e78d0f0c5a31b2964d4dd1491497e53c8a47143a3d668748c1926a93c4eb458c6c96c720e40a847399e2629e2164cb63059215fc39c8f590f1e565c77c877ca1a72fb492f90d29f2f5e146194f5996c61ce41b782c9004a1e4c2f08f591f2e4b2455097172b154b2639c82c9004a1e4c2f08f591f2e2d8c1b797109f2f54e41644f598f8a138c3e48d490ea24b2239ccb6305923d6465787390f1e565a657ca832b1a294a39ccf97059200943c985e51eb215fc39c950b0efa1a6465781f703da225c85388e89f2f0b247ac979109c51ce6ba0975d0e7229647cb8a1c9eb30b242bf80250bc2174c2e884870efa1a6405c81ed1eb15d06ba08a84aa73542cba88cc52a715c5e36786d114612d8e5b180252a0f1f443ca5281acc228fa7cbca7f076e0fcc0e78d3896c72d8c16480250f3217942bf97172eda542c3be855f28e64d8a657c57f017a02e45f4928096c70b2401287990bca36dc7cb8caf2a0e5d0439c974d14c91ce6bae97412cb6254c4a6895916022e543f996530e722d8c829927314315d0652a8aaf14ce5d045154caf9f2e0b2401287990bca5e345328a53195e28a2bc6c2c9004a3e5c3cc85e51b6e3df4bc8978d2ebe45e2bc6cf7d076e596c4a9895910ee1fccbc68e54af2315fc012950b0efa1a640f6832b017a02e45f4978f89364d8abc6c33501a652ca7cbca8314b20b2401287990bca28749b08f971135348e2b78d22ae7f1cbc367973eaf17146c34b47f18fe23852bc3d78714492c2e0698b0aaf132984bc3c64b1fbd5e166708696aa0f0cf4a8357838da25dfe1118e411b595df643b97299fea3762a83c6970d32557c87c42c9804a0b24a839729154229d43678a65177e1a6451f81f706065984111888510c2093ab94ca8f14ca5ca4677c3ed039e03fc68f88871106308c44e81272772109c01e8a3f05ea33bab94d35b14513f968438423019a3f92b57c3b106222ea2a83c02505922a0c5298aa12b1a1e645328a8f07da333c51485ed2a0d514636783ed07620c448438e5f01aa19243269623113a108c18082fb15b2201422994511aa9588e58088831aaa113c71f5507951e29945298a7508ee1b3c2ac83b10d3207dca838dd89fcb054417d8f86859300941648a5f14fa2a24b9495f1089a25643f98fe527022adc51c4fe594be293454485632d5d) (ReplayFast.packedGroup 6 0xa76a5b83170539205e40b8a8f20ee2aba40bc817296e158c6884f0fae06295273ac2c90c7e07945238e75150a32544b088831e1e5d32788ca85059218fc64a896115063c3cb564e759cea4bbc5414e75859219ac3348d0f0eb11c0e470844d0e05343e6fc875114f20fb4a4d8d0f062e1bbc1098a691d6e5b5c34e84770d9e22ec7974d0fad5a526c2f68c1083cb079454f8e750d122a94531831115022a342b189d51412266c950863f065a17e468783b10cd219ac7238751058e57ecb039421120a02741f689371e222264439924b2c893c465748c8b246e4acc2dd8229142539d60f28a81151a298c9508a9f06222754504899b0c7e4dca71dc6ef0d2d35765b38cb899274fac8ef4bd7abb6258214ec563108a229c423895f19720a72169c0ff14350a7664a8a7683cb4a8431f85f9053a1dcc3ba82d3139a29f44c98a8914be2f5c1d88c93154656e464a92b712c2257c647888d077216ec1c58389087242ac81c81e51f41324e52f8a7d0c7e1f3cb578a232af241cc51c8a6f076236ac71d890297af0b4c5448a7d0c7e2a845eb8a5e935f1dcc7fc8aae90ff365c9aa42d385a61dcc31f887f1e22296a43fc2d313561a2419689af000221fc54586ef17e71a6408f870c90ff0b4c19680010ee621fc3448bf32b061bbcbb892eb15512fce19680012a721bbc796487f94b229e4542800110fe0fccac18c9314d10b4e33586690d1218fc73a82d30f9e35745f98a61195e4ca26aeca8b195e506a5f9cbf30f9e1a246ae83b12af232bc9f94d5da0e6397cb204bf38f9e2fcc3448caf2d5e2892657c75129f21f1a5f9d6af25690b4e73a866b0cd21a2431f82d314b6357453042d38d1a1a2c34487750bf22fcc4c589c52d520ec44a9894d12b221dc4418b7d0fe6376468e8ceb07da0ab40e691e505a52fce5f98caf17af1dcc196965b17ae44644a980211602323c5c685ba97e71dd47d28fe5058e2fcc3f890b9223226b44b981c7039a497e39091169f4b4ad49158cbc9ceb19ac33487730c7e2964a6787590ea239d454187cf24bd39d63ac875114f20cb4bb78eb714d2589c23b86cf11c232b4256844d2bf6581c582429da5420a745448a7d0ac6297c31f8e751f4a2a8a73aca890cd619a404b82c714be29f42b1863f2aee2a843e796af144641ccabc8a6f1cea28e292fc7c72ba61e9273ad2b70622158cb3c88ff298e23dc439847307e2406c73a89fa97a3337c51549bb9a8e28aa3acc00b001e497a14ed2a10c7e0a743ac8a5b299226ec5e88f1194ce1cbc4f6897f061e0fe46e489611106323c91b836306ca16ec11582292c352f46532863f0f9e296c83995792d8e295c51788e108ee58ca4ddca59299218fc6598a188eb34a845e883110c7e0cb43ac80011e22560c4dd8a6b13f22a444c589c50d9e15643978c951f4a0ec4697896112c625942b3977110ee36547388ddf27be1ac438b82b1204a4984bc449bb9e2204642b18fa5137634bcbb855838bda011c37985370cf206ec0d88ccc9e230cb4a9c872f1e211d669508bd1053a18fc33587592b062a3c3e783b12af257faac1c3b10ac632bc3e790732af25c5ca2884771d261c9439387c72b064fcaa28c937146132be196899f141a32bc4ec82d528a229d2b20c00b001e00344764759a5422f4431f832d0eb20fb496455958ee239ac88b4759862242c43ac89e1135a4dce1f68d888eb30ec43ac4fe5951e5abc5144bd18c7e0cb45e88a8507e6325443f896112ce1fcc7f24bd1853a2a0c53c87cf17a241cc9b9957986e63bd292fc00d124d3ae63938a7e97a30cb41f6925e853b0cb414e8a5b29920c3c75c8bd11abb296431f8ba71aba2864376832d20e60b543de837321890a7631f95952af25e54b20895312ae220c6ef8dab14d60b541b9829caf2b158cabb559594f25dbc534847714d21b3c75b949b0dde5652bc9c013002a0caaa5bd4b7152155e6188832d2af15e462b6847b11fd5e369ac86ab0b8147968f287de85a720f4435903905a55e2640191e50fb15e1e1f88d98aebb0ad46ec574581aa163a950c2c914c60cb495057058ee65c12721c6d31c851976008865c96170c3c58557398fba5ce2984c3292611569e31495a6a487023c921540d8dbe50326e2c4951b89546e368951aae8315943024cc79a1a331ab93c7492376310c3e2866f29f201e2a44c365020a040ca445169806245a2b76c1cd23cd527e047949e82ef3ed40bb493199ba24c2abec9872af93a369e08e8c93031b544c056878af25bb2899c16522652e360198b8cab1f008cb4353af8622563a32ed3af02d5102632e8408ad6b084c1224bbb88fa2eea6e3c53f1b8d273e19089ceab4f569cb0752438036490aa41c2d529054e7e111939ea0cf1b5c83342278d1a089a242d51509094a8e03292a2aadb1694ab656938afa16a2a80c3272a0152063449480ad1700549a1537f8cca4dfa68ec30f1a393fee6638ffa9df31dec77c56578ea25ad2764c6a31d913d867b092feac6315dc93854618b625182996c5792659436e1be90daac1f18a4b1853dd86464f729e9c1ab27a54ae619092b8a58306ac96052ad88824ab2ac5c80510062b6411387d8aaef0c448d88e14aaaf143c22a51d987e2071c8ec4ff7957224f46148ff6aa1b023c0488428aa171e144a387f312862c8449e83b1138227d44c38a7d14fe))))) (q (q (q (ReplayFast.packedGroup 6 0x47927f2c64b296d38eeac18fe513d226d471d86d10d9e28b45229769142e40060e78c8f110620c42b180ff1a8e170494581270c9a1a9402283692a7e1fda71dcb011aaa11346a0897b13d2365464796231c7628b41819001148a11dc65c8f3b0d6a1924326809f141540065168c510dda088c800824e937f11dc4df51e58fb222a4aab4e3b960235542268e3a9fcb1dfc0f293df1062560c8f28fe50da21b3c51f8a752ed257fa7f2ca0d133e220caf68a3f1fca088c0819358abdb28344cf8d95191e3b0441885632bfe5da453a95ed2cba11dc79d86492c465ac28f2d583078e21dc5808d55089a479436590011bb147965808b090ac6323c89c8d5518b23654760871f2c46595c23b965123c9595e7858fa6ac4711ec21986aea3cb323c2b185bb0c9217040d28b01161244e45fb8d95061e2b74b1191e50d6d3f966ca821d1106088c91b86b525660fd45094c93861e324c7f256458cd658ce20787c8abff28a406996ccab071dfc0f28a7d2bfe2584b198d332b0557feaff877f03ca29f4b19c72f2b07560c542561d8106366aaffc77f03ca29f4ac18a851106291caff9611a1c64db2affc77f03ca29f4ac18a852e7e29a4bb48a1d039e192c61ecc3d0d01574e1e39728ab074f7c541871514fe48f4b7d91f526de1d620e5c1cb0d0155de27894851e52005aa9cc3f929fd33ce6798804a29f36ec8a79064a96f16ec23e847b27d70c3c1fc9488a7bf1f3c75d4a0f839e50f488b80d1141e35029d0c3eb27414dce4f592a1881e4dba91ed2a10652059491e536f82c637c4977c0830cd618e4ae852eb8de64dba31cc4f90c714a863a882952cae13e438951f5881a5a7a8f2c3f52e09463e4418c8f246e4acc1b2961d0b7546363d987251a4d3f96187975a9f0b020c0b1861f0c4a14547b18c9b0c7a0eac0c691331f0a13f400a829a9f0b13e414b807c9ebb0414b0d45978dde2efa14ecba50b2d079614e8a6303ca2a3455694a5153e2a042b18bbb192a25844418c8f0b7611ec1f98a9f1412266c8f24acb842626466328d0e83cb0a740f28a51153e2a344c88689154a2b2c796c3871a563c46150869e95972a7c5318a81155639d45f6863f12a6009458088831aaa5bc42268ab7956e28f24c8c29d03ca29445408acb13222aaa787cbdd2e2934be57f861e93232a342b18a63153e27545048d2f0d960094150863f1c8e0b1c7f28a3d0de229cc4eb87dd2a2626445524d2f94c60c5c54685631a562a947878a3d1a5e463c5134f0f953e1b448c64d2f953e08fc109836d18ca343c0238a730d9e544a687c27504e20b8411e4caf839e347c689928897bb182cb088afe95970a745408a6317da254c18b8418902f1b4451f429d859218fc0f2829d0ee6205c4e68a7d132628045448a5f149a2b2c5518c9512c225944b38883191e377c3f983b90b764ac4812843902062f7451c92e104921f7c1d98806974f40e460b4acb949a18fc334866b012e0b1c9778a01139a2a84af8895312ae2c046478ddf1a824194812943d0cfa1a0404f8551039e3e1240bc29d0ee607945658a5b102e290a565c29d0d121dd43b982c90c7e07946578d0f159634bc6958aa91eba25845ee974695970b2431f8f11174e436c3ba87731cea267c50689d9155e2b2c8214d0f859229540008a4f1a5e5dc4ac18f2c995f0b2431f86690cd632bc97782c90cd619a431f8d0f151e5aa41db895712b224dc6ef87f3146a36ac9b0836f1ece29ac2f68a1e9a1f343c3b98e751ff228a49ad95ed14ea238447284770ab21b3c6568d81095a59842268eb5147d39d6346868b0ee60edc3d0895312ae2c046478ddf1aaa2fdc6a08cb92272419433e809f23ea3e9a687c7591a1e2a0a657c68912f627a45248a47149e27ac1638e7514a61f3c6574e758d1a1dcc1db87a112a6255c5808c8f1bbe350483285bb287a027c5094ba7a96e2a3a565cbbb2e5d0a76164863f03ca0a7453e8a8914be158c5658fbf15452b2e53e8a5f059218fc5448a4d1a224bbc550429d83ca0a7452194c914b6205e164863f174e35fc9ad8a18853b079473a8acb059218fc14e8a49152232544b088832cc22f7451a429d9e1e07941648e751596205c2b1829d21b618fc6978d2b15aa32545dd896112ca220c6478ddf077216ec7da885f08f6479618b9488a0ef367c64a4f0f83ca0b2473a8acb102e2f766978bbe902f158c31f8a551efa2f7214ecacb059218fc3e88f0f102e0a741b8879d8bda1bb43ce4acb85922b2c31f86690cd61f3c83b968514913c761b78f1ca0ef5a1483b50b9964e2bd283bc56313d226d44f582c71fca28b47fc9579142d3fe66a38d971a3d2b2e164866b0cd218fc5654ee5974a2f7c4538d8b163d34462b18bed12a6255c5808c8f1086377c5fb8d551a8244e45a2831f063a409434087d9039e206c06b4acb95962a3c50689d914a632f42b182c71fca28fc68895ed14ea23844728c8f08ee15643678cad1b0223ec74984b50d0a347c3988041038e3b927f2c6d1060659844428887110621845908847113a2da44988cf11dc9344654786f3182217b46778a2895972b2c6888a6b2d523e966ee8daa9a23158c18b884111fe253423b95ea959734445658f2fa30e28d2688cacb14925aa460889590bda1fcc9b08a1e9597158c18b8841129a2fb214ed0db053a2a3c5578acb14e9) (ReplayFast.packedGroup 6 0x357c20796fb2835357e91e926526de506a141c6a714922a2454882830e5e2a3c6b18c9685071a9c5488a7914922a244e289f913161dfc0f2837d19be0fe41878d5f15161a2493e896112be259c43b888320be244c92d87f31fc24acc925822b04521f7c43588070506415a6afcd5f1d761e8c7e5caff051e3d7cabd8e038c260ea26afc7ab04c255dc9e049178d9e4942353c6a70efe0794ac18a4d122e4f7c55080991a6748f44e3840f2df6025a4e3d23d24ca4dbc04b49178efe079455189c7122e380c55049178e4a5794385870d09e20a3c48b49c79546192c95b8a01139a264c2b18d3307f20c3c4b0896512ce2c0443b8883191e377c3f9923725660d942dd92b12496040c40389c7044a1f7c2168d54938f264c4e691170cf920661898fa68ed3158c187923710820cd4409868b0d1a4542353c77f03ca1da466f95831abe1a9c3bf81e50e4a1c9c40c8a4f247a271c3349082938f48f43e6840f1eb627aa40cc7310e661c941e392231602220c64788190126023ca86912b0d0d20662b19139246e355418783c7210e033400e94b9102622b440c863f0f9a0fac95982290e42424a40cce5f102f2d14aab46a793b228344cf8a530e4a158c39387330e620c3c40b8883191e48dc9f488430d4e5c1408185c0902f294c5538fcb145248f44ec8a0d133e227447d943d10261fec4e38817147e206431f87cd081e3f96b7d8cbc903350f472f92b70cfa20645f7c3c3222d271e4a98fcb061e158c11f8bef138e010423b86cf0ab218fc25a87cd117622e41f588a715d21a2ca4449c792a623ec11f8bef0d9e156423b8cb90d0a23840e38cad138e204a7e5c0ff199e47f48a74d5fab061dfc0f2876919be357a701c64b1c05357e2b187330e621cbcba78a551346277450883c71abe2c0443b88832e8a3554584844d1bb248dc0fb8ad90d3a1bb43778a7714824cc422788bc9abf0f1c50889dd134623eca1e8ad9061e1c8438f94b91009337e9ef87251d92337c385870d2abe0a3c14b8b0499bf4f7c37686990d2e116c2328fcb122f4f04a974811a3120a6a3b4c77f03ca20449ef876914a645e491e96fb26e51da63bf81e510224f7c3b48d5f12a6248c48b8cdf192e4f7c4868a3e922f1dfc0f2881127be1da46af89532b06245c66fcc97102d245e4a98c97133e28fc50689d9122d2ea61ba8794922f0c3c491889d0ac60c0c3b889171752206248bc557061e0f0c1e2880b122e2dcc39148198aa2155c1818cf1061e52e421183f5101e206488b4a0f9112445a408cd5f12c220443b48d5f12c2248c50784a32e2e1564699877106062902507cd5f12c2254c5078cde993f325c5574a0f8ed2357c4b095830efe07946998a410da225846998a41060627744d18a77124623ec44e8771193e28ac0e78889269a283a64fc92306061dc444e8cf10dda046434b844d08ca4f043d58aff193e0a8c33d8889085238ee1e29116993f248c18187710aae44ec11192b71aaa233c46a8b4715d22184a9f8f0b26b242340fe48199cd6327c0fe47699abe258449188fb0efe07943b489e9136a25ec40c8a4510224f7c52986cf0ab21a1ca1e8dab0e3e073493948198ed225ec4da95831abe23ec44e877f03ca20649ef976914a6285c0e7868711121c84507488987ea0bec21348198ed2357c4b088119a6629523b4c8190d9e1da23b5c3c70d321a5c22681f7111235523b4c8192b06357c4a988fb113a1dfc0f28e3b17de4f7c3bf830f0d4a42c44d689e114520f1ca5c943d0ed21dac390871f0cfa108c4028649102138ee40c8d5f12c2560c7f28e3b0d4b073c069856301fe4a248a7882d15d2322c35285c09fcb357c4b08fe48d4b1a942dc93589033560c6af8923113a206423b86ef0efe45ac46788d5168e322c80c8cad2a7e1ad477586492ca2217c593516b88ee158c5fb974522d6243c4888b6d108e3604b288029227232e491b92738c923b4a8b5c4772a7e1ad48b58cb91dd619241af95cf164d3b4e2ac8ed299bf325c66f516b91c240062ac901690331dfc0f295831abe23ec4a9896110322fbc7f2cd332b3d3b4e88f877099bf2abca5d8dc897df4f7cbb48c9714e9206611f856317de38ec06981cf19be233c46c8b47191620dc43e953f227220646dd812901f201143fb87d90d1a0c4c35881d91b5d337e66f8e3b9a6628aa5f7d3df17de237447088e5174a2c8441b95ff24e626b471d4befa7be2fbc46c88371da52fbe9ef8bef121e308c769cc972bfd2fbe9ef8563227254fc71d9273039e2fbcaff8a0d1da6555c416830f01fe22a4574917e9c7754fc5fb8a290e3e35547858b091f4d357e64795830ac638ec7f28a550c960ee466e85bb01ea291423686ed1abe1b448008a2c9abf3654441916b145a564c1118d5ea2d7158c647864b19ba291437685bb08da0ee407a9001abda5db27f2d16b0da2560c71d8c8f11062c042b18bf7200229044f28fe4a003560c8b586cf1c7652dc80055ed86e6011c2f68ccd22de13546cd8465010a03baa5bc563061e52dcacfd76914ed4006ac1916b0d9e1b4471d8563191e44e418794b71422400451554b7991e220c32591df0d4a16ea8b5cd952a7e560c6478ec116022fdca5b847719723cecb28916b0d6954fe23d959e83fb1fdc401804303fa095aa5bcd951e16158c647913916022fdc2c68b092c46)) (q (ReplayFast.packedGroup 6 0x4b0b8ecd2a3628ba1f1c6630d323aa4b3281ed042e182c1f156b1a9ba0e54b3a96af985a54d47968ad4ad3f0dc48895675872a5374164863f1d2d57a653e95e92dcd59460c587aaa9bb0e5414194dd0bc23044b248f970de60b2431f92210fa2594464a5671909607fab28c6992a5e07dc3d583af1efa25844b388770fe60ccc5219137142d59263799754a9bb0e54164863f2c92012cb28965729b9599e6ef9524acaf1bbc1b78acaa9bb3e5c64a89670fe6537450e8a4714b2073c67554dd992a259c3f989651bbe258427396572a4a5374820d04114ad595e43b8f7d1432285c4b989e1135a28941f68da30762492c7f087170452417cbc456518dde5dc2b24c2832c471794affc3731ecd576667a8a46ab8f490c342558592fe26e45178a190da20c0c9dc81cf03961dc49a683fd222d3ec60008d2994ae24345174c7980ba0afa273d5b9144629347068a5e87c70b0c3d54395850615fc27383950fa231e42f2956507c6355c6944f0dae2e28e436e8a6e9a530dd43ca86cb1e1a29f453f8a331a52291a786cf0d22f2571caec94b29e1b2a9c5298aa11a5228fa1f1c4e7072a0a0c63c85e10fa23bd41b783e30c7e56121f1c3950fa20a0c2738c790bc23bd41b785e52ea2326c7b18f0d0022253c1f1861a9e1b5d44377857f1e1a3ec4312815d2bdb5e2c0334f0d813604443be808303723c32ac3c29b07515616ab28c9512be25945ef8ddf2b8e4402abbc09b1dbf189476f861eaa5b0c3cb604c7989ce0e543e882830afe1e4c36586ef2aca54b431f8c78aa5b0a0c3c982a10dda15fc2e885d31f960d2c64d86250136309c3be8327160954969fe8fcd0d0953760e78559187547569fe8fcd0d0d151e30e85470c5a156a746d58513cd388e3d5851d2781337e10886a098771a1461d8f08981b034c90f49418a7618921cac4e7050615fc3be830d064e0ca41ca8a7d150a249caba83f91b42438c3779576872b0a0c2bf877d06520c9c186861509ce30344a085e50bc2337c71196710c7e3aec1cc878b15fe183434c8b2d03ee0fac7468a551546290453b8a2b2e2e0e52746d1d52bda2594b8b8ddf1b5629ba711c329064e23cc95c88cd120253744714cdf8bc215fcba8862d1d1a1e9c3c586972a5a11ac312843f2ad5250660682830afe1df41948327061a185427389db2a4a18fcb388e2315fe18345968cdf07d60b8cac3837503ee25043cc86cb2bda29545518a4114ee0e5451555eda3aa25844b28d951bbe36ac4ff8a6e99bf0a0c2bf877d064e0ca471189db19be1bb477d4e238afe1df419483270732276a66fcc0d009a0a0c2bf877d06520c9c4ed86152a4a59c431f830d09ce18b43178aff1d1a183407991a7050e0ea409d83eb01ea185471191d51546290453b8cdf2e2e0d94486959f9ce222121ccc3992b071eacabdc4ed278154962bf89db0ba2174ca5b843f088a043434b861d0c4a18b43178e8d1e3607443d3878d29053036141857f0efa1bbca9285e50bc23034abbd52f2a8b1a5c3d5845f278154be7a38afe981b012c3778329064e0c3434c92b90072240403f88e704220fe415f906d15fe1e3c60655258dde15fc3be8329064e3d9c4ed8373296e199c08885d5297b10fc34b54b78afe17442e9844527d3026c31244e7850615fc6ab84e69f9715fc2e8834b0c3909ce17282729bef17845e7c6f30f252cf62bf83270652276c13096751c0d139e141857f0efa0c347e587d109ce29f45238a83150a1cbc1e383f91b421ed48718b3d2af22872273c4e71f961f44141857f0efa0c346fb93e92d822f3c63dca4d296e28b25e7cc7b179e52de3978223296b0fe46d053e98afe1df419483270bca1e4c4ed82a1271137de2738fcb0fa20a0c2bf877d061a55e491085e12d8237dc5e78a4c9bef37dc8508a45142e0fe42ac8e01839e1ed461d86869bef0fe43978e0089cf3f2c141857f0efa0ca419384e7123613e46fb863d02ba2fa4b324fcb89ce4f047e587aaa7cf380c7af4da19b421ed28a3d14715e54a661878faca0af0c3c7ef44e7a90a13c427395152cc91e7679e92ef28350a0e3ce877f03ca4a64141861520ad4dce10994bca5331e7454882830b2e28d41fc8a89044653fc39786d112c2220c6ca8dfd9bfa0d8a939cb15299623ca928c31b0fbd4756af287baa11b04148324b0d8ac62c3279ed23d001a53dc9b74f1186420f5cb6996911e7a01fc788502da9ce3c4603e841698eb19acae8479d8efe0794141879d18ea1854190877d2a8a0834788869898eb1854190923d1a661df498c85970ac2161c11d90872a2a01f4466902d0da20c0c11186ed054223b48cf92b522d613c434f8c750e15421e190820d03e940b6190877d0b0e165c98c88cd124e1b441818223205a3fd4127502d853a217263ac72503ee2434a9d824e8feb158c6bf479da10e1dfc0f282830c2a559479285630f3a1f443258c9512c2323c6ca8c7506de1fd46a396492a36285263ad02d0f291e763e883710f3a52d4ab2864b0e2a31d2843c2830efe07941909087211945ae1b8915089cf13c4b0a96651bee4a64273862502ca599a8a8c32125964b341a8821501ce019a846c77d263215842c393e7124e240464e864b1c9a4754987508786420834a9246158c2a420e34f86a784061a62141c77f03ca1a9c14193df20af2a3c9e88d63a47a) (q (ReplayFast.packedGroup 6 0x20c3ae953d0d86111411b952f21c10e66141877d279a0b24bca83991d7619e43c58b3c87330a0c16493cd18d6558433c943b1b8a53f41cc8b2d07522bfcba393c087334f343068398ae8f13b431151b7a63a0b2414197470ef616142bf86172f2e5e6404181bd075a37c40f7875d236d5e660068291075a4ea417886e709323aaabcbd74705061b8498457478b3a0a0c370931d05920a0c3e8877d065200e4bca86672e8e122422d894b2a795e5633c943b1919204640883ac85c30b9417086c2a9530b9c17586c2a63b0b241418087295215042a286c10dd24c74901877ca63b021c042877b2a2a185c98e56e9952229549aa8a2aaad73e64bb652398dc20a0a5e8ca8517a22a42816c72914e1183e0b2860f162934567b18d1507d3018c1f44f85a4721ed26b3cc9b0c7a0a6c0c7861a8fd70a2c1d542c98fd652c4164460fadd2359a164c2830dc21fac1648327002a183c14193a90fa23e142bf8793205a5e54a9e86c3093212e40f4869ca5573f9c520502d85064ea40b18083064e0a5c1d592ab0e221f44141857f09e24b2c3ca8793002a0044bb9907306ea2cdc1188207098209ba7c2cd571f090b2614186e10c1e1fac14193a9059254f481693098b0a161c01c502d82c60a0c6ab956b0c4a111498442c982c60b2403e858720594ea66468077166a1b0a816c2831aae187c3128f630a2a13e431e8039031a0ca4a5b91328c1f0a0c37087eb050640b4193877d0c1e5e54361807702c64ea2bcac2f10eb94ea614187eb205a0c9c3be860f03de0eac9e0862d1e85183e9c5860f0f5540b69e693a90b0a40b29d4d3cd2f2a1df41cf86252f2e31ac22293a905e20bb43645797873a381c386807d247d5e5601c85850efa0e7c3128e07088a54f2bc5c1132edf07540df4039807200ec362570389262b7ab3dca6b1b0e29c2773cee700cd56ee007800d2a5955ce1818934aa7b1b1436082ef0eb9523e37482330d8950dea1b961ea7cf1224b4553a98eba547a98bc72914fd4b4e361823503de54f49d44ecd8d92587c0f7953c9c972c5430e95730076008c288c51109a1380e31693c115fe0a3c9f34b2f8c96392a1cdcb2f0ef6523c27887ab07361882597c77d165e1eaa646c6c5186e1b023fec6e909322cdcb8147eb85061b843f5857f0b3a1df4194952d28761b143608ecd2d1608cc29f84f90eb91fae14186e11c061f444a787fd010e5db4bbc87eb1f3259ea3f5c2830dc21e545b785f12ede0dc4abc8f630fd51ff614186e11c061f443ca894f2e8e41cc3fe837506421df42c28c8d1dce56ea646c6e10d32083463547fd9c061f44141894f2e8e41cc3708f1d0ffa3d8c64686990d2e081c22d8c6a991b253c6468d4f262e01fc244845b12951ff64a782830dc24b4c7a18163262e1ff4119859d0c3a1b14222807ea5a7253c64692ff262e4b4c03f574785061b845b785f12af25dcc34b845f2e8d5dce24c972f0d31380e14186e11c065db4bbc80872e2e5dccbb757798a7e14ec36057738c5a4f043f5576f962a18742c296b70d315db636185430d895c5ea34952f2a2a2c5430e84f72ef1380e14186e12e2e5d6cbb686151c055db6370973f15fe1a5c308845b26121df2701cebb0d325cfc3d189391c061c42badd52f2e7f1eac34b846527815c5e14186e12e2e5cfc14186e10c5a5d4634b974788d6548cb45573f962a1a6434b95452a465cbeb5b86c49e8718847a18d14ae2f0a0c37094692a5e2c54aa29703893200e436256d38a7e167431281652e155b1e207840d07d627ac04b8cbd2d8e57326cecaa1155e28fc55395a31b3a546ab63c3c70606088c49a56c195422abc5298a3f2e9e0c3c1118da08ffb020c04394e7040e1ff2b58c00f001a002ca0f52d3864e4b4c69356af996a59ee242845b0101314e1948c52aceb0fe4187961784461cbc6d04f19857e08f41038f19255609d2af8cb1505220a1ca65807ea62f32f4a0d875928564c5c95a55e990e637629d8caa9276229529efc065160940ee18792249ea740ec1d64c8d8592058c4a78df100f90b2604180850c710a0e141857f072a199416493df0bc23d4c2e9848b090e32343e7936f1c4a10344a7859d2a595616bab8354a6df021458d840f26de5c22ab5c0851f094f7eac28283072a199416493df2ea2326cab54be98afe1df4932839f17d1561614183950cca0b242bf859d27be1bbcbaa83e300965614af48087047a0afc3c796ab0a7e150c76655e98cca15fc94f840d1dee1f2461b82e525cd56162ce808525de5dca19cc0d3067155d6aba8a7caaef265c4e88a0515ed55ae2bf859d0efa0c8410b869905422c12a96c03b006e1762a6ed5f115414a069408a64a96f59ec1d54fb18ba6174408584870b3a276a780c9db02223c02746d7551d193b362bf956b0c493a36a968a5489cf15fc2e885d3296e122cabb43e38afe17442e9834b27d10e56a6e83952d5e53741f1804905060e5416486670cc618fc64a896112c625944b388831ce2377c3f984e71d9a59d42f086ed0f261f446958fb108065ccc269846d1d1a1b4450a8517839e1a143b7842689a71354269851701dd3ec63979329058e5612766d5b914724ee451144e7abd20dd42738db72e2e1cbc7d843e3a9ba0e54b5883e326b654d21f1c395059218fc64a89611b2a5ac4a6e82830dda4d6c83987d107c6) (ReplayFast.packedGroup 6 0x271e3b9906685c7022401285792a22271c171877d2cce32aa171c0890f86009402589c705c61f34a888579186e49943a8960b0ef930de02580250af245e41e38c37010e14fc30e8eaf274e004464b8211047a256413787f305ea340ca594c37804a15e41398c370eb635643c782e529de09bca6885a885c70b8c0da8cab9e8e551a171d4df0af2104403b8cab05c61e3c13782112a8e4e9ca9449c7aa221f0c04480250f9e15e44e395d52a1e0dd41e387990efa43143a8874f2a625be4b33c1612f0154c6ae689372651544602585792cae19d44e3950f13125444932849f12a223348c38896aa2326242bc867529be127c4a89530aa1f271cb8686892e1e599a96ac013002a0cac709427398f230dc1394caba9be104403b8caa81131f0c3e786690cd61ef404492d5157617ac52995ff2b214b5655d85eb0af24b543be896f0b52037cafd832aa5cf037c2d552d58bd657fcb884abb8bd60dc455d921984061e62044c5790f861f3c31f86650f7a4b544b790ff011229945148a8f14ea073c68f855924321a12044c7c30cca15e431f87bd25aa25bc87f950f0f8615e4334866b0f7a4b544b790ff00961df41868afd076e57ec386827701120fb41c48b7d11324d8412492b511ce285417380b32d261bbc973550f94b6297c52b979d14314b5633486650c7e1f0c3e792d50dde2af4a8887c30cca1f3c31f86692e8e3df4a8791790e2a0fb45128a8b27fa03fc9be5747a5aa44fca93c04b2cad4b5602497470af2179c37690ff25aa189c077513f8bce3042613d76726c1271e5118a391512297cbb393808f871f0ca939749179e309cb228ebb247a5e7c3e487c724ca271c31f86650e4a4ad4b2081cf28361b3c2ac913f11f61a12bcfcc270af2167491e96452a4e5d245e783eb2f3e1f149f787250e9e083c04b800b256a5904007929f13d6005c07f86cf26aa22144438b21108e3ceabcfc63f0cca19a404b92b528365904bcec1cf08ee15647b58e0b0d091f0e61385790f861f243e280250ea21e4c20881b52df3187c2cf86968f875be468695272e922f3c613863f0cd219ac3e187c70e4a1d449948cbd012e4ad4a0d964126c21b3c89f889c8f8719ac61387c31ab610427acca651452294c7ac8a8ead8f0dbc77a5527984e549cb228ebb247a5e74bd086cb2d8e1f243e39265138e18fc33287252b9a357c1818b6b2c82450e23b855922855b1ebce8c272a4e3aecbcf87c50e9e5b1abcfc6692d8d5e762bc8d572a4f3434613979d2a4e5e840128c270f865e7abd0c7930f2a17ac1ba579f8af25e7c2f5879305425bfc2d3579f86ea1e5415096e0aa4f3434b7c8c272a4e5e72b7cce2d0cca1f142ee96f92b2d5e763e487c724ca19ac3a88cbd012e57348c39328aa4f15e461386752f3e179c3c980250cd61f0c20882e92f3a169c2d48ad12a4d5e7ea6f8579184e19d424f8951131254c6ae59530af3b182c3875799861e4df2b33ca5b145e295c48e8a18984f15e461386690f921f1429f8e052ccd5d262f591ce841f0dbc1075667984e19a4ba44c27984e1d6c3e2866b001e002c00688f329173434a45537d86ca3064a1c491d923a1ddc8cf50c3962630648614c2781064df43e287c72d56103403b8d0d2f3217ac8e78c272cce3df4aea80c32b225e6e1e39224af3318fc1f5840d05c634345b595112a1e5d1c02586ef2cae09bc8bc83b703ee2d2c614889b158e52ca9bec2f10f9219949be85eb2cce037c3c985790efa41cc2bc849f0542169c3058fd1162e01fab33c7930af2080c2d5537d85d60b940418c3705e215e4b33877d26fa179c3c98797040651041a085aaa6fb020c1788c3705ca0bacb3387c90cca127c2bc877d1a1a1f24332979926fa0c9c03f86ef19454df602586ef2cae4df419557998c7e15e4ba38321064e01fc7e884610c32182c2d69797a55e0ea2b33cc532ccd2f3e2f38bceaf1715e42649208accf34343e486650c7e2dac025978b0dde09bcb2b950f2a2207dc8bc8b4b10f61c54b33578b96d634343e486650c7e5d1ea87970f2a215606005800d2b012dae3768b6aab0f247423b877319f926fe36889be923b11dc11180ff123a4b8aab5c74d0a99558624c8c8ca79b1a6434b821700ca11aa98eca570dba28ba969d779088a323268ac74d0e2531ae312861d03065c7a4a7c283059231ac042866b081e058cb2294750f9e253c63a8015064e1df41d383ad0afe34540f783d52f1646d424c86e10d8931d60b1840f0cd6020c0428c7510221614190861f1a2a326cac351b7801655fa635c2830dc231aa766c015001a12643aa8eaa98d70b24635866905063d8c766800b081a52a462951b586e225a27b1c327001a53dc3aa92d29d9b0b246358669050600e4a5e8c8c9acf1d5403f84890d8131ae16482831b8a359c3708c6a9acf0a0c1648dc50022161c0b28b15001618943a984f709d223046b34dc5881a4aa2635c28318d655ac0064beb947e2fac53a4c6b85920a0c601c03918064ea4954800e98071d4c24986c0967b2bfc7b149a9810601f41948810873315042a286c085930b24141931d279a0e6400a83270efa3aa430b9799010606f46f8875d25a646d47664399a79a0b241cc85850afe26a21ccc283236e4f3498e82c90732058c0de807d18061b8459e4c039c06300a59ed1b7263a0e6414193cd00fa)))) (q (q (ReplayFast.packedGroup 6 0x199430f861d0112371458a81631d4254b4894800d0ea6237a4a0c94112de3b8c4a08b4d12de51d47b087490af22b94b71849904061b024b7c9410af21df43a486690cd625bc75f8afd0932587c10180b324113b8e3a487c501123a0a6f2cee32521250692785790efa250488d8b4d011246dc932861d0c4a18ac05e8de50d2e0214230952323a6480c3625265aef25e12927c94122362d3404485790c521874927977919c1474e9ba807c9283446c5a680890af21b943be820323a618ac313862912821d4c9d385790efa1a7cb43820b1ab202f41954941811246dc2bc87cd23ae480cb628de512821b228e9c2030af21df488d8b4d0112187c05e96b3162e474c03e524f8af2187c92a96b302ae5cc290ac5790c3a021c0418ce12d65475e04281b51dbe189400a8445242946de3aa88dea237446c75f454d8eaa153275fc69708c23afa744ce890491464e1248a30a2370224334866b1d9a18fc5a686cb232618a48eb91b7011218fc36591930c522d34334866b1d9a15e43be91d700fe0c94880d10114e62aac531911b14a144063c4893d128a2f7c6ef95c32201475e23094db23ae1e0449e8bdf2b865a1c34f51d79b8629d28c9c6690cd63b348eb80cf001623cc8c986690cd61ef4a4551d78eaa19a43358ecd169a02242bc877d249e12648eb961ea49f15e48e951d7816602f4bc551d38026118492a832a969b2d343a4923d23263d6ca3a840f00f1464e334866b00f1419e0728d329d5b1034b6e807e969b2d34044857920ce37142ce86e50efa0ca4756862911be1d4caa191918af21df4190859d08c2003c207816328f93ab62bc877d06523714044861f1d5a058c1cf800f0f921f54894c77d218b0c9c16f50678af219a43358ecd0efa0ca483380cf05be55fa833c5790efa0ca4044866b0cd23b344eb840d189a01fc74184610faa40ee3d5957b1c453f96ae384b49d0718a43ea4b4d8af21a5c4c2c4610b3a1df419480388c7308cca2c40898c72396404447c3951e28fc5328b4d145118e604485790f86199459f93e3092e125431c87fd0e921df4a3a80b923661054afd47fd986613f476f80631d0518e6044866527c6125424b85dd0af2167431c860f13b51f0e04485790f861d2431c89850cd219ac3fe80792a4653f438649858e9251d44738f6109324a4436094e305da547a3fec7c30c7202242bc877d0e9219a4335896f1d9a01e42d6951d01665a2231cc0890af21df43a4859d247a0ca4b7d8985019e18e23e1c0890af21b843be87c30d2e118475f88e71dbe548cab080bd0d8a020c3fe92029d7f19a433595609ac702cc19547c38af202243be86e10b3a0ca43e14d5f839a1092699c321295a0f4c15d83aa987311143604b4f87da2d36bb393b891cf1d4c61241158af2004c19481652ba2045458a85a1018121b667792da8f87328c01c44e79b5628c2171d19309a5033e334866b001d02263e187cf0af20224067886d05c619942ee93e308da139c5508aa70e4e29d41f186cf1bc63654491890d2bfe28fa171c7c30f9e0224067886d1fb20b8a436c579247a16745a68fe485c71f0c3e780cf14ea156455086cf151e11dcad68aa7121e365438b87190d121c9c6ef89232342243412ad2430d0d033e04487c30f9e15e406786650bba2cfc9b7825505c6139e7d884e685c702240678665167e1f0c3e7936f04aa17742bc83e3157651542ce89db0efa118418690cd01865e6c8bc4255a47a5bec7124243878e40ea067cfd90af202242ce87c30f9e033c91e877d1a66358c5a696fb047a0c3419483212c82357c007803500323d6423b83c70d9e156412186ef26f60afc95a878f039e03fca20937d089a0fdc2569129117215bc5748c8b138d090e3e785790b3a2d3491e96fb0efa0ca400785590d9e358c23b83211eb2357c08b830d2b9a0c0c12a88e70bd633bc96d813b0f1a030c34b8335089a21b2067c09920ce45e4187824326f61c54390871f151629c451293fd08ee03fc171937d0c9219341fa95771a1230e406749c781fe11bc07f919115ba4d62121d06722f20c3c1e38f0d009a090c2f587150e42265c4e88a05151629c451d84770606088c49a83eb07ea0fdc4e392e31d7e1c9439887cd1026203c31f956911062d3a4e3c30f121224446148d810fe60cd41b392fb0186493a121c715151629c47e68243144a271c51d50678af2355c0444f59969a48f4b7d89ea9abf002c007802299df07440c281890b512d3604292ee85c754947058f6a84ab088c01f825510b6218c5748b6d06c626fc1f58d5e848728945458a71123a28ea044c5790112009417185eb0f32090c59f93e32dde0434085812b186611149388e25006e433428984fd120f1d44afd424385c6022401285eb0f320dcc3e187cf15765754ac890671e1a0f1c1218a5b14be295c51784770606088c49a83eb0f9a1c94483424385c6022401285eb0f320dcc3e187cf15765754ac883c720ce3c347be85790bf25c4437b877d23ae11345a68a3914de0c0c9c0855907da4f9449a889d0486474a5a6c3c71efa51442ac83ed126e28d423b84ad1176230c614888d0fe61c841998b4d06690b8e044802505c62af4b774b4d878e50e4ab894e9039a076c5a642e3811200943e187cf05c629945148a8f07da33bc7ac42e385c6419e0448cab804a2af261bc3ed2651) (ReplayFast.packedGroup 6 0x149c7ad903b2136005c859874f0c3200949948cbd13d62ae449e8c290a4942ce81d909b01121f5429387c4a137184c2938025002e15e4314861f0c3a3b8427881571a7a23b4033503b802e149c9f78ae71eb6184c83486cd20761c943a78f3d25423d64712800f00160c3c015978f2c821e044a1893b195a2c845748c8b2daa506c5dc909b2a7e390c3248e3ea0d3005c29393ef15ce184c81d874f2542025a81dc0170a4e4fbc573808911bd2b9e3148ae6a027184c2938017247a00943a8808301125aac77087d49eeb581c9d34f5b8112184c2938017247a00943a880831dc2237a79dc6cd0f02250c656965d08261134b124ee18af218a4b9684692e361a62750c68b2f21252e36986d5177e28c2293c0890cca184c334849f0c7e005c2bc8527133628245398e47153e2a3491e875108ee1b3c2ac8a6316da12b4226894b1d4249549d3860b1ee93a86555911914a12db6367847711722d1c645901919ba44742e187312cc5252e31485792416583c4a5951d0bea13c406f80e92c0601fa293c5270c7e005c5b68dc314ea32167d48a568c33186452f4b6d8cd619a431f923d1b865902293c6290f4a18a40448665002e15e458b852724aa080c6954527802e2c5c314866b0cd2199431f86130112321427885270bea583c60387ab040623a60c58e828a4f005c04486130c7e1994334866b0f7a2c5c64284f109f218a45b688e9089a1eac1018699075e07dc2938a451d171b3476c48e98c5215e490580df01d2019c83488e8990b18a474585f50b1604645b68c85137a27c45358a4514ae59043668ab907620c44163893b128a47648ab8c8b1bbe409485b80d91036203c398847d2031321631485792a3a482c2268b6d0a4f1b4c3c08943195a5b544a387f312762ba449e8c291efa2de42938a5b149234742ac91fb07da0ec4b2745278da61e0449d8c8b12862c8465684771dc2447466e84ad203202ac08287730a4e4c925b6cdc314dd2c5e314866b0af248f4a62859d019e0b7c3be473d88ee03fc67e846f1e761dcc3bb856f0e621acc589833d87ee2b7200bc089067a536c19e80170c2602242bc86290c3e18741a58c8514e62a7c3678aa50e4e15643148689141227542bc8a8d08ee278c38c87172342243c6ca8b6d1bbe248c2568917121a113417d924324aa482c34290b321be193408c9368867b0cf430980170e7a2c5c314808909c71f5427142cb8da615643938dc30e2e245c6f18af50d0e2014165847503362b6239ecb170c520cf400b86130e791f0635684ac8e7b02242bc87d511be4dbc3e48d35166a524429f85d90bbe4fa219ec33d0c26005c7508025162e56349d3433d962e18a47508613067a2a844cf8a0d151e29d45538a5314ca1a24369878508ee24f44a1894716421fcc6f086b30e7a1f02750c089162e18a430985790b161f5475083eb081a103c6ab8f5b0f0a00c449e89431276251c6148b2115d21fccad694e52b9e02641e39439061e33d4b58822b066a2b1c0ba81c7013e147c8094ea1802e1f226acca4d1b32297a58bc6130af2005c30e834b0c3e321458b8579002e18740448d590faa3a8481d962b29e2104281dc613002e3a847e5c0250d2d3a866ac8089162e15e400b861d0c3e2c540b18ea12a86003429f88de9eb71e144a1893b16422ba495994e49ab32c5c2bc80170c3a184c6ac80250d2e57f4670808508221f3275fc6cd13ad3a0e03387ab05861a626acc017162e15e430f861d0c262c540b18ea1218a4b7ca498ea1074a4f04274809728365904006966a990b49a47e54c33881a1f3258bc087002e184c0448b17169b1f54b9587c4962f021c2ae8579002e187467080830c3e184c044920b2d6602c481d807f0d3e1a5c10386f492df071c88f48e9912e5aec47447c18e7645a2148c327001a0a44a7b83a4802f02243328613002e18a43e094db25a21e123e0c0170c1a4e9c33487c129ee272a3e0c6130cca19a424f80170c163f44314866b2a863ab400546199f522a82150ca4d077a2a8200bc5790c26005c30c82a108c251fc3e097772a851f0605e877c8c3302243098665002e1864a6d4017802e022433286132b4e17d43e0844d12de29cc5468aa5153e11dc367855919ee278a4b7c0890cca005cad385f50f8211a4ae480890cca005cad385f50f8251fc0a286130f560ebcb83896f1642250c3c08ab913af1b64537496fa9ca0c4486587848f8315e492a920901d25cc200bc6130112005ca6d87c105420e14230846928fe3ca40ae80672a8623b610586988f83022400b86130cca18662bc92550f0a250c59095ad2da2539200bc9d70cca184c04485791a1a1f042ce8619089a0e142308f2911e6005c48288ed190a238a30cc5792412169c2fa80df2076388c862807f0c3220424a0c93d128e2f7c3f996832cb629948748a528c272504309896f0cca3b8ca3a857915ca187cb7181b504064ea24b7c7490cca37147ad8b1b00f1184e4a086650af225bc3a98755169a2c5c30992650d2e30cc2cf85d28c2725044b787530eaa2d343328b17274e15e410186b926fe184ca018d58962f15e43be861d0c3e57f458b80bd2d6650ecaae4b4d8af21df4332859d065254b423086970dca46424b7c94101125aac4b78e831dee15e4332861d0c3e4854b7181b500f2080cbbc496f8cca022446f86290af2)) (q (ReplayFast.packedGroup 6 0x3b8c10493a7054618a4b7d8f3d25424ad47ac8575197a025c007941b0f0a0c3c00c802b01fe24f449d89450d9a2f7c5748ddf079e2c4c8b883eb214a0a8488b872523d50a2e1bf81670412045477186290c4e005c2f48cab022a005cb7d8f3d25420a2a104c1150c5202243a888de82cf0dfc08a80170af22b9497f861d0c3e13c4148967f2a324e8c851920900ce030c0b383d32d6601f4104869e87a702240b18d650ae9059e041923d02cd0a461bf8291002d0dfe08a83d306fe182cb7f869f0ea25c621bfc3d3022a15e41bf95192412547427884c3a806019a1bfc3d306fe19ac33480890af2130c7238cbd265227acb7296b88b6f1bc434d44c3822a1d441e985792412547427c866b0cd21df4059960c87a70dfc33586690cca18fc08a8089247a3cf472380cf00ba002ca0d803b006a006494883d32ce64e9a1e9c115247a025c55c8945184624ec6458ae9002e15e42d392090bd2030c95a8d471ed64a242b784370b6e11f40e28adc86ff04542bc862924162c5ca8e84f12b925944b98428781660b7a08ac01708ce0a1c00b81151faa3f2a17cc53b088a3b7a148c57905f104561438089022a40d42618c8104161d5ca6d420b802e119c19093a70c4e08541e9837f0a4e082ca568291001e1684ac74757850e045400b8467098640d419085790c3a187c90481630eae01941e9852704165b0a3abc1630eae13a49d994cb24e601fc4718e4b0d121c9c3788ab12b99149e2069676893b57c49264115850e005c0448467093a18a4a6d801708ce15e408a85ab01860a1c24e852722f20c3c242c6970d3e1b2c0fb8bb08517003cac74115850e130c00b8467093a18a49d38089022a082c5a64115802e176c2f480110229082e043801708ce121434b820b05160c9ca534527898618a49d3801708ce2a9c55086890e4e149c5588a3e8a4f084490644c39cb2005a24ec5790c3e2c540ae849c86ff103c0b1918885431f543e54287850e0a84044837f15490a8604482870542130c31494da8987022400b84670cd215e4904951d0986004c27e855b29b5130e00b86690a4d0a860448287154a0a841bfc37f29b10a8604482871c8e103400b84670af21ee47f8832912a2130ca204287802e119c31f82a1274e18a414387b1042a21b435086cb0f0224f45ef8c312d0521b63068627274e005c1908d3320ce0f4ca5b85a110d90a1e1438089054218a400b84670f0a24f45ef86972b861bc4371841290db19ac33480cf001a563a143c2a10c524e9c00b84670cd619a42bc886d2b0210341438c5328822546305801708ce10344a88697097e3f42436c2a10c5219ac33495810987005c23385790bd216ac305866b0cca02242068951157a3f4437884c31b9e21b2150c579054219941bf801718ae17a42339209018634f26b2d41b1d5a4ad269ec7851dc21e144a28c230e2a5b321bfc01708ce5ce2150c01708ce4824061857918ae17a433290df0c46136469e8f5b0f720a845278aa714c20c441de90c08543359415086891efa2ae4393893d1276244c57487070e2a2a3c5148a6506fe2c4a150c2a114bd149e2bc84672412315c2f490df0c461274293806109fa2af434f80150de2085a3dcc579002e119c9048c570bd2437c3118f751a7a1ee26b2cbb318523594a4b47b981121f543dc4f758cd619a400b80cf0016149c27e47b9802e119c20692330f713d6e37192649a7b15e400b84672412315c2f490df0c4619a469e855b1eab364427e4ee1928a308cb5f4ead8f0a073c4a28c23251134f62bc94af0af2005c62b85e908ce4824642d2af0f551ee662987b898d7147496549cb897a09ba4a8c60d274e272c75647b98af2169c90485e921be5e5a309c50b0cf9156e76887aa8a4f018c231849d8af2169c3dc9208802f022424e855b14c6184c2938025002e15e44a88c6b274e18a4555869903ee08548538a5098d74bfc30e861f09e2055c0b0806711da24124a8c0172df6005c044849d0c2615d4809849f12a23dd430985270ab6009400b8089093a15d43a88f450af258dc30f455b893a149c00b808927de48f4b7d8ae70a4b4a842ba449d8a4e184c7ad85251eaa009424e855b010a31aa2adc0170a4e184c01285790cea156c044929f0faa35222adc5790c5234f4770449d8c26149424e96b51e19127629280890a4e3d5430980251eb612742ad9001032640ec6429069089a5a1c34e50698f02250c65696d512762ba449e8bdf20d23ee463385591ede12b423b8475101e0ffc5df929aa0d339a452d503b8c26005c29385251eaa00946958618a0030094a0d9641012e11dc2ac86cd1572405c4a1455b802e149c2928f550c2600946958aa10d9a2ae42ad89429eab14947ad8527002e184c2bc93ef064201941e995b7081e41a436696fb253e005c29393ef07a6019419095b7081e5becb2085592d22003c5738f3d0032184c0448781128624ec6568b2115d2322cb6a941b08ee1cf425692b5089a03acb4383549e774bfc30f849b03664d8a635c6970d324d1c634846103da51b403e455b94ea2a3c23b9000893b149c00b86130af22b9427b8c6b0c4e12742ad8f548a4b40ec84d8527002e184c04487d521661d3c2928f3b0f923d840dc849b178d3cee309903b213618643668781127a2f7cb2d86130a4e40ec84d8089002e3cec30c45258c26) (q (ReplayFast.packedGroup 6 0x182c4a8d02514de406c239944691c70a8400b863f14fa1c9c436847d08f62ae44fa8987128624ec5908ae919162bd43ab89f5130e0cf62b78777067a5222436d01912762ae2305cb6908f642e21a0ca5f16d242e2150c0b70542182c53180171502199454685630eaa19ac334863f0a2217bc7668a7329ce15643be83ed1ff2289c2a68a3d009a0c0c1a081c10d0a1a9689584268a9b1b942a64341864a045c09d834125b5182e05b860b0d961d5433586690db21b6c288854d1461182e05b87550cca19ac334863f0c161444a60460b816e182c3c0893b191618fc3aa910d08da3aaca73866b0cd23234364877d040601dc1928c4d2c3e1f5422587dd09da572234dc96f0d09182e00b87550cd619a4288837f14d1144694b86e3046a3234a73848928e50dfe31f8dc28543103419082f90ef902de150860b016e2a94528869b0e2a2a7c3688a3d0d96199400b81e5081a0be45408a8d14a22aac1bf8511008e1a9451345118cca005c0f2859d2a8a199400b81e513a624140b28f290992144234dca9f0e4e1a2400b8a810c7e199454692b70ac628244ea899b09460b1c749847b0c2e2e9434d85bf11c223945908d8115ea238c3d8c47b08fa158c8bf8229246e22a4509955712f11a6e5d287270ac61a24749847b08fa28244ea82c7020a2b6445595571aa9185e39385630d123a4c23d847d1412266c46e89092172419205bc0170c7e1994150860b016e1a6c30b8a89131627e44e28a8b14b6292455c83b10fc224f449d89450ad2159c6148ddf204a3fdc33e86f10aae42bcb644617802e199430580b70d36158c30b8ab50d9a1b6c4c989cd153a297c1d88785062224f44a388a718521fcc347869122fa0cd406687d9109607fc1f6924a8c2f02dc30580170cca1a6c2b1863f0f0224f44a1893b128a2e944468b211916377c5fb910d20ca44e47da8617149e37fc526953f29aa11f4593461795d243d430b8a9d2dfa298230bc63f191641942fc86170ac6297c1d883112cf2455c21c8691019a1f7c41e903907da356234dca79148e2acca858a58816f005c31f86650542128c305840d05f202dc55986cd14022a243c2893d127625145d28c8b1bbe1ec483240b7802e1994305863f0f02250c49d89451642322c6ef8fb5016e291c527897b1bfe2934524953f2032535423e92ec816f005c31f86650f0225146ef8fb51276322c574893d0c160b1c05b8a7f132e27445458a9d221a419434d87750d560d8c91b81032e091ee633e943d24bd1a6e3328a8b002e29fc1878563114d02de31f86650f0225146ef8fb51846250c590893d18522e9420682f90542128c305869b10da2a244c589c52e4a2bd46f190250e2a2a3c1bf859d12a22b5c6dd8a1f016e1f2c57240b788da1e044a18b21127a2e94206842b0f7201fc05b8e9d017213241d786bd22de3b6437880471b2607dc6874ae588fe22cc45595570b192b5e3c0893d185225146ef863f204a0dfc4a882f90b3a2e9407a87b90f962b5a3dcc42b085a1ee256bc4a3058e11fc45988b704521fa40808d0492a31c5c38c87ab10060ebc930903690db182c150869b0f0224f45d2893b191618fc832910d17ee25146ef8fb512862c8430b886c91c70c5418987d90e2e3f4a436c781127a2e9449d8c8b0c7e41944a28ddf1f6a103417c84a30f631ec43e5c5510cf91ec607a910d0ac644e4163859d0f6212042158b450f7301fc2c8816506522b5a3d8c8b7287a1fa234dc0170c7e1e044a28ddf1f6a24ec6458943164210343328987138229e453e87150e4e2bd46f1847d150654fc1bf869b0eaf2c9c2df469b8f0225146ef893d1852409438b87190f56200c1d792611a45185eb468af48c170a843aa860b0c2e294453183b1252e08641198a3d07da55ca30bc60b0eaa0a8400b86650cd619a431f86e3252e08641198235191a3df41bb878529ce359c49d8ae919163f543be84bd097202cc05c8363027e0fb4aa0460d8e56460a305c2a1081a0be433586690dc63d8ca578d6689cf2c0c3c243cf8dd64922150c0170cca18fc15083cf03ca3afcb8387811276322c7818dc314de1a24b6543cf854219ac334863f0eaa0f3c27387d50f8e182c9d444e78cd219943358ecd29ce18fc00b862f0c5a469c3be830d0c1a080c273869f14e6294453181f71b560ec47a588fa8c1b1534ba844e7802e199433585ef0c7e1b2c3728781009a24ec4a289471916377c3f9837725b655041f6971d09cd0f3e3aa82a10c7e0f3c3ea87c705da1b0c305c6cb22010f3e1e787550cd2199436083d3aa461a5a1e7c6690cca19ac76694e70542080cb98877d00c60cac00980bd1a6d0a86332863f002e103415087bd0eaa0f3c1bf87a4879f525c79294db061e52643c293d1127a24ec2b18c8b013224bc78142a1881a0be4a57840d0f8e1f541bf82f905410dfe57f860d16590be63bd86171666539a150c7d50542188c3be83272b0601fa150d6430fa90a4653c8a69238a29f2145ccef0275082e17c86248113103c3e64017802e119c0444209a9521c320b3cd03143104563a8870c811304541bf81670c523b8c044820901ca3f2c2bc923d2df644ca104c089022a0dfc0b38ee304163f2a044c37f02ce082408a8ee30c5202247e596fb2542002a044c11506fe059c77180170af20a2ca2085db1f96022408a837f02ce) (ReplayFast.packedGroup 6 0x29fc393886d13ea261c5408781128624ec5908ae919162bd419ec47b08fa0cf43ab4b33810e16c43aa80b725520bb40418dc5162f0ba49e74b03a3e619aa3dcc80910421e1449e8c29174a015c595909301ae0764674466bab9e447c40283b3084519a61d9880485d3004c36480cf8b0a111475740b78cd619a405b800d019e002c01d82e9002e0a0c332c6e119190ba63358669016e033c332941b0c7e391c17484bd802e1d6404b800d001600ec01a80190056158c0118785165624f44a1893b128a2e945908c8b1bbe355465c910d216e19f4a1e844d168a184cb20847d0a9213443658fa708aa089c80f42e9816e19a4335800d019e002c01d805d252255fc33586691c8e0ba499480cf0cd619a4005800d00ba00ec1f68785128e1fcc03c86c50f7a1b943d3907d2b990ba63358669019e002c006803b05d21ef475d42e9801a51ba05bcb03016e12f400b828315ca0ba48dd87cf0ea248f416386650c7e2c5c3dc8b332d5228d45a6c3b726d52cce58b80170c7e199416380b7247a1d4425e828305d246ec3e78b030f720edc00b828315ca2fb44a9895712b22c046478ddf0fe635546d5867d089a464c2a4911127211ee64dc8a5b1d0e11b488688dd191e2e9447d87b8962f2c0c05b84bd002e0a0c57282e923761f3c3a8923d0cca18fc5478a65147e0c5c1f683030f862c5c236910d11ca36043f9836306ca4114213821901ea294c0e086c3236a0dc4596c78b28092c5e00b82830ea23a1a581c017097a0a0c05b82e923762b94519923d14b21f3c54183b70ea20fb418b82492dae226a572c6e92ad50ba600b82830ea219ac334866505da0ba49d492910e261b9c7c9463d8ac624f449d88a719161a348868f5d20c912f600b86650c7a2b9431f80b7247a0794163861913221b343c0893d1276251425e8ba517be2ba46ef80332d5211f423d8bf71f6a4c1c3dccbf714ca40943dc4991932229e2572c0b7247a199400b863d03ca1d44335866915ca1b2c69586992bf6581c55a81f729ce2bfc3be87ab061a0ebc5de4ae595ca18f458b8033002e18fc33282c7016e48f40f287811276322c4a28ddf1f6a2c0c57489431ce21d445968a8913160fb47bb962f0d5a1a6c5998f0f14912cce53586f11fed2cb601980170c7e199416380b7247a07943c0893b191625146ef8fb516062ba449e8ba517ee5bf43c089451bbe18fc812893b1916419449e8ba517ee251c3f98ae918521d4416383ed062e3ddc0818105165a3c3c5264b2d80660ec4925904524c2341c8194b17802e18fc33282c7016e48f40f287811276322c4a28ddf1f6a2c0c4a387f315d2250c590893d18524434544898b138a0fb418b96611eee0d948128229162e3cb45244b17862e0fb41d88dd9066a47ec925809f20663c5439886ae960753244bf8a5f14b616ec2df8103020a284c34683191f552b9605b923d0cca005c31e81e5058e18fc53c8a7d13232acc52c8979938227d44c383ed062e1e2449d8ae919163ddc1b282290206041450990190b761cc42b693068c7b02dc31e87d529f246ea31ec63d016e005c5408665151a158c91e8a630ea218fc4bc8899132218e451e4991a47a298c3a88bdd07da4114b8a8a5092f3322c5748a8d0b760fb4236910f252118f63c28979016e19943a8923d17ba264452d866512762ba431e4ad78766445a4c8c0b71276322c3a8863f221a11b46f24979802e02dc4c889790f01264636586db2ad628ca4bcc0b717ba1d4491e893b15d2005c52c86650c7b19a41f68f7704324a4494b82610931182e67196a88a2339d468844c98d12344225ec93d12762f7c645910d2d5108ce53194c914b62e042dd40b7846602da150cff9142908ce00b82830eaa19ac33486650dc23a1c15093a90d86313411982350f9e1a5ca739523097a12e43be8d6708ca302405c80bd01660dd4264813b031218f217cc883191e0d8c652910c8543005c14187550cd619a433286e10a220f4c74340b78542199400b860b03ca103417c8d57016d182e33282a1016e005c31f860b1512262c4fc89c514f22a2cb928ab90d9a250c4a28e711642377c6f190250d3625be5358a89157225146ef8943164239c449e8ba50d9a27144fc898b0d7a3c2c10987cb0de23fcc2c6469ba04a156480d891708ea1a6a3e5c567206e330c459896f0f9611fa4b7c55920360ac4401460b8cca0a8405b80170c7e182c55985630d961b3436c86db14de28e4471c2130f0a24ec645964d06da011c4c8460b816e0a841968017058e18fc3058a7f0f0227445028a9d0ac624ec4a28c8b1bbe16fc8868cdd204a11f423d8781128a377c49d8c8b1a8e04140818ad9103a22ac06b8c4f0c261152305c665054202dc163863f11c6158c3c0893b128a322c6ef85bf221a3ed43058689020a25e44a8460b8cca0a84471863f0f0224ec64589451bbe3ed449e8ba517ee250c59080b7058e182c4b749d388f6158c3c0893b191644e449e8ba517ee229c18f831d0fb2284c40d88a901fa035caab8c4e8c171e0449d8c8b221a158c2df893d174a2fdc4a18b210c1625e62518781128a377c49d8c8b128639c42b1832d2c9a40944bc85510e56460c3b88a3905ea084c378836d18b525e62b187811276322c2df8103020a351c89c910d15b2204c40e88b501ae12045a28c4e92df158c88685bf020a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a0405b849d14a20d0420687cd05ca0bac6e28a9f247a2a94546857f010e183c4ea899b058e020c187824b10f223f47f0859d120a3294a7583d9058a29cc10886cf0ab228f48938c5a849702dc6e280cf068210343e682e505d62a7c91e8aa5151a15fc043860f1642546c51e859d120a32941ec9554819f02dc1258751019e237a271c98713ea2a0c52c8a7f076e1e1418b893d1276566c4468ae90e361c7483a838a8497092c06780b7236e0d04271860a819f02dc12580cf0d3600943ab495195fe572234dc0b7019e1d446ad92a8819f092c34d80b712a200942bf8083010e005c4b78a7f14c22a7418b8ab907da2bb449d894714762ba43f9836306ca086407a93630ba6033c24d85e3098228949fe8e0d084e293c17a821304dd25be3c2824b0d3602dc4a8896f0d9a297c1f68c3292df250c59080b7010e00940418b3312de30cc6f1846d2f0a32fa619c93b15d224f4446857f0106021c18b836501ea4d8c0678edf028a51cc6ac40cf8026033a4b7ca5f12de0c347544b3392862c841f587cd07da1c94012857f0106021c52f86891bc62ac42368a2f26c617449eb8111025e04c4139496f928624ec5908ae91bc60d94236936492a31a6c2bf824b0106021c05b87cb802e4aa43aa82ed05d21ff476f93630ba653bc24785f728b21df4a3993d317391a6e1258341016e296c34d802515122a2c366801714f22ae44a18b2115ea08646f189470fe625146ef8c231ce224f43449725138a262c35e83171e16229c66188b307da3fdc524821303920bd448b91f90b6625ba0e4c98b138a330c45989f904da09bc1b6803d0096287c25181c90b661f2a34dc083010e4aa43aa82ed162d092e6198cab166602dc24e8dc5081a48f404180870f0a24f44a18945174a30a47388cad1642377c125857f1dee183c39282eb05ca1674754895100fe0c34a758ca516f20a8c1ec82c504221bd434b844d16ea16548b187732b320b2eac980d51b5a28ec1658a30849702dc24e8b33068237146558785128a377c49d8ae912862c84738893d185248f4163898b13f227145458a490d125c94366830f0d5e1af47f0886d14d6156434d871708ea0ac48bd824b176132ae05b8dc5081a48f41a08a891dee1e1439282eb05ca250c73880870afe183c041859d12a201fca758a6f194a24341ec82c5042228e2652caff29952cce00b80b7093a371491e8341010e29e453e8a7f299e291c559857f15721c9c307894316421abc236936301ea1c9c55c894316421abc23689451bbe24ec5748e71138227d44c38083271a0c3c1b28a6907ee11d4b768bb08683005c2d88341166632940f2923d29b52b2e0238aca994b005c05b834116663294826802519562ae414e893c99df1924366868b0d1a34140819339190132ae52f8aa1217e0a74526893d1d3e1b6c5df8a38994b0d04619c0b7081a5052581cc810679274e907835d0d65185e326920086832ccc05b8617004a0d043abc083010e1d447a295fb2c0e5084b1b94e71a5d0d0600b85b116661d5c30b81e5016e00941638b0315721b3449e893b18522ba41a089d3186607dcb9e82132e6530ce3ab86a1089a4cd24e9c563157224ec6459139128a377c4a18b211ce21b343448727140e1f846f18b692a7e44ec64085bf204a274a1a0c0170b622ccc3ab856303ca2ae449d8c8b227224f45d28bf712862c8436682c713da432453084a30d121c9c5b4953f19020d042df4b038ac60b1c4c98a01139a2a7452f87850c1b24ec57489431ce224f41f683171d8a0d944538103020a1a3c3488d0510aa2b6411685510c191da65fb8b0315b1185e3ab8b33016e1da454f86170d9e1b44539886d1479185e24e8a9f247a2a942d882c70c2e19346198a3d194a2424a8d4ca594a228f44ea899b0ac62e94614974518b70c0c393830f2a3639ac6ca9117212130ce552823f10da544c5394617893a294491e8aa50d121c9c4ea899b058e3a5430b92b714e630a44368a3d18660c3ca8d8e6b121e445c80a4c33a46e2c8ca8d449d86420f5c24e476996661da44a8c6cd0db21b6c537886d14711da620680b718660bac77f87250eae48f42b18b330f0224f44a1893b174a39c46458bf72272254462d85630f0224ec6459139127a2e945fb8943164239c4614840d1dfe48f4163913b194a293c326864921ea293c3b48f0b078640ca652c781128639c489d8b212a7e158c49d8c8b22720b1c3448de116d2320632687e9115e555c99a4c5b858e280454e8a4d0c9a192487a8bb114de21b451c8c53a3061c6488b4bb18e2e3b4a4a8cb330eae158c3c0893b191644e449e8ba517ee25146ef8ae912862c8420680b718660bac77f8725247a0b1c2df85bb1f6a25445d88a4f246e3c2cb0d4bb1867a53524a8c78112762ba4526830f246e1e044a28ddf204a2a7449e8ba517ee250c7388c29058e25444368a3916a739ac88b91828ed32ba43b48a4e8eaf005c5d88b33016e00943ab864915022acc629801714b234ac34c8a4703ee2d4a629c01715022acc52c8a7d138227d44c38a7f0e4e2f763c4894312762c84574953f260d2ec600b8b3314fa2a0491e94cf15662ec224ec49d0a4e2bfa5d8c017247a29fc3938781140e250c5348b210d62438c436c6f12eb51d5e3ab8b33002e29f454085b1058e26423abcb33002e29f45408ab3247a) (ReplayFast.packedGroup 6 0x205e21086868c231f343b48aff1aaa184422696d28ed32c54b5744cb8eb6022404b40cb849602dc3c28943164224ec574829119160bac49e8ba517ee39c406784cb0a3e1da489d80cb102e2934503886d9bc654fc57a822b1605205e3c2893d174a251c3f989431ce2147c49d8c8b15d230a48f9913b17ee158c30b830f25662ec49258717100a447c02c8ad90ee2109c45782250cf6205c68c40cba2762fdc2b186170f625d146a08a4d019654fc56e8af48f6344ec5fb85630c2e0fd456c87171f9d1da6125878512862c841488dff061e1be47d544cb97ee158c3ad8089001a002c007809713d600d41878a070e4e1a246f1953f15ea2da411584ca8523005c53e8ab32a360a444368a3289972c9c3d8435b8e5a3f12184c1f7049d0bae019802f24d6271213dd5cf06220ec48fd8d992cde59e48ab80a105f61a3c3488ada8497092c55282eb14c60fb418b8a8d002e2a0450489d5133602dc06788e700f209ecb429465061228f4181835b0996248c490892b110622343f98ec506ca108c213821901ea0ebc0e08cab0f7e06fc0a2838f04ee1eac57f82150589132e51e830314c6132c3b4855914e61b8c362848928e6319498447698ee21b2c36e869714e61a64232821512a1132e51e830307da086411b81f103d23ddc4408883174a227421183af06aa030c6b5859486b70c0c1f680b7019e01e40c987250e5a1cac6558ad904323ddc441889d23f21c5c335427b954a298c1f683170ac628244ea899b14a234441d88a3d2972132c18194c712ba1a3c348827b0fb254121acc80f0fb2040c945424b86b20c5c17580b7019e239c03c8cbf06b20fb43c289470fe624ec57489431ce2064c3518ec506ca08640188ac119561c94125968528ca1efc1ad8ad714690d6e3c2893b15d20d9407a8ec50062251c3f995cf128639c449e888d174a064c2b191f30ed2183413f8d071111092e3c289470fe6064c3518d1104964a9c524424b8f0a24ec5748ec50062251c3f995cf128639c449e888d18522e942b191f30ed2183410f8c5b145901e6005800d00f2300c39286e304950d6665f80170f0a251c3f9893b1916250c43082eb299226e44f68a5b16a60c341878f7d0efa51942c28587145e225c36d820d06b23f9c1d78355018635ac627435986061b6c18c835907ea0d6c1279065056a433c426820096a7033c17580b711ce4ca40c98a6114b626e44bf8017299232fc3c289470fe624ec57489431ce224f45d28d2323e60d8c10c8b5328ca28bc10f8cab0e4a314a655d3cf0b0a32aa5a9c78512762ba41b1893d174a251c3f991f3032627b44dc897f191630a45218d11249628bc10f821b16a614bc8194d23928639c41f583f50f9a1c945a99465145e1b6c69486e31b621a5a5a9c193137225fc4a18e71127a30a45d28a4321ea34445a98a2e9a231b94a978f4302ae156c7414cbf802e0bac52c831714fe0fb406780b711ce1d6453c89c113ea261c3518785127a250c49d8947185222347388ae90fe60d941b180f50432316c5239685197e15842c2860d279e09fc44487bf1a0f0e3c0e08145037d32fe10c8017032627044c3877d0cea0c944938cab0e4a32fc5198ad786063f9c10f918323f22b5a65fc6e51ea2393a655c0cf016e1f34a2c91d698b70ec46749045162f0a9c1c447cb8c9244323b4c3ed13a2265c51d97131fce087c56b45ef862e0fb42b18f350a5e1da226dc3ed14c11276019802f1ae62712175c0b7019e005c17583eb081e3aec3df8079278e147c3e58b1706ee17bc26d849d150117be02685ef25b607443178185162a045c9ff4b179aae54543abc20d2105136e59985ef06ee1e1449e89431276251c5d28c291ce22ba43f98b172b9e1d5c4cb89d1151628ec52791f3246e4acc159821f09b52cce36c86db14611d5e3c289470fe624f45d2837d0f3e573c5998a4912f61d5c5164b338f0a251c3f989431ce20134599872d05f61dc421381c125b630ce2ac81cf14352cce3c289470fe6573c4a28c2312762ba44a18cad127a30a45d2804d1f722ccc1818fe7084e47e41e181c1038e4b6c56c954b0e2e2012599d5cf146a28c44bb91f3246e0c3c56c924b100a114c99a4b17930e27d44e08a7914fe3adc5238a332306491c18792370e5a39ac4b7c71715ed1f2e37297168eaf47cc7f387170e32225234dd259069e030c1b696bd143912765468a51199e289a1a0c30f1f550bae17583410dc65cfc3088afe86830bac2c385850ef602dc3e687530e4a033cbb982030496058c7a989a885d702dc3e687530c1e0bac2ce86e31df600e2175c0b70f9a1d4c39287c9019e167412581631352187c3128ca508820ba63d1869f05760ea2125c575001e5904ab08def0ab21b944a195cd1ce2460a067c0b7002e033c14192a929f2033c05b824b0afe005c14180830eaa253c95482ed05d21f1404387fd0ba61e2c9d4424b810e005c06782830eaa02dc95482ed0106253c58b40cf819e02dca0a82f111bd033e1a080cf151a092c3a894f91ded092e067824b14c60fb418b80b706822a342bf80171502020c0438aa505d6009454f86890e4e127417287fd26c6174c23684b90bc6289c7068a510d42084c51e86d111a51276012857f010e12743fe978e893b020c04380132f0a3aba175c57f0106021c3e542e5802653aa125c017019e)) (q (ReplayFast.packedGroup 6 0xe6e03980b70496005c06784cb0e4a1d2401286992ee21a5c08f844d08b61e14388839b127a250c0c98ba51642355453e8ab31e160f42265c24b00e6033c5f982032dbd12f633d8770887b5b841018bf287a313644c389f514fa296455983ed062e1e2449e893b15d23ddc1b2822b0206264450986490b6a55f43458ffd08790e6e61b93290eb2002c0068097062e158c00c802b006a1e14366893d1276251c5d28ae919161fcc8f98d1f1d8a0d940e486170456040c5ee87b90bdd092e03980cf016e005c1258359097a14921acc3590aea103c1cd424b80e6033c05b801707a2092c3ce84bd8e9e13dc59c95152a2e189464d815d290e019a125c3d100e602dc12582918e9e237a125c4cb081e0fac00b83d1016e033c039829123ea32f4005800f001a025c00c802b006a1e1425e893d128624ec4a38649174a2c8457487f31aaa47cc46f87250d9a466c12544cb87a202dca0a43598e9e0d621e8c0b700e60f4475d87bf0737380c1cd43d1816e01cc3e6938b0e1a57743d5435989ee2ce4a8a9303051e1c3a148d4750e92103c9c7427b954e1b34a6a40cb900e200c3ef8359020645c2039c0cb00e6536a03cc20d261101ce065807300f21b3413440798196502400b80cb0f02251c3f989451bbe24ec6458ae912862c8449e8ba500e61f547928269093a2fdc1e88a05154e4d740e4943d00f20fac8f9919b04961ccc409957708a25a82125d53f0a1e5a8a03cc0b70f9101ce06587d5002e033c05b85f90d461f143e4872507d601e430584e30822064c03986cb0db21b6c1258aa71f522982125c0cf07d61a8cad88785127a24ec4a38bdf1852223457487f32bd61c5451f8d1f062e28a476280470432316c15f836d14a501ce3c0893d17be01cca618aa680e7182c3c0893d174a2fdc4a18e712276251c3f9893b15d212742b1871514ca34c430683170d1e1a4403991f322e22ec438b81031f4e43da03cc0cb0faa02dc62080cf2c8a01e20a8c2bb0535032e12580cb002e07945468a9f154a054441788811136237448489212a3628f413d8a5106420f5c265427b954a2a7c4f18a732a3628f400b8a810ac6185c05b80cf0112147c50489d513360c3c13d88d910fa3f8414886cb2a5e1da2148c71910e225ba13dc5630c2e147c05b974504f61b2c30883eb256633d411582290206424c18083c3084509ee2b19745061e185c39387b104f5054600b81e5151a2e940a882908997084c92c834f01860db4b5e8a2688fb084c1b6834e8523294400b8a811a8231540618aff042a496213dd48906c60014003822b0e32424a0a8c017153e2a34540830f2dd502263ad80890ae9032e1258017019629fc5458a9d0f0a24ec6458151039311f43e54151802e29fc3c2893b15d2250c5908a9d0d9a0724785953f02a208ac1fa8dfc82a3158c49d8c8b0c2e24f454e8a0513a2265c56c88131a0a2c640a8925a8393005c53f85630f0a24ec6458617127a2a743668a0513a2265c05b87250e662b6440e81c90f9a0fac43686ad0d5217041ae88a683931e1449d8c8b061e3eac0a8ccef0c79032e1258017016e17e4065802502a2262c4e28a7914b65c945448ff7062e0fb43668ab9149238e48ff8943128a159c7388b211846377c7858de315ea330c10c88b30426072417a89170ee2154423f41518522158c13d86cd132628044e68a5f07da0c5c7d587850d1e1a4449e893b128e18345d2888d15d21fcc037827f22e247cc1c781031f42054213dc49d04f60f463c089431ce21c9c89d85630d1224ec6458b2116d254fc57a8a07127a2e945fb822b164e3204832427b8f0224f45d28bf7128e1fcc49d8c8b15d2250c738888d093a158c5008a5f0c1a0fb430b8f7700e61cb417d8889043e47cc13d87710cf628e45d88a4d11c629ba148c98713ea270453e8a5915661c9c5ee80730c9225e2065c24b002e033c05b80cb131627e453c972515121b3455c8689128625145588b21184628d457a822b07a2147c1488a4906420f5c1099259069e030c1b68a1f039e048c07d93ab16550a46b928a890d9a005c53c8ab912861c645908f0b127a30a44e289f913160c3c7f0829120650f463ad808928350a4655c89451bbe24ec57481c707ee33d40d286808197092c065832107ae0a4436686db14721e14109894524b20d3c61180c306da5af451142918196092c00b8789128625145908c230d36127400b8b970f12250c590893b19162514611869b0ac62ba473883d10e4e1a246f08b6905210f4600b8b970f1224f44a18b211276322c4a28c230d36158c4a387f31ce22e94196837d0f3e033c05b8a010996185c28f83d110ae47cc38b8719112a447c211485787ae0c841f587b117f605b40e691f102ca591c10994a087a3158c3c4893b1916185c50089470fe62ba449e8ba507ae0c84196837d0f3e02dc392872d15b2204c40e889310ae1f341f591f310da25447f382b707a1254651c822d04260c641a78b1306da288a436c789127a2e944a387f323e6158c49d8ae906c60da418d80ff01ae2caa34dc3d7064229f457a90e304261a6a148c727227621b2065c24b016e1e144a18b2112762ba41488c8b127a2e942b189470fe630a406780cb0d961b3436c86db156a29bc51c90f50c2e0c3c265851f0c220fac959924b28860b5c1d78d55089a1eac350821115fd) (ReplayFast.packedGroup 6 0x187487097948eb3159454d470f8eb20dbc1b9870e8eb30dbc1b9873d95362a1435cc5650d711c3e1648f968d7329541878a2b150a27744d181cf232a57045d688d9174a191c43e87f311f23f844448cfb289d1aa6367873c8d372a145488cc124324b12326ca6714aa16c41d883ed0c19186e51581cf142227744d1869b0c36299c68f8caf1ff2221c44186490c9a377c44e8889084a2b640bc934b0cd51a6e8c5861b87ae31fc16446118b623de46bf4479845a215442c8d0500ea15b432484790b75183e370976d279d1836b748a2b11062274563460baee2182c2a186b90ebe0d2cb0a460b8e161c34222834b2abe1b9434f81eb127250ec2c194728b6b1dec8544567878e0c0c92084228a8f0cb4b2d4525802e2972279c883244513a63de87bf037d00de2e885d50cda19bc05c80371c4a1d444cc443d8e9e1d2424d44118d3e085410682990a2a019a1f1c6290c8a29721acd58928410ba600b82e88333066487842e98cc6123ca9e42cb862e345a067c7210d9a1e1449d8c8b15d2250c59080cf12790a46007800b001a23ca067c71f17be4ccc2b18807019e2c643ba847b13a505863aa87c482170edc52140cf8ac63eac345868d019601c4b4a40b785020e22039d75f1485005e03980b7002e0a0c0b087490f8a51d4085894f019e46ac75882910afe187c2e982cb0f161b0a148c01700e6253c06780b705060584a3a8749021610447b082910dce1b0c16581e52d4d0b2e64d85cd0e190a4600b8073016e0a0c0b08749129e51d47b080cf0522126494886c12a3e07960f7870c82c302dc03980170506253c370926502c215fc3be861d0c4a0b2cb524161802e01cc141810b016e1b840f280cf05220ba4165877b261232d44a7869903ee08340b0965b22f232a44a9416194ca058451f831707da46d41818a53076224d49f2895d04322be2174c6e1012a2cec33241e5816e01cc148801700e60a0c37080cf03ca0b2c2c285872ee50b2e00b80730506042c3709265016e18743128c9b02ae57b2148c017129e239c14141e5801e55820bec6e91a85058653283ed0f8504c6ada8e1c825f111424c410f87da0d82085c01700e60a0c3e786e11e25022653c8a590e724974ba64073819e02dc00b80730afe05f4540808914c6043c555810b2df615d4097936326fe51b408684f9120a289c18b8675026104be0be808914c60c5c0678575025e042c00b8a81021e2aac039857f016e0ba4513843d090e51cc098ca51077a489a097c10b02fa043c555808914c602dca3a874907d62fb41db8317129a2df469d410f811202dc08584cb021d042e0448073016e0f8c0b0408982fa033c05b808902160a44292410b811205f4a6d408982fa005c54080730afe033c05b8359154a167404485b50ace4d8c54f80f50d121c9c09784e909e614fc9e0962d2c323bdc30d816502160fac14d8a271a66294467a8d131b7504be2bf859d0ace2a7c2da85d126c602143128e0502ca026c77b938d025e04c4b858a7304061b3c78c8dc114790226039857f0b3a02dc067817d06b2005c2ba860f0112058ca1d862526c6174467081e482fb02dc039817d07c60b2c0be80b7052201cc05b82cb02fa50542bf80b71c0a167427980cf016e005c0408b1519360a6c57d8b3d0c350b2e0be8073016e0f8c5f482ca87c74e14a6f8ef6859705f403980b7010a15fc2da93630ba20b2c2f1855f1d510b2e03980b70afe05f42da85d126c603d4067859d0ace005c1f1812f0262042c0408ea91aae13cc6528adf061a151c70282a3089a080c3c287251e3224f44a1893b1e1a2e946148cad15d2458c5bc8e090b2a2dd43b98785128a377c4a18b21195a39c47868fb9059617be537890d147116d62bf85430a76381477b4567892e1d4ca3743e3802e17dc1f1417d82c205f405b80cf00e615fc1cd810f254250541f58f6103724d8c24d9473049625043c2443d802e17dcacb42e9a54215fc00b810d04964d8c79d90ed093505f60b080b70ace043e0b080b7019e01cc2bf839b05d205f4012810f1ec206e49b185d31e2e126a087c0b7019e01cc0b082e902fa00942bf839b002e1a6479697710d2e3aa4125845b08ca07b4b8d952d2cce18bc087976e87a30fb41e8424b821a47ba105c3ed29a505f605b80cf00e60584174857f0736005ca3a87491ec206e490993630c5a123c23596e082c301cc2bf80b7019e0e6c0be8161282905f62bf81b9036a082c9b14161819e01cc77b80b70eb6092c2bf839b002e10f43fe8edf26c6174c0be816102ae123ca1d85f70b6a03cc6888b9c8b6b0c8c754443d819e01cc77b80b70eb6092c2bf839b002e12549bf8bc70ba257f40f2c10d03c90e6e00595ba85d315fc981828f07b2186c57882e91a9e54b2125c0730afe033c05b80170c1e0ba412595bb02c631d400a8ede85d3103ca7b800f2a59092e05b80cf00e63bdc3ad824b02c61f242bf861f0c4a57f476f82e91949092e7128b3b26c507967ea85f680e701cc12580b7002e0e6c0f280cf28ea1d2421e439b8736092c30585b5002e02dc012904d053a2eca2dac39b00e602dc2b3c74911bd138e0f78236873702dc039824b0736132e3a78c2487a3291c8748a1c87370e6c1258a5b00e602dc18b8785127a24ec6148ae91d8a08641e880251e5a1a648108a4887a351d43a48f61279d))) (q (q (ReplayFast.packedGroup 6 0x2584647964101e6506c006800f001600ec01186ed09a617b46a392b483a303cca0d87a9012e1b3c0e8942b0c961cbc6d98d65190507463d480970ab203cca0d80171f661904644928681e70034005800f00761994079800d0016003c0e886ef119903ce07985e5256a1784b2087a9012e1fb46b395cc8fdb0034007800b0fda008c63c47ed81e60034005800f0bc259042ac85e5256a282c49387910f1e073c3d4828303a23ecc4668d430d0e27ac47d8b0123291ea6005800d001e00ec33241d181e6179495a85e12c82359c04b40f381e60034007800b007638942eb8eaf13b615fc7d98a0b124e18fc3bd80230f2e1f3c65e81d10d0207040e781412569074647d88f916022f7c92b87a1192e030c1d7835113d503ce006800f001600ec71285d71d5e276c2bf80f30f9e1e343de8cbd283e3d143f640f3801a003c005803b1c4a175c4ed8a0b124e18fc2b080f3239e0dbc95a8cb313d503ce006800f001600ec71285d713b615fc505863f0ef6008cae683031d62246c3d489eb06ea03cc09d81c111460742079c0f3031a50b20e8c1c103a24b046758427030e465c44b47a9801a002c0078303007638942eb89db0afe18fc6e592b5039e1a0448187f3277210a41f58c37075e2fec94987a89d630034005800f0606276c3c986cb007638942eb8eaf0afe3ecc50589270c7e00d400c802b1d6227ac6e592b5039e1a0447d88f912062c045ef88a50fe6495c38f933317da457c67880c7269a512a758c303061e159c64b83c707d60fdc1fa895312aa48943e388771ce2035439295949d5f003c005800d13b615fc01d8e250cee175a48ec91d0ee6467a756c6411afd35d62b28d75221139ce111830f01fe561c6cb9358941717742bb89da905f220c44e8426838b0fac95940fd8caa1cbc73940f9810201f403f8467038a03e403180651dce396434f86cb0de21bb404b95cd042e15d462a949d112d03e60e2808100fa01fc2338ead283600ec01a8023003203bcac784d10bce17a436586e30de215d495a8097023a57347d984fb0f12250c49d8b2119164a149368b5f08f603e407e8a0b15ea0a4434f8e232ea50716040807d00fe119c756941b006a006401586291dae18c47d982a30d2e3f54ac786410d961bb434f80970bd215d40fb8215256a27ac729878911f624f44a1893b0d02072c33e8c291642322c0e28557105e4a1488b880308f6089c3ec4eada146176c318958e8adb15b434788a697df33c44448bef08513aae2d5851b1cb533ee67d8a8e9d47040c59386b50d661ccc81344d589a614e426a4e9fa5760c5c5324e9d948a286c74980170f9e29b453a8e95a32a312464b45cf8b9e06ec6464e9394ee29142c58a1b20820b2453685651ceb19146594e4b81a2163a581c3230abe50ec5814e478bba0dc40a180eb23a138e62478db920aa14e4a9e4e279d0e4d043624e1d8a360d54ada85a50c6d382652d8c53110625846224e05952228ac7fc8a669c0736dc02d906e8617063c34f851b08820c2c0334dfd93fa005c5084de5800a0284ba0915f0a5613922dac577131219d43be8d5713b6118420885b49bc307340b984289b2740544b24d6786061b3c2ac803f039e1a1c47d88fd18a23b047388d83096a1ab448b4d658ee639326adc51b0c7535667438495217a1b8470c81e904b24f3268bca67062e345a6a0c0610c7534f613f83888cd30ed43344d3ba5ca1e8269bd0d3143d34c65578645153134be96c870a9a471bec2fe4d19a5fa237267dccfb1451184654d856b0c21345e6348aaf152228ac8618a669a2716142c3803904623f6a67dcaaf297633ea688ca5b1a0f192c67dc3f90f6e25844418c8f19c133be01f81cf1062220c760812725c212d482590d901ee10b47c84ce19e3e4c0266fc8f719872e548844cbf8a9236e2655ca29155e2a640e78ca58c8a389c8844c9b8c9631145b3910c9903422400b885498eb0eac1d281b5247d2fce53c8a850e7229ec93b8b670f6921565f9885514f131a61fc918a98a73ddcad78368983326745434c038e720da25f9c8551dd92fa66bb8a1e97bb436c7bb4b97839e28725b4cc4712c2220c685487590ea04a25a9caaf2e9e1eca59ec22308ea1cc435a4b31992a0fe47f44b038376174257dc899172a22744418c9520624e6a57ccf7d1b452b7e4b0888323bd2b0637785dd0aee2b04234846115be396c34c8211040e019c07189da932326449a44adf9e8e3b5a56bcceb18323472503d5e5188e25844418a0695831bbc9628cdf1dad2ac69e08901074d281e7be939a920b2954533918b1a3a306448249e38406583a3f5c3270fd5274e7ff90e8933317742bb9167167d264604281bb18d24f8a057c5770b565104057801312f32cfca9b85d492df17ac2be92e692a3365464788830d5125069438a9a920b0ec487492ab2ed228aa480c329218923ce238847515b5239e34888a691c74d5468996bc91bf1ba43ca44fdaef213f2449c48908b61342436c77b089519ce33980170cf1047600b811c90af163c42ac5650ac62a1a3fec6410ff920be18a8ea28ffb24f449d8945174a322c6ef8d55250a19f4226927a8fbb15ec2be89008f974dec026814381da0dc42f593a502851f0e3b9891c8f73088c59847b195223de472f479d872a1b8434e87dd041a4c243be8e5727ee5a2c22297030ed3) (ReplayFast.packedGroup 6 0x159401a80190056495c3d08b7502f20adc287880502ee225c1118f7707022f24ba0852b0c0105de006800f001603e449380171f6600e42ba80232b9a1b543c0893d17be1e845d2925702f20adc00c80350aca2dd4287880307ca20e440388ad12862c84452802b06fa45d42178b1908aa24bc59e84e481f303e465e8177004600e400781a3075e08741e381f713d64ae49da421d8046573411180390aea1e144a188610daa47320d1c0232b9a00e42ba86d517c905de007800b001a225c01c85750f0a25146ef893b15d224f45ef80171f661a8c01195cd007600d400c802b1c4a088c7bb840107fe068ca0d812116b64a7cb20863f0f420efc0bb41a392762ba41118f7707fe100418b8c8b16be55bc4c041a192762ba4111894316421b54358877506ce0d8c0d1868b0d6a087464588611c8603fc0818a130fb244d416640f9801e002c00680232b9a00e42ba86d50f1224ec64580f92c820b7c00b8fb3250e04843be405d974a35b2011c00d001e002c01d805d2656025c01c85750f0a1a8c01180390aea1e144a28ddf001a003c00581a1124e00ec712941b02422d6c94f8bd5186d008e49d8ae900460e6c9598229045633d46458c792856003c006800b002e3ecc01a8019246e040c509928480470174006800f001600ec995809713d6084c0d08927007215d401a80190046246c16f80f90b364de4b2092b50da61e244a1893b128a2c845748c8b1bbe1aa4a0d92f1253d008e02e800d001e002c01d932b012e27ac10981a1124e00e42ba803500321e7c3c2894312762c845748c8b00461b2c3788edd2c824ae49bc92b50d524d1ca0d4023928e1fcc4f58213001a003c005839b00460174138826f06da0bd476a92b48343003c005800d176e225c18b8c792856005c7d980390aea06842b2839b006a00640158785127a24ec5d288a5114e2ba42c686010bfa282c2198f7709b2141c04b81e30d123ef414882a305312ede01c857518f250ac00b8fb30aca2edc1878bee976f2edc01c857518f250ac00b8fb30aca2fbe5958785018624f45ef800f257227ac10992592d360d525dbc0390aea2edc6728cbc976f351c3cf8c7928560df401c85750342005c7d985650736003c006800b006a00640158bb71fc22ae44ed893d128e2dd445288a70fe617f4219868d2496141c641978883430034007800b18f250ac00b8fb30aca00e42ba839b006a00645958785127a24ec5d28ae90b1a068444b92f5062e3ddc0d2809f114e282c21980970c862b720d0c0390aea1e144a387f312762ba449e8c792856005c7d9856516560e6c1be8bef084a108c0ba819b060231e4a1580171f6615945d2858d114a0e6c007800d001600d400c802b1b1e068440188071072203c8ba8f23085e2c626c7cc792856005c3218fb297df0df401c85750f0a251c3f98c792856005c7d985651656030c6c78c792856005c7d98565007215d459581790f0a24f449d8ae917de0e6c007800d001600d400c802b1906190c0d04d8f875e0e6c00783c3055e27ac95c84272a42073c95a41a18aca2e942c688a508a2141c30291750142068441e883b0fbe2b6458c822506c5320e59581790f0a24f45d2858d12762ba401a801900562254401830f256626dc45381e308661f625f7cc792856005c7d98565007215d4007800d001600d400c802b0f0a24f45d28bdf114a495c2c6933317da1e8415b850f1006201c41c83e522ea10bc2958b1909ca1bfc453439b98f250ac00b8fb3007215d4007800d001600d400c802b07d62fbc65e8785127a2e945ef88a50736249c2b287a126663394af0858d075e0f244f5850f1816200c1fa83f7028a203c8af852b2e810e6e01c85751906506c006800f001600ec712812117aa0e6c95a8d658c7e36325f7cc83283600e42ba800d001e002c01d8e250f0a25146ef8bef124e04845ea8b5b073630de95a92f12c812fbe01c857518f250ac61b83eb002e35943c289470fe625146ef893d1852003c006800b061e00640158fe11b1e107420d8bef0d0d363e63c942b002e3ecc2b280390aea30dc1f58d650f0a24f4644cba50b1a1134614830f1599320e1f58c792856005c007800d0016320c48d8c89186e35964f5800b17f605a40c18c5499130fd41fb8c891a8f282c04b4c8998f250ac007800d00160c3c01c8575002e3ecc2b58035003200ac3c2893d1276229c5748c8b0d161a345af8ad91a0a040cbc64bb780722edc2ba4c83986e0fac1fa83f72d6200e42ba8c7928561e1449d8c8b127a22945ef80171f6615ac006800f001600ec01a801900560174948809716be203c64b89eb19060ebc1e483cb1816200c0a285090c09320e01c8be30ae931e61fc800d001e002c9478039170a15d25d6c5651759282e006800f001600ec02e932a93b700e42ba800d001e002c01d805d0d961b343628096919b2d7c366856b19ba11dc71e86571d45228e01c87850ae9199611187b51b4225843ba8d8e83a349dc32a8f9a81e715ac32a8e4c80730744b20800d001e002c01d80230cca134c01c80171f660744b2085ed256a03cca0d87ed8c821ea62b58d7e8ccb0744376964080730744b20800d0016003ca158039012e1cbc33240398dce00e2332d42b03a2590433280f328360034007800b0076008c2b189270bce1bb4269466581e6506c32581d10f66)) (q (ReplayFast.packedGroup 6 0x5dc7368eaf10323f7a4b6ca47142e25b452448c9929e215431a8e250f9e3de401d88c91496292452a910912c225946478ddf0b7e36ac34080f51bea2912464c373129e18d471287cf1ef2232471489691d8a29e45428a69237e361a762c6e9129e18d471287cf1ef23b14726ca871c9a46fc5354ec59dba36ac758d77b11f538a6464894f0c6a38943e78ec52ed21bdc42a8f791d623b747148993139a2a4c6eb8aa29dbb26f44c18a6d1bae29da766c3ab074a06d420b4ec586e63de453d8a79150a29f41878c8324762cc437980470bda086407a81412c3a0afa758c6f71ef22a4480e8a6a9193253c31a8e250f9e3de44648a7b150a44244b28ddf1b565da45344eafa56e25844af89651602323c4528ddf1aaa2c245a28ea3a2be17f495885209193253c71286350f9e21547bc830f1192263c4fe8a8715364adc1fc8ea3174a30a46aa8c9d12c225944b38883191e377c3f985bb168a36ac958867d2496148c9f5943509013a8e4af87b69193253c71286350f9e215408c8f791192237447c895f1c9a16fc34080f5038233348848fd69c9b442454848c9861e253c31a8e250f9e21547bc88a51192262c4e28a911662229c8af85fd1b46029c0ce81070876078c41548c986fa253c71286350f9e21547bc88c89c8730a46ec8d4783ee1bbc34c48c9974a5d145848d55114a0c3c453915f0bfa10cc283852111f6220c64792370b76053c6a3847311911486a1e867d029e14844644e3d9966287a71dd005221138a618787b11fbe2a544cb89d11516375c5544e25929e18d4377826e9baf0c3c7d691089ba7220446e94f32911363e19393829a8f2294453915f0866053c41e88ad08a934965258cb31441347e54d85652b8132f66218c4d1973103c206800a989b310c3e48c4d192319bc0054c8394d229ec53c88551aa6382c66e4c79878a447a631ca2318c62892636cdbb039e552c01781a5084e2b1c3438889055e38ea631c30f245930de50b8e3714892fbe5228cb914912ede071807c97270c3c6d74b8f8ca234925a9cb5315412d9e5518a412cc2299a58ccc8f1602215442b962695df159492b858d266203440638aee96070a5cb3e42ff8d160bfa505c2bf010609ca4f5c57d0af601f44edc4670b6d26065c78aaa85e7002c11a82930e9a0bca493c2351eca1b0a2e7c5d50b9e174248dc6990d2e085423480668b731df44c485b8914728ac3948a24912f1b8c3cdc399191916e658185b88e8b191453b47438e961d3400546a98d865db43ae45b98ef60c8ca9545858b0e161403e45758bb2174c24785f6873706f46eb408180164b4c7ab407f8ad60e6a03ec07d010201fc005453794be347c511452b862e296a238c7250d8a08646d044018e4a41621ffc1e9046d0efe9378b6724ed0e6e32a8c9124dd0b8e00b870d0e164bdc03292d8803319bc3368018859b00bc018935885231bc455e42718dba21846568d83172612ca137c7a50d2e074e28d8c6c834727844f28a090f3627c2098d4df0f8e15143e4409783a6064201dc1310d46025c5e287cf00760c841eb9373034601241378271296e302c3d5877d002602d41a8878d0f1e105c34b808505c63312138c321012e02fc3be426f86424cfc04b4131812e0c8499f81310076287c5e280f90f9e3de404b832107ae4dcc51a8e57017e2fa4605890307d64f62098c1310347025c5e2832107ae15f40728dd306a208543c78ed70b5104c61eb832100762f143e7809701f23de4137809d06fa04c41a8975718160fac0d1413187ae0c8401d8bc50f9e025c07c8f7904de4dcc04e801300220df43c681310346389c1f59473017e2fea137ca9b0f5228aa07cc097002600445e287cf059203e458a8f2927463c441c241a390aa068c510896d14f5087651287a91529068e937896112be259464788a51bbe16ec0bbd0251aa250f430085fd0a46053c21a883d116a354c2404097812e3152098ca2315462a244b68a7c81e3288c69f8a6e812f2f143e7803b06420f5c07c93ad012e3b5c15d834f1c3a1e343504097826207ac15d809701e206341a8878d25f21a5a078c0f100ce0d4428d878d0d2d03e631482c880770f5c3d3832107ae0dc41a880e72586253c06e803b069e07ac15d87cf01f2020c14d809700ce315428d808509de1c2c3af8e29181103e61908169296e105c6054097810201fc03e803880770c841eb93c91dfd00d62ee848f0dce37ac011c53709a5003e52b8a6b1ff2286a006cf69207e412a005c00b001a003c01d80232b9a006404b89db2c3e50dc39286e32c82228c4a18e71121900ae309858c803300e42ba80232b9a1b5407c942b0f1224ec5748b9512862c8449e8ba5001a003c005803b006a00640158e2504460fe4970836923be1dd43bb831b192a05dc3da86b30c7e16e40d2874528362b642eb8d0508e210b4b2085db0b1a249a0bbcc630e8614b435a40f9802e3ecc01195cd007215d436a800f001a002c07c89270aca1e0449e8943174a21840bb891b0346088c2c780c3043a49640fb91cc843b0034007800b01f2249c00b8fb30aca008cae680390aea1b545ba844d0f0224f44f5830f125e0a4487d869f09f6019410b41a3801e002c0068897007215d4011955b2b9905de01c85750046573436a800d001e002c07c89270f0224ec574893d114a2f7c5d280171f66) (q (ReplayFast.packedGroup 6 0x2b8c84b43d1948e29641d883d1185e0e4a35fc48f15821bbc24a8699042607dca348ccd00fa125cbaa82190d7e096446f8f670b963f3c3e785b10efa20ac18680bd18d23b7c39ec73d185242e45c9908915f12e4e82085591fa628845c98a4aa17f297452c8a19232a290a85cccc1212e299a39ec88123be1cf2859d4532c0142be192943b2685429626f93ba93e746ec49f81bd13e619ca84dc831024d42463d38ed11eb942263228a7aa0fb2a4c2b28a7ca0eb29b42b28a68a0df28dc2b28a32a0d328742b28a20a0cf2a442b58a9a93a731a452d8a1f1492274c64a506594961594523505987e62972826ca4b24de2922060c0c100f93d56311861f0a7a3d527c6ca491f1a3fe450b503b8f8e06f43e2503594ce0c4452a47598eb22a12818d1091529409e1b7835083a7074c3d250218bc21b9c2478ae10a8a173a80fc77d061a25946ef8a550002390ca5a8a170432073c5b291e7148940762f0907b0dce123c3e887bd0f32175ca03810d06e940561d79013a59e1e82802cbdf114a1e8430083af028a0ea20f0c68d114e078435943f187de0fc41d99418a0031a7c8418f509fef0fcc8848fff1da938f60e78e3c9ddb0c8c77649a586da26927f9c01725d13fc61f6830311ee216c44c8d51287a15442ab866b0ff22b64021821f04993fb66a98925924a3c7a691c8f9114a348a55bc6cb0da22ada7f5cf5f24ea14fc9564fd78bc2123c60880490045364e6c98c949fa744243228d929f9f3d147364ee194923e34325801714a939067208ee09f9707c49c14fc58f9e41ca7e1c0ff03a13eae3208e5e9f43314476089049f37349c66640238046134c2e885d7010a4e5a6dcc5e10dda36e424790bd0a72134a757c6dd1d5d009e013869e9f2f28645178d6714ad3e4e1a1845f0d3d3e46322900c9eeb4b1c2fe4f69aea65de49564f638b1219d27b0c1bd0ce53d763d28feb0f4d2c8e5918b109eb70c8c7acc32500f93d5e1f58c1e9ea70c0c3dc4f519c3a1eaa7a5c0170c6d35363228d4c9e7b2f143d287a7004e063c20840e181c201f279dc46d26553cb634b879506ea41c471393cd0926548a794cc6519993c7e36e890c9e331f3c789c7c90f8e5c24788c5450ce53c3e5348a7d143a0a0c53d8eb7039e30ec54287cf143a38dc48187f307a22964712ce250f4930ee3228c3a9e0733346ab4ef79b2e38c2776c321064a0a64220807c9dc70dc49fa4ee18f4e1e940c7806705860c2c7f14edd9d8a253c9e084fb0f5614fc0bb90509d8b1c44ba98939278205dc3d54eaf921a37ec5714e6d8dc25dc434c803b27821a5c3d5955f02ee43e2721c6e92ea939063d28b410a3643ea71ed1a91c6d38a63768ee691d30ca403e47dd802a3f6a071c0e3065a1a5c23487dd155e386c3148c0711d21eaa3eec69903ee429c53340e38fba299c34b869908d211840fb8211040e019c03e80e30b5218cc8538aae8fbb1f7465a8579065a386e34b86992ea624e46fad2ad0a7e1c326decd9b0af21f746d4c2970d2e337c9568cd49b3716743be86970652118403e43d3aeda0f4c36246bb802a0044b5b86bb0d31361e666877c9a4b22744a9919b26663f0a68fc3210755337e386853f0e212f5e5eb8c94999b160c2c0807c997f16ec2e08641133931e6074818f0b512ac62f5837101d604fa4b6c49707324f8a30dc49528e5135652a858b09aa186a1c0c303039e2a6c7bc868111f2240c45287f322be340c1c093b88c373204548803b0c35135652a896d14ee0e5437391b50bc2123c02484d50d8125b652a896d0dc25a7a4b6c559145638dc47d8c511d82295448294651481241618186dd0019186e702861b1ef1238e14187b088b3386c94343958de625b454285e70f320e5452a896d150a179c5608a9106e628ac07f89050f52583c603846308b2030c86f88e307d62ac23d4ca9115363de43d4496d8b161c3c2c5839512da0a0c16489691f2d25b62c58ef319020e547bc8c78872b0e5489f8a84872b0dbc7798a910b16158c4b68f79072a25a430d496d86de3bcc5488563007625b470280472cad31e62c58c7905063bcc5488a55197e0c3c25080f50b7e23744728c8f1b0223ec1b28681083a390a250c5ed008e1bcca6b8ccd0026366c04284a109a532fe2c58d1e98f3162c4b495c112db25a4779803b1c0923261fa82fb04561ccc48b89231242220c7208ee490570ca499f4177929e18d401d8e250f9e05dc5258a550c8a36f46d58a452ed23fb240ccef3009505de40c8177129e18d471287cf0076232435c896d105622fc510482b929e18d401d8e2502ee206446487cf0d7225b46d4856515e626b44b985b1192a0c3c598896112be368c42188a503c617f4300843b033a029c41581068d731ae454d496d8c8a2884069896d15261ba463c8ffd0b2931e60e788d9174a20dc47c81291c6e1a1c01e8cbf14d925b60698645039e27244fe898f0ca2193c39783f9061e41b41e283c312da163c46c8ba50fe623e4444944e92db4eac6d048c9ac4605da40cc1772c46253c53d86351c4a1f3c5428cdf143a073c322898713ea270467685570aa20fe48848b3112ce03ec3f98ac718f2109a0bbc94f0c6a38943e7803b1ef2215446495c112da05dc53c8d7f143905de7bc8d251c7a0df48e1896112be25945808c8f114a377c5fb8b091aaa0bac2dd8b450c26) (ReplayFast.packedGroup 6 0x327c6248af28f2f27a44da897b142e292c5238a4514aa294c3228d7711f623e45808bdf15de0f243d0460ba0862a82156d0a722f109968749045142904462bb8c6f0afe09944158561199a044415683eb166e53dc3368d490f8a1c9430587750352318a305cc6f04ca15dc2bf882b0ac2333408882ad166e53dc6a4866d0f8a1c9461d81a91e1a182c3cb4c3b8aee1584523830f035230ea59bc57718de15fc1328561199a0444156909084cb31bc1328110934f23ec4a9965b0b2109962bb857f10560fac66681d70ac209944d342ad8f9e269c41587cf07d6075c132410b986e294c0858de684cb2c0413289e9136a25ec50b8a4b148e29145298e3d07922bba132c88310ee2c041878cf5059a2c4409483c71bb20cd464b809f1086256478a87f3055904a65148af31505044663785770afe160c2b08129010a19b408887c90f9a503c3e785430bae1e2c13289a791f6254c61b8c970b2328a471b8a7484cb20ac5808b370d1209945148a530b222a0a132d5db22f104a663785770afe160c2c08ccd093609943e487cd0f9e04a42eb80f50222026cb848df1060e596c4a989571062220c6ef8c371a3a5cea183d761145104a63e7804b0f1e1e2c094875b134e282cb5b81ef04ea0c1c388806509f5269e786882b1b8e27bc3cbca2d142e359c5224273878e269a094c78b0f1e1f3c02580830ea209cc7868dc71e1a1e2c41591790b8e3a7409494b28b8f28cc50e8d6714d10996666877b0b8e19bc0058e930f8e1e4c3cb8f6504ca0dd2749c5770cde18fc2b087cf0f7a39d476291791d2637e2762ca2914a632cc5414e93996652ca73ad5fb199937de3a787510015371e5148a53150629d4094c0d3025136be38a963a98df31bc2c1858106ea1b8460486990b925cba637d469199931b61ba91bc8c170c3c3054b37966e29fa631cf0d1876182c3448a3b144a2a5452791951c922c42305c8a7108224244678dad2b2628548ca8a36804f33342bb860b2e8608343c68026987728cc53f8b7314f92ebe5268a2d16e6293a4efcbaf10c5182e2bb857f0dc21b2c20881a9105630d44ef860a986b3a4c53449df839e3b242ac800d146e290461d8a3a801b15641818f1f12463144760800c8c1728847c88a2a882306a414386e108220a0c3058e410f9e1e2c48086b9199a16042c1808b2abe1a7c49c8cdf0e1a13ec3af80630a2a020c17881691be25cc2045c581199a43ec66a808b136733142ad4901869643ec8b2870a8d7317442ea81bb1366277c33b460b88220a1c01d8f3d0f9e1e343c5860b2e8633343be85d10baa0c9495e4411850e1b842ee8577198e1df43e786b9258a02bc4c6803b08211ae63708461133202e48d981f302221c4438680831b8d0a1e0d486990d7230bc2ee85770f321df419f81ed050e24046038e1a985f1a5c34c97712abe00ec87c46b98d2e1a64230845f08825dc401d8ec483532b04377975503522cec35c85970d321a5c22f84411d892cee2c080150026178424385d10baa06ec78046b995821afc37797550b2e39d456086ef2eaa1afc141859710561ae4834906520ea034c3678129839e156471b8c3511f623f44189017095204a235cc6ef0d724b722c8c0d31ffa164235ccba511f21bbcbaa8ac10d7e0a0c35c8a21140f38dc53646b9974a23e45d786bf0dde5d542cb8c3718c61afc37797550b2e2e9447c8c3711b21fcc41b8ac105061ae471b8cb31d264e84636482b944629f483e8a6f0a2e1cf20d4c3d1035201f228bcc6f1c6d0f463778cb483531bbcbaa86bf103220ac1e88ac1050602742c185172ee22cec7fa8f7d140e22740d4887310f62ebc85f83ed041630bc3449065108106a67be8edf1b5e06a2503cb0110ee42fc76f83ed1c1a06a60d48a448a2f1afc40c83d115820a0c37797551de6178428b86990d2e098cba9846525b2008a28bcac11bee1f3c6348e6d050617847be8a071676553407a896112ca259c2e985d51b2a377c3f9863f08da534c7ef89e70a2e41a240cc6ef2eaa595c1b7881887a31bbcbaa8ac11fea0f4273acf0f14fd1ae62b28e7515821f3c35c4e6d9bee1f3c1ca4b3ba7fa289454a8a4f0aca46546598ba50c8a23e455486870f9e37dc7e6482b8dde20ac65a807c966f289454a9195149d1cf65118af314991afe35f882b0e7a51a403e492d84622d9239ec6bf15f200ec56086ef2eaa00542c084950d824084362948f125a1cf257cc7cf197924b6736845f27bd1cf6859875d010a24b235fc6ef2eaa2b042d886bf0d8a3a1ca478b3704323334810977128ca42cc7be85d10bb2364403e869928da02e40fb94071d5231a439e46bf95821bbcbaa848f092a1a640fb82130d7e39fc1e88f7d2ee21c94a34807d013a333457c8edf1b5e290c52283ed0352005c84b901f15c506a67be8daf14860fb42ac81cf14962cec343864701f606a44814edf942e33a450c4b3b8ab23df45bc81cf1b5e41944f489b51486292c52786871c7a23ec47c890307660ed458088a50fe61634213888908a6429488f86430bf92be6247887b1bbe2be452b8e3714312be643d8ddf091e0f447be872515f22cec3e7866f0f920fac00b8c37185f30a444d83b12a1a47ec43d8c232a962ebc4398b7d10ee43a49f28425071226b45109069144a0bec18081cd0502403c5c9c64321252be64398b9518d2))))) (q (q (q (ReplayFast.packedGroup 6 0x3b7e1f694129d972a3c762ca891e5e296a749ca6b1afe286a737d19314ad395e5418a59282628724c4c9891c2601f2717c645146d367e3228a208c172a849408d9f0c15382675486751eb138163e88b6e9b671f448384095aad602524d7c72f29762a3c53a89af1b6639ba0adc15b00f9038e0718a549bf71b6c52048e9864e23a204ac00b0e9602526f9d47128dd37464a1893b03422c845748c8b273e4b8c08287730eea55a42978f351025357623486310a392ac670f895301aa0334580884326621a2c856496f8caa357493743258a263a0a0d6c0e90c5616a208bc0eb06e217ac02681431be62ac40d6896f1c8e045c1928469234a5d641a9496f95620dc42f58df3035a25bca2d8116990b13cc9594c7d9b3e326261cc8412bd12c565b795790dc241cc2f58c1d1e5a3e641e94aff8f9e1e4a570c6e701f12afe143807893cf005424a8e26924f1b9c83d8c3f0f9e40723cec6e708e3123c2388c3e8ed306f49d4455b9582156a307c0eb238113f678484fd13cd156e3e88e2c89fb18fc23693e285930fe452a42758bd60dcc91740f9a04230fa05ec323215d01e613a80790c5a18bc57f80f90506005c16486e10d2e23b4a97930900921df405e83990ab654f46dc843f198902f69848017017a10fcb8f953c817b4c2427e807d017a18922adc9ab2c02485a1c2ca2514fe3834527427580f22bfc13a80f905061b84ac6427580f209d407c8283002e0b241c286e92a5d0e16634832b8002161ca9a43298ba6469c09d407980f209d407c8283002e0b24194857f1c861b843be969f2f261a640f693cc865301e407c8283070a09d43748d13002e0b24a3283290efa0cac05e855b1ea90e1600b807904ea03e414182c918d20e1437085870002319498493431cae51cc22284930ed1161e5308a2f14ae1ca49188dfb1e3d0e1603c827501f2005c164953505061b843ce8c652abe4c249a1861d0a82548a13ac0f90506005c16491b52ed231a47be827523720004521897f1372296ca9a817f05d3192c7d6427581f20a0c373857f05d22b820bfd2312bcd01e603c858701f20a0c3be80bd0c46187c1c28fc880f303e41418275002e0b24370817f1ba23a0c3d586990efa01e4768417f81f20a0c3708275002e0b2455f8b15002a183c1cc976d0c3a188410c81f12d6e15fc0bf818118d20d54a9a80011c11183e07c828304ea2c54370860f2eea3aa2307c01701f209d41418b150dc254f42368abf0592183c30e8f430ac21dec0ab800b124e0834634808900024b24bb58a188c1f09d407c8283162a00543708c39002e54f423682c90c7e19cc4d590e10362055cb0085610322183c6348e050112030cb5b90950f6d30e600a80f905061b8400b81810c421a644d581e92c02183a58ac6e100fa4c24870861d0f360e6424a8672957f03e414186e10d7e0ca498490e10c3a1d761cc867286531b8465a427581f20a0c00b832904ea144c7e4467986de2afa194c0f9247109d613a8c3909f90b7e24a86c084eb14fc3ae973501064b4a07cc6290f5609d4b0780f9241634343c586a10583062c161834d07c109d607c8d0d0c52005cab6947f180e396c0a285eb0f161e3c2f3804b08d20b7c63f9199030253b41f082c3058209d456a921d2bca31f216fc6290af211842348fdb1d061df40f8815b05bd03e607c8629162a17742f58679241632143148011065119e63148678962b18a42bc85a70cf311a49e143298af2005c0b28329162a46b44d58679242620426f3c37311bd31065458a251dee5c820b0c7c918820584207800a9bbb38bc3424da58f9e2d869db87a490f341cc5104745924639c44418f2716c1160e5388f1f1475022e2bb857f0b061604666877b0ac21f3c43c808b14da29dc5228a310e8a3694537408b8afe1f3c2b0877b199a16042c1857710f2022c5258a9b186b2a4c5c9d675146d022e3e785610ef633342c085830afe15dc01385e510f22e4c31f8645154654d49d8808b12020a5c66f84fb0bae1c34031810d247e05a46f84b938aee15846d588f911ee22945ca85fd22121364551808b27612d8646a88fd0b1e1a1c061923490f3075c3e886e10d3230bcb5b8e7f2eda1b143ae846d058e2d8452a8a41150a2a6c53b89a313ba284418786dd0606156480b88d510f2227c47e9745161239ac6788b931b552d8637086992d6e39fc3928c351b8e28dc1fc8b611e3d30d6370869903ee2914518830f06060fe49f28001075e30d452b4dc78c8a46fc8844c758e2a2a52637c29719bd318e005810d0bad312639794b498771a8c5168a5521420fe43324c358dc21a64b5b81eb18ea39fa602c303078e442c28b4b378dc25df23cbcc9712a61b8443b8efd0d31145e18783f927c904464528e66804f04442bb8ccd03ae15fc0138a17148a1e5c2ac8e37035223ec7d08a2c804f15842bf8577022230d428b81a9004d145e28b8aef1509145e28b8b370c8a34c49148a20966f3b143f7cfa5192d145e8448a832b8a377464b40278222104428b80270d31145e2bb8111186a15fc2c185810ef615840fb96b70a2e1b2c78686c50b923b2a28bc7ef150a2a6c515851723291fbe3f78a1d262e2cdc51947ef8ab230140698a21142a228c32287ef1e3d30162c788cf11b22e54448887d06760ebc1d885171442481c50c4b379e3e54ec6024aef9456) (ReplayFast.packedGroup 6 0x6b42a38a2f0a4a1b8450c858714ae33be71b883584e223f22a3c1ad1432151c0d487968a8f299441a8a430a8e255c6ef85250dc206b450c8e37157a295a3cbd0f114b5161e3708abc864b07dc84541ad8a4a3964292883514863df40d68a652cb21e5a0d6c5250bd606b47328a66835b17ac2928275106a0fe42c386e10d32386cba986970c5206b419248358a4a20d45f3c275236a045a464c3031192216c4308b95113e3d3c60782b32302411a464c6e1119124d61fb81c3084d20d649a836f00b628640e78a2f0a4a0c0c8788a5b006a295c98e803f1c6e23ec481883118a21fcc09388351b0524d62928a19126a28bc5d185dd14b643645f349358a4a286449a80171b7a40ac52d49358a4a25ac52b8a670dba156429286a312fe26e46348d07277224d4677889c9c0717ac9a94d11850e0f4a5f3ca670a4a1ba413a855b1a212c7e2f38fb6941f07a410b493589461cd449a931d1a52247c39a864f17cd24d632785590f5e149437482750ab6286452d81cf08124cea483c6e12ee1234e373857f01f123267fa93128d4f1b847fe4271807e21841389003262514964698a590506297435388fb1602149437690a88d4f234c1418a5d0d4e28640e78ca514ce1494376897f1372434c34086870f26191c3e78a651192236458087f312a64ccc3d083c9141d2326469828314ba1a9c50c81cf14b21a043208a5b0d0e152429286ed0aca42fc2c6844d1c051a9e29286a711924d6c52148c9945e149437688d314b20a0c52e856514be0cb41878b731c362982292c5251efa295c4698a590506297452f85650d9e15647d58a5b119242fc2c686a70bca1134517804d21da088c18187452ac61dc2464ca5f11a60a0c52e8a571f22299c3678525148623545d28b011ce223e44a98e371b56151c50c863f14ca1a9c46087251a51149652b88d314b20a0c52e8a5f0aca25fc4f689b9120e299c2ac89350d4e0dc4517804d04463eac52d85e51b961f3c53288c9030e14943238ad9027e2e9458088f912a63494343841d0f4104fe2c780c3027d061e6d588fb11f22c045ef88a5216504fe1b89483238204fc0e0818701ea1a1c58f921a926b297c02596571f2d241e52b88d3050629747c88a5e91a73bf452f88d31fb2045c7cb48d394be3bf45178a4311a659d453348d39dfa28bc5218f7d14be088c46987cf14ca596418187a11c3e090c4a9895903ee030c44187f321164d640b38429009a03d42f5923491a73bf45178f7d14be1b441118b6b14ae241c52d8477126a2984344872711a656cc1f58f18926b0c0c5b58a57002e29745218cc714ca596449a83eb0f8e39ce3928fec920f39cc2f58b6b14ae3bf42bb90ed1a924b5424d85d10baa425c33789072d3943b652f8a2f0da2298434487271b8139ce5b58a571dfa28bc5218a5f143239cc52d85dd24413bf677e836f148643d452d8ac114ca59647be837314321e8470f895703ee377c84590eca1eb3bf41b98a1921e3341c53390d9802e1fb452e4efd8dde2f6c52d89490b62436400b8a5d26f63bf286cca670d4e4362705ce0b250d43b671b8a56a137426c4a950db8c8235f66be9286a1b3341c50c4d119a222862869c5ed0bc2286452d81cf194d4326ba990829deb17ac3cc46a786e61a9c86487cf1de91a9e53286a712a6432a353c6a714ba297c64786ef2ed25d54867ca57250e296a865c5972cb5432653386a714ba297c8848961191e06a452d92872ed2295a353c373002e0a0c2f59509058317ac63f960f180e0b0435350c595760a0a861c7750d560d9a252ce7116421dc42528de28a4b193c321852514cd0b3e29882cf101d42e67ad83549cc7159473150b392fe15942c787a102f2163428789ed056e200c1f288390bfa10bc857c71500e142a62b292dc80e3159430085fd1bca053c03884e4a12f19b433793288b37166c10680e4a12b0344595508d8a1e4c9a834c65124c61a02821c315019a0cda42cc859045934f618b87df1a0a204c5e48d3ca08306eca1450218f9e1f1a80fc0e50ef921d643a858ea03b5664ac549d38f5e274a4d7c9af155d00de00b80368417082c52f50178eea55a2169c5b105a53f9e00b9388956f1b3455b46119a0e1842784c5811e11344e2bf8d12821f0c4408742e58b020b924d4c15f135106b62bc81ac8cf30c8c33c4e079c0e23a22bec7490e1505ae2bd90a881cb15ec0b5407d81ca01f20acc15900f9057e0af807c81b7036c03e40df81be01f206ec0dd00f905960b2807c816702cc03e40bf817e01f205cc0b900f902d605a807c82d715f403e40b1816201f204ec09d00f9004e009816a82d3004c0b44011802205a2245c48b0bc6175a609ca5f145e3f9c6098ab89fb728548228a1884d7081c135826d0de2012a73ac5d70baa19bc3368e749fa715942298b748a1715942858b748caf195c8464fcf953219045474b539a622d4a7d0c3f510253dce474877c9dfb15ac32082d3191e23ec6a98efc9b7b29743f68a1881c736f40714f678dde2af26cfca1b1b3e36aa7acca372c2e2a4a7aac8551532578c5149205151d3d0e39e8a7c9e5f0fe45574f2d95121b4451a4f0f93be093a784cf730ba1006600c963300713c0639291fc8227073c51440bb8176044a77eca6d1d5a286a77bc0e90bd604ea169d64d0b7e33741694ef39106323cb178cdd0a6d)) (q (ReplayFast.packedGroup 6 0x230488086730dc240841f5807929be00ec6ff8727152a2a2c2b5830f1882449c5888a3b0de65d2469151278c1e1c943e588c1220201e43938a8b152a15ac31f8887108e33743768a70a2031b8430787250f9640841f587cf1bd6061c0d49101223b449c393911d1b960ec452751018dc2183c0d487cb0e4a408446087cf1bd6061c1f5863f153a3ebc51c91291bfe372c51181cf22024ee2894c30307621bf44ae51278e4e28ecb808a24a23b1c9c9f94eb99d7229f288dc0f10e4e549243fc87f1c61365e5258a171c62365c5894d238c1e1c94460863f00f243d42ac910f153a2a4c5448d231aa1443e3938eb9152a3eac5455101a862228287cc3b127c91f2e37090f68c1f1b843e5414386e217ac0a1860e8f971bb4af290f121ea1bbc87b801701321564026872713a2265c5028a3b152a359c5128583149e1f2c53f85651f562a2c2f28223027e2e9458088f912a61c7c3d082b70ec5160e51d8303192e0f1c4aa89591ce21fcc21481cd038e160a3e5c5eb06e21f2c30750f79d922a8a87aca6f0e4e29c2878caa10e4e2a9a876d74f1541279e37089e6a1b338dc53b50bf8fa205f2754cea91eb602f427c8495040621b27c3c0e1018108be043822f2a01196685286050bfa053c32c8f869eaf080c3c94bf186a608545f885ab06a211847ad43539eae0d4a707ce0f129d428639a86591bd93ca63708f28a0cb08647fa82529ea341941eeced707ba3d42832d0a120ca5cda850c59b210316b4832c4692b913d4676b82151ea20d547abcac91eb53d4676b82150b4a1a7a6b2c32118aa3b5c314821518133d4434f454b8c86152c33e411b8f0a24f46148ce903ee24ec574837d1efa0ec419a89470fe61dfc1bc83ed1a3a33ac763966f0236086417a8fdb04da1bc48ac4897891e225a02fc06500bd225e37186c529c24d0a337d0810bc6043444b85d0851717945b78c090ba619bc1c187bd1cfe1df46ac823501660a2a499c35f14a2072c4998a55214242fa499ca2d06be29440e58a4d142e35944994deb8f8a1f1c20683829acb1c945288a2d1b1a18fc7ab87cc92671b541118a1713d225ec4da8787128624ec5908ae91b5a1ad478587750d16430c1b180f707ea34144998d8c92d7325452a41cb86be29444b5878512762e540e5910914a9072e50b835f14a2072c5298d65142e28b438a8a4f1eae51d20e5c96b06be294450b81cb149203fc516926d108e25144b841cb8f3e25ac2fc835f14a2285c51689e912f60c0c36d81cf183e1e241f68945128e377c3f98d03186e0adc86c8179039618fc6f58a4720ca2caa86cd34b112925ae525835f14a228b400b82c9183e285a48ec001129e061a1afc375123a28b450b896b148a00fc0e786dd186e23ec481883118a21fcc0938d8306be4ee2869c1cf1d5b15646ee496b8dce25ac3cc8a470bc2292477087f4923b0dd450b891d0506292c83290d3148a36dc7568a48a1a7285c5168d67149924765168375149a088c50b89e912f626d44a48a450dae00fc48e8a490bba02bc4cc80f50606360c42d886115d24e7c44f836906ce24d41fa831b063223ca85fc7af05922e1261dca4d145a1ebc3688c3a83f31c5453f8a3b078e2a543d089590fe64bec4a98877129a15944e88a05132e073418782471cd621040fc868b217d160e2c187310e661c7c3909576a17f0f1c38f9788a1673fa4aa65097a08e36727b2c3210efa333410682971a4e3d9466f875ea08f55941fc95e52a9a258438a88831b2a2a74bc18a3a9f373e6c6ab502b9e5e5b02801d675153930ee61d8a4c9ff31ccc8974fb785e2577a7cbcff91451390679e8e409ec33eec1e94efd843239fa732ca2101a629ea70dc52b16e53246b4e8328832f190449e893b128a2f7c6458ddf0f420adc0cb43838cda32420cbc8a50ad616fc75e86812cd2229c30081970152200c1c194489baf15ac569407780ee1b1a6dfc0d310e9239e18c88e69b7b2b3c2ea85d1021a1e6a567cacf1999340632f933699e7254c4a68c15172a1e143db8645152d27ce4f981b3002127ceafc81b302d1232633e86810a1a34023b1c7310ec633ccb4c47978dca0472292c30f08150cfe32d83fd0f6d0ba6b9389f2830f14943708186835b14f47b041878a4a1e5c0c3848f217a03e436286bb1999061e6de82e914ca1e5c0c395070a4a299c6348a19035a29644bf89ed1372295c6df930f192a311c3928e7f1c32356419f82131d5228bc52e865b119136fe0d68a590a4a15843bb856524562974521836f13ce38220c3c1ad14b2005c52e87971b7a2994292944d28d61d2452b8e871cfe38640c381e90c7e0b8c3e6479785d21e5c50c4dbd85d228643cb82e90a4a36f42f0848f00461afc0244dbd835a0ba450c852514ae38dc47d88fd160236f400b87cf217e05f41388a2e9b7b286452b8e3711ee2e545338c692462104453042e98a4a0ba4521969f183a46d452d8a571b7a1f3c533864b1b7d36f60d68a5914ca1f4400b8a5d0c82061a174c2e91b7a299418785250bca1e4c3e78a6718d21e746de8a650a4a17943c987cf18d2390c196828706550ba617481ad14b2296c6de8a650a4a25fc4dc9771162a01e43e78a5d1ef2375c53342e9835a296c6de8a65061e2964292897f137241c43e78a6705d232726dec30f065a59642c3cff51c3d151e6ac8e7e835b) (q (ReplayFast.packedGroup 6 0x42c72c807099f3005c3f68c7498831d842a0807700e21f2c30780170e4a310c31f85310c821f346fe898f13922a545108c1907d61cb467f8c40940b021c04186731b891d862a087cb2a6515063e58541002e01e45574541821601dc3e5860f0a82419c640856b0bce2bfc54c45418a82042c03b80710f96183c3928e87252e12342448e590e022a141ca8761065a54d434b8d8f11d211943be80bf046e4f04a5b487f9a3244323b0c4d526b62952380c8c10ed240822a0c72500e201dc08584a3154e267c4ec8a991f9e3a1c2368e59150616ec58688dd174a22946aa86010bfa141c05084e10e023e9c18c88fe82171c94038807702161504a04887f0e4a183c03880770216150400b8a0514ea3f3c2ac8e8708da16ec4708cad0ec23cc2502d40b0e4a01c4085801710fe31d43208d5311f6323c50285ba98bb29d47e78a2902263ab2621c715043928162368e8690ff1c9403880770216150400b94090ad631d454c4541918240840de86730a823a1a3caca6b1a7e287a381c95b1a7e2882192cddf1c6d042e3e58a770216290436e832500ee2a442ac80710c1e1c943ca8a2b0bd61e4c3e8807920ce3de4743846d0d2e1c0c2dd479580ee1f2c2ac81cf0b06172603c956482170c943e58a7700ee156403882751456073c2c180790215160e54890671ef23772192c7cb14ee01dc54880710e4a2a14192807915363de46a988fb191e4444743432580ee01c470287d1162a17c2085c7cb2ac9026667c8a9080ef01c43e5860f0e4a026485e9113021601dc0d48a77025328ac6778a40821701c404c860f22261c9485e91bd064a2f6c16f87d1002e3dcc2c18a9914522a0c2c88a750aca23ec6778b01147e04a4a32810a8b0701c4307872505be02641928f73222642f41c2d4c312ae377c38a91d4864b1b042e4879883f30fb471e40f187da0c5caeb8360813301c4307872520aa1b0c0fc80f101321a6412c83250e2a28a2192c71514ea33bc51f41f981e201c43e5860f0e4a01dc0fc8a2a80ef2bfc3e788c1204240ec62185cb00ed07e60d490bd1d0e29043618a7708da086436e803f0ab212d45b88d8281e301c4307872505be0dcc1b885e501e201e457f8e870d86125c6ac81f901063eea0fcc67700162cfc11a969c81e317940388e050e4a01c482a8373009a0dc430782df1d0e1b0c24b8d590aee0a2c08694452d39026603887cb0c1e2aa404c837306e2179451d8a4f15fe2a9c77e84db0acd02663e58aa900e21c9451280f1149e07e4553902115f202641f590e9030d07e662e8a2481e32894038836f14760c0c04c8ed51146136a04cca2500e21c944508ddf1c6e42f453840718f96183c39290f700e243c43e790210f2a0fac04c872701e207e47168deb030e44741b7838483f302643938a8b01321c9c07887cb21ee005c392807121e2230431f821c81e302643e590f700e2183c87887cf0f26005c2f285eb0bda443c87a40998f9643dc392807121e2230431f860f0f9e1e4c00b8a9d1526026460e85eb0bda37fc83e90f5061e36ac47d903d11f102663e590f700e2183c87887cf0f261c9481083eb118218fc3ca903b1446026401d836f026228e433993b90bc222846ef80f08133288c3e590f7002e2a4c392807121e240841f587cf1bfe02646f5887f151102666ff87cb21ee1c94307807121e21f3c511879320420fac460863f030e534c70688a114fa377c2f3911a80e3026439387cb21ee183c0388dff18ba0f1c64b8a2512a621dc0fc8ef506e6160c1928dd883f31f2c87b801700e237fc3938c5d144a07e41b98a0505aa29c2502c7cb21ee005c0388dff03f21c9c62e8a252c46443a038c7cb21ee1c9c00b860f00e228941b8969f1dea1e6488785ed14e101c608c8071039e3082038c72712061fcc512807126c2061a038c7cb21ee005c393873311f623e45ef8a95192e37fc390871f114a2c0450289970e620df47c18a8b1a463ae42b2933324ae1634abb88030c8e20e41f285fd085e01c27c1c017152a190410e4efd8e4a3a1c392860f16363bf424b800b1b8a172c307872505be471a77ecccd0d821b0c24b944498bb293c64b895712b2377c3f98725078e073ca1c842907d61d9c62e87cc9a470c849a34c058aca24ba451c3211e521df23e5c7af0c1e1f2c4518c05262e17ac3e88792980b1ca43e58aa71dfa301454588a31a463e0c51d83f90acd3e0e3d7860f2eca41aa602c7291dfa28ec45187cb154e57943d7860f2d3e30148354efd9146183c1b9911311461ca454595ff1a47228c30785ed205a1564758928c98830c0c44e8d25126a2b62451c7af11461ca43e595e50f5e1f446208a3b07f2341c9dc8a8b114241ec6ef8fcd1c6931063d787cb0fa21ca455395e50c1e05f48359229262e38b46838a8a8f971ca43d7860f00f231043e588a30f5e40c41fc89671a0e1fcc54593b90ab628ea3e5c0790f961ebcaf2860f188219143928ef506e241ac1878efd1b45310603c87cb0e6a1cdc394931718822a2c3228565140a274481883f912c2257c4b28d75077e323c4528ddf0c262d140828f830bf9310603c87cb2bca1914394872520aa40c48df902c8f971ca454a460f8c1e1b84af2460f8c1e01e439287cb0f9e2304810903b0dc244043398c4115262a242b594df16c21bb46914c418f961c9430787cf2076) (ReplayFast.packedGroup 6 0x261c4e08a33148e29e453d83f9061e4acc91b83030bfa39ac10f91f921492ac67bc8855009224763d98b070f6625844b28c8f1bbe2fa4340867d0b76152423684d1089a16345cb47c38dda2f4a1c0c91d02ff1bb401d817f1a5601e20bfc6ed0d321bb477d803b0dda56340da8e2902da4d6c2518f5b041a07dc04c803b030e361c634885502fe25844b28b951062220c6478ddf2a965d341758f791f6a1a045f481cf05423fc451041b58d325d4c34b92ad08ca116c043811f0915026652080990dda01dc7ec8a850d2e1a6423281b50f864d6c01d8387009228ac0c3975307024b642f080228f87290404c86ed00ee06d4181869903ee1a5c22d84651fb2295476e8187206a1f0a0dac0990dda01dc34c81f70d2e116c2328fd9155e06d452a8939214e061c4a7848a836b0264376869708b6119434c8f5b041a28040da91b522d630b2500c5850ef906d604c87d10f5217840da49e3a7ce3d6a3d4c7a9145526fe28c84ce8f6301dc53b89070f61042e4838078813329044f18a2b14ee00fc08589bf1186219436e80990dc241941e949bf93c628ac53b810b1522290436e8559137e412c3538aa28133026455149e393c6045c520810b14ee2a4450889a300ee1b742ac8a011546088c23b8ab10d3e420c2268f7916da12b2558ca4106061b740fb8939049e1c34628872512462432500c07713c6045c2f580e28af715ec2d485a701d24efa4f1c10b14ee01dc3d8876b128125a68f68f1e928329dc3d889018fa22c523d8c7b11509238e551828312811ec64718aa28ed71b8461746b981d62fc2085c04d0ed61ec45428e4714aa17940858aaf00ee24044b48b61050e278c35c4969830e0ec4aa7490180ee391c2f280e28f8731a487c410b809a1dac3d88a851c8e54d4085876b0f622a142bb85e513ce471a085c04d0ed61ec45428e4714822a8c111810b14a904ae095899882170c3c1218c970186254c866888302151ec63b58a77148228444d189dd0b161ec455787c3129e1d644808aa312d229543e88dca92d3090c64b83c7061e2ac2480c7b10ed62abc370969f0d32295444bc1f704e51f0e3b587b1155e061c5f6895311062d9c370969f0d3250fc52a47b18ed629042c58a770ab201dc2f2804d1c820a1c3708aa30506088c3ac86b9007604fc7248b668d730a1c370890101161ae23b5ca41145629dc6b38aa30d531b8467746599c2a2952071c6e101c5183e07285c988c23dca04cca910f8602620dacb6f00ee48847b28c2c81332a4407f8477044633f48d188e50eea360404c4011836a0042245c70d0e2214fc27d432b8e4a1f2c69786c0825304a42c5832b0b9201dc0389769208e46d424545c98bda2a64141894f236a4bacaa9448b8e2a0fe45278f85147504a60948f24865701dc195871526b601dc195856500e217b4376899f13b22834529830f1e5e1ed46d0896112be259c10c88771106229449787f324963f8467a82690f3a1aa454792eb058e48dc08181e70cb10cae0388aa707f24d441e3935b149d06c611f807900ee01c40d88a6d0dda0fe41878da11eb20864362879d08da326c54341b1836201dc322832d047e01c424582dd137a260c1fc830f22120cac7d68a6b13ce179404591c6891719142b2913d12c2257c4b388771b2a22943f985fd2a36264c50089cd07f20c3c6d08303043e33c49258fe121490b7637680770c8a159411f807103ce1ecc0c3896112be259c58088a50d2e18042fe844d1aaa0b72096c48f1c7254f4096839909150b760a28883059a1fcc43b86ed047e0c3c421870505ba172444b848f0f3a1dec66686c507d64c6a2e4c32d061e2de44fc83031bc239ac67890a4836301e403b81b10d961bb47e38a6d0c8a3a120d8c07700f2172432281b11e9a233a2e4c23f14da41c461a41b183621e4a192cf2d0d7906c603b86450bda17945ae967b137a4a64535410b9e4e266203bc0771552042ca1941298fa22daa085ca85155201c403c810b15461a240d88129148106c6554807115461a247ec8aa30da2370453b4129872a2b0453b8a9120ce3de458e410b950a1b8403c80710216419c2ad8bdb148204a4b4f805b036228aa085c10b072a156c13a8a7715223de48698a2a836300d453b800d8dba0032085ca4102162f6c094803b2d3e016c6348a2b006a4ee453b8325114104a62bb8bdb0bba0dd4570804d13ce1a5c4b681292d3a04ac2d488ed1dad04a623485dd167e19dc0d8813b1dee1694741410b953639645488a411fda29da03bcaa900ee1724a198129072a042c2c5875915462b5401d93b082532aa40858aa30d1201c453b87b10d9e06a46e08a408217162c3ac8071021629dc3b581a90c1e04a23b5ca9b1522354c47d876196021d76353947a8c1f29dc7218a411e3e248c26acb010d4e1632085c58b072a042c26a85ed12d2183c85e8db9091e04b4a9e85450bad183e2c58a911ef254d46c786970a834d0c226846d10fd13563ac80492b8236e47bc410b865a46d426a40778b161b843778aa305061d649d886e105061d643778a412aca2a8c554803b2a06061a038c07700e21f2c307872502162a442a08a8f11821f3c81d875c8a83042c03b93d082171d84085876b002e1504bb48c430c8233e451048ab915611523b5c541284601c40858c41236a15043078cff0e2a45e43b58a7e99ff)))) (q (q (ReplayFast.packedGroup 6 0x179c2f085ed150a32045488a2b0fe22f4453388cf129e322c7bc89ba915b07dc1c947d793aa266c56d47cba6ae08da3d6c2b5284a454a3b4c3990ed1182e00b89c8886310c483c43bd88aa397424043398672182c3d68283077a4e9a3d6c0170441182e00b809904410ce600b8221002e0264377952f155e1eb430583388f5b005c04c86ef2a5e42fa3acd1e10015182e7a393a6877b08448414339802e2a148418211040e07dc52a8283160a253c2268187206a0ef43058953160221dca5583391c8628aa37dd46505050cbe1978ec28cb31544321867c8c131dec98a8ccc88c7118c86044a581ca176ca2d90a30b562634024807d00ce121c4df42218c12129455787210e3e29dc55682210cb21bec3c0893d17be2fb45339083192e2954190820d14011bee36586db14822efc6728a548cb32a145578a1113462a6c3ac8ce514aa196436586db177e290232cc78117ca2dd449e83b707962e944528803100e495c41c88ad22ea10bc22a4221955e1c8438f8aad1422268c4ee84671cb20a4455e869f15462904365811d03ee2ae41818a9b128625145f28e7110c2377c1e5824f0ec608848c18551222e191c4644609894a2abc55684a30db21e0449e894517be377c3048a550df6420c34f8a9b0cb211346e190d917da0ebc7318f791456299c54294610642387237dcaaf0e421c5438f86d90f0225146ef894310c239c42ac8a11134627740fb821314820c0c486824f05b2370c3438763033614c43a34609955a1e0449e8bdf193d12963e98aad0c121f2c3d68a7714ce28444d189dd1e7a5a145548a9b0fae1bec76484a5150a2474515800d1d6a2902252c6890db215946f78e631722370c56989430c8e0c7418f84a505f623ca37dca9b0ab20cb450889a313ba47a46b887170e3224f44a1893b114a39c44308cad2306241437c86fb1456247454287591cc62104302844f063a3ef248ec59b07ba4d9a3ebd685153611347318a8507ba11a4a1347ad8f96182453387d3155a268c4ee84a30fae3cf455487ad150a1d6448e8aa3135611345ba94651bf526ae7ea8aa2923b1b3455c86891d922dd449d884117220c7418f842d23c91eb62cd846707ba16b45fc87ac8fc3191c98f47d79fe61f2e3048a670fa62ab452a95350f962a143c2893d185233a40fb8cc70c121f4c52a9535155a1f2c5428a67047e343454d946315520ec44d189dd154643dc3668ab90fc224f44a185730ae230a4590871929aa49843eb47cb847e299c55689a313ba162c3c2893d128630a45908ce903ee1f2c55186cd13560c2c55487e10e3240dcb38430b8f4e09bc34f87a5061624724d5c1f70d1a076457a86b115521c94137869f0f4a2b4448ec6f119891f2e0fb94628c131f2c55487d306fa2ab450889a313ba1e9475d8cc70f4e09bc79e8a9b150a1d641d793c10d9629543c285031682146c5ba89b7165624f44a1870b21f61a7c06a8c29114a39c439286f103ee1824199830106261a6a3e5c7d3155a2d845428ebb0eb21e1449e8ba50b1a11343e586cd0db22a8c7ea8a768f972d845428ebb0eb22f143c2893d174a16344528a55165603544db8a9b06fa28444d189dd0f4e4f0428187190d361a441898ad28eaf0c34566469b8fce201c41f87df085e45d232cc7a1155d182e32c8a6686b30054245411fa1060d6408f82b98af2005c3be81ed0166301c2d587d11ead047e2ee82b91a1a3f64841975309ee0d6424c85eb030e13c42bc8017023e1a6c68b81e712660854106860a8d37081c108860b80ce056caa3411fa1065d4c27b8359002e26ac339811f0e1a1d7c37091bd0d8a572c12c837485733f642f5804b030e420cba984f109ee15e42c580170fa21e3c3c58629070e5c6c3be8e830f5626ac18681ed0572018438682170e4a282c10c860b0c9a1a6a305cc692aa10e0651f8a53292a2a9a0d8c6ed02fd04b60d881290dda02641af81e7030e253c0bf812d025201241c08098836304a4024812d013206c43e5860b0506253c3ab818718d22b8c4b0896711061fccb2a83b70e2a499a305c1b1025a04a4024860b212e1d5e3768e388c1702640d887cb025a04a43058a99151e3f0c514460b813206c43058c750caa4f42305c1b1013204a464a8961191e1c5453f8a251ad22a2a1c0c7cb0dda1f443e188551ef224720d8c6ed025a04a402480990362278c3e88db90f26182c1c081871b1e3c5c713438199f60e04b56460b8eae28021c0cf7910aa4c4216ecf4914f106c637686990d2e085410682dd08ca019c22d94b103624b2c0ac8c0a836304b404c81870362182c386872520a50b7614192ad2cc906c60c3809904ee182c1db94fb14721cbc8294129825a1bb409481b1236a0a0c34c869708ca116c8b5848b2ea6047c04392ac836304b46d9812d02521bb4141817f8d321a5c49c846508b6122a096c6ed013205fc1c08ad505ba2ac40968c3b036228e4717906f20ae28ea0d8c12d09462b840d89002825b36dc376812c95c3291c1fc830f2cea1e7453e4ab186ea36da16ec0990dda05fc1c08ad50f962ac4376817f07022b5404c87cb05b92b5634c89390d2e37d438842dd8bda0e047bc817f0dda026464a896112be25944b38b0110ee220c6478d95114a377c3f98ad515c229245438a3515160b741924ae19aaa113433e976322192b5642a89f514fe) (ReplayFast.packedGroup 6 0x37f43d4891d1412068c04889fd00f218a404989e118fe17ac16093c1180e15eca4280de812702344fc80911a0e37f2048c1a3011a27e4034806b00a201b402780530c1a27ec48e8a0901c627940488a110f9e2f3c4f88e0b0fe1024604889e103462474504808d13f201a4035805100da013c029860d13f6038c4f280f30caa27c42f38bcd01fe2cc44f440918346247450480e313ca0dcc2f580931422024436587988127247450481a30bd6038c4f287cf239d024604689f900d201ac028806d009e014c30689fb0122024c07e41a3811a27e40d1891d1412183414187ed13f9068e48e8a090c1a0a0c4fe89f5011a27e4034806b00a201b4027805313f6038c0478fab194a1c3c0d1408d8c1a247450480e313ca18541b7837313d2278433f8a0d15820a0c04689fc8cff038c4f2891d141219fc30ac91d1412038c4f286150dde2f6a30ac60d123a282407189e513ea0a0c4fe966911f623e40d48b0117be283492b8bed0f42325c06189ed075e27a419090268c1b038c4f2860d28ca27a2306c60d0c2a1ea6506808f07f20f1c69d46158c1a023c04989a313f21ea434286151205268e07189e5123a06a4504460d81c6279448e8a090dd2023c0498a111bfa183450687cf1bce350c4f089e9011a38b44fc87a90ad63772306c60d123a282407189e50cff0dbc4f492410cfd183648e8a09142218344dd89f501c62794374808f01261a1ca2c88f917be0a7464b90cb13f227a44d18d56937724745048dfd01c62794374827517b627844d5c7ed13f11836036806b00d2014c02780510e921832337cccd091e19ba4d1cf99199926161ee85ad08d211848cc90b8923b1e144a28093011e24366ef868691c727ac62b48df8de2084c1a78cb71eb51fc63208fb48f632d049e047a98c82192c6fe475d9856049a102d379040a0392387c7cf14210236046808f13ea15946df464d9fb204b2071c64d00d201ac028806d009e014c07189fb0da202440478093113a23ec49187710e4a1cbc50886830c7e3a643e6464d80d201ac028806d009e014c07189fb0da2193233fc3c72a191936628806900d60144036804f00a6038c4fd8091011a5692306c7152aed17b621f8f72870f118448e42518f02159466c40e38c1a07dc0718091011a024c2f689f1070e282437080710dba19fc12882190d8a11b4afb913a870f17b44f886df0c1a07dc1c345ed8bda1834371823f0c9a282474386c505de0ffa326c6e30c9919fea9d913a8bdb18340fb823f091e396433f85ed141119fe4fa89f9011e024c09687af002e37f4320867f11f62c04990947a8673039cac68ee681c7038c19c864d141118563f986148c9b3fd42f643398672038c11f864d13e2013438789f5028633bc4f0470f847e038c19c864d13e233bcb3489e111f25a7c14e89f88c9b46d40248db913f239644fa8eb12cd118561fc95ce86730ce4306c0e30d310ce60fb8339141a27a4048808f078e10a4654889c8bdb1b6c1c3c783170e41fa19cc0e30d2e113434c823f0572282419c958d1dda0e1c23783d718aa0f7428d89f50c6e4c9c0c689f90b0718243be446f8d320e1cac686972ea606d4289955f1dae57221c3c615070d0ce611f80e3057209bc56a80170fa50ae613786990f9e11bc56a893906722bc415c812d0ed511be34b8699007634ac7b443398d3224e4386874d07fe1a5c36284b91a210afe24a86c90ba241042ea40e38dc21b8c4f886cb14120234049878712862184656907f207e12da04cd4bd2d1502066d3893a80ef02640408077057e0ce45d180e286730afc0408099154611bc54886ef1ece1a6434b8a77040e0844226846108d21b3c07280671cd22edc65685a911fa0ce43f8446f857e02641cac6ef0ab50afe15f808101321c3c3cc42bf8dde0262107c37301d6469496b8abb0b5631e46ad4081810229541ca85eb1456073c2f38a770bba02642ac820f0f1e160c686860d155d083e107809900ee2b941ca85e714ee15642f58a2b010229540e786e90096162c66085dd11be0afc3e8821901fe160c9ac864d110e2b9c9f78ddf18bd020604c820f0dd20e542f385eb009617741b7947900ee0394572877d0f523d6c19c8080841f0e542f5820f08de2952107c3950bd628ac0e78aa30bce29dc2c58cc10bba083c54d8f791af9083e1ca820f27c21e2c03b803b1a55083e1ca85eb1456073c55185e714ee162c66080991346284455790db15360ce42bc8077184e254453388fb041e317c9f6439581322a143ae85e10bda0e546408aef14aa42fc14187a88ebb02643d88a55130a23e45ef875d0be2238c5578bed0f42299c1d7832126e5238e0d480988f6324343aec5e50eba23ec5488a770ab2354454d894f0f611d765488a77150a2c0464788e30f62253c3ae490d813217c448688f917be06a464f498594aa29dc48685e515221fc404c833905061ba403b8d132ad61df47ad808189f24384040490da1b228aa237caa31456268c508858b0bce330453b846f11ee38dc51547f19aa62a6a237c47701fe2ba4645935919fa11bcb1e935f2db5183648685eb0b1633042ee87f114ee0cb437783c70c1a0fdc51586110af2309c53383c7134628444a08aa32e5211dc439887b15d2322c61189c7018a5af24a0c9851f9124363f8879f121a25042f8490d950a0cb43778e8c8fe3)) (q (ReplayFast.packedGroup 6 0xb440747e7805a013c3f447db805a013c4044075805a013c03a47a9809e1f9a3aec04f1015016602780588e1f013c40346bb809e2012359c04f100519fe0168fac8c1700b478a45c3805a013c46244f3809e2c9a266c04f15b912ce6838a168773341c50d436b99aa14541ac42eb862e298a04ac6eb01290b3637186988583018c24542538ee6346c837424d93e617520f4c04f005a223418b8ae3192a100c7e091e3081614c47ca80750156029c43788a7182e0e3c1549098826b087c1158a38824b1b6c51a40fd802a0a6204cc389071e05cc81c40318db628ca017c45b0dc6122466584cd026a1342016c02f01fa00b2017c09913aa2f04018802f1c220d9a07ec09913aa04842b08b81227100b607e802d13ba00c4017893b15d2342a07ec099218d00ce24790bd0cde1aec362402d938202644ea8031005a005c4e48565006626c407e824d137903f609289c501fa273424789c103d226d401989b1002e27242b2809913aa1b8c9a1820d0d3a1b6c6d8424d9ae21b7c49e8b59174a07dc6b641e9859a00cc4d8809913aa36044a38970806704944e289c101fa2734018802d005e00cc4da81e9137a068c35989ac83d302644ea86d903d100ce07e89cd024a2714019809913aa068c33f89ac83471bac24785e31b7900ce4e08017139215940168033137a068c2c688d5195a5ad42594125824a27020d1c0fd28ce2732092c5b1013227545c082ea813303f44e681a3137a396404c812519160bac4e04125905a068c4de8099138a03f44e68031005e09344d691b5136a0c3c1b38887108e00bc01985c324da192c092424d805a00bc58741a38132271412689dd0346128c07e89cd005e00cc12989ad04ea26c436e864b220e3ee2129c24d13ba02644e2864b01322714251802f0066170c4708cad04a61d744da4253806602644e280311e5509360d184a301322714016802f0066005c4e4856b0c8216f447088e5195a20dc7dc86dd13624dec16041a381fa273404c89c5138200b4019855903461a9c25741a3805e22e46568c8b11fa0ee46a881258c162772078c6e1177d026607e89cd0dc200c401680f113b21afc4d8809920f626f434c86dd03ee3ee45b88252813303c44ec8099139200bc3e789dd0346191459889b481e303c44da84f3059903c609280fd139a00c4017837106de26b44d888a301e226e20d1c12506de26c407e89cd060600c4016802f07f20da444288612216093204cc0fd139a00c4017801713ba02641b58b68813303f44e686e111a62afc4ec801713ba26d416688812176061c70788e9034602621b5c6e10e4a0b7c2bf8e08824b03f44e686e1006200bc6db8bdb137a04944e48017129e27744dc870f136a0dac4428cad0ebb1ea47dc470f81fa27343708bdb024a27244a789b9222626b44e080d3062200c4016802f243d049607e89cd0dc2444c4d68bdb138236dc4de802d005e1c3c3ae88d511b232b441b87a9136a034c09247a981fa273401680330dba15644d89467095d1d762b280fd139a46542c689b5089a393c36e89b08e1f03f44e686e117b627042b29113135a36dc018802d1f7222ec4618ba510ca46542c689b5089a393c34e930b13611ace1878c0c8cff00b401781cf0eb918563e287c729f20e0a0f4c4a31bde2e247dc40fd81fa275436681e88c1b360c430894312e107a607e89d5006200bc3c1894312762c840f4449d8bb6448207ec0fd136200c4016802f0da2360c42d8b4703d32ba49ce9598834706a44ec802f1d9d03f607e89c50dde5d544d681a913b21a8c016802f039e20644da909b192d03f6017803301fa27242b581a303d219042e28c8f11f636ac36889bd13625da46bb89ac85832c3c4d641e993aa1b340d141c9973e084476b41a381fa27242b58031005e00cc32085c511ba23844528b210d661ad434487251cce274207ec01713ba4cf400b89dd0c9600bc01985c281e71b8c2478c3f0d8a133434e81e90a7233342e740e386324942049c5bb150d024620783a5051e0e9c0aa80670a06353c0af842b012205147a09475002e064c37b870b0f4e1c943e780930f563b5c28d877d1ade15846668781127a24ec4a288a51916377c0718a931512354c32c8641250a12042ff8f811165038e6b78d4f0efa33343c0893d114a15841d3814501c629ec6388a7881c735bc6a7877d199a1e0449e88a5174a15841d381450b1a163c06180f324b20d4446880c306a207dc3be8ccd1ade0464a909323094611544578801008632ec51a80e3146d03ce3c0893d174a163401089451bbe24ec6458ae912862c84452804f093a03cc0718a4916120c3c785865915ba1f6c1b140f3809e292c5438f0b16120c3c0e487df1f4238fa071c64122bd024e20783a7074a353c0aa8f410f4e1f3c147814528ea005c54b87ab153e019c76b851b15021df46668a8d1ade3eac53986411dce1a7c37881f7147a0c0c111824f10ba22948af4091852e0a3c0af815509de019a047c8cb09c902363748749002e1b047a292d90af901b61f5947480d72a6451487ed151d01a61c1945c80a7013c00d913100890146027801b005a2bda027c0511bfa013c0468d0713f10146027808d1355013e4f0808d13f201a4035805100da013c029860d13f6247450480e313ca023c048976921b627c2048c60d123a28244fe90c513d2) (q (ReplayFast.packedGroup 6 0x45c33242f18d4628dc5cb9675030e00ec61d41ad8e062dba00cc473152606b423987c71442073c1a487c50f920bc400c875b15260fac0388a870262306443c8a372d8e292cbcc8ccf15322d8453d4879a7721b444b788988f8f006454a8a930d1255e48398a371e1a2da4536447396de11cc381c5e5162911ce1a487c902c2061c8de8b6f0dc20fac5108473150e177453d8e0d14960dbc255cf29017a1df2239c1cf062e2c4c5a78883146e2274b638ceb14950d2600c807110f22dbc8de86e10ed218fc54a877f131e1f1c6268f11150e2c540c981b7133a28840e783492d8e292c8a78a7b12b61c0c47d88fd1062323c7388d09024e3dac255847313890d2651086e1146e0dd45a781870692302a43cc63f00322a54549868900e206b478983eb117228dc368896f1b82226453693b910f122e60d68a8700322a543bf86ef2af25b1c3c98a211832292c8a78e9112b629ea0d6c01900e22a5434487c314da1b3c6e08a3703522e7a00cc93f1526279454c81ad0c2a1f0c6a4875114da0e0c00c87c9030e0fac1db8e3d117124fe3708b9d127d06b654389e515322a4c0d687c50f921d3c56c840f030e0edc61388b9926e2884abc8a36835b2a4c543863f035a1c945d18a6d0d9e11dc2ac914320320c0c18088f71172406c7f24ba3950e2dac8398a7b0fea28820d6c7c7035a1c2a5cfc71515312e763b491ba972f0c5c2018f5893cb331c4f24b9198de3332436c86d11d12e3e04380830ce519fe3bb8b47191619fa5c4c64114412e1e50d8c2714d526464c889989703016445744fd9246247c6ca8b9509f92dc67b997530d312db61908297203d2da60388dc096472c1435cc5eb06e21ae24f5c75d21dd2526591951a8267119c4a490ff0dda46742d789eb02652d9e78c87cf15b234d481d4b63839a071c4e24b598bb61742593c6f103912b960758ed70f462b9258ec0e50b5919b6336963095ef15dc82e4aef80ca3502573ce711e3d2b961b6945e8d7303ac35c93dd01c916e672385770bba16e2570c0870106558256fcac106ea2f6a162c7ab058a3b5a56ec5df00d12b6e23088e8896712cc5244ad98ce6002cad587c8959b12547e84abf81d60db410983528fbb1f740724ab194461fb4549413382660122554cadf22111f7611887dc9523084c5d1836f1c9e168c1a944c381da130a515d3b301c9284e10986f1173d2836ba9869e8f2f1b9402f45f588ce0a4487d41bb8376157a2e4c9b9084e0fc421445a1838e26e2276ca4b1dfe297212ec07109d904f609e813b04ba0dda276c729154904762bc8f73023a2bc4130828f274d0476230801509da04740b1808310220c8434b879728f913b60b180830af216742d093a72a8e43842e485ad1ee613b427c80670536062c8ee45c98af217222d0c5790b9215e42ce81630b42462419086970dde51f22d0c01700ee058c2bc83eb037a105466986970c521b8437686ef2c125bfc6ce8bfd129a355c64b94ec823b16845158697023a15e40de81632a8e168451586970f2e16ac6698a0d037206bc5098fd5173a17d2515c163037a551c0dc85790406118447488ed018117d62cf8fd50be9284e5e38a118efa125447445a182c606f46699547141a16842d28697023a1b8c5088797009a0ddcb7a4a118af2058c669862b26a63dca506c6271a6608549668dcf0b4a1e5c34e4a0b8b0a05943114a0987761c7438d86b294032a34a528641002e2a5a4fec1cd038e2d8c35948c38eea24ec57481a111863cd43f8467fad9e1702047c8a517be1c543d086010bfa1c8438f8173086a14a402c808e89431dfc03b8f79192a25844418c8f10aa2c044fc85bf10be03d44b28ddf0942589c4fd8d530cfe29124fdca9319ba29b2250c4a1025927e67bc8077150e2a2453c8a49232a0fe467a9675143e393407a8a3509430dcc25045378a6e2a221dcc3b914d527d621d89f38fc620fa4f8cb110c1527b61e28d5e93d329242b58a4a93cb3fec3778e4092df2d1c574977e92171f6435947d78fd21aca332c72f0fae199451a47d78fae1cbc1118cdb25e637244b088831b2a5e0a3ebca37146225bc51940e392c21dd4485402d805a038a027c04f0fad1eb602787ac8d3700b4027869a8ec7013c0168762919300b402788c893c300b40278ff893bb00b40278d3c93b3013c01690a4859f013c01682ce93ab00b40278dd08cd3013c33443f1805a0fc24e8c04f1a4927360278dd2939300b40278b8e938f013c01690ac91e700b402788f2834300b402781a0919b013c01688cc8e8f013c016874688f300b4027847892a3013c4a8463d809e18f219ec04f0679032e016804f019519ae016866a819f013c01680ce938b00b40278bb09383013c8c749bf805a013c76949bd809e40724ddc02d1f4d07f602781fc937300b4027911e936b013c01693069363013c01695a8935b013c0168bc8935700b40278fbc9347013c0169160828f013c0168146923b013c0168d88912b013c44a48bd809e00b445e48d3805a40ba462c04f1edd230e01690169177013c016917e90cb013c509482d805a40da409c02d009e40ca407c02d009e424a405c02d222d2026016804f1f291f9601687e4801300b400447e3805a1f8a403c02d1a092016027802d201d1f7e01687de8fb300b43ec4803805a013c56c47f1805a013c40947e9809e) (ReplayFast.packedGroup 6 0x21f491b85fd09ba39ac0654045847e128c00b80191506159465980d3232a190c323887511b201143f987f7109b22243f44493802a124ca374833971e1f322c0c5811aad1dae220869684030c8c98a40258402254c491889d04e61f140128f790606006432586470c86262c38a87a10ed61c8438f83cb0cf61acc35d87c71e5a1fa44f084bd1111080601280190c82080233dc6e10e923a1c7a28d2e840320cc13987c5004a3de418188570e4a1d2479682011dc20f1c64b895512b239c43f987710cf610a2100c859004a3de4139883310ae1d2479686f71f121c9400c86430c8e365462887c506060cb443183c904463c2c1fa824f040221344014863860650446818a1f26b629ac78f8ee90f41216641980251ef2215c13987491e5a1bdc7c487251b2a220cbbf87c490af00944198f791b2a220c13987c50c7e1f341f585671dc221641d783b710ae061c1909345081e5e0c00587c70dc239fcbbc8b3928ad21660128f7904e61f1431f87cd07d60c0c8094857804a3de413987c50c7e1f341f585671dc22c0418183af076e061c1908859039e287c1b886b906a229e4061885690b3109c4508ddf184109ce3778d47177e09cc77048338e2a1daa3f5c0cd01aa242a012c0250f3e005c3e847c78c962a223e2c64b14691e3e3f288588ed7192c5454025804a18fc38a864b15161dac34c86970f1e3de43e297530e9e4ab23c7c1870f3e005c08f80772ea60a0caaf8db31a6d192e325864100ee005c00c476b8c7e2a2c3b58f790f921f14207874f15b11dae3b5894e804b18fc3c78f7900ee192c38a8a8b0dc20a0c012876b8af21daa3c7c78f002e00643208715151624fc3778ec48f1f005c00c86410c7e1f243e2840f15b21d3c9e8476b9c0e1df23adc87110c91cd636a81a10f0d126e96c849b0a861c2a248c4911ddd1c0e9a787828cbb18c476b8629278219743f541b38c623b5c314828d06b105060d581b302811afe693901e8ccb1cd440145b99e663ffc67842f1878a202a138c0410ff61fc2129d2c51322396a08bc3cb0d7500661388a6d0dda2af41388a6d0dda3ff44c78019022e01dc3e78a9905e2292c1388a6d26b628842dc8a3714f61994381878f060601240e786ed28f616342ca8db900460344549846d0da2094c484890f12222f7c6ef87f30d7e1e82381c303039e23645d287f311f235ec8c086bf926a222434383c9101519961388a6d14f61bb46da8a87053a09c453686ed1b6a2a1c08b807705e2292c9ad8a2100321f3c2dc8a370606073c54c898f113623e46bd91810d0e50f41e48889101516e61788a4b04e229b49ad84c78dda30441b78213227e5d0c26381ac84e30bc452584a30cca1ae402582712cae09c454982f11496199435c8a211ace28da138c2f11496199435c8a210946012c3709465146e00fc1388833161e16e460c466585e2292c2cb8a370cca28846b386a91525199600c811700ee1f3c1788a4b0946165c51b830315321b740268a7b0ab21994370878b15261afcaaf869f03ee088c7878223049e04fc42e885b10c61ddc5ef8ae91bbe1e841b1841d0d0d1afe00c811700ee1f3c1788a4b0946165c51b8a990dba1c5454a86650dc22a4c3c5804d14f6156438587251e3e248c58082231b821dcc09f46658032045c03b87cf05e2292c2518597146e2a6436e8715152a29ecb4f8a870d2e1134aaf8d550afa2354b1f8a928c9b44b4343460f8dde1a6434b82070c1d11ce474901e8693156448242f18032045c03b8349144211cc54385e52bfe28dc181830f0f9e2a641e38c971c3e090c4ac81f701861fcc21481c105e2520a239c019022e01dc3e78a99078e11cc4a988771bb207dc580864d14f635ac6aa464d8032045c03b87cf15320f1c239895310ee37640fb89571bbe2554738834914424dec8458a3714da159c78f8f011b5511ce00c811700ee1f3c64b8a988693045c03b80190f9e2a64187922b14f60f1c1a48ddf192e254c43b8dd903ee422c5034349878e255c3d041178032045c3d787d085e31e3434c40e381c61ed20d6c2130dde0dbca328d0e822f06b42cb81ad007641641788a87188a259c3f98187146e4ee4510935b022e29b41a48eae85e306b401d81870f5e06a451b82f114da3abc03883490d7210421a4c0710e5e1dac54942f1835204b42bb83dd21fd06b63d78a4b035a06a451b832b05e259d4549432b83521932178c1ad03520bc451b8a4b003229b40458f1f0efa24ac3f99049030e279c47442f180e21cbc54986e115a906b60d68a930dc20bc439280711e8a0caa178c1ad15261ebc7bc8a8714960bc41a4827510aa0fe41878dc9165e2584236888319424caa1a4cd0714410bc60d68a930f5e3de451b87b312c639c478f8a6d1cb204b20d6ca4b17261cbc35187af1ef22a1c6838dc914422584bb4937b191e21544fd4019803201dc1fc81ad06922a4c23982f10e5e06a4b6387b518323fa45254473803201dc54c8349152606b451083f90e5e1ed44b088831b2a5e0c51b96c71742292a1a4c1ad1442006403b83491a0e2a1a1a4c6e1035a288400c807707f21f0c53683490d7e0ae451b8a9504e2258c91843498dc238b453d87c314da46f40d68a21153248a4525836f19de28da0d6c349035a2a4a1a4d07314da55e451b801900ee0fe436b822305e22a646428a4b1b96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a0a176c02514d61fbc52441bd8dc205cc0b087bf0d860bb41ff8e1882c305cc8388de7037a058437d895712b2377c3f986e1183a1e4cb2c85e51cde00946d541bd82e606f465e8b14837b06f4a6f86730bca2dba417cdab28151bee00b867b298519467d287a08c4315943d08953129a255c58088911bbe16342fe86590c2636ac217845511520f9438a84e4892f44345fb8b8d1aa105ce2c5817300320a0c7e4858b105e05cc00c84ab00e2253c0c38077092e3344ade449780ee2164012863f0b1620bc0b98019095601c414186e124ca253c0c386fb18ca279c713846b198a125c28186212c0a002c1638ae30ca2193c3f4896112be2c045ef8c590f420eec50482b72aed21662c5882f02e60064255894f00ee58e464a44ab89560a0a0b9c07710b2257c5ef86450aca22942fe85090f420adc300817312ca377c45c8021085e01644578dab08a922e642c89611602448a43cc0a102e2053a435c83b100520be417858b02592166884807690af191471d8a16905f5da43cf80770fa21f0c78e84b3192e48a44a69253143d06c600b81b08e8b1154457872100b11aa604684e28d4f0c644f9814e8957253c864955f1f9106b600b8e950031066e2b28ba517be2294998858d0f421c5422781790e1e1acc3ef83e51bc9003e1be856507da066c00781ad2826383401a8933082201c42c88a3110f229bc7e384aa8b230fb471b8e3d11ee0ebc5ca9109248a01da0d6c3ed062e0df450a81ad142e164401a8b4d2d051646208964b05431b8425541ad942a286c2b38fdb006a227c2088e7100e23c7a0cdc3ed062e0df42c5856500960a8437783d112e6286c0d68559142e0ec48bb80d50d4e06a401a89a7223242ec69d8b010336190c44d93310b211a9e1f6837d0be24b2432591191f2e364c57f807685430fb40259413006a1fb470683d1035206b4524400f830e0fb40078a1f14d628d471b912b2771003e0c383ed062e159432582a10fda003c6d58fab1fda23ec511872505f1031e06880c7039e15945f6934d0a1e061c34d86b303ae001c41c83e51e06009485741d5830a07522c8c9b9084513f63ef886a89ab057c1d3438192be22944b08b010b1e05c430042038e6e087c6d0417f98fa3f02035c5e71de100fe0508600806b00fc01a8cfb007e00d40358901154104ce5708f6080d700d401f806b135d00fe0358a75026605fc370803f2eaa080c4a79465060d080e0358a75026605fc370803f2eaa00d4655417f806a2abc55082831a62403201fc035007e1794702403f80d629d451f86dd0ab228a401f817f195a1a9c25b417f826600d40358a7511fa258c0bf894f030e00d4557877f15c6554c754825c82ff34c46d541338aee17740358a75006a2abc3e8879316de1b2c3778aa121da28fc7578f1f14ca247c27e8b95154e2d4c7b982031fcd01ae01a806b0fa21f0a035c035026601ac096976914522a0c01a8aaf151e3cbca328a531eaa2c2c4a783b1030d04ce72c806b806a01acbb4935b205501ae67d8035802e006426a80351f9e2a3c2b5806b2ed235fc514406b802e135401a86a900d64d6c55e817e808b179c09940358d52135455e84d50bc200d41c092eb103228a4089804514a50e0626a86a9002e16449ad817f82fe005c00c8a830aca00d41c08aa08b23135451f8303006a2a8411186a91b6a044c1ba859106421aa41e7cc651b0d00d626a8035236a1aa4bb484e3154e0f3c42b44e38e921b0c38682e785ce138a1e7ce5909a900d626a86a9006a3f5c41740358e8a044c51484d514a620bc01a8045124d00d624793e316ee00d43de83cf009120be00b806a8e8b135483d8a8f105e1d14514482fa0e213523a2c0170fda0062354c6ed09a916460c38e9f07da20ba26ac6a90e8a1c9447084d5154229d400b801910b22a0c7d58a8f0bca159436785590b2228fc026870d0e160c0c111955f0d3e07dc49c824f13be04fa3a2c4d5154229d400b801910b22a0c7d58a8f0bca15942ac8591117228fc02687751e3e088c3a248e189aa2384550485989aa2a8442c88e1954e1a2403888b994ea1b3c2c88dc1147d216642c85eb09aa005c2c886b914a64d1cac888e9064e11840b5886395de2c1242cca7509aa2a843678559002e006454792bf250e23847388cad1cd212d4226803d0286164434f8a3f12723a9478f44d590b21352307c577285e471a26ac4d50b2228fa26aca750ab2005c54184d50d0e073400c8d53151e1f8432c86dd047e15944cf86e10c1e19ec4f38a53154e01c49e6830f138a075c4918b0110ee163c2c68e6b08a6113c3f544d58032159426a88fa8d53164451f8a7514521aa453a8d671541216637088590b220f4e1e9869708c22b847dd48598c1e294c3708591009a17742bb896d0b9e11b424a91c7030e0ec442c828b00d25a7411a87551cfd216651f8a750dba2faa307c6e10b2228fc53a8017003233bc514969f151e3fb433d80708b2316442cb8a528b231bbc30797551452005c00c859115060c3c7fa8bac8c1f2a3c00b80190b222a0c53a86ef1d62354a2c8c5910dde4dc442c45918dde4dc42c886ef17b60dbc52993710226240c3f98ceb0c1e299242cc01700322a3c2b58c5c90af005c00c8a830aca28fc529899f061e249c7e78a8f256e1a5c226947b169221fc46788d908721a445748c8b1122) (ReplayFast.packedGroup 6 0x23e011808f064205cc02d800f002e00642b281611446206450a83030336286ca59877d035a4ecc666419b82c2016c0118173002e023c19086ed0e2a28943be8da919990586011805b2d3e1b2c1b885e5011e0c840b9800f002e00642b2881926b645ac2c0804d00c6470406e820d069e0ebc32887a11f8e254c4a68d95112227fc2fe815989b2335204bc0110755023e0c38173002e00642b2808f1b5619f42ab809712a62534580889118b216342fe90e7085e1d1204bcbed030d023e2b288fb11f22c045ef88a50b1a530c2fe844d09b2283202dc05b00460dbc0478173002e006401288df075e188202dc097011e05cc00b800f0046009402d8187065a058407cc6ed0369025e047935b0045023e3cf800f0046009402d8187065a165c765851114de0edc328408594de28c4a818a7080b7016c01181730642009400780170b1602145448a6f156236ac328837111f60ebc1a880c31631021602d800f010a3c342c58173004a005c00c8565012e19446d58fab079223ec47c898b1b2a2c6404781e10335025e02d800f010a3c340118173004a005c00c856514d6260c5188e9306060dc48b585030e42159404b8ba517be2294772858f26661804345868d0d6602843ec409790ba237447c8931204a1fec38740858b2e008a02dc02302e60c84012800f002e00642b2808500e24d6c37681ab18b2163c2c680c3089a016cb2b8097191e23ec07c40978aca098c47d88f91b2a023c942832480b7012402d9386810b162c0b9801700463d8c37b82090f3e0c84012863500324d6c376877d1e8a09e4ac6870b00ce1dac6e680b502b2021404b4209804605cc1908025002e00642c582090dee3d8c3a8874f0016103c9ad86ed0efa09e434b8c0b0886057a13cc37d0aca0ebc96587a10a06254c4a689571602323c4488ddf0b1e16342fe860117d2409485b842f0a410826011935b004605cc1908017003215940d5858f018608241b79386841305cc00b80190aca162c01181ab0b1e030c2c6844d0f3e003c0128635009208243df92a30dda363c76d900511ba23e4131c67d17d215246a5910c84135c241908f1315b22cd429c853f09a2133c3c88c6b06a106ae0128ba511f21a0438a93fc82c35c8c44197330a6e1324b1741099dbe2852011c00f035629340848173002e00642b280230bca57fc516816104460c0c3688a4522f206b434f81f71272093c3868c510e4a248c48b41ad8b161134aaf858d0e1623543928e71122d008e0d5810902e606b46db837522f22cec6db86ed0bc2005c34c8697040e098c2328ccd00464b645b841ad835605cc00b80190aca30dc1af88fb0dde4c320d5c1ad0212003c0b98017003206f410481190bca57fc78685b1192e0c3c2b2895318a221dc441884316f21a2c346830f078e090c06688070ff206ac3288a3100863612104c1bd035a05cc00b80190aca1dfc18790b1192e254c5808877108608248ca858d2e8a2c24123868b0dde286c22989c71429082643b95d2837b1bb44f741ad8212003c0b9801700321ebc1878c97078e48ac4aa895712b2387c5118e711bbe1fcc0fb85e52bfe28e4b238567038e0fd40d686ed0d3106b678685ef0e2a19643a341ab904e190c3238803020e45c2084c1ab14920c3c0078a89021200940b980170032159464b83c712a619444218a6b0d125da40d88a8a835706ac0128173002e00641e38620835704240078173002e00645268fab148a5da40b0c1b122f10426012810902c21fd45244161821206b40b941098212285c18786ef078e161a084ca1f001e288c012817302121a2451281b11cbe286a084c017003215945118973142e2854111830f1d42229c3bc8843108223fc5a488dd11d6233c23b82d30c2e17f458497450362141c4dd89c7144a203413e827913b1003e0b980170cf605cc3708109001e009400b80190aca1a5c226858d174a23e407ccc4317d1003e0b086e9001e123c56780f8801f05840b9808d0dd2042400b80190aca162c1e8946524ca33340078f7305be12542258755089a50042c680f511b220dc6d7400f82e6005c00c800f030d05863708173002e19ec0b98109009205840d58017003206f474e800f1146061a0dec71523aa289441a8a3a835705cc084804902c25c9c65e838482c31b9c2f0848f004504260b981ab236a04240d18926821306acbb481ab20e200940b986e70d5246d40b08017003215942c581bd0ea61d54005829d268612244d481092cb2596c4a688911bd218040e08208853b05cc3cf858b02c206ac3739071037a1d4c3aa800b004a1aa48da8017003215942c4859d0efa5964b2d92032812254c4a686c5191e22442368de90b7a18040e080f50413051427441bd802e20cc361823724064e0a0d5c6e102e605840d5808d0e9251d436086c3073206f41048382837b20cc3e541ab83565d54012946505da0a7447c882e835705842c581ab037a5a7c2a39112837b05cc4198fbb1cfd06ae0b987530eaa002c0de81ab1ec205840b985e52d3e01a43bd869903ee24e41d682ad030d06f60b987550ea6002c02681bd0b160ffc2f2969f021a04ec78d84e887ff05cc3aa8f60837b05840b98c4d162905860b980170b1605843df81bd20aa5da494b8fcb28ad06f60b981610f7e005c00c85650dc206f4baa86c108da5194176829d11ba)) (q (ReplayFast.packedGroup 6 0x292a25cc1b3041a312cae4448b83ca2a4c00c8a970d9607d44a589db146d0d362a296090ced0796200848b0aee07942be84010e92005429d92d90e1a1264956851503de1b0c1a684bf0b5d0796200874903ca4a42245c7490991100624583eb00322a5c54d80150f0a24ec5ca84b91ee6297420084ce89733114090448b9536122c54c80190972297454b84010f0a24ec267c019152e2e5464c8121099340a43be440180322a5c2008a9a89731f4c5b0448b80322a5c3c2848b127a29745ef8d8b1a9d122e18b840300322a5c4c7888b19e61e14327893b172a2ba48f189c8869b0d3452e87490186006454b81752052292c075877d144232bc090434d8e92349a183c1c301f6048a171c019152e1b2c36c8ee714d9098e96584690d3e08341a68b1c84830f1c642830f04810986ad0848a84b7039403184690b5a4d4c86f80b3074d096618791e284671c7c3eb41f580322a5c36f86d514da396454941d9880a1fa446241af87ee200a0d3c36d0de22b2a0cac60b0d621abc0ec923710c905d61f683b10276251c3f98425062224f4614833502ea41149258ce9111a0e246cc81db032a028482d413d8d1a1f7a09dc0191f4504e602d90871311046e0828365034e35e203dc7851276300484687d680e70c9c0fa402f8dc62efc371876900e601ec0dc8137081e1d4c3df82e307d600bc7be87af1cb2320400b86e302361dfc00c8187237a3e3496490b1027211b4995821904b2314c34e8881110e11345d288471c62355450e41399f1a3df409c8b132e422e242648cbe8273221c4238cbe8237396400b87af190204e4236811b046504e672c85f31efa1b8c269932b04b6086434e844d099e1e1449d8ae918a504de496848f199a176205ace57060e003c131402f8dc601cc03d840f1efa0b8c0d781b90ea60fac01780b50272011c207813704c2358c3be40b5aed21b8c03d8017008e39640d187af19020b8c20783eb2dea04f434c402f808e068c00b8e590dc6162409c80b5112600bc07741398f5e39640d18c812ed2011c7be80170dc604e409d813d0d3a113425c932b04322f0c267ca8d150247dc1b1413d83ee0964995846d046604f43c2899b151a2a5c5408a0114a22a9488684c98762323c402413d927a30a409e8ce91dc108ce2648a5a827b24ec645893d185208cc2dd93d480e71b8c72c8c3f28b21b0431c93c70462123424481b9035e133c05a850700e65da4023813c8a0f1b8c5df44cf8dc62efca2c86e30d8218e49e381b9035e396461f848d00e6011cbb4848904621b8c3be80b3027b04e409e825909721a72039c40f0d8211b43d78c81002e0fac03987012592132408dcf8d0762046a264c2330c82297208dcf7d2c42046c46d4073881e1ebc640801707d601ca131d65917c6098a039ce5700e6126e007803480e73df4183807304c633947c642e38dc61d2404a94590d82103c11882e2885f0c3c5de43ff92a625344418b950f6e5ba21e8d4a90535098610386e51f39059608e826111d205941d691ad052a002a1e7c59b130a168c34f439b8e5a200a05cd3470f9a1c341ce85770e1a1c2cb7081f30696118405c85d887333d6c4c4438595b61d5a1afc5a90b4e03a42348e8286931e1455542ef8f621c2a176cc0515010b7e51b801714810ab65a888d2853b08ac1fa836284f3251c3f9893b15d20fdc0cc84248037006c00f825684c7289c5318a81152e280c528423b84122a7c1fc878512762e545e58a93127a2f7c7f98bed154108e6b4e85d884134d6c35c828314de371c54941e1861e24f46148335128e1fcc49d8ae9249633d4563870f013e43f209ac7510705003600b8a931326078453e907d001e2a843e789e500e2003451195791f8a28e47868a6f06063c7c7f6892312522a245808c5110ee377c6e5858f0b1a1f8432c8a4d019a0354229844f117a271c4018135049d0036007801715421f3c4f2807104121f0c0d48a6f001a28e2104c1cf002e003c55087cf13ca1f1c789868119660fac4818a4d0fe65b1c9dc8a3883c3082451181e10f9e2d846638b6b00e229bc71b88fb11fa220c7388f1f147206a429b420984124dec51c86b9149a3f143e78b61198e3c3452f807107623a242f742098d7229349bd8a390bd6005c5498aa1192e0f1c4a9895512ae21dc7388ddf1fb229bc78f8d5300e22a240cd8757268d078655081cf001e29f40f086871c6e3ebc55e8a6e83c3003c53e88fb11f231447608bdf192e29347ec859714de0d2451c41b5861e45c20d6c9451bbe24ec5ca906883572e943b994cf0b1a163c21884530fd61a443468a9c833711a423084670aee005c3be849b006d05ce14b8d4f07d20d620b0cac51ee504fe52780d3144904bebbc812e811f027c1b2405b847208ec1778d26804720640cd400f80b6008c007881900b605cc09f8161011e18fc011800f0b161e7c0cd9771035633343be8f5b035a17642e885e50f16157c1cd87c8835b0d2c21f8a0c8357005410683230cea3f8c03193cb16ae0dc41a7419b9e060a5cba59086827f058402d8023001e05cc00b80190aca01c438a8a711f9a2a7440c804d1476088c78f8d671246289458085e5027d0586011805b0bc2023c31f8ef90dda0f3a063c021003a164a047c08f004605cc00b80190aca35dc47d88f912062c045ef88a50fe631642c780c70b19) (q (ReplayFast.packedGroup 6 0x95c510847d146e1b6c3c48019152e095c510847d146e0c0c4c7893d128624ec4a38ba51ce22ba464587f304c22a1c1f68cf11d8e4bd412491f9043e086c08183b31016460c3be85610b3614bc4078a7a84c324ec5748257144211f451b826114da0abcb308a92855f1df437183390c11098654d85b1128e1fcc4a28ddf128632b4738893d174a006454b86db131e156478f87250f560f74343867d14f6071c0e6863f0a621f3433083eb11de23d4478866b0fce22d422884530e66120c2564257834a28dc1099000834b006454b83ed183d024e54d80ab14962f1400c83d706420df454b8785128624ec4308c8b034a288423e8a3706061b6c13081f7041a085412b824f0432088c549877d1b0e28142b0809308da51bc94887bf053613b2130c3d70642302212bc019152e1e144a387f3060633c436d89451bbe250c4308e7103ee08341278257043e088c6c38a870c921fa43fb80430ab23c7c13087470e2e1a1c0e6805084c30c0467886db0e32460c15a8531049e088c3a342578db6095a0d2c019152e02ac52583d71aca29ec3c289470fe60c841be879f131e04640e78261034a0abc21383eb18165d5c92c88d106a109860e7811900322a5c3c289470fe60c842128d7b07d628dc60582132b0906963c289470fe6073c44489451bbe308c49e8ba50d0e38dc2a88557112a05e42ca8ec3060e10c445588028303098407241758f560ebc86040ab81562a4c54d817514ba12e454c813b127a30a4187832d131e060416d8a950e321c5c0d281d705c6158413088a714f61a3c7f0890a834b0cb400c8a9702ea297416d8a95027625146ef893b19162ba44a188611ce224f461482bb034a106c17b82c7140a371431c90bd285e18fc51b8b3314da086463b8f1f1b06071c0e6872b00a10bde17b946e883730a4187817514ba263c4748f731b0e15840728a8711ce29ec2b692371fc2032a17bc493088e10fc005877d0eae103c1d791dd0f99069654a813b128a308c4a18e71127a30a4187817514ba263c39287530eaa002c20789a90856069453d8fe10e1e1f7c473856110aa12541c185d901ea04346dd8a2085770cbc14d82f700ca01841ec82bb0e4a1eac34f8f4b0b3206947b9432f940a3714a7e8ccd092a172c8e342f7a8de0a6c032806107b20aec3d5869f1e9616642f642db8e9215f48f0870d052e51bc29d92d9255a1e5c7a2418182ea29740c08a950e9215f48f0870d052e0274222946e830306041878019152e05d452e813b127a250c4538e710df226dc53d81a51ee6098404e41a59cb2118453686971e3e1b9451b4181861e006454b817514ba158405285691ee629ec5648e5903ee29b419b8b291bdd02ae00c8a97131e06043668ab90e4e1c6438b8943127639c45908ae91bc60c3c8ff843710e2546c78581a50156029467a915707ee0f1420d880b0ee106963ec884b0d6607fc1e28e8a832b1eac386828f1dad060625c8a9b05b629b400c8a9702ea29744c786cd1572250c49d894716422ba43f981a503020fac206840f158e27b4211842505663ecc17d8765038e147c1878f0b19ea200c4099157013e413a0c0c1a500322a5c55c8a95153206541878019152e05d452e8a992782140c1ec893d18522a544c7833305ee29ec0c08ed708c50bde15a893d18523f844f5419580322a5c55c86cd02ea29743d581950e1a0a3c76b8a7b061e0bdc386419580322a5c0ba8a5d0f4e24ec6458ae912862c8449e8c29131e1c943de874f1bee122c048877b061a455c19982b5053a0cbc54381a1032a15bc04f8ad3097f430c2e0432f8496121c5ac8e64834b006454b8ab9128a377c49d8ae9128639c43668a95153205d452e898f075e0f0c1e281a5065e1c946fb819301220c3414e880b102e1dc2197c3af00322a5c0ba8a5d0f562ae449e8ba50e1a0a3c76b8a7b065e0bde00c8a9702ea297414a8ab912762ba44c787cd0c7e0e0c14e863d150d06961e283c3075e006454b8ab9128e1fcc4a28ddf12762ba43668a95153205d452e83eb061e2bb467a829d146e10342078fb30a3e263c17b86bb100606940e38cf10eda1a0a17bc40f1bee006454b850f0f562c9c3868a7b073a1df42b08b7485b7006454b898f0da61e144a1893b128a39c46568ae91bbe0b6c1e185590d0e107421089170ec64acc28787c085b7006454b8785128e1fcc4a28ddf128632b473886d3099212fc2a9850f269638d433e84b7095a071c23b852d0cc223d440087e700820bdc21182db2305132600c8a970f0a25146ef96ec897f006454b8785127a30a44c7975d13d512e600c8ce5152d122e6a788e9074e0e940af82951f6510063788ee686471c5c35942e585ca5a720c0c18101c90b2e07d82cb0f110b8e2ce8a5c84c3060454a8b9f04c2166c525426180322a5c0ba8a5d0ef607943d583d907b60ebc9e282e31cf50796319865c830310040c081e504c2292a0f2c4b903c909860ba826083cb006454b8785153210040c081e504c3098452e41e592762ba449e8019152e06041f581e5152642ec18b8a4b15da0d94191820d146e4d1c9bc8c1884c30a5ca7b874f0e1906060f28a93030229740ba8a4b0646122c1069347150e006454b87850d3e250c2268467195a39a4536418183ca2a4c00a8019152e0a5c6a78df1075e060413086cd06d611a4131869f1cf6) (ReplayFast.packedGroup 6 0x279201cc6a3003201dc01c82ff2c2503a63a7840e80733de442a8077094232544b08b011062220c6478f432a9627e48ef85bf177613ca013c011129e0a5c00c836b0f4a1f3c03b86450022253c00c829706d61e943e7807719aa13642ce8cdf1a4e16242b0803b231a257c4528607028a37c4a7c909f1f6e1d7c01c80270bc2306a01cc5e51c86175c247808a802300441c38725007215842bc818101ca37c40a280e91b4a01dc892811c81d3004401c80e50af203a40b9411d8f66257c45281590c0d03a6008803901ca353c2bc836904c500e67b980390022384c1d18711088203a494a90dc81d300e470983a30e22110427784d90b3a04741908145055e00640b783870e4a18ec6d280771ef2180c96387b2807300447b98e130b3a00e40b081890b5616b40c280e916c1062622e839d00cd061608e8e130642167c43141658b5216ac22e863a82c316740088f73023a00e4709832126a617ac0b08165051e019c22e8b0482cb0ea43888b430882169a08ec11d15e105865b0857b01d31e8c7838ed6807300441c38f730b3a05bc01c818b031a03a40c283a902ca02ec14a870908c200441c38f731c2605bc436898d0a86179c24f800b0e920b0201cc011070e3dcc01c84410e124a542d64039870e3dcc0b781610bce00e42be874f093e3f4201cc16f00220e1c7b981610bd602ec2ce8711023a384c1cb96150e4a01dc3388f79007206440e08c3c8073167c0c4886d037e150c01c416f8aee05bc7b985770bba11844c6416f8aee3dcc2bb859d02de019c20d824d070e384c22e84ef064221b42489615265a4d4c24a800b021a2cfc09a834c849b02c470984ef265d05be2bb859d0bba0044147824d0b4e396c0b7839d91d211047af424d802215dc2ee824d07b20a3c032839d231223a4578863a873b00442bb85dd235e093614783a5075223a47af8af1088a09321c3c70d0d7e23a41908d27051e2b4458242c18ce206fa0e8cad10b4e265428a870a823b0a54147811d27de4e9c005853d235a282c1d1931882df384c05883ac802305bc1cf901f02de0e7c70983a10b3a15e4160801082df07440b7829706b2335469394f919be144ca7b83868723291478f8a2c86d30a5c1b5416f83a211cc709839d02de10541b48713088a13d49f1840f0ced05be2398e13073a0e440e8816f1b4a52c43d58ed729f21c347f583879f921d7a0b7c4731c260e74388803508e6384c1ce80e5070e074400c83eb088213d4207807702de16ac06184d90032090c52489e90caa3dd4937416f80ee00d41be85eb004a1edc1ff89651bbe1c34259872517d20f340b7440f881e103401c441b8bba3aaa1c3c1d11aae03945b68b0306d6098a1b4cdf7247d074608e8017247e15e457e8f7282df19142b5910312ca21242fe86011bbe258441881d12a961a0433e816f1f3e141441c86b2867328d478f8a6a85ef14544ca42e3801e37e216dd00d0e5e074453542d988f626ea167c1c707fa109215dc01d003e0cea04bc09707490abe2d38e030b590a964dc842911120f0c3eb4261830e298a12cc077155907a627084dd121506961e28334827711d45b1868681571c7c3b140298fd23f7200cc029027624ec5ca8c47005200643978a92803300a41fc801900520694525813b12762e543db863f188a2a1c574893d174a02ac52e8cf501ea07a4510825914f615d42b08af284b3060450885d883d300a400c8a97034a292c09d893b15d24db410c89470fe624f4614830f24962e5412c8c45150e1ed43928c0f13da3ccc0558a5d131e04644048003102629ec2ef860e834b006454b8b7f00522e541fc8029034a28843da81cf00322a5c3c28945128e377c3f984270ece1a1a0d2c0ab14ba0cb4014811907f206941eb8d6500322a5c0148a7b0f0a24ec4a38b9515d21fcc7998c9d0f6a303c0f48b2b04af095c40d808f01ae05e46af408f8146023a12bc8250fd2423c16c836883d31ddc0f441f596563b0c0f4c5691011069600c8a9700520fe44c78a990f0a33cc38f893b0f422e541e48c951e9e26c2055c019152e00a43c2893b172a325457189470fe625146ef81ad07e6263c05581cf226e109c1d983b5059e4d2c35940ab8052006454b878512762e541f98c4515c62ba40d6893d181e0c5c0f48003101100a612b81a500522a640558a4b00322a5cafa8a21157e28dc0fa8e7c84af02ac52581a50302355c52e41a580522a6400c8a970156292c4c78a7b0f0a24f449d8ba517be2ba4645933317da1e8452e83af07920c840d280c304020d441aa821306f60464710858d0a1e1acc387881f01ae028c04e809f0b0222ec9458a86834b006454b8e211655024eb4e8bd4805302ac5258019152e263c0498a5d00520ebc8cc85030f0a0c5c1f6893d1276251c4468ae90fe64bd41c4838b084a108c15280a713f903ee7c98f5a80532a6c12b877b061a3d6c0148a21034a28dc1098ac91442073c00c8a9707da263c3c2893b128a251c5748ddf0fe64bd42138889084a03d460c80fb06020ed440586850c7e4212014c387005228dc10989a50f561a7c22f8f4a8053006454b8a7b07da10ac4c783030db625c4576893d128624ec4a38a93174a39c46568ae919161fcc763824919e247e410c821f04360ecc40591830e4a4a5ca1786c914da2a1c42a846d0052032a12bc019152e)))) (q (q (ReplayFast.packedGroup 6 0xfe43d7808b005e253c53e885505ba324c5239627002200bcaba894f01164d6c5f940e9805e0044aa64097991e220c1fc82d319c21ddc50a8b111445022e0948097011603a44a78019005e00440388141007620ac499830f1e1a06442b2964b228e062c3448a3a828300d400785c714f904a607480110251025e0748011012e04a60d4816a812f36dc04580e900220dd401d816a811704a404b85e52bfe061401a803b0282146c22f87a511d2022c3be412981d21794aff8011025205ae1718034812f03a404b806302d605068b585e52bfe03a40a08129005e3c340088071129e00641be877f031629342f7800d124601dc44186450311062e368818b0aca06420c5c6d10322062c1c88f1f061e2dcc538418b8da2248c4908b0110ee36540638dad2a3627fc3ba8a4f1cd606aa0a0c01122d657fc4a78019005e1dfc51d8a3920de28b4344830f114e257c88482590f9e3d7204bc5e52bfe03a44a7802f0022062c01d81410ac21dec666869f0d2e07ac0fb86cb012e0ebc0ce8a3b147228b4344830f187106760088071005e0c0c0ce8a4d001a145c03b419d84461ee4127877510ba2ebc614917c832329f4a678a331b8229a20c5c0e902d700d40b581858bca57fc00780e9146629a4017800f14fa1b5c00894cf16d105ae00786ed26b61a8444b8a4682831794aff80e90b3a0502094cfc50251050601d894f160a017c1ec86370f5503a600885770bba061400a846102d626342d580c303161ae49bd86970dda01340c880e900f22d843be87cf0f1a1a7c1868077033a050420a829e833b00bc0088c7b002a05a488a829f01ea0fac859419180ca2c8a074d37b0d7200d431d801701d201da0c5c5dd030a15dc23085ab131a355c9a941338bba15dc4bc40e9805e090c61d402f81d200bc3708e591f921184099818591d24d1a0c0c96d082a4ea20bbc011004a1c5410e8a8a82b328547188a3481d300bc0ac857701d105ce33e8c330d01056601786e91cb21f74074c6e9128200be017800f006a05643e78e2502b200bc00780350f9e2be401d80e882b300bc007803502b201dc00880710076253c00c856506fa1dfc1fc87b512c639c432280a7025a0e420acc077002200bc007803500e200ec4a781a9188e3de40b9403f929e003c01a803b002201c41fc87b512ca377c00c856506fa1dfc3228d7702e6029cbaa8a16805f253c00c8011005e00d401d8071148e0c3c01f807722122aa44b182191ce205640d4932b10aa29e42368b2e82b301c4519812d1e3e29a201fc02f006a00ec57c87cf007e03a658a8c6c807f00bc01a87cf1c4900be0088df8804f00bc22d88e90749008e38a8034802300440ac8023002203a40ac87491f3500460088027006a003c07481590b62261c4a7801906fa291c1878c97078e090c4a9894d12ae256470f88831b2a22446ef87f3221629f414e816102de0fac01f863f0c861f343f888030e4a213c45a883b10f205dc0c087730ae20ab42668f0b0d6e1b3c2d94181908618140ee843b0fbd05de4418003013e4d64111872103fd00fe0bb8573007d05de0c0817719da073c2ab8551054905de0bb80d8830307340b88683085218042a887670ede1dcc2b884cd0d6105de40d86590fd105be52395d913da023c56380d9260a041a0b0c19907ee34ea0acc027006a003c0088987129e00641be8855004a29e40ac8a47061e325c1e3824312a6253470f88831086224491b81dd0c0217f405089f510f105660088027006a003c4a78855004a29e46bf8a1d01d200641b88159075e1e844a9894d191e22442fe84d905aa15f4b1341598022009c01a800f129e21540128a791afe28741b88f6306423b8c1a880dd1aae110c22480e9004e00444a786351ebe1c2c033874f0a3a0b542ae40e9804e00d40078011130e253c00c86f706fa01dc8448c9512c2257c6478bdf114a1e8464b83af07920f2c523832101d221547b18a790c0217f430881450a1228741d394b70d660dc420b883907ca0d440c980dd029e10ac08184e50a521712074c027006a003c008894f00ee422464a895f17be25946ef8035001e325c52387d11b96287471b87c314d1009e008815901d201dc0138ccd02c206040c287ab02ee32544b08f73031647840b7418b929e00ec441807706fa1dfc61d81898032029c2b2961120f906160ac8027199a3dcc9e084ef1c2e1df20c0c16100220564074807700761e943d38177075e32544a7837d0efe259c3f9801907f2108c1818a2d20de029a074c7cf1bd603a409a87c882c31dfc31f818102c209620c0c011129e191400c416f846e125415f878b268505660b78011007605640bb87a50f9e01dc64a8173929e215400c837d0efe25946ef80a710ae36acbb48a4482b300444a7815902e61f3c0068fef0af905ce0b9816f0022253c42a801906fa1dfc03b80a7861e32545988bd71b4625844af885f03c621dc45286010bfa029c0ce843b0fbe20f443c81a5029d05ce0ac816f0022253c42a803b00321bdc1be8a47149229340e58a2d02e61f3c03b82c9209a01fc1df8d7512be25941c08103085a22946ef8ea282e700ec008894f00321e9c83882ef1ce629120acc16f0022253c01d80190efe1a8c0ac8a47149230ec7d58259036229120b7c011129e18fc7bc816191821f3c07487c882b30c3c01c811d8f9e) (ReplayFast.packedGroup 6 0xa0c03f84112cae39043e78f79007d02ee00880f8808b009401f40139fb2042400984110b2e00440c3801327c21f3c03b8109007600fc1dc87c501d21f1a009c0bb0212004c01a80170032009401d8011030e00345c384590045004e05d80132d8e011205dc01302122f641b780888027004c3e84045806a009401d8109007f01dc0088c6920ee00fa009c035021200ec0088187002e0064009836f008a2e1c76580251aa615ac77988fa8027004c05d8799002e004410686952ea6039417b85a681771e2c10682150d2e3bb44c4401380261e2c34c4013802e042401d801106a60754076811d069e01143bd8f5b0176004c0e884e91bed0476076801700224f2c1a283e71c260af41ac807c82131ae41b882d50212005c08e8130828329f47c58c82826300440c38017003200ec01a800f14fa29a45f68953191e4a1c53c85e5179a025a085c1cd0b410426008803b00ee4d6c35c8597095600643228e96809303acba4867915ca039422b403b807601240d482a081e3006432287b312ca377c45f8d9e81df17440dd85d48077012401d8011030e1dfc0788a3501de09643e782e900e204245f38b1f143e0ce449583ed27b10426024877f01de09643e78b150efe03bc12c8017007629e400880f1146a061c50f83ed27721d8444e40ef8022061c01d80f1146a03bc50f91b517ce29ac757890700e103be008818707e614ac10183030b721ebc9dc8ff7113a226c44c8c51110622345ca8bdd1f822b8c9188c0f04321c9440186c3107621a4373809914d645549894049807600440c38035001e01240778a79004a2f9c1db8a1f0f2a240c3f98d7b152228d2077c6e1006a003c00881872d3e03bc1b78bdb1dbe2872077d69f011300d4008818702122d345f6407f806a003c008818707da395a024d1b50dce3f5c8da8035007600440c38edf143d00ee00881870b6205040858019007600d40078bed12a6255c4418ddf1aa629a48da974c807716c40a0807f0022061c08588550c961b84ac6846f02ee17c42518ee700c60f7c18b803b0f9e04c40be8f6301de01249a1889308da02742dd8089161a23fc43f8c8f003a10cc47d86810c264ff434889ba8077054446f803a82ef1e6457f815080ff16c458a91b506e2042c00c864b0022061c3e7807718d2325403f83bf12c2259423680f51106377c34081c120121ba4596410b802e05dc2d88901002205040bb91b5021505de00b80770c9632544b088830b62050400881872e9a003c01a80790dc211ba0a8c0770c9616c400881870efe0dbc1b88c69192a0c5c0bf896112ca259c42f873901fe04145808883191e377c3f98563221a28548f98fbf25624b8412484390766032a0a0c141002e01dc0088be70b62047c0388079071a00d44b387f30e2a594a0a0c01117ce16c40c3801902822a443708e59057200d45c38d5311f6240c64787f3270205620a0cbe7028203fc5128715006a1b842cd83dd0efa42047ad834708c21a720a0c01924da23946c0801125ea061a099c7cf13ca022a095c7cf0253004484840e98e5e3aba057c77f015e003412c40af947200440c383ed060602bc8248ed5149a082451140af8022061c18b889915f62e5414191090031025e00780112936061a01fc011030e0c5c9528fc120c258ba011c03f0046011451a801700221bbc34c86972ea64ab429e84ca804700fc04b80af146229c45608022815f01c40088187062e02bc3e78ac117b228ec4bb8f0d07da03a476b83dd145a1e9c1618ac9026603d49cc836515ae11d44428e7116c503a62ee85770b524b140958252815f00d4a118011030e0fb401a85dd10324dec057917912fa266204bca8b0046022e008808a807f08fc0088187007e011449b8ecb075e4912022c0110aee17740cd9347131a16ac34f81ed0b6a4b54059403f802200fc01a804501173c64a6f8b66808b08fc0388011030e0114b998a712b3e3c7a022c23f0aee3c341118011030e0c5ca6a89111b023d441b380f51b2204ca01fc011230e061a01dc5e7025900e60f58150805f08141074011805e1dfc01c8259001a00ec3bf803904b2022c0088da5006a4f443bf803904b2005c00c803b1b4a00d4045802508b205dc3bf803904b200ec6d2803500221ae48bc8715037a29c201dc77f00720964017800d007e003c01a803b0116005c008802f1e320fac5b3851f0f9e01c442a80191c4a01140c586ed1f8a2ea2022c00f006a00ec04580110f8a28d45168a3b12ee0c3c34488a7139900fe017877f00720964006808b002229fc01f803b1e321f3c52383eb1c4a0c3c4a48a32807f00440118a7e807300bc04580110f5e0fe404b803500f200eca7f8f7912c22c044418c8f008a21544fc85bf007e128401c873d0e7100fe0228097006a00ec00887af011600bc1878a4729da30ec376803e808b022c0178011012e0fe401a94ff12ce1fcc4b08d95110601e43d78f7900e21dfc022830f19ea217c0748a89064a0a744f6937b143e2b1c90881cf0786202c9fc40e9812e00d4022808b002201e43d78f7900320df43bf856b014d011601d80110f5e022c01794ed1876011437681c8812f0fe4074895f17be025c64b801122f1025e1fc80e912c2220c64781291fb20fe407489611106323c09480110d723654017808b0096595c0388f0d0d7a009404b4129801e)) (q (ReplayFast.packedGroup 6 0x47e006899a823b00343e9410f801a17ca084c00d154903e6006837881e300341bb40e9801a2aaa06dc00d0fa902ee0068a72816b003454640af801a17da054c00d1501025e0068a50811b0034513408b801a1bd2044c00d153d02161a5870a80ff0f2c0e68de880f33dfc2b580a921562114424860080ef394c4754071839e58d2035c12f0d810136943962e80932fb47c740459636349c14a800b199a0e0c27a853b047100ee006914c806b034c9f8402f91d21352012c00d0f022aaa011c0db0181005ea0e946e802700343ea91ba80230f5c6b2400f81861eac2d28484801b0094017877f008a0964006801102320dcc0248035001e29e413a806b00462a22008c00d002600bc00881870efe011412c803b07620fb40128a1f25922b1c44d88a12176377c01a87cf179e38dc535400d80e200440c383ed009a220c7bb877f008a096400b80190ad6004c7be807710861aac00640778c9639e2038c011030e0fb402688831eee08643bf804504b2005c00c856b0c96323c01286e91ced01360098011030e1dfc0228259002e006401d83b107da00947be888f113a23ac4a9838921d233ac3d080350f9e0124325856b009a02346f393fd12e6170a026c77f008a0964008803b030e0ec44a987a1009a00d2024c02f143e004c00b80250f9e5d2409440458022061c1f68049008a32540388960808b00bc3d78025002600441398f79008a00d403c84ab2ed24b22038c03b002600447be888323be086443b8049030e0ec41f68025005e32544e9896700ee1fcc93c4049807600440c383b107da009411f802f00263df43bf864b193205fc4b0895f12ce217c08281031b4621dc44690bb0fe6086416b8389006a108c0ef82f500ee012403c80190ad6323c03840499932259c3f983b105ae2584647817f020604141f680490ac601c203bc6ef0022061c1b988ad04d900ee009802f14923b84008818707da00947be803b00ee25ac2598da312c24decbb48219191e291c5f7910d1e76293201dc013005e292401280111efa005c6cb937b2af2291c3e7849a804b009401d40798022047c03c4071938211e2012c071005e009472c86e107a500960068013005e00440c3801700321a8c03f80352baa3b2cb2c80252176116444d81bd232501fe351804c80e303a401a803b002e0222026c017026600be0098011030e00bc0268000805f00bc37781a92eaa01fa026c02f009a1a8c1418013012e02d2026c02f0116004c0268283015e588c415404d805e013403885e500761b8457f80e9006901c6009804d126600440c383ed0762099459b889c809b013403881a9006901c603b8011030e31a401785b100263df40079659148e42ecbcd88811136257c205816e809b00bc0268e4300fd013600b8089005f022c2d8804d0d46008c1ca8011030e013404585b10d46008c017404d8022061c1f685dd009a02bcaff8084809b01c42bb85dd011616c400986e112da173c24a80bb006a2b0456f869706be01342d28ed70c6623b464840bb8022061c1d883ed00263df485d8edf1a76220444d82431c3e4ebc0e382492336076c15381ff021e212c412908e80e317740458013148a29345b786e1017628b4078808b0022061c14387cf00e23abc03b40f180261b8405d81cb011601342ee857712da173c24a818116de00d43e880690516020c170969d05e645e205dc08b00262914008818707da2b047218035142e596471e408b9fb2022a05ac12b0069022e05d80b5002e022c074c011030e0fb4009800f148e159c51940bb8022061c05a87af0b62004c7be8e6d006a003cb2c87a112a6256443b88830fe602ec1f68a47066a05840b740bb802202d43d78e6d002600d4b2c87a112b21fcc4a9888310ee1bcc2f08f7d030e15dc9b88e5516960cd40fb83ed256634747b880c3043203d417a85ab13962d6a05ac0130022061c00080b50de6156a05ac01118d2004c0c380012c9202ec141832b016902ee009801100ee31a47be879c811700d4044c013025502160098a4d0022061ca69889b217600d456080ae809314cc53c403f88ee15ac47f403b8022061c017c001002700fc1b882d5007600bc1418019002601c401f8011030e1dfc024969f183a050442a800f006a1f3c03b8f790f6608ec1f98d9305b640344b0895f1f9a155c42f8a6b160224bc64d8d55063a0c7c16c4049805e004c0b5803b0dde00bc14180130022061c02490750109012601d802f0506006401f80890092372c3e78f9100ed022601f803b001a082403b4049805e00ec141885502821bbc00c801300223eac51a8e1b151500be01f837102863bd42f580eb157601341338679009200bc1ab80e51eb631e40b2404584e63dec03c8034807f00ec022803f2a4d012e00b8018808b012c01a800f002600440c380711e4a022403b808b008a31a418b8da115f6088c9b08a14808b012c044803b008a00d2045c08900ee004c01d8011015e56e49ed40898076003402580350076003c009803f1e4a00d400b80190022061c01185b10c9611645c3404b807e004c01d8f0d0096022c0578011030e0c5c03883ed0112088c4b78b25123e3c7c538408980f200640088187142a1644518404b802601e401f807101e201da01fc4c7002600ec0448fd9025a1f3c3e1808a802700ec00982830176042402580130076) (q (ReplayFast.packedGroup 6 0x46643d282730c8a4424079895e844f07340e387d683d70fcc0f588f912be1eec39f8741119107ae188888d114a0e246cc85c3050215c44d540f3914a03cc27085fc81e72294453915f063a26aa051d59d127901de1739290808f012c0178097014629143718e59148e1e144a28ddf01e635dc50b80470aca24f45d2858d0c2622949f8807709c6293c79b88e705d61802023c1a3008e1ff452440f38096028c522802f1cb2291c2b286e3012e1e1449e8ba50b1a113449d8ae900ee18fc770848f01e61b142f1821912660d9c07a81368147028c52780970096370c3218647012e1b643c489451bbe250c738855912f61a1c0e5c7190e2e07345b186bb0735028e04b84a3005e25ec02586f70db215643c48945128e377c3f981cb01b61e7c051863f1dc251d41f582b303d6291c7e98687039a27aa0f5c02f29f215dc56e8c3683970ba401741b18902035c41188b680ef00bc170893d00ee1d244a28ddf174a0c34025877d0e1a1c2c0d88a450ab2072c523934701ca45040f786c88397162c6a8955f14921a7c0f58d8683631ddc0d84077949e1ddc0178ba500ee028c52281b19cb23f54523844d0b19028e6e1809680ef00bc03b8777061a025c4bd804b0c8e3b849a38d87148e075c9f887850b1a028c4a1844d1ce23f5434b8a4528d21b2c2ac844f145a1f7c1ad87f080ef025c03b804b0c861ddc04b802f1b8617f452284df0a5239643718a4f148e51ac2738a48832b190419e41118396176c9e08e51026a0652087c47f116622dc40382270fcd042e344873b171502be6668b911972353a031c5650221011634b869f0de224e2017c097036229344bd804b005e29143c48943127625147388cad1916377c9438a4900c603443928dff021e1c3438580b90f9a02bcaaf80452dc103462ac91830ee20bec068847505da191c3f887fb0d0e042c0e7850f2be503462ac82b1230612d412a84ac80c706c404b802f148a1e244a28ddf128632b4738855901a208fc17784b5095a018c15882558a1e0952031c097036200bc3c48943164229341778de3149e1c94042806285df012c0178a45149a06c404b87891276322c9438a49128a377c4a18e7108da11d40318559012e25ec3b882ed0c7e39445238fd302161a1a176c5590d0a406c085406381a2012c0178a45149a06c404b87891276322c9438a49128a377c3928dff00c61a7c1038ccd0ba2043e31f8daa81a3012c0178a45149a06c404b87891276322c9438a49128632b4738855905de0e4422687251bfe12b4236806395a21c2caaf8513024200dc3be402f805e06c404b80d100c628b401e8a4d04461832031c03d00960bb404b80470de2285c0e78789127625146458c231bbe049c07a810f186218fc03185d2821f292477092852ec61a12068c02f007a012c0d8809705da13040878789008e251450b8c231bbe073c09380f501a2329c52440d1812e30c431f85d900c716dc666402f809606c404b82ed149a25ec0318789128625144a38b211bbe1fcc08786f105e6178c2ed8a17148e073c9f887e11862196434380d10c7e15242ab84d1137211b424384270852378c1f583f1075e293c3e68a431bee353c01742f3928a377c49d8c8b14923b8494287fd08da291c26885e90a9233b450b410f8362025c3c4893b1916128c526804b05e62924770928508f6043c2f48c31142d043e524856b1dc2025c3c489451bbe24ec6458a47021e4fc46a88b75204a142c08c90b720150bce2f1893280c7012c0d8809705da29340318783036229344a18861145a0c0c516869f03ee4722177ca2d012e460c39289751bfd018e04b804b0de2441426b85490a32238c5238ab90ffa25145248ddf0d0e018c84e42ed812e11342338a470aca2dd2031c6f1012e45bc88284d7090e018c28c86a111c6081c5238ccd2d3a4fc4061832885d7028401042e392761a2c6458b471199041608288c285c31e1404b42dd8aca46c43d042db8a1a1dc216cc641092d0b563ba867e85a711dc4ea42058b360812101c75304050b0631c8df2857f17e431d42b98bf218da0b4c5f902d10abe2fc8588855b17e427f42a78bf213ea150c5f90a0100663118018853f187400c428b8c3e00620adc15b00310a1e3138018850718ac00c427b8c5e00620abc157003105760ae801882c7058c00c42758c520062139c62d003109b6333801884cf13dc00c42538cc60062126c4f9003108ee27880188473161400c42378afe0062117c579003107f600a84952685007600e869a8037006c0fe42218bc63ec210ec77513e108566098260806f1dec01b420f84f603a2104c6190111008e6668022840b0f748404203810e124a0f2c01d0fd507563688b3c804300844dd401f803e1eb2041c083045d07462bb849c839718c48b641c9864e0792092c125016906fe5dc811e837b319c08f41bb956602a20d8cab5012d06ae31280188353022448b80ba834b1b343584023ad3a008a006c00d216906760068348833700341764191801a28020c5c00d0441062600682ea830f00342ba404f801a013a0c2c00d156d0606006898082ff0034a0a417d801a5bc20bbc00d083105ae006954882cb00341824161801a536a0a8c00d0825050e006915882830034b144133801a4ed2098c00d2ab104be00694cc825b0034a51412b801a0dea094c00d1479) (ReplayFast.packedGroup 6 0x18622a8171170100fe0c880bb007e02d2011d45b08c23d6c2bb85df28b64b5c28d82bf2b6a060c106802280a30d441aa82130255009e0068259007603a402880970096004408480610dca32d40f586990d2e0f440fb844d004e09841d880ad025a396405483930aca2eaa096c6e5196a027404b869704c20ec41f6869903ee07ac11f87170e321a8c08f80bb025a162c76b84691d0605b4359870f10a6207c0b4833b1c7a03620b4c3b107da21cc6148ae916fa226c959838905ae0a04116412d936611aa056c4431b21009e37286970d3207dc0f58cb5004e02ec05687ab1dae331428d820300ce32e494a40ad875e4f0422f88e906660c146b0887a804f11949e0802680c3003412c803b01d2014404b804b015a39643718fd501521a64226856503ee163446c887d1bb20ebc1d887ab00c20982056c0510252003412c803b01d2025c084804b002202ec09680ad04c2051c3d593c107b211a434f805f141e00540b087530d9214ec29a851c82c315741508d5c828f2d840258633039218c43d180e51ee6080c564846119720ab449c83a91bb605a40db87cc825b04a404b804b0152156438b8719023e0c0c056812d07ee0fd40a3872b124a19620a3c7170e32089c3f4864d078a0baa096c3030dba15640968f1f06b61cac11386a50d0d04b6181856512462484494892b160222946ef87f32e8a2c242c6858f0fc2196421186b3003a0cc43f48691043609f440a40ad86060fb41d8904512ba227c37e8ae680a3003412c804b00220424a328129007602b407487190e2e1dec1908f5b04c2080c1f680510d3e3f541a38343017608143d580a9025a12542258515055904b608f80b5032204b47f64051a8ca04a4181844d08c2117c22d80a92b920ae405d856502da156436e858d11aa23645d28e71195a1fcc47c835b096e33c432c8050815b003412c804b0022042401d80e90efa166c05683eb07da098462a8bfb1dfe060c15c80650a364ecc197829a815b1df42cd80a928ca1584094811f015a0c146c380b5025a3fb405d86e30a823f52096c7190e4a1cac39682f911f62322056c0a928ca04a400a93b3041a113434c858d0dc6235446c80bb198a39c43f98968801b00340b08129025a025c0a38261015a067c106869904ba1b8c75780ba815b004408480ad015200340968097028e09840b08f5b08061dec918896112ca220c6ef81810c7e064424a90d50bb106060c08dab017a1b8c05d419f8022042405680a9001a0c146c38181816a06042b1827f089a23dc7ea82e0830302d42b18d5504fe233a0a3c12d012e1ebc01d82ed01d104b60b0800d015a04243d7818104c200ec12e80e90e3204b40a3832d025202a408f85650c8a018436586e3017615646d588fb11f223f447b8b01114a39c45ca974522be17f41ad87bb033e2762030c6990d2e24e40e9851b0f460ae40308183042e07b41d5427f972a210437c87b28303079c0b0c00d0f5e1b9401d80e90d2e04740e9400d815a0044158800d02c21ebc0a3c11d05dd003600880ad0562003404480a90212098434487af023e0604571896112be417c446925b028e0ebc08e87a6828f100c60b838904fe0aac14087170fbe27f40a3864f0aa24fe2158c10901120ac405442ef8f4a1e9c13993c085c336ac05d42558fd20baa0f5c6e51e8d054e2bb9022815b02b4046803b01d21ebc0848153023a2d820a9c153012e047c13083b104963b5c13a82a30c8a1c5c0f5424b8f5e04b20a9c0eb040902b601d80e90f5e02b404b811d27c102b6084803b01d2073c3d7811d16c2098487583f30762228469c8ddf011238dc72c80ba8023042405682e104aa0984008871501d103ce1d783c70f5603a2056c0ad011a092c17d8109015203cc04b800104b248a418a87770e321c5c0a982ee81e702a417d82590eea042401d811d01d21c6438b80f2860b361c0c8424b807603a412582e1015203a417d87770212519410980890312096492c80c302d6163c583927c85f702b41868189061e025c17d8213007603a40088c5507ae4964ada8f4b2eae461403289ce85f70c3c04b8189015a0c34095816100220f5c179c351069e5d5c0bd42e58aee176c23390a3276626341ee84a500ca0afa125c18900220b82056c0ad01520624187809700220582073cccd0ba6092c17240338dc600ca056c03b01ce0964056810905f61c6417942fb8eee0c34286850f0b1a2e9447c867d0c8a0bde11b877c85e703a412c877502d60bbc04b811d01e72f14079826085df03a43bb831106260c541308259023a04b491887a712c2257c9e08b01114a0bbc13940e7807602b42c580e901ce0b82177d7450b1e00742c640e7861a06240258c550b020bbc07380dd0572146c9d942ef87ae160a056c7770eea0c3405a8191007603a4187809705de096402580ad16023144647858d0b7616fc03c850f168a062418c835d07ae008423e84a70952360c09440ad80961ddc08488eb11f618042fe90250fc213840c480ad023e0df435342ef80760c3c04b87af01d20624176c11d17890bae38c832285c30c3c04b41878c7e061a0bdcd1f296e00e20a9c3fd07f632cc0bd86450c9e21ac0a9417b81a6073c1fe83fb19662bcc43a864f11b201441e2817a856319142b28fde84a709b4129800a84ab0df40c440f38622025c3bb811f0f4e))))) (q (q (q (ReplayFast.packedGroup 6 0x9e40b085730ae222346ef854b016e277201ec12d0efa0c347a880471bde1b642ac81bf127a250c4a38c29195a1fcc08883b119d20cd43ab81f70186113434c84ad096e1b94236803d01e20494319859f238203ba092caf707da0992088c12d1bde25146ef89431ce2156436c800f0096072c53040f7928e1fcc49e8c29001e3d4409680470f560ebc199833503ee030c34c8af70dca059c1818a2e81271df418686a300a71e1449e8c2916f6251c3f9893b15d22234025858b012615ac1168a5700a629c2049ca5b076233a41f68f7704922c5a029c3ed013d003e7a8812d008e014c233800f01261a7c6fb81f701ee1dec04883af085d03de14884671ade1a7c0fb80470f06250c049893b191639c449e8c290e4a17d437b804b0f3e079c3be8f731dae0c341c2844505462de419b83c50222030c89085e902b2460c00dc55713d5003e0298467025a3d44023800f01ca4f146b78226801f04b402982911cb2128c5b0837d1ea2011c025879f01ee3b5c3d182a3001e1e144a18b21024e006c5458079824a5c9435e401b8f0a25146ef864103f219f42ab801b132e27aa00dc785128a377c320867d0aae1b3449d8c8b250a11ec5af943d03f2250c5908689003601e44bb89bc824f28e400d8a88801f011c0e88195061a003a00dc971128a377c49d8c8b1286218449e88a506061b6c320926d03f2329c639867d1b1a3e7c2ab8839003503de2338f51025a07c4023405396c23d4409680470096014c04987490f7e05d42b080e502420a5c3888df10f0a190426c814521ca24f2049cd2724ea039476b81e680a703dc02980e5278a072410387ab01164f04234869680a73d4409680f7008e012c118898314de29c43668ab921ea1a244a1893b128a2c846458c231bbe079c38c81c9047a29ac6f1846d1306012c029821702e60b1c2ef8f090125014e6f1846d130618fc32385d10bb2177c07a8a1b039e342409386870aae202ca408052847b19040fc8b5f2a7e50f433e80790aae26f2118c0f704621b4c4eb42319ea204b402380f70f0a079c76b82a3128639c449d89451bbe08b45748cad009608c411e81bd01a2370c39287270c7e1f348ea83eb0bbe434467a423d8f0a25146ef89431ce2012c4c98a9d0ab2072e6e186590d0e191c0e5423193162a2454587170ec60342116ce2b009503de0968f51008e03dc07293c503da089e0e481f71a8905d602381e7028e022c6cd414780963b5c318828f1ebe523466f8461054d048e722905081ef011c3be8f73061a11840ba8e45028d031606280f70245079e3d593c108d207c2096c2271ea2062c08e812d198e2d8414895e5045a079c52f86cd1bda0f8c3d2422d949a290c1f98b98844f3964096c18b023a331c5b0822707e62e0c096422794c2295c39486d91e0a09d43d2414b82965e1a0edc3ef228900260ee860b0012201c181891913c20b6c391414987620c44614888d05fe229c67483351b320e242b985fb0292076c6c687e310425a0210dc7e50d25027e1d88785127a24ec4a2827902c230a444688e71e6e2ba46ef854b066a33d404f89dc842f1a0433e86590aae089a108c30f008d08164738f3713ee1f7c303883d029d07e60e68ca683e30c3c0ba41ed8d9632d459941e1a4da03d4060814518e5074e50c8e3114b506de19080911bee49d20d7c2a70e25066e0cd804a833f4a146f18a8a83370ab429e853f184904b6096818a80d715f43a4806a832b19b42938cb907062ddcb7941858d2e1a7c36581f70e05036604780d8830323240bbc647100505a61fa81ae82c3251c3f989ed03c1050e6458ae9032904ee0338ed72ca216a2096cbcb04ea092a064c24d0e150066043823b0532006414f81b70191045614a811480e7081c11880728213000c0a740f98e6e1992043c74b010d032600582931a2902b608f87e9009e0324359408784ce1c2a03ecebd056e1c3a030c6d10d9a04a2013c7d905d5005600a8495199a112a006c68f0d220792002c109004e02243448727000a003405d803f88ce0224148869f1ade04a40fb8f5280232244439400d804e02243678011001a096401d80e902121c6438b8005007e248c6ca811f10e2042c11389291bbe479a01fc4a302120224393868900963c7c0d48129007e018403e8153291a3b5a03ec55901121b3c084808d039e01f46f1890d121d01f617a857700fa03e4096808d012e128c025846d0276098404382111dae1eac2d693c107b64d4c8ae93fb02c1021e56481432d1e08f4162808702c24f0203ec3dd04260f3c2d340618aee1c9c78f81290d9e047c226846100c211b423a8b63015a05a404b82050cea01f20b4c08d08c204ec7b9826082770ec40fc412d8efa07c413540ad8aee2afc0498bd501ea025c2ce8ad704c101862ac86cf19ee378a01fc4a3007d001608480270112003412c804b0022001405d80a90ab21b3c2b28727023e066c6ea88f9124204ea002c4a3001a0964008804b0212009c04486890e321c5c05685b10152066c48486890aca210c48a8845109221044678727023e2d242c780610c8e190c0968005000e138421686050e0e1adc0b882d1101d04b6226811f08aa22a445788b100b211fc06a8de3030a025a030c5650bfa457c2708060815b02a42b28089023e02d40c8817716923a844758841007e457c46784a30b1e) (ReplayFast.packedGroup 6 0xe402580710aca0f5c1908b2b0186160a00ac03900e22ed409d8001009615942c6844d2766361c7ad80150336145407d87aa807300e4000804b00e20cb43c289451bbe1f8449e8ba516ba251c3f9893b19162ba44a18b21017e01e45458a610d9a067c0a18ec680f324f45d28b5d0aca24bc29586cd014d00e601c80710002012c1eb832127e21e14061893d128649644528861164207dc109817b028a049403c8a3b0d9a472a03ccc7300f104966398a8880730004038803900962ecc351832d0f0a24ec4a2894715d2322c6ef87f3017f15945d2858f0b1a2d7405f83ed062e3b1c04788a70862078c090821a817f296c32086591aa62d1409240398002012c01c80c327e100e61eb8321140a1df492c820102f600e405f81271dfd01c6000804b0f5e003c53f8785127a250c49d8945128e2c845748c231bbe1fcc096814714fa01c44978f37053a05262b98a7d14fe261c0dd865915ea1c642668647042d01c60078a7d061a0c5c52c83d70376546c57a8a3306ba084c23e925900e228720a3c001001e261c02586a3027629641f68ec725ea086407a81210ac2186c2ec86c90eaa0e0a090c3171e6e229444688e7114e04841d981470e2e26aa0a3c6050e0a0e3a09dc0010263003c1eb83210efa31546c38609031a4ecc28d8f4a825b1e144a387f3128a377c49d8c8b127a22944c38c8114f2239c320928524da07e433e85fd0206148c27081e9100e05a415940a78d12029a093c20319710496718928524da07e408181b082430c5c0ed8249071605343c7411d839a0ed42124111a81a035a00ec565174a0072087cee11929029e49e88a712862c8449d82d524b6239c3ad401d914a163c43c915e8003003c0c5811d003a00040548f3d012e043c1be82ef0aca1914053410f803a04743d287a7031e3cf4000800f02620f84161830a8003047400e810f0e4a09bc365800f1e7a1e0c4a387f312762e5449e8c29174a1e943d3818f075e00040c582cf1e0a2b8c17794f512fe290c1f080f705460af41618cdf06161d7c10a82c7101647aa087c7a50f4e063c386870b057a2d0403340f7ad2e5d12000c01d023a062c0078f3d04de1b2c37186e50f0600044a18e7101e21c9478282ef1a5103c6386870b1272557c34f405f97ee262a00ec01d000900de81290f30d6500763c2893b172a062cad18785031624ec5ca93bd003a04740c590d714c22f2c3d2827304f6019c0f58c870001007608e818b001e0df43d28bc505de1e9c1d793c10a06146c02f869f1faa075c0f6859d03ee1e148508561127a24ec5d28c29114a2e54078818506660aec18a803716ea037c00e833f1e9e200c38c8807089e29c2078cd4d149d03be18883b122b633a206fc5652e8902de216810e816709842378bf50dc605f40944085861e0d0417f868d0fbe040c25f406d8a1e3552034c4f30d69017e722805e80a73d6c9d98d86807f08fc045403d9d8e0c5c18191830492087c213854f0cd206644014037a62e3a6a00bcb3328ca3afa007cf51001e025c029801708ce001434f804503ee1c343928df703260a4409483031cb2119c6b78089023e0c3c01f8223049e217442d8c5118522ba4491917d1cd60a741788770802f00f40298085268e15dc7a8800f002e01a4130809725aa01b42ef80b30c6206cc01b969d2acd02ce042800f1ea2025c029803d002e098403685df25aa4d1c2bb80690f562bdc76880df027600dc1a59476810b003c7a88053007a005c042806984c2025c3a4806b0e1a15dc3be81f325aa01b405985df15ee01a41448ed6802f005c04285771ee611846518491011615740a38e230f5613bc9e04085811202ec02580779cc202d200bc1150e9201ac58d8d27002d01b61f683b1017638f40464053807a0474663403d800a003e7a8812d008e003c01e84671cb21a7c1488d6f03ee1e0c49e894318522184674965e807b003c7a8812d008e00f40368ebf0f0624f449d894718522ba464587f300ee014c9a380b70762455c3ab846108d203bc01b843d010903be0238c2919d22dec025858b0bbe0fb4047820b0292492c10e40b79d7e1e0c49e8c2916f625146ef8943195a39c40258a5f14ae0344392837f0171014e75f8783127a30a45bd89470fe624ec645888d009602dc1d88ce90296076c8ab81f70d321a7c045844d047e03bc5378a6b0c8215ac94290b700a6229a077c783128a377c4a18cad0ab208b425b84ad151211d471b8270816f433c52f4077808e012c1868311268e297c52b92872cd901b601e812d001e3d440238f7d016e0ec403585770efa4b545d98c29111a1d5c234806c80d71d24386857d00d645043728076816f3d44096800f007a3df43a4870d0afa012c52b8def045a048452d877d01ee5e4c0f98ed70c620a2415380938a7651ba036c04b0e9215f438682a704ee14f40368388807b003c7a8812d008e012c2c5803d1d7e1e0c49e8943128a30a47388cad1bbe2dec04980b714de29c434483ed029102de1d8831122ae1e0c49e888d029630a45bd89451bbe250c6568e71016e034439389e11c6e3db440e9148816f0c4404f8a9c81273afc52f8a5714c21c9c06840538d1a219201ec00f1ea204b402386a3007a15dc7be8052807b003c7a8812d008e012c2c5877d061a024c01e898314ae29c404fc3ed07621e1404f893d128a)) (q (ReplayFast.packedGroup 6 0x8941b040538d761d740b4880310a20d8c10f81fe80530014010c0150002011c3c2893d174a012c01085650b1a11344a28ddf0fc2465461480f700f22de449d8ae912862c8434f8d6f03ee0ccc1e180290cb20f0c9f880cd0fc20a7440588131aa21a1c785841d101100a63c289451bbe196449e8ba50aca16349f880cd232a24ec6458ae9005601bc28786ba8043008400781bb14fa005400080470f0a24f4614807916f2251c3f989451bbe308c49d8c8b15d2250c5908cad1ce2012c14e80b714fe014c8ab833304f207dc34c80bf03ba1a7c34580b3143a00a40b780d507da045452c402983f200a206ac04b14f205bc1c183eb0f9a1c946fb80d1021a29a425d84c5014102fe00780010096005402380210f0a24f44a18e71164225146ef807918522de449d8ae914fa0a7405b8a7f00a60ccc0fb869904f206ec8ab89470fe632b4569856b1c421d5c0b783ed14b202fc47480c58e4a2b42029c001002a011c00783b100a6296205fc1a501a2438c3788a68805319045af8e31216e00a2029c00f0002012c00a804700421e1449e89431ce22c844a28ddf00f230a45bc893b15d229f414e80b714fe06ec65683af078a0f0c32c82170c7e19043238a791016014c3f880af0d0e1fec0e78421083a287416d8aed06c6088428780410d5a12bc53440b794fa1bdc4978f37029101e600a8211000101be4138803020e06d2010c001009600540238785127a2e9403785650f5e163422680b727e203343c2893d174a037c4a28ddf1276322c574830f00f2008205bc01500021d24091869e80431e1449e8ba50aca16344a28ddf0fc24fc45ae893b19162ba44a18e710d4604fc01586591516008405b86db0db228ec0d18a70816f113428789bf1faa29c203cc30f0fc22e948ca8b5d0aca3cdc47388a7100e1f7c16c8827107a041c68e917100f20072036c06d017e27aa053c5650f0a24f4473830f0f0a24f479b8ba516ba037c4db802680df003c00a8001008e1e144a28ddf127a30a418780a7013e29fc03781cd078a1a1c1998eb703ee0b3204fc0150002003c3a4857d217a557c72280f080df011c18789870f0a25146ef804b013e296403785611ee616741018495018a02dc0c981c7191a479c3718a68818b1b2c36c8efb14d102de0258785128a377c32c830f130e1e144a387f3128a377c49d8ae9128639c405b95c5186219bc50e406f861e1e1449e8f37130e251c3f9893b15d21a8c47380c500de0fdc67895d906c60c0c080878e818b1e1449e88e7061e3cdc4c389470fe625146ef8c230166287406286db0db228cc0d18a68818b1e1449e830f114e25146ef89431ce230a406286430a961544395868523061dc400f8421066503163c2893d061e229c4529011061e1e144a387f312762ba44a18e71016f02dc12a40bf87863ce205bcf2311123cd425e40b3839e031444487df100e1fc403c85510d09029e0008015008e0c3c00789870f0a25146ef893b19162ba449e88a50d46012c3d78c8114f219040fc822d246e49b42dd8a69020611b437186c10d8a1d2410c8a7f1d8e0812050ce75026a175a048c0d5078a45da029c80b128a377c4a18e710d7601e44f086830ee2107c2108160805719642c68641250a354c5a2802b0779008679a8746802b0004025800f002a02a42b2805304c206241f680910112008423786cb014204a45888223060622044428ba510c2163481f824e81430054000802100a611bc048808904c20fb40258189001e02a42b282130de21a7c05d955f089a1564388870b0b1a09dc39288cf11aa2e945be8e7111f20e2440b89168123000400780390041014e000813100a501e6321817680e30c8409582f280a7005405a80010096003c0548565023e0644029826103120fb4010803901123eac75080bb17ea02cc094891d1102221c49b868d174a22946ef83b3005626ac8af4053802a0004025800f0152159405a81911afe02341eb832108fa04a418180210122400401c8df703ee0224385822300c21364127885d114a17f2010c005002b0004025800f002a00e4029856500f201c423786cb0f0224f44a1893b114a2184574825116ea11349d98a0d0d3e333426c81f704261df4045830d1eb6128c215965f0c0a229c050850f0042078c76340798002012c0298565001e005401c807908de1b2c3c0893d127622945748b75089a283434f84d9042658bc32085fc80f3000402580530aca0054196837d07ae0c8408a81b7012240046fb800b0f0a0834595870b09ea13ac49e809d0186136403388a500a205b408c80d7103620e48ba4053801e000400a80390096261c0dd8a7d1572250c49d89451ce232b45748ddf00a601c42378a5907da3b1cb7382130de21a7c75b8a69089a12b435680d080e30f5c0578d5680a7003c0008015007229f455c893b19162ba44a188610376261c02587af190229e4942926d0c822d7c23d81430e72589c4da81a714b228cc1eb832106060c2480040398e9215f4a32870d05ce4a4494b84452abe014c8a040158f0a01e400a8001007216c40258071127a250c49d8945128e39c46568b2115d2377c3f98565174a163c2c68b5d014e298426d8a9d0fc219647638317011e10c426640a78aca2e942c68b5d0fc2029c497831b0e4e1b3432c8de301a202da053ca5f07da048476340798002) (q (ReplayFast.packedGroup 6 0x1e402581491ee616741018461159a32e415680fb0a2a054c12d404199ca0c3c0048e5900de1b643c189470fe624ec574893d111a30a43518045026e316c05b403f962e33a2017c5770012339472c806f0db21e0c49d8ae9172a1ebc1fc936d0f6a0864392942f28b23dcc06240118e9215f48f08010803729dc53386d91cf900460098d27012632e2004c131009600bc004809f02ca0224187801101520b74121868b0d1a1c7c39081e4802300240448121026200bc004830f0112047c04f804b002202d42b5801b12a621dc4418ec11b2a210c1238ea7053a48dc345868d03ee2b0c05d847712a202ec0fb8089013e1c7c390869f007e02b4226885103aa153c3ff8041096100fe0fb81ff007e1a6200dc0090262027c64b802e802304c4004809f0022052401d40118b62162c098802f00120c3c04f81650282098414890bb07da02ec440889b084a34740cc8e3d13da090c06c9305211d0026098802f0096004400d80b300f6024455c8565061e24f449d8ae919160a74004805716be046c04287f0801304c400d807b0d9a012c00880910aca00bc55c8081061e47fc49e82ff114e00241d881490089002655c89431ce20c3c36680b31db209e48ab80cd056a002200dc131005e059c0a14011826200bc025801b016601ec55c830f0022015c2b58147020a01bc148804e8023006c098802f00f62ae44a18b21061e012c49e82ff0d9a02cc04783b1078a01140a4812f015e0044040408f803601ec098802f061e2ae449d8ae9053a250c59086cd0166455c13c80c303a201bc047812f0246020478580a511e5023e00d807b026200bc1878ab912762ba414e804b127a0bfc4468c2901661bdc0a48045026e02dc077808f045213f200dc16700363afc36d82911471006e098801b005d059e098802f078e1b345f241498136008a090c6cf01760a44030408192862c8403d8131005e04bc09181210d560202098c18b0262027c0b280890e5e05ac9a84131831604c46728127029104c652682c91731042637b85650d46372438f872112c2257c3ae87a910862294031883f22be17f43a1843b0326042434940f5826224ec5748b95127a30a404a818b013a0c3c72c86e3217a123c07a809103fa1c949a186c5018a335c47487b503de3c820b0c6e30cde42f424785e319921d4c1c18c6282b32ffc11940f59cb22d9485e892d04321c9466683671b9203d40c34155a14208ca082c223127a24ec0d088a715d21cc40828366828f1b340a382e30f0d007e00f8ed882a307fc630414f8cbe101c3db40b981661c940978f3510160a44b6c80b8829b31cc9368f9f194d052e05989ea82932e6403d41478da6375a0a2c057024e4e5200dc01b0f05050e672807a827f0a0c03340239a9237ac65c8135020d0006000802282770004a6e413780024a72009c001002504c6000819c825f000487841138002044a096c00119f5049e0008f2e824b0004adf4123800252fa090c001041d04560008268820f00040bf410380023c9207dc00107d103de000820881e7000494040f180024e4a074c0012d05037e00096f681b70004a5d40258002009206ac00102a1034e00091da818b0004aa940bf800204ba05bc0011d3d02ce000899e815f0004553409f800203a204ec00114a5026e00080da812b0004514409180022a0a03dc001154101e60008aae80df000453a405780022a3a027c001147d01160008a64806f0f2c5f2402980024a4410c81c50025009e043875880430fe4120401b982a488a00acf4f0f0a24ec6458b951a0201ea008cf0b0ae6009a007c00f0dd6123c136879a801f08dc4968137012a026c8b9824d0355001e52385631491000e2b28f3e80030084000804b001e02a42b2811f002a011c187800304c20ec41f69177000e41b4440889b11f24bd48fd81db084619643f887e9060220a401b8641211d000e0148001002a011c025800f004202a42b2830f0122047c1be8115000645dc06980cd011a001c440889b11ba23e449087e10cb2006c02b82a306020a9421181c107d60fd40b487f11076231c414814f002216c404f8383020e0224a0787c90f9a4d6400587250446043427481a902520554200401180ae012c32c86f70aca047c05a81911aa6354488680bb08da0114044949f08f607ec2728dd9002217fa022c7490dc6339c271401b80420004025800f015219643f086f7002a011c2b2830f0122047c3cf801b0b62027c03780890d760a7428187f1278220a4027810704524d62003c0010096003c01080a90aca00546448046800700a40228881113623e449080210002012c00780a90cb21f8400a804707861bdc2b2830f0122047c3cf809d0006001c00d85b1013e01e40448557099a1a1c20e92b2813b0084000804b001e02a432c87e1002a011c07983c3075e15941878091023e013c58488d910fa410c0fb80530d3e1a6428185570d960ae4343818308422c0c3b880c50139013e01080010096003c05486590fc21bdc00a80470aca0c3c048879f0036027c05780891ee60a74215804e8037047c05a801b1aa101160008015008e008401480f307861bdc025800f015215941878091023e1e7c5d2858d089a011405d845313d5011634b80150002012c00786f1008a43ec66f851519724a5415c407980060c3c35d82a5104e05a440181cf020e) (ReplayFast.packedGroup 6 0x6400a801f28ca017e5998be080330054634801b000e007c117801528ca00640438b3300da1e0c230893b1eb62e5417b87b5192a1264392863f0e1a0b9c36386950266017c15e80f1051501760038009009622945ef8ba50e3e5134a32831716661e8415b83c10e2a29c44cb8a3b14fe2314387856524ae01741f2881f114e2dd46f281f7089e01f200bc007002e1e0a03ec7df03c6044201cc039000d01962be87490e1a01941739141252101b6003822f2806130c09f85ac808f261c0234065800e15dc33a870d07320b9ca17405f800e03247ad870b04761c3402f806701be0a34058835480bf03240ab95fb02b5005600f80150082028c3c24041800e012c37187492b1a3d1494b86c10b9a123424481ae802b1e14051801f1cb2005402f80031faa1134020405f803e1b8c24790bd0d8a1d347dd804da8ca001a00ac007003e1b8cac68e59001e31a4024878513c624f449d8ba5172a2ba40108007003e1b8c7ea869908ca116c1068067047203840ad816d018234b400f8e59002a299a024c00728ca007a007c0070dc60bdc05e81a3001d005652c8a5b29921c8400a4047950a268c52c4019845e0194143801880831e1449e8ba517be1634af7403fa38629e2014c787127a24ec01488a6806b00243d082b70aca4ccc59587a900b220844658de501ad00be5df800680532ba464584be803f00bc025801f005202cc03d8045012a1b343c4893d128a251c5d28ddf0fe6044c01a80910aca1f8472586590d0e142c2e440358052007c0178045012a044c03d86cd0f12251c3f989451bbe24ec6458ae9128632b473880b3009603cc09b8e31062e0b2c212811d00ae0ecc14880b901a201ba014c007005e012c0148785127a2e945ef803f042600d201fc02f0096007c3c2893d17be530c49d8ae912862c84020809b008e00fc30a8725026a5e0c1f58106807f1e1449e8bdf01d201246c64029800e007c017804b007e3afc3c1893d128a2f7c6ef817300924d1c7ad8ca300522b2201fc785127a001c017804b003e2f7c45287a1056e284c1728785127625145748c8b1846377c0e9954b07761c7c32c86bb007e15ac320928518e6065c2fe964d086a1a344d5403f935a4a6a00fc02f0096007c059807b0d9a026c01f806f0f12250c49d89451ce232b46458ddf01a24a1c392812f0c2a015a01fc00717ea035200fc007005e017c0368ebf01161e0c49e894312762f7c6568ae9191604ec0268c6516aa06f401f958d05321a5c289801e809b001c0258001009a2d52036c09b00be00bc025806b00822ae449e893b128a2e945ef88a515d2322c6ef87a10e3e530c03680212c5e0124639819700fa42ac345813c80db001c2f18615026a37dc073810d041a4ecc05084bb0d3101ae003846701d617a4515912080bf001c017804b00a63afc3c1893d174a2f7c1098abf006b1a7c2268bed0069014e5fa8006808f3ea4517404199c604ea01fc02f00961e0c49e8bdf027639f43c189451bbe250c590893d17be298452b88710e361c743d0810b022e060201ad12314b100be017807b00f2034c5cc402f805e2a8c4e18a66805f03dc6348b988053084c045402180be261a00fd55f01fa11aa006c9b10d01002619680078012001c0068259013e026c174803a801b001c04b809f00121a8c911887724820082003c00d008e295404e897b0012007c36c8a451cb2291c0148a49000e1e1449e893b0e422f7c5ca9333002900a60068009008e007c36c8a4514aa42f416487251709007e006801f145a0c0c0238a550f0624ec5ca8f4f128e1fcc04e897b0592566c8cd842724c6056200fc00d008e29543c1893b172a043c004800d008e1b9452a878312762e547a789470fe602744bd82c90f6a566c8cd87250c720b04740941d03260562006cce5001a015c3c2893b172a3274672802f0122003402b8785127a30a41878fe1174a02cc03c804b014e01b2006cce5005e0244004804100f2012c00686db0db2013c03781a3006a0252006cce5005e024402080790096159418780b30f0624f44a1893b1852229c7388ae91fc201ac0378fd3003e39ac359814b0d1e239c00687d918c200a4395854f230500a63598053020222ea00fcce5008201e4025802f012201ac0378fd3061e1e0c49e8c291fc224ec5748565114e02cc027803f003e0f0c387884f005202bc473800d02a100a6004854d0e9200a40398b1b2839007e672804100f2012c017809100d601bc7e9830f0f0624f46148fe10aca007c453403f92762ba449e888d1852339418780090d46011409b80b7076200fa035cce5005e024402080790096159400481611a420252020cce500121ebc02086db0db2013c03781a301e9010667283f9061e0024017809101661e0c49e89431276251c6148cad172a2ba43f98fe1249614943da936d0e4a03e410c90bd0d761b242aa806e805f339405980091cb201bc36c8783127a24ec5ca8ae919160c3c0178057246e010403c804b0ad601ac057856d11ce02041e183c50e2e032a040cce5005e015c0048e5900de1b643c1893b172a2ba40208079009615ac49e806b015e239c187856d1bae48dc64588a501663b648ab856b0e2e0ad437f80cb02e21812035cce5005e002472c806f0db21e0c49d8b95008201ac03c40418f5e036c64a402f808233940048577005e)))) (q (q (ReplayFast.packedGroup 6 0x24f44a18945128e244c5908c230fe6000c057812f0d122bd400c871904562764383886705d5000e010807b0002025401b8ab91276322c5748943164224f4006804b01221594059800300ae49fc5af80ff1ae6430c014847b24b60c64266880713c21ac2001c021006e00040078003007e00bc03a825f010900de000802100670254007800d009601249a380571c661e1a010c00f001a012c015802100021e0c49e8bdf0f420ebc024805101862e9492b8102804300ac007800d009600040248783127a24ec4a28947174a2ba461187f30066014406197571606017c1f58cb90a3e00fc010925714fa2874601803700321c7c8cd822b0fad00fe666808680671e0c49e8bdf1b1500ae0078049268e00340258781127a229449d8c8b128a377c000871f006e1c84611954b0f5220fc01586b3128e1fcc00c81cf0cb22132015c001001e0df40a68a1e801b00040158079001a1e1c49d8b95024e48c4057802302590036006802b83161e0c004c001128a308caa58ddf12762e5449e8bdf1e9e1c847998009039a0562012c04500ba0142011c00f000201246c3934700e604ac03a401f80da012402f83a502ba568200cc001001e01240e183f7060e10941d780c300a1005e2b29094801b008c03d4009a6960032000c001002e002436d804d009d005e000800f0092006400b80570ad6009449e893b128a007c5d28c8b1bbe1df4019802b012100ce02a80e5015a166405280a0804b0004012401f8002005c02b801f009e00640598119128624ec16981a110c2322c03787330e623614035804301221fdc32b87e8802f000400f8019001e1e0c00b8003013632f2001c049017e1df402d800280330004007804900960bdc02b802512762e5400c4023824e2e6403c401f8002003c024801f006a014c051809d0d3e0204048844d2abe117c28d80c3012e313c04185610aca0494129829e8033327403c401792762e54000910900f1002675f8053002d000e0428ccc8003002400c8023000600043c2893d12762e945ef88a5172a00843d087150e3e1c84023803f14fe00e40c54023801e026c0008cbd0316013401180331665008e3c1893b172a442400cc00f00920bdc025818b00121e145f1893d12760adc5d28b9500423d3c0d683cb02b10026004806b16660154007804917ca0ebc050901e80130134000c0010012006400180710f0a24f44a28ba517be22946ef80210f421c7c38a87210046029c023c119165605e402c870f1196207c6f28046814f29e453e87630e69008e5198a39019e28d200cc0010096062c3c2893b172a54e2004c00101461e1449d800900d6022c3c2893b191624f44528bdf00aa003c02487a1075e328c05080e503c21e1449e8bdf0f420adc4a28ddf128639c44c58a8901560ce2004cb95009654e40c540018136003c03880010012062c0118deb0e4a1e1449e893b128a1c7c5ef8ddf0e2a1964390811526661f8451d86cd12de0fd4abb400980021e14661893a8003029c025818b00e200042d883f900321e1449e893b128e06b45d28b9515d21fcc6078008814f012c0c580010b621e0c49e893b128e2e945ca8ae90fe632540538f330c9e0022053ceb314f901c60078049014e014c1d78ebf17c90006051805500d6000457b808b0506023a004c11907f21ed400481f4800f01c400340ad9456001a028c051000d000600080068013002412b40a788fa001a052c263000d028e55f800681430804003409da2a2001a04cd58d000d025e06e800681273d6c003408f9236001a043cd57000d0216843800681034ddc003407d8266001a03ad743000d01b6965800680bf302c003405d81da001a02ac0eb000d01261908006808f002406b404587aa001a01ec20d000d00d61098006803f0db4003401b800e0c8409c401994661b5453e40178d9a505a00acf87000d003e00a800f0096005c02b80191c5601ba00cc00f0096005400b80570ad6007c3518e5901221e1449e893b128a2e946458ddf0055005e007804b002a0114059801700de0c5c36c8789128624ec4a38e7115d21fcc024804f003202447e980b7026e0c0c124821f007a109c8fc83b30cd20664401872b13d5006600380150092013c00b806f0db2003c3c489470fe6012c09b8303084e00040894017803e0054371848f0d8a1e1410c893b15d202da007c015008a007c03c800f00de034c00b806f0db201e46588bca802f1b6403c801900ae1e2449e893b111a2e545748409080a053c91890071f821f6c03a883f10de005a00cc6d91962001c11b86d900f2186c3c48aeb1735005e18b809903be0a141548055174d003e00a8079008a007c371800f01a60c5c2388144801f005400f8079008a034c5c19231015e003c64c8056802b005400f80190036005c49e803900b9006e003801f00320054a32806500bd006600a8017127a2f7c3d089a1000e007c00a8019002e24f45ef801b008e5194599871f29861bdc3d082b7174a159406388a500da00d200dc015002e24f45ef94c3000e005400b893b172a30540c58c69188e1c940648f5b1e66311417b80f91316274200cc0070032005400f946516661e0c49d8947172a1fcc634801b1d1e1ed43908f4f0cb61d9421183b70f06251c3f9897f23f20552036c783128e1fcc49d8b95134628bc7a7830323020cfc0aa4019800e) (ReplayFast.packedGroup 4 0x1acc4168b01006a35b2009c001000600ec25180530002000c0a0805b010a003c01f837d0252022403080010012000c38f8721016a0034054804b011206443f6807f0e1e1acc3fd88390086361442e8063003a064c6fb400f80020224094822300c209640b5872f01c63122006c003000200ec0008003001a006c0a0400d800200d4564809300a602ec051808d01120034025934700ed00360008559011209640b5872f1c01002e00080a9192a018c4af400580020012004c001023d000e04f800180061b2c00086db005e013a000c0030d9600043c2893d174a42a43c280090016000c36d82de8003000400580310005002e01a82450005000600186cb0002003c0248025011d001e0dc8014800700040078049001a012c001877d0ac2001c0598095003202443c3893b15d2322c00980af0042015c1578d6901fe18fc32985c11b8a11b4a3780170ea61c6465c800b0e2e0bac408815f0e1e22ec215802c8043003c00c8020802700040018019000e02543c3893b1916003400780490efa158402587490046004c02b82af081a235ca374019800200cc003c00f0006000401580190f0e24f45ef87a1075e01340034021800600040248d8700ea51a409540198056003401c8003801a012c000800f06fa0084059809500f600dc0488ab9002e)) (q (ReplayFast.packedGroup 3 0xc0c00980491b0e021414b82351d9a05ac80a4013801a004c020800f00ca00e2009c00300120004130800f025209640c484032702227444d889911062f7c5ca8c0f08160762007c04d001b0004044801301761b3c00680a9002a04a4007808b0606088c02586990d2e07dc226824f10ba2e94891401580060004004803b0112004c05d86cf001a02a401a869f089a557c00a804b0e221c2c13b8725002e335401f80b508ee448c43f88cf0ca62d1c6458eeb2a7e01a200bc001000609840c483b707da452c5f6401580020024001800d0152022412c872f002602ec367816b0f6a25846ca8f0b0e421c7c4af8bdf2666) (q (ReplayFast.packedGroup 2 0x2c38f87250e86457c3d48109032620fc8314017800209640b5800f02520c0c00a80b5000e470c4b387f308460ebc009804900fa00f480f40078002005412c80070176000405a8191237e3272003c00d0026009c0b180490dc63f5404c869908ca116c033803d003e08e40034015801a0004001800f0252) (ReplayFast.packedGroup 1 0x14006801300220004001800d0012004c1be800f025209641818015016a001c32a816b2386257c4b388a50fe647e417e80170152))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471399 : (runProg 6 (evenMask 217) (s2471399,get4 s2471399 0) p2471399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h27 h28 h32 h44 h46 h48 h54 h56 h58 h59 h61 h64 h91 h113 h114 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u50 := (R u114 Z2541 114)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471399 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3359,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z870 u50 50),Z4003,(R Z870 u50 50),(R Z870 u50 50)⟩,(R u27 Z1546 27),(R (R Z2299 u46 46) u61 61)⟩,⟨⟨(R u71 Z310 71),Z3574,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1022,Z4120,Z1022,Z1022⟩,Z1769,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u27 Z486 27),Z3763,(R u27 Z486 27),(R u27 Z486 27)⟩,(R u56 (R u32 Z1178 32) 56),(R Z1904 u69 69),Z2712⟩,⟨⟨(R u70 Z667 70),Z3912,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1431,(R u121 Z2104 121),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3417,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z905,Z4023,Z905,Z905⟩,(R u32 Z1601 32),(R Z2326 u125 125)⟩,⟨⟨(R u1 Z373 1),Z3618,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1056 u69 69),Z4156,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1798,(R (R (R u114 Z2593 114) u118 118) u122 122)⟩,⟨⟨Z538,Z3827,Z538,Z538⟩,(R u121 Z1249 121),(R u7 Z1962 7),(R u56 (R u54 Z2768 54) 56)⟩,⟨⟨(R u7 Z701 7),Z3936,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1468,Z2156,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z162,Z3458,Z162,Z162⟩,⟨Z952,Z4047,Z952,Z952⟩,(R u65 Z1673 65),(R u48 Z2383 48)⟩,⟨⟨Z417,Z3658,Z417,Z417⟩,(R u70 Z1097 70),Z1834,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z578,Z3861,Z578,Z578⟩,Z1298,(R u71 Z2002 71),Z2821⟩,⟨⟨Z739,Z3957,Z739,Z739⟩,Z1491,(R (R Z2194 u44 44) u59 59),Z3247⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3512,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z987,Z4085,Z987,Z987⟩,(R u114 Z1727 114),Z2408⟩,⟨⟨Z453,Z3721,Z453,Z453⟩,(R u71 Z1142 71),Z1869,(R u114 Z2675 114)⟩,⟨⟨Z619,Z3883,Z619,Z619⟩,(R (R u27 Z1343 27) u28 28),Z2064,(R u56 (R u54 Z2860 54) 56)⟩,⟨⟨(R u1 Z806 1),Z3979,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1528 u96 96),Z2257,Z3322⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3376,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z876,Z4009,Z876,Z876⟩,(R u27 Z1552 27),Z2303⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3579,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1034,Z4126,Z1034,Z1034⟩,Z1775,(R u57 Z2499 57)⟩,⟨⟨Z501,Z3786,Z501,Z501⟩,(R (R Z1214 u96 96) u120 120),(R u54 (R u6 Z1915 6) 54),Z2742⟩,⟨⟨(R u70 Z674 70),Z3918,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1450 u61 61),Z2112,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3425,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u27 Z913 27),Z4030,(R u27 Z913 27),(R u27 Z913 27)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2361⟩,⟨⟨(R u1 Z382 1),Z3632,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1065 6),Z4161,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1803,Z2607⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3831,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u121 Z1261 121),(R u7 Z1971 7),(R u56 Z2808 56)⟩,⟨⟨Z709,Z3941,Z709,Z709⟩,(R Z1478 u125 125),(R Z2166 u122 122),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨Z188,Z3486,Z188,Z188⟩,⟨Z963,Z4053,Z963,Z963⟩,(R u65 Z1684 65),(R u48 Z2387 48)⟩,⟨⟨Z427,Z3666,Z427,Z427⟩,(R u7 Z1113 7),Z1841,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z590,Z3866,Z590,Z590⟩,Z1306,Z2011,Z2843⟩,⟨⟨(R u32 Z751 32),Z3961,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1496 32),Z2198,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3519,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z997,Z4102,Z997,Z997⟩,(R u114 Z1736 114),Z2422⟩,⟨⟨Z460,Z3735,Z460,Z460⟩,(R u71 Z1150 71),Z1880,Z2682⟩,⟨⟨(R Z628 u69 69),Z3896,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R u57 Z2074 57),(R u56 (R u54 Z2871 54) 56)⟩,⟨⟨(R u65 Z821 65),Z3983,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1533 u96 96),Z2264,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3384,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u114 Z884 114),Z4013,(R u114 Z884 114),(R u114 Z884 114)⟩,(R (R Z1581 u91 91) u96 96),Z2309⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3596,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1041,Z4131,Z1041,Z1041⟩,Z1783,(R u57 Z2506 57)⟩,⟨⟨(R Z521 u91 91),Z3792,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u57 Z1223 57),(R u70 Z1935 70),(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨Z682,Z3922,Z682,Z682⟩,Z1455,(R (R Z2141 u44 44) u58 58),Z3098⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3434,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,Z4036,Z928,Z928⟩,(R u1 Z1649 1),Z2372⟩,⟨⟨(R u65 Z399 65),Z3642,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u54 (R u6 Z1073 6) 54),Z1822,(R Z2616 u59 59)⟩,⟨⟨Z563,Z3837,Z563,Z563⟩,Z1286,(R u7 Z1978 7),(R u56 Z2812 56)⟩,⟨⟨(R u71 Z721 71),Z3945,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1482 32),Z2170,Z3231⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3495,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z974,Z4060,Z974,Z974⟩,Z1698,(R u48 Z2392 48)⟩,⟨⟨Z434,Z3708,Z434,Z434⟩,(R u7 Z1122 7),Z1848,(R u56 Z2654 56)⟩,⟨⟨(R Z602 u5 5),Z3875,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1318 u122 122),(R u56 (R u48 Z2019 48) 56),Z2847⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3969,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1506,(R Z2217 u123 123),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3543,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1001,Z4108,Z1001,Z1001⟩,Z1749,(R Z2429 u112 112)⟩,⟨⟨Z469,Z3753,Z469,Z469⟩,(R u71 Z1156 71),Z1886,(R u114 Z2689 114)⟩,⟨⟨(R u6 Z638 6),Z3902,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1417,(R u57 Z2081 57),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u65 Z832 65),Z3991,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1537 32),(R Z2271 u112 112),Z3337⟩⟩⟩,⟨⟨⟨⟨Z35,Z3390,Z35,Z35⟩,⟨Z898,Z4018,Z898,Z898⟩,(R Z1586 u91 91),Z2317⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3614,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1051 u69 69),Z4138,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1794,(R (R (R u114 (R Z2589 u113 113) 114) u118 118) u122 122)⟩,⟨⟨Z527,Z3817,Z527,Z527⟩,(R u57 (R u27 Z1231 27) 57),(R u70 Z1946 70),(R u56 (R u54 Z2757 54) 56)⟩,⟨⟨(R u7 Z694 7),Z3930,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1460,Z2148,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3441,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z948 u91 91),Z4042,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u1 Z1656 1),(R Z2378 u112 112)⟩,⟨⟨(R u65 Z408 65),Z3652,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u70 Z1086 70),Z1827,Z2626⟩,⟨⟨Z574,Z3854,Z574,Z574⟩,(R Z1294 u58 58),(R u71 Z1994 71),Z2817⟩,⟨⟨(R u71 Z729 71),Z3951,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1486,Z2188,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3505,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z979,Z4079,Z979,Z979⟩,Z1721,Z2396⟩,⟨⟨Z443,Z3715,Z443,Z443⟩,(R u7 Z1129 7),Z1852,(R u56 Z2664 56)⟩,⟨⟨Z612,Z3879,Z612,Z612⟩,(R u27 Z1333 27),(R u56 (R u48 Z2028 48) 56),(R Z2854 u120 120)⟩,⟨⟨(R u1 Z795 1),Z3975,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1516,(R Z2222 u123 123),Z3318⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3568,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1011,Z4113,Z1011,Z1011⟩,Z1757,(R Z2433 u112 112)⟩,⟨⟨Z478,Z3759,Z478,Z478⟩,(R u56 Z1170 56),Z1895,(R u54 Z2701 54)⟩,⟨⟨(R u6 Z650 6),Z3906,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1424 u91 91) u96 96),(R u121 Z2096 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z847,Z3995,Z847,Z847⟩,(R u32 (R u27 Z1541 27) 32),Z2276,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3372,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z872,Z4004,Z872,Z872⟩,(R u27 Z1547 27),(R (R Z2300 u46 46) u61 61)⟩,⟨⟨(R u71 Z311 71),Z3575,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1025 u5 5),Z4121,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1772,(R (R u48 (R Z2459 u46 46) 48) u64 64)⟩,⟨⟨(R u27 Z490 27),Z3764,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u56 (R u32 Z1181 32) 56),Z1905,Z2713⟩,⟨⟨(R u70 Z668 70),Z3915,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1434,(R u121 Z2106 121),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3420,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u27 Z907 27),Z4026,(R u27 Z907 27),(R u27 Z907 27)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R Z2327 u125 125)⟩,⟨⟨(R u1 Z376 1),Z3619,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1057,Z4157,Z1057,Z1057⟩,Z1799,Z2594⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3828,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u121 Z1251 121),(R u7 Z1965 7),(R u54 (R Z2778 u50 50) 54)⟩,⟨⟨(R u7 Z703 7),Z3937,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1471,Z2158,Z3200⟩⟩,⟨⟨⟨Z163,Z3467,Z163,Z163⟩,⟨Z954,Z4049,Z954,Z954⟩,(R u65 Z1675 65),(R u48 Z2384 48)⟩,⟨⟨Z421,Z3660,Z421,Z421⟩,(R u70 Z1100 70),Z1835,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z579,Z3862,Z579,Z579⟩,Z1300,(R u71 Z2003 71),Z2823⟩,⟨⟨(R u32 Z745 32),Z3958,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1492 32),(R (R Z2195 u44 44) u59 59),Z3257⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3514,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z991,Z4087,Z991,Z991⟩,Z1730,Z2419⟩,⟨⟨Z454,Z3722,Z454,Z454⟩,(R u71 Z1144 71),(R Z1874 u5 5),(R u114 Z2676 114)⟩,⟨⟨Z622,Z3884,Z622,Z622⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u57 Z2067 57),(R u56 (R u54 Z2862 54) 56)⟩,⟨⟨(R u1 Z808 1),Z3980,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1529 u96 96),Z2258,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3378,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u114 Z878 114),Z4010,(R u114 Z878 114),(R u114 Z878 114)⟩,(R u27 Z1553 27),Z2304⟩,⟨⟨Z315,Z3589,Z315,Z315⟩,⟨Z1035,Z4127,Z1035,Z1035⟩,Z1777,(R u57 Z2502 57)⟩,⟨⟨Z504,Z3787,Z504,Z504⟩,(R (R Z1215 u96 96) u120 120),(R u6 Z1918 6),(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨(R u70 Z676 70),Z3919,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1451 u61 61),Z2117,Z3095⟩⟩,⟨⟨⟨Z88,Z3427,Z88,Z88⟩,⟨(R u27 Z916 27),Z4031,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1640,Z2362⟩,⟨⟨(R u1 Z383 1),Z3633,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4165,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1809,Z2610⟩,⟨⟨Z556,Z3832,Z556,Z556⟩,(R Z1263 u91 91),(R u7 Z1973 7),(R u56 Z2809 56)⟩,⟨⟨(R u71 Z714 71),Z3942,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1479 u125 125),(R Z2167 u122 122),(R (R (R Z3209 u118 118) u122 122) u125 125)⟩⟩,⟨⟨⟨Z189,Z3488,Z189,Z189⟩,⟨Z964,Z4054,Z964,Z964⟩,(R Z1687 u113 113),(R u48 Z2388 48)⟩,⟨⟨Z428,Z3670,Z428,Z428⟩,(R u7 Z1116 7),Z1845,Z2647⟩,⟨⟨Z596,Z3868,Z596,Z596⟩,Z1309,(R u48 Z2013 48),Z2844⟩,⟨⟨(R u48 Z752 48),Z3962,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u32 Z1497 32),Z2201,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3521,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z998,Z4103,Z998,Z998⟩,Z1741,Z2424⟩,⟨⟨Z463,Z3737,Z463,Z463⟩,(R u71 Z1152 71),Z1881,Z2683⟩,⟨⟨(R Z631 u69 69),Z3897,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R u27 Z1348 27) u59 59),(R u57 Z2076 57),(R u56 (R u54 Z2872 54) 56)⟩,⟨⟨(R u65 Z824 65),Z3984,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1534,Z2265,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3385,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u114 Z886 114),Z4014,(R u114 Z886 114),(R u114 Z886 114)⟩,(R (R Z1582 u91 91) u96 96),Z2311⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3599,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1043,Z4134,Z1043,Z1043⟩,Z1784,(R Z2511 u50 50)⟩,⟨⟨(R Z524 u91 91),Z3803,(R Z524 u91 91),(R Z524 u91 91)⟩,(R u57 Z1225 57),(R u70 Z1938 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z686,Z3927,Z686,Z686⟩,Z1456,(R (R Z2142 u46 46) u58 58),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3436,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z931,Z4037,Z931,Z931⟩,(R u1 Z1650 1),Z2374⟩,⟨⟨(R u65 Z402 65),Z3644,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u6 Z1074 6),(R Z1823 u44 44),(R Z2618 u59 59)⟩,⟨⟨Z567,Z3839,Z567,Z567⟩,(R (R Z1291 u28 28) u58 58),(R u71 Z1988 71),(R u56 Z2813 56)⟩,⟨⟨(R u71 Z723 71),Z3946,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1483 32),Z2181,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3498,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z975 u28 28),Z4061,(R Z975 u28 28),(R Z975 u28 28)⟩,Z1704,Z2393⟩,⟨⟨Z437,Z3710,Z437,Z437⟩,(R u7 Z1124 7),Z1849,Z2655⟩,⟨⟨(R Z606 u5 5),Z3876,(R Z606 u5 5),(R Z606 u5 5)⟩,(R Z1319 u122 122),(R u48 Z2022 48),Z2849⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3970,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1512,(R Z2219 u123 123),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3563,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1002,Z4110,Z1002,Z1002⟩,Z1751,(R Z2430 u112 112)⟩,⟨⟨Z472,Z3756,Z472,Z472⟩,Z1158,Z1889,Z2693⟩,⟨⟨(R u6 Z641 6),Z3903,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1421,(R u57 Z2083 57),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z835 65),Z3992,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1538 32),(R Z2272 u112 112),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3412,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u27 Z900 27),Z4020,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u32 Z1589 32),Z2320⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3615,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1053 u69 69),Z4139,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1795,(R (R u114 (R Z2590 u113 113) 114) u118 118)⟩,⟨⟨Z528,Z3823,Z528,Z528⟩,(R u57 (R u27 Z1232 27) 57),(R u70 Z1949 70),(R u54 Z2761 54)⟩,⟨⟨(R u7 Z695 7),Z3933,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1462,Z2150,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3443,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z949 u91 91),Z4043,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u1 Z1659 1),(R Z2379 u112 112)⟩,⟨⟨(R u65 Z409 65),Z3653,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u70 Z1089 70),Z1828,Z2627⟩,⟨⟨Z575,Z3858,Z575,Z575⟩,(R (R Z1295 u28 28) u58 58),(R u71 Z1997 71),Z2818⟩,⟨⟨(R u71 Z730 71),Z3952,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1487,(R (R Z2191 u44 44) u59 59),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3508,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z980,Z4080,Z980,Z980⟩,(R u114 Z1722 114),Z2398⟩,⟨⟨Z448,Z3716,Z448,Z448⟩,(R u7 Z1130 7),Z1857,(R u56 Z2665 56)⟩,⟨⟨Z613,Z3880,Z613,Z613⟩,(R u27 Z1334 27),(R (R Z2061 u112 112) u120 120),(R Z2855 u120 120)⟩,⟨⟨(R u1 Z798 1),Z3976,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1517,Z2251,Z3319⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3569,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1013,Z4114,Z1013,Z1013⟩,Z1760,(R u48 Z2444 48)⟩,⟨⟨(R u27 Z480 27),Z3760,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u56 (R u32 Z1172 32) 56),(R Z1900 u69 69),(R u54 Z2703 54)⟩,⟨⟨(R Z656 u46 46),Z3907,(R Z656 u46 46),(R Z656 u46 46)⟩,(R (R Z1426 u91 91) u96 96),(R u121 Z2098 121),(R u121 Z2944 121)⟩,⟨⟨Z850,Z3996,Z850,Z850⟩,(R u32 Z1543 32),Z2289,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3373,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z873,Z4005,Z873,Z873⟩,Z1549,(R (R Z2301 u46 46) u61 61)⟩,⟨⟨(R u71 Z312 71),Z3577,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1027 u5 5),Z4122,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1773,(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨(R u27 Z493 27),Z3773,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1190,(R u6 Z1909 6),Z2719⟩,⟨⟨(R u70 Z670 70),Z3916,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1440,(R u121 Z2107 121),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3422,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u27 Z909 27),Z4027,(R u27 Z909 27),(R u27 Z909 27)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R Z2328 u125 125)⟩,⟨⟨(R u1 Z377 1),Z3620,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1060 6),Z4159,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1800,Z2604⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3829,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u121 Z1252 121),(R u7 Z1967 7),Z2806⟩,⟨⟨(R u7 Z704 7),Z3938,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1476 u125 125),Z2161,(R (R (R Z3205 u118 118) u122 122) u125 125)⟩⟩,⟨⟨⟨Z164,Z3481,Z164,Z164⟩,⟨Z955,Z4051,Z955,Z955⟩,(R u65 Z1679 65),(R u48 Z2385 48)⟩,⟨⟨Z424,Z3661,Z424,Z424⟩,(R Z1105 u118 118),Z1839,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z580,Z3863,Z580,Z580⟩,Z1301,(R u71 Z2004 71),Z2824⟩,⟨⟨(R u48 Z746 48),Z3959,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u32 Z1493 32),(R Z2196 u59 59),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3515,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z992,Z4088,Z992,Z992⟩,(R u114 Z1731 114),Z2420⟩,⟨⟨Z457,Z3724,Z457,Z457⟩,(R u71 Z1146 71),(R Z1875 u5 5),(R u114 Z2677 114)⟩,⟨⟨Z625,Z3885,Z625,Z625⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u57 Z2070 57),(R u56 (R u54 Z2863 54) 56)⟩,⟨⟨(R u1 Z811 1),Z3981,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1530 u96 96),Z2259,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3380,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u114 Z880 114),Z4011,(R u114 Z880 114),(R u114 Z880 114)⟩,Z1575,Z2306⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3591,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1037,Z4129,Z1037,Z1037⟩,Z1778,(R u57 Z2503 57)⟩,⟨⟨Z507,Z3789,Z507,Z507⟩,Z1216,(R u54 (R u6 Z1921 6) 54),(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨(R u70 Z677 70),Z3920,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1453 u61 61),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3096⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3432,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z921,Z4032,Z921,Z921⟩,(R u1 Z1644 1),Z2363⟩,⟨⟨(R u1 Z385 1),Z3635,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1069 6),Z4166,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1820 u44 44),Z2613⟩,⟨⟨Z561,Z3833,Z561,Z561⟩,Z1269,(R u7 Z1976 7),(R u56 Z2810 56)⟩,⟨⟨(R u71 Z717 71),Z3943,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1480 u125 125),(R Z2168 u122 122),(R (R Z3210 u118 118) u122 122)⟩⟩,⟨⟨⟨Z190,Z3489,Z190,Z190⟩,⟨(R Z972 u28 28),Z4057,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1693,(R u48 Z2389 48)⟩,⟨⟨Z431,Z3701,Z431,Z431⟩,(R u7 Z1118 7),Z1846,(R u56 Z2652 56)⟩,⟨⟨Z599,Z3873,Z599,Z599⟩,Z1312,(R u48 Z2016 48),Z2845⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3967,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1499,Z2211,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3522,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z999,Z4104,Z999,Z999⟩,Z1746,Z2425⟩,⟨⟨Z466,Z3739,Z466,Z466⟩,(R u71 Z1153 71),Z1883,(R u114 Z2687 114)⟩,⟨⟨Z633,Z3900,Z633,Z633⟩,Z1415,(R u57 Z2078 57),(R u56 (R u54 Z2875 54) 56)⟩,⟨⟨(R u65 Z826 65),Z3987,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 (R u27 Z1535 27) 32),Z2269,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3386,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u114 Z889 114),Z4015,(R u114 Z889 114),(R u114 Z889 114)⟩,(R (R Z1583 u91 91) u96 96),Z2313⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3602,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1045,Z4135,Z1045,Z1045⟩,Z1786,(R u114 Z2583 114)⟩,⟨⟨(R Z525 u91 91),Z3805,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u57 Z1226 57),(R u70 Z1940 70),(R u56 (R u54 Z2755 54) 56)⟩,⟨⟨(R u7 Z688 7),Z3928,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1457,(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3437,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z937,Z4038,Z937,Z937⟩,(R u1 Z1653 1),(R Z2376 u112 112)⟩,⟨⟨(R u65 Z403 65),Z3645,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u54 (R u6 Z1076 6) 54),(R Z1824 u44 44),(R Z2619 u59 59)⟩,⟨⟨Z568,Z3840,Z568,Z568⟩,(R (R Z1292 u28 28) u58 58),(R u71 Z1991 71),(R u56 Z2814 56)⟩,⟨⟨(R u71 Z726 71),Z3947,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1484 32),Z2183,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3500,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z976 u28 28),Z4062,(R Z976 u28 28),(R Z976 u28 28)⟩,(R Z1716 u50 50),Z2394⟩,⟨⟨Z440,Z3712,Z440,Z440⟩,(R u7 Z1126 7),Z1850,Z2656⟩,⟨⟨Z609,Z3877,Z609,Z609⟩,(R Z1320 u122 122),(R u56 Z2023 56),Z2850⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3973,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1513,(R Z2220 u123 123),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3564,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1003,Z4111,Z1003,Z1003⟩,Z1752,(R Z2431 u112 112)⟩,⟨⟨Z474,Z3757,Z474,Z474⟩,Z1163,Z1890,(R Z2698 u120 120)⟩,⟨⟨(R u6 Z644 6),Z3904,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1422 u91 91) u96 96),Z2086,(R u57 Z2927 57)⟩,⟨⟨(R Z840 u113 113),Z3993,(R Z840 u113 113),(R Z840 u113 113)⟩,(R u32 (R u27 Z1539 27) 32),(R Z2274 u112 112),Z3341⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3413,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z902,Z4021,Z902,Z902⟩,(R u32 Z1590 32),(R Z2323 u125 125)⟩,⟨⟨Z368,Z3616,Z368,Z368⟩,⟨(R Z1054 u69 69),Z4153,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1796,(R (R u114 (R Z2591 u113 113) 114) u122 122)⟩,⟨⟨Z529,Z3825,Z529,Z529⟩,(R u57 Z1234 57),(R Z1952 u118 118),(R u54 Z2762 54)⟩,⟨⟨(R u7 Z697 7),Z3934,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1465,Z2152,(R Z3104 u122 122)⟩⟩,⟨⟨⟨Z141,Z3445,Z141,Z141⟩,⟨(R Z950 u91 91),Z4045,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1661,(R Z2381 u112 112)⟩,⟨⟨(R u65 Z411 65),Z3654,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u70 Z1091 70),Z1829,Z2630⟩,⟨⟨Z576,Z3859,Z576,Z576⟩,Z1296,(R u71 Z1999 71),Z2819⟩,⟨⟨(R u71 Z732 71),Z3955,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1488,(R Z2192 u44 44),Z3245⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3509,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z985,Z4081,Z985,Z985⟩,Z1724,Z2399⟩,⟨⟨Z450,Z3718,Z450,Z450⟩,Z1132,Z1860,(R u56 Z2666 56)⟩,⟨⟨Z616,Z3881,Z616,Z616⟩,(R u27 Z1336 27),(R (R Z2062 u112 112) u120 120),(R Z2856 u120 120)⟩,⟨⟨(R u1 Z802 1),Z3977,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1525,Z2252,Z3320⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3570,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1017,Z4117,Z1017,Z1017⟩,Z1763,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64)⟩,⟨⟨Z481,Z3761,Z481,Z481⟩,(R u32 Z1174 32),(R Z1901 u69 69),(R u54 Z2704 54)⟩,⟨⟨(R u70 Z661 70),Z3908,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1428,(R u121 Z2100 121),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z856,Z3997,Z856,Z856⟩,(R u32 Z1544 32),(R (R Z2297 u46 46) u61 61),Z3355⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3375,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u114 Z875 114),Z4006,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1550,(R Z2302 u61 61)⟩,⟨⟨(R u71 Z313 71),Z3578,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1032,Z4123,Z1032,Z1032⟩,Z1774,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64)⟩,⟨⟨Z496,Z3784,Z496,Z496⟩,(R (R Z1213 u96 96) u120 120),(R u6 Z1912 6),(R Z2726 u61 61)⟩,⟨⟨(R u70 Z673 70),Z3917,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1449,(R u121 Z2109 121),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3424,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z911,Z4029,Z911,Z911⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2360⟩,⟨⟨(R u1 Z379 1),Z3623,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1063 6),Z4160,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1802,Z2606⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3830,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u121 Z1260 121),(R u7 Z1968 7),(R u56 Z2807 56)⟩,⟨⟨(R u7 Z706 7),Z3940,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1477 u125 125),(R Z2164 u122 122),(R (R (R Z3206 u118 118) u122 122) u125 125)⟩⟩,⟨⟨⟨Z187,Z3483,Z187,Z187⟩,⟨Z957,Z4052,Z957,Z957⟩,(R u65 Z1681 65),(R u48 Z2386 48)⟩,⟨⟨Z425,Z3663,Z425,Z425⟩,Z1110,Z1840,(R Z2645 u123 123)⟩,⟨⟨Z583,Z3864,Z583,Z583⟩,Z1303,Z2005,Z2832⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3960,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u32 Z1494 32),Z2197,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3517,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z993,Z4089,Z993,Z993⟩,(R u114 Z1733 114),Z2421⟩,⟨⟨Z459,Z3733,Z459,Z459⟩,(R u71 Z1148 71),Z1879,Z2681⟩,⟨⟨(R Z627 u69 69),Z3886,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R u57 Z2072 57),(R u56 Z2869 56)⟩,⟨⟨Z814,Z3982,Z814,Z814⟩,(R Z1531 u96 96),Z2263,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3382,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,Z4012,Z882,Z882⟩,Z1576,Z2307⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3593,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1039,Z4130,Z1039,Z1039⟩,Z1780,(R u57 Z2505 57)⟩,⟨⟨Z513,Z3791,Z513,Z513⟩,(R u57 (R u27 Z1220 27) 57),(R u54 (R u6 Z1924 6) 54),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R u70 Z679 70),Z3921,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1454 u61 61),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3097⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3433,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z925,Z4034,Z925,Z925⟩,(R u1 Z1647 1),Z2365⟩,⟨⟨(R u65 Z396 65),Z3641,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1071 6),Z4167,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1821 u44 44),(R Z2615 u59 59)⟩,⟨⟨Z562,Z3835,Z562,Z562⟩,Z1275,(R u7 Z1977 7),(R u56 Z2811 56)⟩,⟨⟨(R u71 Z720 71),Z3944,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1481,(R Z2169 u122 122),Z3211⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3491,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z973 u28 28),Z4058,(R Z973 u28 28),(R Z973 u28 28)⟩,Z1695,(R u48 Z2390 48)⟩,⟨⟨Z433,Z3707,Z433,Z433⟩,(R u7 Z1120 7),Z1847,(R u56 Z2653 56)⟩,⟨⟨(R Z601 u5 5),Z3874,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1317 u122 122),(R u56 Z2017 56),Z2846⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3968,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1500,Z2214,Z3291⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3524,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1000,Z4107,Z1000,Z1000⟩,Z1748,Z2427⟩,⟨⟨Z468,Z3752,Z468,Z468⟩,(R u71 Z1155 71),Z1884,(R u114 Z2688 114)⟩,⟨⟨(R u6 Z635 6),Z3901,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1416,(R u57 Z2080 57),(R u56 Z2878 56)⟩,⟨⟨(R u65 Z830 65),Z3988,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1536 32),(R Z2270 u112 112),Z3335⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3388,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z892,Z4016,Z892,Z892⟩,(R (R Z1585 u91 91) u96 96),Z2315⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3613,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1048,Z4137,Z1048,Z1048⟩,Z1789,(R (R (R u114 (R Z2588 u113 113) 114) u118 118) u122 122)⟩,⟨⟨(R Z526 u91 91),Z3816,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u57 (R u27 Z1229 27) 57),(R u70 Z1944 70),(R u56 (R u54 Z2756 54) 56)⟩,⟨⟨(R u7 Z691 7),Z3929,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1459,Z2145,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3439,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z945 u91 91),Z4039,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u1 Z1655 1),(R Z2377 u112 112)⟩,⟨⟨(R u65 Z405 65),Z3651,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u54 (R u6 Z1077 6) 54),(R Z1825 u44 44),(R Z2620 u59 59)⟩,⟨⟨Z569,Z3841,Z569,Z569⟩,(R (R Z1293 u28 28) u58 58),(R u71 Z1993 71),(R u56 Z2815 56)⟩,⟨⟨(R u71 Z727 71),Z3948,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1485 32),Z2185,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3501,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z977 u28 28),Z4078,(R Z977 u28 28),(R Z977 u28 28)⟩,(R Z1718 u50 50),Z2395⟩,⟨⟨Z442,Z3713,Z442,Z442⟩,(R u7 Z1127 7),Z1851,Z2657⟩,⟨⟨Z610,Z3878,Z610,Z610⟩,(R Z1321 u122 122),(R u56 (R u48 Z2025 48) 56),(R Z2853 u120 120)⟩,⟨⟨Z792,Z3974,Z792,Z792⟩,Z1514,(R Z2221 u123 123),Z3317⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3566,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1004,Z4112,Z1004,Z1004⟩,Z1754,(R Z2432 u112 112)⟩,⟨⟨(R u27 Z477 27),Z3758,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u32 Z1168 32),Z1892,Z2700⟩,⟨⟨(R u6 Z647 6),Z3905,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1423 u91 91) u96 96),(R u121 Z2093 121),(R u57 Z2928 57)⟩,⟨⟨Z845,Z3994,Z845,Z845⟩,(R u32 (R u27 Z1540 27) 32),(R Z2275 u112 112),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3415,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u27 Z903 27),Z4022,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u32 Z1595 32),(R Z2325 u125 125)⟩,⟨⟨(R u1 Z370 1),Z3617,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1055 u69 69),Z4155,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1797,(R (R (R u114 (R Z2592 u113 113) 114) u118 118) u122 122)⟩,⟨⟨Z532,Z3826,Z532,Z532⟩,(R u57 Z1235 57),Z1958,(R u56 (R u54 Z2767 54) 56)⟩,⟨⟨(R u7 Z700 7),Z3935,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1466,Z2154,Z3158⟩⟩,⟨⟨⟨Z161,Z3446,Z161,Z161⟩,⟨Z951,Z4046,Z951,Z951⟩,(R u65 Z1670 65),Z2382⟩,⟨⟨(R u65 Z412 65),Z3656,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u70 Z1095 70),Z1833,Z2639⟩,⟨⟨Z577,Z3860,Z577,Z577⟩,Z1297,(R u71 Z2000 71),Z2820⟩,⟨⟨Z735,Z3956,Z735,Z735⟩,Z1490,(R (R Z2193 u44 44) u59 59),Z3246⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3510,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z986,Z4084,Z986,Z986⟩,(R u114 Z1725 114),Z2401⟩,⟨⟨Z451,Z3719,Z451,Z451⟩,(R u71 Z1139 71),Z1866,Z2667⟩,⟨⟨Z618,Z3882,Z618,Z618⟩,(R u27 Z1339 27),(R (R Z2063 u112 112) u120 120),(R Z2857 u120 120)⟩,⟨⟨(R u1 Z804 1),Z3978,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1526,Z2253,Z3321⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3572,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1019,Z4118,Z1019,Z1019⟩,Z1768,(R u48 (R (R Z2457 u44 44) u46 46) 48)⟩,⟨⟨(R u27 Z484 27),Z3762,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u56 Z1176 56),(R Z1902 u69 69),(R u54 Z2706 54)⟩,⟨⟨(R u70 Z664 70),Z3911,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1430,(R u121 Z2102 121),Z3052⟩,⟨⟨(R Z868 u50 50),Z3998,(R Z868 u50 50),(R Z868 u50 50)⟩,(R u27 Z1545 27),(R Z2298 u46 46),Z3357⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471399 ok2471399)
