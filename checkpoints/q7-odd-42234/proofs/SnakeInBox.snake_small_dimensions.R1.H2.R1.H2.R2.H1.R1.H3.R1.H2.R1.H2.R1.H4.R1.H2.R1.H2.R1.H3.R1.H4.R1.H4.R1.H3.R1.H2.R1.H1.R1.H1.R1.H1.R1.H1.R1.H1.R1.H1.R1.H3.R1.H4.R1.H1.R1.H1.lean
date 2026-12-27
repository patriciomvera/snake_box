import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2460671 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 128654135607336) (lf 286739) (lf 286739)) (lf 1400875) (lf 7315497035) (lf 9298226494919463764140)) (node (node (lf 954862087250813074) (lf 136354072559706) (lf 954862087250813074) (lf 954862087250813074)) (lf 11879686313) (lf 52232641470535) (lf 17114718399)) (node (lf 4093911069) (lf 1414164371881812010) (lf 139103053717709) (lf 3178801)) (node (lf 55528894308389) (lf 1548465) (lf 61029808365639) (lf 3359079))) (node (node (node (lf 1417373) (lf 102266795671606) (lf 1417373) (lf 1417373)) (lf 1417261) (lf 5436465223) (lf 140203773485287)) (node (node (lf 118209782161559) (lf 139654620758136) (lf 118209782161559) (lf 118209782161559)) (lf 1387139475112755220) (lf 122060220711062) (lf 3350935)) (node (lf 2214846491) (lf 68723570860077) (lf 69825364451359) (lf 3522875)) (node (lf 1026919682631049378) (lf 111063963566275) (lf 136904835915945) (lf 3391859))) (node (node (node (lf 5570224147) (lf 126456320278586) (lf 5570224147) (lf 5570224147)) (lf 12684992677) (lf 8781650092566125297862) (lf 202317522141232)) (node (lf 119307280507017) (lf 12282290327) (lf 12765570287405265141786) (lf 3244303)) (node (lf 14966579355) (lf 16980091037) (lf 6376103969) (lf 3162443)) (node (lf 127005875314855) (lf 1630279) (lf 131407411765419) (lf 3473789))) (node (node (node (lf 46731190542357) (lf 125358553464916) (lf 46731190542357) (lf 46731190542357)) (lf 12819243183) (lf 1744981) (lf 208915598770268)) (node (lf 120407194837147) (lf 101717107875993) (lf 68725718605909) (lf 3277083)) (node (lf 6644080675) (lf 17114325179) (lf 1876069) (lf 3440987)) (node (lf 97318121824421) (lf 12175328513094859710530) (lf 7315693645) (lf 119856968712216)))) (node (node (node (node (lf 1335443) (lf 100067638165556) (lf 1335443) (lf 1335443)) (lf 10994736874783114616866) (lf 6241755205) (lf 8523735147)) (node (node (lf 47830433718291) (lf 128658162139236) (lf 47830433718291) (lf 47830433718291)) (lf 1482915) (lf 12617996332616565440534) (lf 17114833145)) (node (lf 85837127663781805736280084) (lf 12819341499) (lf 1826911) (lf 3391797)) (node (lf 95119098552483) (lf 855787295642878112) (lf 1612349146650951718) (lf 3359083))) (node (node (node (lf 385055) (lf 119858981978166) (lf 385055) (lf 385055)) (lf 3288703013) (lf 6375989323) (lf 140203773485231)) (node (lf 963857191877664914) (lf 103915996881045) (lf 136903762026649) (lf 3514795)) (node (lf 2080595991) (lf 11658617006051033448476) (lf 140202699612375) (lf 3277119)) (node (lf 56628003282983) (lf 55531042086981) (lf 136355080093864) (lf 3375481))) (node (node (node (lf 10403094675) (lf 139650460008506) (lf 10403094675) (lf 10403094675)) (lf 1433647) (lf 1712334) (lf 2039929)) (node (lf 119307280490633) (lf 31339772813353) (lf 122610245001371) (lf 3391763)) (node (lf 8191210140627843104918) (lf 34638576148527) (lf 193520355377184) (lf 3195219)) (node (lf 819750800968704162) (lf 1468229558850871362) (lf 129758144315562) (lf 3383707))) (node (node (node (lf 86321931657363) (lf 138552693194836) (lf 86321931657363) (lf 86321931657363)) (lf 16040452267) (lf 1531274456545771540) (lf 1711436585126035516)) (node (lf 120407194820755) (lf 16711622837) (lf 6241820749) (lf 3277089)) (node (lf 11208532131) (lf 17114325167) (lf 1603340847750594596) (lf 3375457)) (node (lf 128105521160359) (lf 129206375243971) (lf 110016824868412175078228012) (lf 136349643374616)))) (node (node (node (node (lf 17716936713) (lf 117659824472116) (lf 17716936713) (lf 17716936713)) (lf 129205167038635) (lf 14832738507) (lf 8523735119)) (node (node (lf 47832446984211) (lf 128658296356966) (lf 47832446984211) (lf 47832446984211)) (lf 1499283) (lf 122610110881991) (lf 17047716088)) (node (lf 14832345243) (lf 12819325083) (lf 6376087583) (lf 3522869)) (node (lf 125906229436579) (lf 5570601027) (lf 128108608413863) (lf 3309933))) (node (node (node (lf 1433759) (lf 136351656640566) (lf 1433759) (lf 1433759)) (lf 7315234853) (lf 7449862223) (lf 1144045712696983726)) (node (lf 18143619768341) (lf 1396149973103861798) (lf 136354006204568) (lf 3178765)) (node (lf 6375596055) (lf 12685107357) (lf 140202699579599) (lf 3178821)) (node (lf 56628540203047) (lf 125907840311491) (lf 61030076801067) (lf 3473785))) (node (node (node (lf 1269907) (lf 1867876) (lf 1269907) (lf 1269907)) (lf 3154468903) (lf 5704933443) (lf 25233924152)) (node (lf 7969822186296669536392) (lf 66524279136281) (lf 120960977551514) (lf 3211543)) (node (lf 1297054836638056472) (lf 69823216705567) (lf 6778806339) (lf 3490133)) (node (lf 26940786663461) (lf 127008023109831) (lf 8389501035) (lf 3506559))) (node (node (node (lf 117108525670547) (lf 126458199326806) (lf 117108525670547) (lf 117108525670547)) (lf 8781505959783715651750) (lf 121510599237829) (lf 139104060407996)) (node (lf 981871590655615122) (lf 12416524441) (lf 8389369885) (lf 3309861)) (node (lf 1368227) (lf 140200551833775) (lf 130307766132901) (lf 3514795)) (node (lf 128105521160357) (lf 129207314800843) (lf 139104127639757) (lf 100066832859176)))) (node (node (node (node (lf 368669) (lf 128654940913716) (lf 368669) (lf 368669)) (lf 837765199746654370) (lf 15906611405) (lf 69826438324303)) (node (node (lf 10256777044239291965458) (lf 136355146301546) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 1482805) (lf 122060287959238) (lf 3219847)) (node (lf 14832345237) (lf 1548349) (lf 8523604047) (lf 3359035)) (node (lf 125906229502117) (lf 6644359235) (lf 127558852591782) (lf 3441009))) (node (node (node (lf 1204243) (lf 116560715481146) (lf 1204243) (lf 1204243)) (lf 12684992683) (lf 16040714443) (lf 7449976913)) (node (lf 88520954929301) (lf 12416639143) (lf 12765570287955625001034) (lf 3293453)) (node (lf 12819112095) (lf 12685058221) (lf 1144036915530088606) (lf 3162439)) (node (lf 96218610196643) (lf 125358017388738) (lf 13355938164155175485482) (lf 3375485))) (node (node (node (lf 29139004465171) (lf 2064508) (lf 29139004465171) (lf 29139004465171)) (lf 7449468967) (lf 5839151123) (lf 16711884985)) (node (lf 50031738724379) (lf 66524279021593) (lf 6241869901) (lf 3490073)) (node (lf 88521290514584) (lf 11732696719070832476190) (lf 6913024035) (lf 3424599)) (node (lf 10920724719606218145828) (lf 126458200178887) (lf 59930565189709) (lf 102264782405656))) (node (node (node (lf 117110136316053) (lf 139652339056726) (lf 117110136316053) (lf 117110136316053)) (lf 1369121227842879528) (lf 120960776315028) (lf 210015244632126)) (node (lf 1946378261) (lf 9150418326558640242840) (lf 139103053766869) (lf 3195179)) (node (lf 55528088969251) (lf 1564857) (lf 129757943210148) (lf 3391845)) (node (lf 8560118009301034123428) (lf 1053962173398221003) (lf 1135037413930598604) (lf 117659019165736))))) (node (node (node (node (node (lf 548883) (lf 136350717116456) (lf 548883) (lf 548883)) (lf 32438613270563) (lf 5436448837) (lf 1135037413527748780)) (node (node (lf 954862087519248530) (lf 138553095848026) (lf 954862087519248530) (lf 954862087519248530)) (lf 97318457409704) (lf 47834326425623) (lf 17114587327)) (node (lf 4093878293) (lf 1414164371881811994) (lf 139103053717661) (lf 3211569)) (node (lf 55528894341157) (lf 1515697) (lf 1612349146651181126) (lf 3408231))) (node (node (node (lf 1679517) (lf 1490998) (lf 1679517) (lf 1679517)) (lf 3020251173) (lf 6376005711) (lf 131407411994831)) (node (node (lf 118209782145171) (lf 139654889193596) (lf 118209782145171) (lf 118209782145171)) (lf 1387141674136010772) (lf 136903762043093) (lf 3416479)) (node (lf 2214846487) (lf 68723570860061) (lf 69825364418639) (lf 3178813)) (node (lf 1368103) (lf 1613893) (lf 136904835899561) (lf 3424627))) (node (node (node (lf 5570256915) (lf 128655343566906) (lf 5570256915) (lf 5570256915)) (lf 15906218149) (lf 5436465229) (lf 202317387923504)) (node (lf 119309428007063) (lf 105015642742935) (lf 122610379350219) (lf 3260687)) (node (lf 12819095703) (lf 139100905971885) (lf 6376005665) (lf 3195211)) (node (lf 127005338427555) (lf 56630687883331) (lf 130857723322570) (lf 3506557))) (node (node (node (lf 46732801155093) (lf 126458065109076) (lf 46732801155093) (lf 46732801155093)) (lf 16040468655) (lf 51132995624981) (lf 208915598770236)) (node (lf 102814874558611) (lf 136901614297257) (lf 51133398294557) (lf 3440925)) (node (lf 2886000675) (lf 12819292335) (lf 59930162520133) (lf 3490139)) (node (lf 128104447402149) (lf 113813212455107) (lf 7315693613) (lf 125354526933016)))) (node (node (node (node (lf 1597587) (lf 102266661453876) (lf 1597587) (lf 1597587)) (lf 102816082665643) (lf 7315497029) (lf 8523735143)) (node (node (lf 30238650343447) (lf 136354743648356) (lf 30238650343447) (lf 30238650343447)) (lf 1482899) (lf 1540282755446358038) (lf 2089213)) (node (lf 10805813403) (lf 12685107371) (lf 6376087639) (lf 3424565)) (node (lf 99517145063587) (lf 1597507) (lf 13208364209366475784230) (lf 3391851))) (node (node (node (lf 647199) (lf 125356540198966) (lf 647199) (lf 647199)) (lf 4094042157) (lf 7449731147) (lf 140203773452495)) (node (lf 963870386017198226) (lf 846777897163456660) (lf 136354006221012) (lf 3547567)) (node (lf 4228112411) (lf 11658900734477227884572) (lf 122610245099679) (lf 3309887)) (node (lf 56628540153895) (lf 1459212463857246274) (lf 136355080077480) (lf 3408249))) (node (node (node (lf 1220755) (lf 1736788) (lf 1220755) (lf 1220755)) (lf 3288719399) (lf 1712332) (lf 3080313)) (node (lf 119309428007061) (lf 31339772813337) (lf 122060556427466) (lf 3195157)) (node (lf 1318945) (lf 34638576148511) (lf 193520221159456) (lf 3375445)) (node (lf 1035923583082487970) (lf 118211393151171) (lf 130857655943338) (lf 3408255))) (node (node (node (lf 99516071190675) (lf 139652204838996) (lf 99516071190675) (lf 99516071190675)) (lf 12819226791) (lf 1531270608053633044) (lf 16980484317)) (node (lf 120409073901723) (lf 101716973658265) (lf 8389369941) (lf 3391779)) (node (lf 11476967587) (lf 17114325151) (lf 1603336999258325028) (lf 3408225)) (node (lf 128104447402121) (lf 129207314784459) (lf 139104127639781) (lf 138548666662936)))) (node (node (node (node (lf 17717067785) (lf 119858847760436) (lf 17717067785) (lf 17717067785)) (lf 129204361715875) (lf 15906480331) (lf 8523735087)) (node (node (lf 47832447049751) (lf 136354877866086) (lf 47832447049751) (lf 47832447049751)) (lf 1532067) (lf 122610110881943) (lf 3162371)) (node (lf 10805813397) (lf 105015911211163) (lf 6376054863) (lf 3359031)) (node (lf 99517413531813) (lf 6644342851) (lf 131407143297191) (lf 3285391))) (node (node (node (lf 1695903) (lf 138550679928886) (lf 1695903) (lf 1695903)) (lf 7315365933) (lf 14966989007) (lf 1076488969238724782)) (node (lf 18143619751945) (lf 1396149973103861782) (lf 1794139) (lf 3195149)) (node (lf 6375858207) (lf 16980091067) (lf 140202699579551) (lf 3195205)) (node (lf 10846928735012546469922) (lf 125908377182403) (lf 13355938164705535475786) (lf 3506553))) (node (node (node (lf 1220629) (lf 1884262) (lf 1220629) (lf 1220629)) (lf 4228243499) (lf 5704933395) (lf 25233924152)) (node (lf 7969822190145161576584) (lf 31339638497305) (lf 122060489179290) (lf 3227927)) (node (lf 10805829789) (lf 69823216672815) (lf 6778806307) (lf 3539285)) (node (lf 31338833174565) (lf 117661570228418) (lf 7315742797) (lf 92369177608216))) (node (node (node (lf 117110136283283) (lf 128657222615126) (lf 117110136283283) (lf 117110136283283)) (lf 1450033) (lf 119311307415701) (lf 2089087)) (node (lf 981886983952621714) (lf 16711622825) (lf 68725718556749) (lf 3227943)) (node (lf 1400995) (lf 140200551833759) (lf 128108474179749) (lf 3195235)) (node (lf 128104447385737) (lf 129207314768067) (lf 139104127639725) (lf 102265856147496)))) (node (node (node (node (lf 630813) (lf 136351522422836) (lf 630813) (lf 630813)) (lf 1053937981860438178) (lf 8707854109071898132676) (lf 69826438324271)) (node (node (lf 118207768879251) (lf 138554169589866) (lf 118207768879251) (lf 118207768879251)) (lf 33538661720085) (lf 999917878962077846) (lf 3227907)) (node (lf 14832607389) (lf 33539064504365) (lf 8523603999) (lf 3391803)) (node (lf 810742502202319010) (lf 13356277955) (lf 130857387475110) (lf 3457393))) (node (node (node (lf 1543675923) (lf 117660227125306) (lf 1543675923) (lf 1543675923)) (lf 15906218155) (lf 14966972615) (lf 202317522370640)) (node (lf 101715094462613) (lf 12416639127) (lf 12765570287955625000986) (lf 3326221)) (node (lf 14966595743) (lf 12685058205) (lf 1144036915530023070) (lf 3211591)) (node (lf 127004935774371) (lf 125358554259650) (lf 131407546245323) (lf 3391869))) (node (node (node (lf 46731190509587) (lf 2080894) (lf 46731190509587) (lf 46731190509587)) (lf 7449600047) (lf 6107586627) (lf 136904835801273)) (node (lf 50031738707987) (lf 12416639145) (lf 8389369947) (lf 3162395)) (node (lf 1335331) (lf 11732696719070564040734) (lf 7181459523) (lf 3473751)) (node (lf 10920724715757726105608) (lf 1663051) (lf 59930565189677) (lf 1245208))) (node (node (node (lf 117110136348821) (lf 125358956118106) (lf 117110136348821) (lf 117110136348821)) (lf 97318524526761) (lf 118761551593620) (lf 210015244501054)) (node (lf 4093878299) (lf 1531963) (lf 121510733455517) (lf 3244331)) (node (lf 55528894275619) (lf 1564849) (lf 127558718357668) (lf 3424613)) (node (lf 8560118005452542083208) (lf 1679437) (lf 1135037413930598572) (lf 119858042454056))))) (node (node (node (node (node (lf 548899) (lf 138549740404776) (lf 548899) (lf 548899)) (lf 58827831877675) (lf 6241787981) (lf 1957999)) (node (node (lf 1237015) (lf 139652607492186) (lf 1237015) (lf 1237015)) (lf 1499317) (lf 52232641372183) (lf 140203773386943)) (node (lf 6241361941) (lf 1414163272302936090) (lf 1135028616763637916) (lf 3309873)) (node (lf 10773132750418941878306) (lf 1515681) (lf 1612349146651181094) (lf 3424615))) (node (node (node (lf 1679533) (lf 116560447045686) (lf 1679533) (lf 1679533)) (lf 4094009387) (lf 7449747535) (lf 131407411994799)) (node (lf 118209782210711) (lf 12416622757) (lf 119311441764505) (lf 3449251)) (node (lf 4228128799) (lf 68723570810925) (lf 69825364418591) (lf 3277117)) (node (lf 30239321546787) (lf 46734412128323) (lf 136355080093924) (lf 3506547))) (node (node (node (lf 10109185061857406386195) (lf 136351925076026) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 15906349229) (lf 663631) (lf 811091)) (node (lf 88520954912905) (lf 855785096552431766) (lf 122610379350171) (lf 3293455)) (node (lf 14966579351) (lf 139100905971869) (lf 193520355475536) (lf 3293515)) (node (lf 127005875298467) (lf 56630687948871) (lf 130857723322538) (lf 3539325))) (node (node (node (lf 46732801187861) (lf 128657088397396) (lf 46732801187861) (lf 46732801187861)) (lf 11745452199) (lf 46734814781461) (lf 208915598639164)) (node (lf 120407060603027) (lf 12416622761) (lf 68725718605901) (lf 3178785)) (node (lf 6644129827) (lf 12819292319) (lf 59930162520101) (lf 3539291)) (node (lf 97318121824393) (lf 120410416455883) (lf 8389501005) (lf 126454038577176)))) (node (node (node (node (lf 1597603) (lf 1474612) (lf 1597603) (lf 1597603)) (lf 129204361732267) (lf 7315628109) (lf 7449927759)) (node (node (lf 47830836387863) (lf 138553766936676) (lf 47830836387863) (lf 47830836387863)) (lf 1532087) (lf 1540278906820018198) (lf 2089209)) (node (lf 10537361557) (lf 12685107355) (lf 6376087631) (lf 3473717)) (node (lf 125905424130211) (lf 4765294659) (lf 131407277777095) (lf 3441003))) (node (node (node (lf 647215) (lf 126456051843126) (lf 647215) (lf 647215)) (lf 7315267629) (lf 6375989319) (lf 140203773452463)) (node (lf 963870386419851410) (lf 1499191) (lf 119311374647448) (lf 3383707)) (node (lf 6375596059) (lf 12685107381) (lf 140202699612367) (lf 3350935)) (node (lf 56628003266595) (lf 1459221259950268482) (lf 1925227) (lf 3424633))) (node (node (node (lf 10403111059) (lf 1753174) (lf 10403111059) (lf 10403111059)) (lf 4228259887) (lf 5839167571) (lf 25233924152)) (node (lf 6789122479188201341064) (lf 66524279136309) (lf 122060556427418) (lf 3227925)) (node (lf 2214846489) (lf 69823216705591) (lf 6913040483) (lf 3391829)) (node (lf 1035927981531652258) (lf 127007486173379) (lf 1941613) (lf 3441023))) (node (node (node (lf 117108257235091) (lf 119861129461846) (lf 117108257235091) (lf 117108257235091)) (lf 16040452263) (lf 12544200348022960848916) (lf 16980484285)) (node (lf 120409073868947) (lf 136901614280873) (lf 6241820701) (lf 3195173)) (node (lf 1351843) (lf 140200551866543) (lf 1603340847750348836) (lf 3440993)) (node (lf 97318121808009) (lf 120410416439491) (lf 130307900350669) (lf 139648178307096)))) (node (node (node (node (lf 1245321) (lf 125356405981236) (lf 1245321) (lf 1245321)) (lf 129205167055019) (lf 14832738501) (lf 69826438324327)) (node (node (lf 10256632915856673923090) (lf 138553901154406) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 1532051) (lf 119311441649815) (lf 3187075)) (node (lf 14832378013) (lf 12550758555) (lf 8523604055) (lf 3408183)) (node (lf 125905692598437) (lf 5033746499) (lf 130857454854342) (lf 3375473))) (node (node (node (lf 1695919) (lf 139650191573046) (lf 1695919) (lf 1695919)) (lf 11879686315) (lf 13893198023) (lf 1144045712696787118)) (node (lf 10330428900450345598996) (lf 1396146674501730326) (lf 51133398278219) (lf 3244301)) (node (lf 10805829787) (lf 139100906021037) (lf 1144036915530088654) (lf 3227973)) (node (lf 10847144907794660253730) (lf 125908377247941) (lf 13355938164705535475754) (lf 3187075))) (node (node (node (lf 29138736029715) (lf 1917034) (lf 29138736029715) (lf 29138736029715)) (lf 7449468971) (lf 6107619411) (lf 16712016089)) (node (lf 7969822190145161560200) (lf 66524279119913) (lf 1810525) (lf 3277079)) (node (lf 10805829785) (lf 69823216672799) (lf 7181492323) (lf 3359063)) (node (lf 31339370061861) (lf 126457663250626) (lf 7315742765) (lf 98966247473176))) (node (node (node (lf 99516339658901) (lf 136353804124246) (lf 99516339658901) (lf 99516339658901)) (lf 3288719401) (lf 121510330671253) (lf 69826438225983)) (node (lf 1286173) (lf 16711622809) (lf 68725718556701) (lf 3457321)) (node (lf 1351717) (lf 9371806279240076607646) (lf 130307497435301) (lf 3309923)) (node (lf 128104984289417) (lf 981897982156300482) (lf 139104127590605) (lf 1376296)))) (node (node (node (node (lf 630829) (lf 138550545711156) (lf 630829) (lf 630829)) (lf 1053944578930204834) (lf 1695823) (lf 69826438291535)) (node (node (lf 100615985504407) (lf 139653681234026) (lf 100615985504407) (lf 100615985504407)) (lf 1387141674337476644) (lf 122060287959190) (lf 3260675)) (node (lf 8117414157133615939732) (lf 33539064504349) (lf 69825364451415) (lf 3440955)) (node (lf 1026915284316102818) (lf 13624713411) (lf 136904835916005) (lf 3482023))) (node (node (node (lf 1812111379) (lf 119859250413626) (lf 1812111379) (lf 1812111379)) (lf 11879686309) (lf 16040714439) (lf 202317522370608)) (node (lf 119307280507029) (lf 12819292327) (lf 12765570287955624935450) (lf 3162383)) (node (lf 10671579287) (lf 16980091061) (lf 1144036915261587614) (lf 3227975)) (node (lf 100617059377319) (lf 1026937276964839618) (lf 131407546245291) (lf 3416479))) (node (node (node (lf 46732801122323) (lf 117661971955796) (lf 46732801122323) (lf 46732801122323)) (lf 11879702699) (lf 6107586579) (lf 136904768684216)) (node (lf 10404224882845128286226) (lf 12416639129) (lf 6241869853) (lf 3195163)) (node (lf 2617548835) (lf 12819325103) (lf 7181459491) (lf 3359067)) (node (lf 10920724719606218145800) (lf 58829040083011) (lf 68726792478797) (lf 116558433779736))) (node (node (node (lf 810733705035423890) (lf 126458467762266) (lf 810733705035423890) (lf 810733705035423890)) (lf 11879702701) (lf 120960574849172) (lf 1720444884026638398)) (node (lf 6241361947) (lf 34638710399019) (lf 139103053766861) (lf 3260715)) (node (lf 29140078370853) (lf 1564833) (lf 129757741613220) (lf 3457381)) (node (lf 8560118009301034123400) (lf 5436448843) (lf 1067481769849749676) (lf 125355600674856))))) (node (node (node (node (node (lf 141841429446674) (lf 139649252048936) (lf 141841429446674) (lf 141841429446674)) (lf 10994520702001000833058) (lf 7315529805) (lf 7449960551)) (node (node (lf 30238247673875) (lf 126459138850916) (lf 30238247673875) (lf 30238247673875)) (lf 1532085) (lf 1540282755446358086) (lf 140203706269886)) (node (lf 6241624093) (lf 1414164371814563866) (lf 1135028616360984732) (lf 3375413)) (node (lf 10773348923201055662114) (lf 1450145) (lf 1612345298024710182) (lf 3457383))) (node (node (node (lf 13691617436) (lf 117659958689846) (lf 13691617436) (lf 13691617436)) (lf 7315234859) (lf 5302214727) (lf 140203773485263)) (node (lf 819742003801809042) (lf 12148056213) (lf 136903762043033) (lf 3482023)) (node (lf 6375612447) (lf 68723570810909) (lf 122610245099727) (lf 3162431)) (node (lf 56627600613411) (lf 55531042021443) (lf 128108541542568) (lf 3252619))) (node (node (node (lf 10134659219) (lf 138550948364346) (lf 10134659219) (lf 10134659219)) (lf 8707709976289488486564) (lf 663629) (lf 24831082578)) (node (lf 119307817394325) (lf 1515577) (lf 121510733373595) (lf 3326223)) (node (lf 14966841503) (lf 1564735) (lf 193520355475488) (lf 3342667)) (node (lf 127005875364007) (lf 1468220762757849154) (lf 1071986469458493610) (lf 3359103))) (node (node (node (lf 10182981046451145187346) (lf 136353669906516) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 12819226795) (lf 1531274456545771588) (lf 1711436585126035516)) (node (lf 120409073885339) (lf 12416622745) (lf 68725718605853) (lf 3211553)) (node (lf 10699552938607316860963) (lf 17114325175) (lf 1603340847750594628) (lf 3318163)) (node (lf 128104984289447) (lf 120410282221763) (lf 8389500973) (lf 128653061865496)))) (node (node (node (node (lf 13020446866) (lf 116560312827956) (lf 13020446866) (lf 13020446866)) (lf 129204227498147) (lf 13758980293) (lf 7449927727)) (node (node (lf 47832447000599) (lf 139653278580836) (lf 47832447000599) (lf 47832447000599)) (lf 1499299) (lf 1540282755446259734) (lf 2072825)) (node (lf 12684861595) (lf 12819325099) (lf 8523604059) (lf 3506485)) (node (lf 125905692565667) (lf 5033730115) (lf 131407277777063) (lf 3457387))) (node (node (node (lf 148439304618014) (lf 128655075131446) (lf 148439304618014) (lf 148439304618014)) (lf 4094009381) (lf 7449731143) (lf 1144045712696983758)) (node (lf 1253401) (lf 34638441930791) (lf 136354006220952) (lf 3178761)) (node (lf 4228112407) (lf 12685107373) (lf 140202699612319) (lf 3547567)) (node (lf 56628540137507) (lf 117111747289283) (lf 59930565173291) (lf 3449251))) (node (node (node (lf 1237139) (lf 1785946) (lf 1237139) (lf 1237139)) (lf 7449485359) (lf 6107603027) (lf 25233924152)) (node (lf 7969822190145161576596) (lf 66524279136297) (lf 999920078253801626) (lf 3277077)) (node (lf 2214830105) (lf 69823216705583) (lf 7181475939) (lf 3424597)) (node (lf 1384489) (lf 127008023044291) (lf 7315742821) (lf 3473791))) (node (node (node (lf 99516339626131) (lf 125358687682646) (lf 99516339626131) (lf 99516339626131)) (lf 16040583343) (lf 1531274456545656852) (lf 16980353213)) (node (lf 837756402579759250) (lf 136901614280857) (lf 8389369933) (lf 3227941)) (node (lf 11476983971) (lf 140200551866527) (lf 130307766132933) (lf 3490145)) (node (lf 128104984289445) (lf 129206509461699) (lf 130307900350637) (lf 98967321215016)))) (node (node (node (node (lf 1376393) (lf 126455917625396) (lf 1376393) (lf 1376393)) (lf 129205167022243) (lf 15906480325) (lf 61030076833839)) (node (node (lf 10256777031044749778962) (lf 139653412798566) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 837769598329962642) (lf 122609976533143) (lf 3195139)) (node (lf 12684861589) (lf 855787295844155546) (lf 6376054815) (lf 3424567)) (node (lf 125906229469349) (lf 5570617411) (lf 130857454854310) (lf 3408241))) (node (node (node (lf 13825851550) (lf 1523770) (lf 13825851550) (lf 13825851550)) (lf 11611234469) (lf 14966972619) (lf 1144045712428351662)) (node (lf 10330428896601853558792) (lf 1396149973036613654) (lf 51133398278171) (lf 3260685)) (node (lf 10805829783) (lf 139100906021021) (lf 1004422578034032798) (lf 3342661)) (node (lf 10847144912193109418018) (lf 116561924366530) (lf 13355938164705535279146) (lf 3219847))) (node (node (node (lf 46730922074131) (lf 2031736) (lf 46730922074131) (lf 46730922074131)) (lf 4228243495) (lf 5839151171) (lf 16712016057)) (node (lf 1269787) (lf 66524279119897) (lf 6241869909) (lf 3408153)) (node (lf 10805813401) (lf 11732412989545260630046) (lf 6913024067) (lf 3408215)) (node (lf 26940786647049) (lf 126458200121538) (lf 68726792478821) (lf 100065759117336))) (node (node (node (lf 117108525703317) (lf 138552827412566) (lf 117108525703317) (lf 117108525703317)) (lf 3288703017) (lf 120960776315076) (lf 210015244632158)) (node (lf 2214830107) (lf 136901614182553) (lf 121510733455565) (lf 3162411)) (node (lf 29139809902627) (lf 1564861) (lf 129757943210180) (lf 3375461)) (node (lf 6789194545579406164104) (lf 1053955576194228418) (lf 139104127590573) (lf 116559507521576)))) (node (node (node (node (lf 147339658756124) (lf 139650057355316) (lf 147339658756124) (lf 147339658756124)) (lf 1053944579064422562) (lf 5436465227) (lf 69826438291503)) (node (node (lf 118208171548823) (lf 138555109113976) (lf 118208171548823) (lf 118208171548823)) (lf 1387141674337476628) (lf 118761685827734) (lf 3326211)) (node (lf 1302559) (lf 68723570860085) (lf 69825364451407) (lf 3506491)) (node (lf 1026919682362613922) (lf 13624729795) (lf 128108608659625) (lf 3359091))) (node (node (node (lf 1812127763) (lf 125356808634426) (lf 1812127763) (lf 1812127763)) (lf 15906250925) (lf 16040845519) (lf 1657385143260282928)) (node (lf 119307817394327) (lf 12819292311) (lf 12765561280206010400794) (lf 3211535)) (node (lf 12819095707) (lf 16980091053) (lf 6376104017) (lf 3342663)) (node (lf 127005338443943) (lf 125358554316997) (lf 130307900137643) (lf 3441021))) (node (node (node (lf 29139004497941) (lf 119860995244116) (lf 29139004497941) (lf 29139004497941)) (lf 11879702695) (lf 102157552558725185994768402) (lf 2072701)) (node (lf 10404368998033204142098) (lf 16711622839) (lf 51133398294605) (lf 3244315)) (node (lf 2885984291) (lf 12819325087) (lf 106993846205060452603936802) (lf 3391835)) (node (lf 10920724719606218129416) (lf 12175256455500821782594) (lf 8389501029) (lf 117657945423896))) (node (node (node (lf 954848893111279762) (lf 128657491050586) (lf 954848893111279762) (lf 954848893111279762)) (lf 11879702697) (lf 1761367) (lf 17114718431)) (node (lf 2214830101) (lf 34638710399003) (lf 139103053766813) (lf 3309867)) (node (lf 55528357437477) (lf 1548473) (lf 1892455) (lf 3506533)) (node (lf 8560118009301034107016) (lf 5167996997) (lf 1135037413930401964) (lf 126455112319016))))))
set_option maxRecDepth 524288 in
private def p2460671 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42c0ac479589aa28ba3c0c7950f0129e61f783a094ef115442f45fb8c16218a2fcc5f9004a17ea39cc7b50e7129d62b4856d0aa20eaa539c34d060529c601180210bf929463df876d09e229443324a6f8a0614040134a6d8a26152421084868f431e843234a6b894611e2534c1430941299e0058a65801a0a5a531c54d0a9e2242500c647140227f235ec7b50d7929861ce83f694bf191c500848694bb0d843434a5b805e025436187930da929664cc89e4916b175c330477b8ace22d43bd474f8f5e1d3a52bc467116a1d3a52ac99913f1294e3d7877a944b177c4bb8a250cc129460808546949f155430a8a0893d7002c02689ea949b19243484a4b80a203ba524c00b079e029c2504a4785e20e22522c3cf11b11d6e24385830f0e1d6a521c92d0ced29062ef87ac8eb319843df87af0eb2121a51fc3a3133528f64ff8652947705b42be479b8f3a1e6a4cdc64b1336119a51cc1970b3e15ea51bc5cf13d928d62cf85768d831b0401747ad8f5a192a519ca2f12ab25543254a31805e1b0c3c986e902a11da63b485468edf1dc43b74a2f8ba21982516c00b01da27aa515c3f311a20c542694a29863e1992513c5df0cc1289648687b88f8f1f1c3cac7c90f29288e31b85c29443265c3324a1f932e19da50ec7ad0c99286e3058a19918e19da50bc9530ed5285630385550b05264e0c0890a8e27264c3894a13918e27e2508c60b0ced283e0e8863c922f245c0174a0d80c60a82505c54d141306ac2c24a078f9a1c5e3d78716940b1f343c2c7af0f09280e03189bf937e1942500c7570f7a1e824ffc98b0f5127f6047848a93f7113423349f98c1219da4fbc4f9099527d622684688d63007c1ef87410d6126ae4d5856893e7194c479856893e307142cd46ad8c1219dc3e386ad13df1ddc2b449ed8a9e15a24f5c3f709a527a630a858293cf18244f2c5150ced22ce459877a93c718542c249e188ae1a4a4efc4eb0cc127761d1847c93b7173433849d98bae198a4ebc45108a6233a2ecc54f0bb20ea42b349d58a9e274e2e785668d2f1edc34b48d591aa00ba4e8c08f0569273e2dc85b508020f7a4e6c05f053d272e28484cc93931ac400f49c78cca27164aa864e8f5b22d43d649c3889a270603184688d2b0b5c32746938d2a1a4a4dfc7b30d5211a24dec063053d1d063da874093770e7420783bc937319943dc86ad0f8e22fa4dbc04f014d26d616d89b3838207f249ec341127926c620a83b6935f10541de49ad90f2128c43548dd89fe23724d5c8f30c951d3614081fe8d4711ac3a686a313531eac32549a7918e19ea4d2c9610c95268e2e685769343068c2cd499f8a16151a4cec34d12dd266e49a87aa8eab1ab43aa8486933319844cbc92b0f712656253865c93271f243bb499192de263e48c8486931b1ebc3ac498b8f921d52470c8e10ced262601783570e531b0c3c9872892cb108c4b246c78cbe1a42350c02f0d421b1a4c3c31f0605261622a850b09751a9638583030d4a1c724c1c39b07a9187630e867693031424250497f8cf625f6495877692f722cc385497991661d3a4bbc60b0a9a160a4bac54d0b0d25ce2a6860b0b0925c60e0859692df145433d48c7918e1f1a4b6c5470cee1da6495876892d709ac01b48e191c21f1a4b4c4db0a8d259e28c854912cb109433b47098f7a1c223bcc7bd0ef1258e179865c8db31dc436c458b8c2a162a4b0c6a50f591b6e3da86da8d7f00bc06f86bf0dbb1edc36e495f8bbe242a4aec487085e19da154c2a90af91bd63d887870b091a9e35386f492b7149c4acc3f109a5255e2fb802692ab1eac4a9c7bd0f752546251865c929f128c4a6c59d0cb9252e15888cb0e0d2526287867a928f142424e49458a5612824a1c91505391c461f984d28d571aac38849418e9a1a8c49fc7ab0c9d24f619f8026927724b432747518ca21eac3de870905411aa6354875092730a8449bc7510ee21c3a49ac7bd0e9924ce176865c92630b940cb81f8925f182c3298679125b1ea4495c7c90f8d24a62c1890d0f51249e3d687af0f31249629484a09247136c33246f38f4e1bca490c3010e331ab438c491f8c2219e248ec7b10ca5246e1e284870862160a48cc7590f5e1f3248bc6c10e7b1e9c39e49158ca223c647887088dfb1e4c37e4913863e0a72488c2c903560a842c3890f8e0e24363e48780921715342b449098236141420884190b91241e251849c920b15ec2bc8417076d23e621e88f8920718b4480c43d006d23fe10b85ca91fb153c2e785b491f7153c2eb85b28f131f243c448f984de00da47bc4130476009a47ac20b062d23ce3bc88f18f7a1eaa477c093012222ea3c3c79d0f0d23b61b785330d0d23ae07684cc91d30e9c2b3477d8d4e1df2473c08f056523960d582b091c71d54470c6ad0e95237e2be85770b46066a46ec4fd004d236e19b88c491b30a4c46bc295001d235635f86b3803e1a6634c86b291a7181c2c246938d26001a468c3f30b91233e003801f0d261ed435848cd8ca20ac43d488cb8f921c4a464c755118f1ab43d4864a918b17cc2f8802691870fc4460c52d099522fe1a68678917b0fb41d048bb835e06c445cc007005e1a5c3db86be916f1afc01748b58cc222ce35287be91630e742e148af83761662456c0a1093d22ae0e0859891530ecc23d48a780f211ea452c10d004d) (ReplayFast.packedGroup 6 0x2e761c9872e8d3b1a7434d86e10d82037c12a8306972305ec32787ab0e122dfc38d8b95173a0a6c5c84b9d8c9e1eac49a89bf08de2d8c1d489c897371af445b89c916d60ea42374b998c9e1eac3848b7f0f5224ac49a86770cf2146c28c834f172f1af436088b713922dac1d2869b172b114c02e89be874b11441d2846697272e4c38388cb0e320acc592803f06052e4e5bf829f00ba2c945c98714964b0acc55a8b25012d2e4e38d8b9186061afc1804b8f88ce0e8c2be4b8d8dca1b9c35e8b6b171725942a24b898c1222225c3c54f10e52e1617a82df0fad09d631e863b04ea2c225c1c20f0b892e06226848a96ff0c74032829e96fb0a7c07c830288bf117c3974b7b89420a3c5bcc3cf001d2dde36e86f904120c1401e80de96eb17bc2be4b738bc2111c31d4b71830215b235fc2550d7d2dbe21b8a609637155c2ac88b889bf137c58d4b6d8c1222fa5b5c4ed09d21aca5b4c2d516a11196150864508ca15aa5b3c4d90d652d9630588be93af0e4c1d6493782ee05f44eb4753854224dc23741cb893e12741e783cb0a7600c40e546ab89ae113c169806313821d2c3a986eb0d5612ec17fc2ff053d24e61698063127227025b1c45108a61a4a5b0c509010a241a22ec45d0d352d7e2528b5d814212725adc45b0e5d2d660d481a71171290e521864c96af0b543274b5587462d4e2bd85770486066a5a8c31b02fa0a725a7c2df10452d363a089c8965b11343e687d10e9e263459686c48eab1d543d44b4b8ede15125a4c3a302ea15ea5a3c9190ced2d162ce885296870d341594b418aaa185459fc72f0f9619da59ec43d07a52cee2ce8594967318245404b3787660e8259ac2750c812cce1a8834f11a92cc606d88ce965f0d3c33b842f122e0f22596c76f090e2ca42a24007875a001c39b4b2987321084234846700ba100c5944b2b824600fc07b80dc96530eb439887390d2615641e44b27869e296a592c6d30d812c8e39787ca963f154c2a8854d13ea017458f4b2182a21a7c3744b1f8792001c39f4b1d89d22c6e1d484669633153439748139026142c4084b178dca05423b0c44f09ae15142a389650d6e1ba40a880f701fe12ec234874f0ec1259e2a3896709d2235258acb15059e0b544044b158fde0b343f84b139626143c28a886c962721e42858884962308342e34b0f89b62202586c5310a6600da585c7e90a8e15140a7814d829a2c26223844511a92c1e43988710c0e16d2582c08f091d2c0e58187f105b21f5a581c2d1059e1f4a580c82f0bae20aa57fc13b02b1070e0e1859a95fb20c44228ae111412bee01a843715f3172c3af8218886710cc22449e38aaa278a57bc4db10fd2bb65768af5913a175c4474af395c227e44174af18c0e16ca577c14101dd2bb644e8ae7111d2bae5318ae98bae159a573c54f0acd2b963b887bc95c7208c570c34d0cf52b7e21f86370a7300c429e45358a7200cc29a4add828a02b256dc2ab0512067256cc5d10bbe22223e4c0ef09a11ef61d983f308fa170c3af84d10bda22923d7c4db10d91cb63d7872c8e93170c21b87488f5f1ebc33047b78f6a141423b47b588f6046423b477189ee1dc23d7c663063e136c40947a7850608fc11a85c48f4b0e741d787728f4728a433085df10291e862d585968f3f25ec3314793804603ba3bac48305691dce2e1875f0c051d263a485c50afa1d760b9875c8ee3130c27d875f004d1cb639686608ecf0ecc3b1c3f307411d7e2e1823b0b951d7611b819a8e9322c41da83f50b851cb626d883c803f1cb400f40078e5a001a017c767005d1d163b387448d6f1e4c35b469f8f261a7a34ec7930d391a6e3d3869a8ddf1e9c37746d38f4e1b4a366c7a70d99157e3db855e88bf1edc22f47438f6e1d0a37cc7b70df11bb63db86ec8d971edc36547278f6a1c9a37bc7b50ded1b163d786c48e5f1ef43d041678f7a059a022c7bd00891c863de875e8e371ef438d46c38f921b0a375c7c90eb91b8e39787208d931dc43b146478f4a191a362c7a30c8d1b0e3cf86468abf1dcc2af46bb8eea157a22fc74908bd059e375816682131b8c08440458d920112017c6c5005d1ade361802e803f1aec00f46b58d6a007a34fc6b7003d001e34f80068d3b1a74003469b8d36001a394c60b0e512b5e16b8a028b1715542c54a61881e298256ac3d10b352b4e1f885c295a3068c4664acf8562281c33c4acd87e2132a565c3f10c46170a3cec3f108811e3e3ce878e95930d4c33c4ac7832a07fa562c92b13f11c2e3d7870a958706542bc478b8f7a1e2a560c1e10b2d2afe2f685c3081e15da3ddc64f0f761eaa55ec45510b92aee02a80b48d7b1af40174ab989e22ade1938664956b096c12c82b095670d54558c51b0cf5017e02f8327053d2abe082829e8d73007c3b386b8955b147422a8486955717342be4aa990ca2a9e2e88662954b12c424e4aa389b6217a550c9f9153f265c5174a9d8b46197254dc54d10c11a5e34b80069533217c4328a9789b628ba34cc279003e1a6438147358f4e1cd2399c7b70e652a56024810d01051f1e3e3863c9527136c3304a91811e1f72547c91913f92a364cb86628f771ef43dd8662951718843434a89835e15642c24a8793f22192394c60d0c1e00bc3948358950b104c2ff4a8384220c5a540c50f143129fe284849894fb14a43434a7b826a)) (q (ReplayFast.packedGroup 6 0x19d435e82ba8ea70c744e642bb961227242a5864107f6052c139893d07120aec552410985a6146428d84b300c6042433c81d7113e186e309861b0e9e1c2c4ae8b5116fe0a840bb83a48c37142425981d70e3a146c28c88b70ea6181430586091132186c07a831d118a2f9c180461b91320b4c03188b70dba1db438e84b31612152c30d82a1176a1c3c18386a904022e6c36bc5c50bd6222a30dc6f90dba06040bb8209176e2ee4183874b01be1b0c001855e83af018c16986950f561c2430d82a082130d3c03182d30a32146c02b889f180a04243a7870b13822f3415041098a32146c1a786c10da6018c1698515055a075c18e814f16fe04243878bb30db202d20ebc5090a3614641a78057180a145443a871d0ea61e643b6867500c60b4c5e386d703ad1d4e110831b02fa237449c84cd176e035c5cf41d780c60b4c05786b316122a9404280b70c8209d40eb840b0ea52f1e49a870912ba2d441508177178d015e03182d30d2a24543d589350e120a840bb8056921f243c3fa4c0d8a2a1fe428480a109420f041a3867505ba2e9c162864b0ffe068c3d887870b11243e487867b0cee0d441a78605182221a443382d5150e184432686bd12c21b946064c118cee181433d834f06a20d1c1568b99113e1fa416e89f90c22182c44c86bd11261b94606874f131a25745938ba7170221d25d3c0a1058a0a3c14881c7001e2e9c1e78944981b1c743b6854702a203d418e80f7118a0c145f3c2010b892e6633d8351122a303c5ab87b30ede151c2a286e782a21b9c22386b2921f212c48784b310ae096616a8b9904b1243e5f38c0d121d2f9e3c2896116ae2f9c3f44c0d8a2a303c3f48c0d10e9303e16a864f11e22dfa606c065063a142400b82dd0142128407a828f0522020c066814b0212035c2698bc9873e003a487c76d181a24543f482dd121d245616a8914921f243c16a8856921f00745ec8b51121e2f22606c34f0a32146c605c6bd0dca30260a88b090a95301e1908663044e0c0259ac613166930161a8834f116d300e33d834f06a21994330854517160c8420388d498030acc042849c83970284162828f0522072c0074aa389d62a8a58bcb8b0a8e1af407f8b1687fb143c5c58545116e1acc34b83fd08b612e25ffc4db0a1e28a44cb867a825304a401f80de938b27145144bfd82562f725f8cb1505ae2fc43e94baf96421ad434f86cd0dc22eba5fdc2a3007a019a5fcc52706c600da490cb7d063e28a433184ef12422fcc33d87cd0f961c2c38d829d06060c040bb8bf78d722fda5f9cbf316fb0c7c5be4bf797ba1bfc0148bf58ba208225d7cbe500ce037c151812902ee123c24583970d352df655c87bf0f721c2c38c8b7c92f712cc18f897b0cf61f343e5870b0e2e254c38d82b314520c0c09484ef17b925ee259851517e61afc42e89530fba129c5d7405f957225ec02f46bf8a32146c18f8bf30f7e1ee4385871912560a7c18183010cf2015435f4bf38a32146c18f8a290cc613bc49086b3116e184c33c87cd0f961c2c38d8bdd06052fa636886e7116e05445f44095891e121c020809497e3142428a8b5f0ff12fbe151806717db00ec22c848a97d71acc4b288b697d31524536842108b202542474a758bbe29d22eec17d05450f761a78351063e146433a86c1116e1a6c3598b7707ba17742ad85b29643128c25487de92cb14645c58965157713bc59085488b5f16bc1044541869e0d341a885190a2a150435b88b70dc21b543598227060a037c5d98aba97a720943ee8bd310b92f9e16e8bc897c30d3c1a88be097b30d3c1a88bd8919f0a745a88177119d2f9622c803f09152f6632787ab0e122d4435988b70a322f625f1c3b308ed2f863598bdf8c2222da0dbc1b703b12f765a8829f0d3e00f45edc6e101bd2f663e6876d0dce2f6445b4915922a2da25ecc96502a215222d8c7bf0f721c2c362871906060c040b285b1041200640be80df00ba0a8a490cb51044e24843834bd78b6208225eac06505452f4e2538b5c97a32dfc14f805d01bd2f3e1518469179b05dc5db495d88a6017423445238a4625725e5c42f090d263e291898f0c392f261a385090a2a19d443a80a1058a12841478291001e068c1e083cf0b12224a5e3c3a5171714645c543a58d7a0e9445b4bc5961215125e1c54f10312f063058816977f182440c40578d7a22dc5b58057176e26fa02bc06100ae0e964e483a50d2d2ef62a985510d2d2eee28a8b8097732dac4e08bb788a2114c34b4bb5825a053c2a080df08a624e25d9c03f01312ec60b78218964f0d445934baf8e2a1f2c4a3c2b30cf602144a34b998c9e1eac3848b5116fe1ecc3b787a9125605dc30d8b9906a20d3c33a8966975b113443c49ef8d8627ba5d5c28f17530a440074ba7974612845d2c527006d2e8e1e88036971b182444c4967971a05444b342598c9e1eac38482a100c62d445bf87b30ede1ea449587b10d4e19e433d851b0a32096435e88b70dca27245b58ba182a2111c2a54b9f84060c125cbc6c30aa615340db827703b11aee06b84cc84b3093c12c81d88d3b1cbc23583930d75187e32787ab126a2e5a30dc64f0f5224ac33d85190a3619e43d5870916fe1c6c49a81770d3a1c6c49a817d02ee06042748b6b126e1ae445b872f0c36187c12a86bb07260c0414d846a8d3b2e5434e845108ce) (ReplayFast.packedGroup 6 0x2d5c5af84a50f5220cc465834d1801016628484f9099a132c06b85150a32146c284805917e21fe43e9864f16be1eac3d487b30fe21c6c465876f117e2ad453986b7063a0c6c0db405985aa2d5c3d587090f661dbc3c5871b122a146428d80590cf20c0c183831d04aa302a02cc5190a360d3c33a8c050d6e1ba437c83db18120c7414e829f060a05dc0298059041211f434b840f0ab616cc49e89da8167135430c40578166075c33d867706a20d3c02b87fb10061fdc22784d713f21844602874315ae096202bc67b069e0d4433b854105a6015c433885f0d2a24543d587b30e121dbc3088753180a1acc58484d90a89015e33d86ab0212220427684e900ad150633d86770a82219c42f82d50c22193460287ab0f661c243b78b690ad613745b3456b8cf60d3c1a886770c221adc37486d7162e0c7414f45418cf6150426b84ed09d2220416a8b5712c22f622a0c67b069e0d4433b8b99110227e43088c050e86096622787610eda1dac3a786c50e42119c25c839307fe0f820ebc50f0a3614643fd885f1102075c48a8b57181e09643d9834f180a1dbc35b8b6b036f1ba460440b3896602cc2a0867b0cee0d441a781b710061fdc30888b70dba2dac38382d70d2a23c42b547078cee182c3ff8ae10fe219ec1a387d305ba2e9c3fc844d0c961a7633b860b0cf60d443d587a90e5e262c387456b8636193c14e8bd10f56088c38d8304836f19ec1a783510cee13542b582d3036e21a44338695122a1eac54387790e1218443a988b70d660fec2068409127a18645b888608c3317ac33841b785a619ec1a783510cee2b8425984ed09d2015c44f89f90c22182c44c88b70d821b745b586f3063605f413b8b510e1a1c1c35387190c320c1406f8001036d18663028201040617145db85eb172e222a02bc06305a619ec1a783510cee1a5448a87ab126a1c24150818102ee015c35c861d0c3224dc34e456b8cf60d3c1a886770ad6219c16a86110c9a1adc3d587b30dd21c243b78b690dae243e18e8aae8daf054458485488ad719dc302867b069e0d4457084b309da15ac44f88310fd227e4308860b113222dc44986dd16d624e418d817d10ea113438e82a300ba037c593848b0eae1c6c3978305177a080436b471d8cee182c33d83510e0e262c361870f890e0e64597456b8cf60d3c1a8891516ae1ecc3b789668a831354284851b0a32150440187f70996133406b8a950ad61f4c16b869500c61eac384871b053e0c6c5b58c050e1e19e22b5c5150ff2146428d85090ad619e4387871d12c2193c4878b148e1f0c1c181822504aa186e5b588b68ad70d3460687f08a8314fc28c851b0a12135430d82d30a8221a4433891516ae1eac3d884cd0ef21c2438d879b01ae1d4c3528679060e181430486130402219445b86f90d66171410484090bd605dc0b2856b10c11a9633a8c050c761034359454185a6146428d850909aa12cc26680d70a8219e430988b716d60c6c3528b508a8313a427682d30a7e146433a8c0516d60c6c5a8870d0e0e1c3c13b879b0e321b642a0863e8c37145428c851b0a12135430d88670fba217416a891516ae1eac3d484cb099a1c6c46580d7152a243c412834d117e0ac455a83070c12069445b86f90411243e0508b910941186e259890f0a2a146428d861b10620d3416488bf17260c6c5b58613116d186e28c861a921f145428484d5121e1fa443a80a1099613342508a9517230e7c21a801707aa028416e80cd06fa2e9a49cc34705ba2e9a487c5190966186e48a8b6b180a0962059c4b305f602cc30d8ae115fa1fc441289391731186e28d85190a2a186c40187f70fe22c54327834d117e2e543d587a9126a1c244658b2505622ad403189c1116e0a840ae8bb68c37146428d84b3121e0b4c30d8867104a1a5448a834d117e1eac3d487090e36232c3a982b305622ad404381a5116e1b7437c860901be0824183461b85a6146428d84b300c6075c44f8831069a186c45f41d78a32146c02b834f03ad243e28a85190a36243c433882505aa0d3445f864f0f561ea44e6c70911962c9415982b1156a0004001803b008206ac45b82a10e5e18240c0855e921f145428c851b0966243c418834d059222fc5c9831d0636184c35e8b090dca05442a5876d0e9e1c5c4ae8b24921f303c12c82d516ae1ecc3b789610a32146c1a786bd17b21b945d040b38966243c059867b06a20d3c49c88030fee0b5c34a80630f561ecc384876f16fe0a7c2a2831b161124e633d834f06a20b4c08488670d2a24543d587b30e121dbc3a98bc482130b4c33d834f06a219dc0848611180a1b744e6831b02fa2d4449c870708a62edc38c8203060a006406f49cd85a6018c0578b0b0eda1d3c3858bb9057705dc15041098d2a015c3d9876f171502ce259851b0a3202cc40288030fee0b5c34a80630f561ec449a87090f3611bc5bf829f05420e8c18d8175021219e43048b9110021ff414dc5eb0af9042628c851b069e19d460286bd16121acc380840b04f218fa059c5190a3602bc25982d3021221a44338695122a1eac3d887b30e121c6c3cd86a70ede1d4c15d86790c0a18243098865116e2c2436e86f90a9602cc1508175030221842f5857d0b860a3c14881db873a003a059c2d300aa02cc06f8303060e0a6c104816303b50aee28a885d0a32146c2848347069e))) (q (q (ReplayFast.packedGroup 6 0x21345af88228c7f146c287831f05a6017c1ee8bf30f7e1ee43858719053e244c5a88303060201540bb80df0dc21bf449586790c26182410443dd85a6017c18f863f14521efc3e087b90e161e3c38c829f12262d4402a81770a1e0f7231fc67505a6017c28c84ef0a7e301459986e704ee179c386879b0c7d025636380950d4a1f2c4a9870f14511a9633b86110cf60d3c1a889f900ae1b1c04a86a5063e1b543df87b90f861c2c38c876f0e1e301437c85470eda28c2387c4db109d1b5617d8a2915721cb427785e716651a9618f82d300be1b543e687cb0e1626344a9829f1452014c02a84d509de29ac3d788cf08ae1a9436246d58cf619dc4fc8611069e0d44169805f0e3a1c2c5a88b090e3e136c0e9ca29142e151204ac0570d8e12cc3a480950f9a1f2c3e787d10e1626343c289530e361e6c3b78761063e198c2ef85e7145213bc26a8ab90966118436a892106062ebc23c80530546074c0ea81770e1e182c2c485850c82155c22286b50e7a1a6c5f283c68e1f1c3c32e46d5863e198c2f38a2909aa13bc55c8351069e1e9c59084791612014c14f82a303aa190430886d48f4f0d3c1a683510d662fa23b0c2c7170a0d3449040958cf60d3c1a8867713f2184404a8b210daa1efc3dc87c30e161c643b7834f06a20c7c60286f90ec213c42a3876d803203fc07b82a30ecb0c140bb82088ec328c42a384d509de11e402985dd0d651c3e5a288508dab0c7c5148ab90e1d02565708b850cf627e433b86110c161d844c6870b14a618141a783510eca12a432a87e50d6e1b542ca83c101291d96230865d180a1d94399801b168a21440c08a748ecb0d3c1a8831f180a1adc36586d508c202541e0876503022fba3b2c65d0eca20ac2ce882c8ecb214432e859d11221d9c5d547618cee184433d834f06a20c7c3b687bf1572198c31c8a310a911d2625986c7063e0b4c02f87490f9a1f2c38589530e36244c5a88a291242198c0bb84ef06a20d3c5ee89c9060a1bdc5fa47498d8e12cc33d867713f2184438e870b0e3f0b4c489817716a20c7c14f834f06a2017c6028b090dce2ddc2778b4b0e3d1c761a7835105a6017c18f87bf14521c3e33186bd09de179c4e44707889a121a1ccc39907911b9e169875316a21aca2eec31b0bb91b1e02b86ab8d1e2162260ca6b08be133218ec43507ed0b063a484ca80af1b1c02b42b989d6271212cc57d0eba17220e5c4ed00ca27d206dc5470a8a048c373405780ae0166463885680af015c23082fb00b219ec33b83470c0a0964401889f15fa27e4305889911260ae43f482dd058222040e5887508aa0c7433d86770c22115460287430d9627e457086ab0e3a007418d817d0546019c00180db17da0f843ab872109810c7607a84dd063a036446284bb0b8a1d9410086e306091aae22a8351069e1adc3748c050dae1acc3b6876b09b2263439084bb0916036c59342c189f22e9c3b086aa85730bec57e86770cf6182c44989f91132200c302834705721aac440870705220a3c160800e8e0f0b4c43a84550e1e1c1c38e8b508e1f1c743a9470790ea1154057867b0cee1844602860b069e0d4435984d916161db44c6870f0d891a761f9800e84b31a4402c86770c0a19ec1a38ae100ae0bec12c87f113f2182c40087ff0e0e1f4c16e87a716be1aac3fc87fb0d3a192a3d3c7a7039614d23d3c4f9174e1d86148828f001e2bec1f9853d0e93050426847078cf627e440086770c161ffc57087f10c0a0d1c17d869505721aac3fd86770c161ffc57087f10c0a0a44147800f0d3a1fe4160c3cf09420b042cd469d88aa1a72355c4f90cdb132c26683f300a2157e147800e8573157c29a8291051e003c57d83cf0a7616542cd803102760ae43d383890b5619b43a4455f89f20a44147800f07e61ef42e5875f0432071c3d0425980ae016416a855f04b1072e25281ca880b152420285468ad7071c2cd455f85aa1a543d587090ea61ecc3b78779122a19dc33d89f90c2215ac27c87090ea61de41a78351180a2c24359854507f610242068b710abe2142352c399090d15ae1a78351161230142a286b309aa136420483fb081a21fc5b8893d0c3221ea2afc8550a8324f430c445f821a012403e42598cf60d3c1a886770c2219343d587b30e121dbc5b4856b0d6e243c37486d680b3016442b41d7821a11f202cc8590fea016416b864f0f56143c02b891503ae19e4427871b0a1213e426680d7060e095428a85190a36143c2308609116e1be41048001000a059422f41d7922a0b5c32787ab0e121ec43cd850f109e0b5c3a984f90cea146460286b307f6111c49e89db0c7506de49e867082132314338405980ae1a4402c84d50a2a146428d850f0a12042458987fb0fc22d7c25282d516ae20a423c87ab0f520d3445f80530e12232c59282b305620a8455a8001000601040d58181116e1cbc304855e821313540848509099a035c265851505f62fc43fc87d30c9e2d7c25287ab0fe211dc23c871b14e60e74207807700da0c640778671006623141fb410985aa2d5c3d58709121e1ec43cd871b122a142426a84cd01ae14fc28c851b08c21a9433c830704aa22dc36586f90c120824000817700ce0a8202cc5150a32146c287850900b22c4c3fd87e116be0b545ab88290f561ea41a689cd117d016628a850900b220143f5887705aa) (ReplayFast.packedGroup 6 0x303e1448c0d8516003a605c28b0512003c142828715f2104c1ce839f0b36072451c860293430d3445f82b10c0a2682604c6071031301e472887083ab0e340ea4c0181960e225ffc11b02220c5a399c2c90e652ff620b83b897f701dc2574bf78a3a19da5facb0b0c952fce08780ee97e318142cd4bef843e091a5f5c23704312fa608a815897cf0b344a14be58c42166a5f0c16303692f7628a854497b31234216848a97ab0d9c5e9c2db058928f63128a3c97a314ac24e4bcf8ce602525e6c4550a3a122a5e3c4550a16122a5e2c4eb13f5233e2d088ce9773155c2ac869a976b132c5d9c43f0b852ebe313852d0d0d049e09281270cf52e9e0478b80974313843324b9f889e13842344b998dde061a5cbc6f303692e4e3048678972303545c2c13701592df62d0865c96ef142c4fe4b678392166a098c355056604c433d4b5f807a0372366c3250d99022e1aa808b056527fe4ff848c8e4b0cac34f872496af13cc33042b9859a0ae25a8c38f07bd2d2e049848a965f13ac52043298d3e1c941944b2787aa128205bc52f0995004e00980b6923b1e1c48e4b178c9a2c2e36187a88deb06ac16786f50c992ac61a88ab095fb041c08189f495af184428c8676955f06fc13f8270952b0c7c3dd496792ce1332543c1bd06c60b1253ac353156a19e251ec2150b8928de27c847c8ac7254c33089350e5e158c2334a258a0e132a50bc18113e5283e0a38141062d15462a885530d2527b62758a2893b7129c4ebc2f50cb91e7e3cf829e939b1b0c3dc49bd889a27f447189c09327052c2a3497b8c462be24b3c43709a125960c189ec92af17bc2f680268c03008c0108600868b0f0c1e288b886870d0c1a280269273039c26849378a262c12490c08f0fd924363c185848e6715344c981ab0eee24344658585056a0ac4097872884a309440b182068d8f065c2bc43ab8aa61cba12bc5df0a9a182c363867704ae160c51287850f3214fc31d42578c161b1c33b854d0bbe10b412b87990f2e294c3c289531216159c4b98661071a0eac39d83c709021b121d5c40902ba1ccc34b83ab08a61b1212bc60b0d8e19dc216867904ae04cc2a685df0c761a8439f89210ace1df43e0853f0cc12486216838d0a2a0f1a363c60b0a9a177c3e687cb0f9e294c3c289530f36242c2b389730d8e1984331863d045e102412581070d311e06251849884af182c2ef8257049a25cc3c0863c922b232c36182b30562155c043808b1175243e298862b0d0d23c609e80a691a70acc12b82b4919f070417181fa90ff1554469485f893e10ec4c147e1889e12ea3e2c0630d2a23c414f422382be088c104416182c2061a3dec44d147a122a3d3c7b90dd612e23aac64d089a1d52371c6e30f891db649d8ae08ecb1aa4323476187360ee23a4c39f086a0f4a39ac181146d1cb633b89f90c16224238fc9d50e3b25f44fc470f869e1c3630986788dfb17d44ab46e98d5e0042373c6d50dae272427785e50cc11b5e27883230cc91b5619086cd8bce198a365c98d0e9e2e0405889f48d8f25cc2ef8a0f12151afe2ac81a70b091ade23b86a5873a18fe20783b8812b025440645dd899a16c622f847c8b5f1514093854a87fb1ad439a83ac87bb111c205863a84ab113c23341dd849a07720b2c4f908f1025600d885a80bf05942d740578bca18ea00dc7f50d8e015c04a801b17fe0c7c02f83dd0a3614641fe84eb14521ee449586790f721c64180825506061efc385802f0d6e22dc37f86e10b62114c5db80df02ee2f521fec05f07ba14542848bff10be2f4c1648b7d12f50f7618f867b0f9a1f2c38589530e3628a455c866306060c0460384ef09d62a8c2e682010d6a1b342e885df10ca218446885c907d60e4c0ba8bfa87270edc2be405f97fe0e4c33d82d300be2ffc35f439385a6017c18f87cd0f961c2c4a9871b12262d44514866306060c040bb84ef17ed080e16989bc80370d3400d85090a2a0f741fe8bd30a1e0c7c51487bf0e161ee438c874f0a320d3c1a88c050d821b745e7805d00ca037c18285dd04062edc34d86c50726119a2eeca2906a2019428c834f0d6e1ba43e1876f18110ff62758bd280370d341fe8b850c7e1f0c3b787b9125619dc3df898d0e160d3c1a8801b0032177458b834d068e13ac55188250fba18443058c0510c61b2c5d3806717da217200dc63f0f861dbc3dc892b0cee0c7c3df870b0d4a212c36a801b00ca0a8c0bb81810dae2e2c60246d78e9e1ccc5db86c513ae11b236ac34f06a2259451885468d4b13c42778be08c7f0d3c1a8831f14522ae433184ef0bce2ccc34f86110dd219dc3e8876f0dad0ff61a78351063e0b4c02f863f0f7e1ee43e1870b0e321bac495876f12260a7c5a8867702ee01544fc8611180a2ccc5bb84e507f918fe169805f069e0c7c514866309de136c2e885e716661ae430886ff0cee1f343e5870b0e36244c5fe876483ab115c243409580ae1b1c04a863f0d4a146428d850f063e075451487bf0f721c2c38c892b06060c0433c86130c1200bc35b86ff0dc21b5406f801901f208240bb82a28dab000401e85dd0411075628a8b210a32146c18f84d509de13c429f847900a61b5433c87cd0f9e1c2c3cd829f0546075432046d5863e184c45b86d50cc61efc3dc87c30e1624ac3b785dd17d51b562f386b28d4b0d3428a85090fb6)) (q (ReplayFast.packedGroup 6 0x8c20787c98f9235de0a3813f099d1f2600487c89aeb04340774d738b4635c604a88369adf02544234d65812a21121f2c3e5052600cc004896701ae03bc086810f0ce211e432a8347051221646b28d6d8c96215a6b2c7ab0e3620344c3883687cb00346b283e5076d35ae2aa85849ad3227c44d8805106622543038d678aaa1bd26b2c293006a00cc460828f06e9358e41d844d107135862b386611abf13ac4304d5d937613426adcb150c993566325889911162ba444f48f39142228c32588f315d9355e33c88890c2a221a6a1c8a11146350c4354d558c96224a6a9c8591aa3298c56c885b0e5a1f345298d4f8ace21426a6c8a30a2a21da6a5cd4704ae352628a886e9a8f14544384a6394c622242aa88869a8b21e45e2886a94af226452b88669a8713ac4cd4d418a2a21d269fc281048d34f644d89ab11191c7e451889b0e3e223269dc86f13aa21ca69cc81d103620644078d3789d628ca58dc28708bd245648a86c306a62c6a69ac8bb056134ce20c85c29a6304f402680ac9a5f13ec5354d2d912a138443e4d2b81aa2a7400b491d923a315a694c349069622da693c19705ca0aaa692c31f1091185e0d486170b09348e4b38a6109a132760c58c9c9a0b06ec6824d218b2a166c2cf81c89a3f018c4044d1d8b3e06344824d1b85160a245bc4cf5832e167c4824b7b894a14cc03c8479082a29bc1a18b3183260aaa299c07919ad14c62cf859681b30364598426b84d607220e2c1c50a6614c433f80370522071c1478b790b35071614881c50d0e34245bd41c586e20dcc34081c51746003c67a82c30b351b8e18f8c6b0dc60c0a68cc4d71381345e05082dd0589345618f8aa69a2711ec3da807c837b06f41624d1188fa02f423b4d0f85c2343267ac037079633d2686c3731a1702741624d09814a33da683cc2b0b3134162cf85989a070f3c2cd4d018c4a188c01b46ef8dde1ad267fc3f3196d07160e280370c562b5267ec1c71746128267dc4d50d7533e608c807e99ef18ac316803699eb2c342504cf3802e12ac0684cf18512003a677c44d14bd27fe22689ff0c950ce619d8339004d33b622784d7137d33ae5358c13022e105c0134ce9899a132c07383eb004d2cf62cb8b3d0b31339e34788768427084c01b433186620cbc0134ce58ce20cde19b8ce3866a009a670c3131969337e26b888099bb113458b4cdb88a2114c45d48cd8356233266cc4fb09ee009a66bc4a508f5335603c811508f130fe2a78c3e99a714b4297803699a329bc2ff4ccf882e106423e4ccd848a090c1554ccb80ea0b9c56d4cc9918a1712663c02711ba0f9c2654cc58872330e2698925099633060888c8a997f011c0534cbd8b32165465dc26d0391316e62d8972997313dc2684cb78b92170c1348218996b099c10c4cb3886a0e7c1fa4cb18b42165a657c293001d32b6018803507a602a600580a8995718b43434ca98c162a02645c13d1915329e0a3813f0999329640a82571039328e1688808932311344c84b5f835606bc0c2412d897e12e40968b5e99430d3415b4c9f943e1982365c6cb0a8d32760dd81fa9937287c45a4ae98a9e2ba264cc41107ed325e27585df192b1134649c9cd0cc11cce41f87f310821ccc4104c91907e06043f94c8f89a6132c08880ee991b00842834c8b809a03ba644c54d0acd30266048816990f26ec26984cb190b044420a8506990709bc3194c4f8b9a170c56c4c2b84da00da594c64516511cce2ef8732979f073c5e7401b8532006a575c5ad15d5259616588e68c63176c4b2462f8c5e00d43184c25839e025200dc67300350f8e1f18c2a942f0b5450b4afb8a9e3092543c43f15f527a62aa89e8844f0b6c543405f844e017a5d8c26517612fae21a8c4e82d705ac5f548f1809a23c25ddc86911462eec43b4c81869a0ac263fc055054131f653084ca92331454247891912dd31ee004807c98f3002c0774c77988e279263ac31f0f3d31ce03182cb053d31c617981fc98d3168c634461d8a321872637c079095d31b6025847c915f0f4c4574c6b863e198a634c4a905ee19720ecc22f04560762633c2d5152931961cf8af898c705ac0ce4217842e1712630c55302ba15a24d5c54f1355317e199867098bb002c03e4c5b940a19f262cca210cf11d6628a844d09d61d6262bc54d0b093156287867698a7178c4e44c5183fe07f40b481a0989f0e7c1ea47a587661e92626c67b025e122a625c44d1335312627a866483e315dc2be81f10b512b263098ac8979710c45e54523931624ac2914c478f9a1f2c3a789531346119a12ac4e104a9108e21184310c7531161f984ca988708642e548ab8b3e22aa4d5c5cf13551f1616b87c498830ddc3384c3f8bae15a2051c0a3094130f603684ae8ef7177c3bd4a5789d6174452b4c3b89c2198261cc4eb145d30de07684d0986b05c40e44c3386a6184c33e4c3181aa034c02380ac93470e8c4d18660985f145450d4c2d80f211e2615c5ed0762170c21e83a09853167c3014c2786822312612c5cf0b6518fe458863e984720844248a4f1085308608c89b1183f002c03f4c1d842e1722386c5150cee121c21783c8849b09343864c1b8b4224ca60cc6610cca179419189c88d931b243e84c1784de0dd40198634982b14ac07484cc9827128c23b445d8832046c013445b88b61172608c1bf0b2d) (ReplayFast.packedGroup 6 0xafc695c53d1b6635ca15fc1470a4e0f5424f82bf136e0bd41be8d2a97f31a0c5fc80591b5213e423a82bd16ba142420a83470b5236fc633c8571b76192a5fcc68300b236a427c82bd16ba051c1a3859f17f214f46338db3850a30225fcc2bd0d062d740a38347181e2fe46d946838d062d726d5cdc91b5619826ebc375127a37561bd8267048d374e434844d10ed2d7602c8dd516b937265148dbd945e2062653c74f12c2329a6cec869189621da5aec2bd00b236a46de8b5d1b03303c6b94b5d89f211c426a83471b022d7442b8c0907aa12646ce4c098066376a5aec28510ae30245ae8d9c9813302442b4d8189f20d1c2cf8dd3181e02546c08843108e37244244dd38b3e13e41a3828518cd36f66de8da89b8720ec04787d89b7f0ce46934dbd80b2336415e857306d20dec1bb824702e6087a6d4c9b100b1354e6b28095188320e46b1899a9813370c32587ab1b7a254c6048661145236fc6d44941928227ea3c9c68108810af602c82bd1bae051c2618c411ba636dc45842bd80b210543b08d9309f237646eb8509028e1e4c29e8035087e0dd41d182bd0b36354a3c9c7931bae051c02c8d9319b211d420a852712d600dc13783630ec20ee42cd800b001a169c14b82f303260ce415547939bae14246ec80591b2613e43c94ddf9b061c7c33087bf0f72294c495867b0f9137760e0859a958b2b1442c4ddb806a0dd26ecc6831baf01646e98dd580160e745664dd380b2374620a83b89b9b37344d4863f9b0618fa6e7c033027e29842694dcd91161dec44f4d9380b2356620a83be9aaf2184625888a8eff1dfc3be86a90f62329e325886713f621d2566c3e509a52b1653186610f7e1ee4529892b0f92159c6ab463f8ef2254c33089d287cb044409f80ee80b30f9402c8acd0c7e35f46ac83b3194e364c562800e9b270c442664d599b26051c56680591afa37146ac8db7887e00da6c9cdc5099535662e3831309a12b361f28ca700b235f46ac8d7d159935de0a38d59950e00da566cacd006d18fe6ac8059194e364401b843f0c7e170a6acc05904de18fc620c26f0b8501666ac8058958b00dc21b8c368adb23ac0ed84ca80b331042b683e51b6e01641d98ac5001e0a2c6b94ac58ada01641d98db707ca0d1c6c9800f05162b142848dbb1aee19ec3e589530c9634564228899113e345440d4d779142366c3264ac58ada15cc02c83b507ca0ecc6db8d771b260dd4007803514c2098413384cf01ca2b140134d939aee0d1c1428d931b9a2fe46e54dcd868e167c6334dcb90ae36766ce885a98cf359463380950c96210c4238dc98c1236f2633c8491146201c40f8da918cd2b161bb824680b336dc2b68573158a01642d18d711aee0dd401a8a6105d20ddc6d74db1889a36c2527c89b106622545278804955319942758aa89b8f128424c84a711e136ee3d587a912a624ac33d8d97909236ec45140599b6e0f941a38d930a12365c02c867a9b2f365c4514db38a12167c6b28d5b0f520254495867b109136be1558d7509a1365e44e886b1a6e2282611c84118461fca562cdb70ada2b146a2c2851ae534961428d70958b36dc6bb856d068e0e8c6cb850917f20a146a288570c9634943d4889b158a228a692c64b1b5e1ea46de892b181219ec6924d458b3e359404a864b108e1eac3d48935125635126d7cdaf0c952efe5df881e9a8b35144b78db29b8b103c1ce83b69b87228c44a889f103a1fac16b892e9b83211444c881b0ba21b8a6dfc60b108136f63d587a912a624ac33c88491b77227468a881e9b6f0f946db4db986f20aaa6dbc3691b6d301e4138c070ff136de6bb8d931b6b14b401b4db39076006c4084db18ba221ca6d7c7ab0f52254c49586630cf636a26d6ca0513d136ae2e888429b53174444e4da79ac620ec4fe87d89aef00cc5308d769b4b20346d1c01b106d366604a88489b2f0f946c9c4cd099601440ed456d8ada35661888d228f270d1c1d18d588adb31043c98ca71b2615b41ba8d97194e15b41ba80350a7a1a446cc8a6a9b432de424f456d9b2214241a383a31ab215b42d08d528adb360c42d867b0f9a294c2b68285012a367e648880a9b3b231c6bf4d9b906a0b3440f4d5991e619ec3e68a5312c235626cccd751a45365e01a8c7c9b2b0e6c1e94d938d06364635284ca9b1f16845b34d5d835621fa3c9c79313760c442684793937635dc3c98d5c9b1b025441c4d8997e619c26c3c88f13aa22726bac0491ae9295e433889f10ea113452b4d7b94c6216c33d87cd0f96294c4a989d315b235824e9c88d13a6226a576cad90cc51f2657688a28f270eec1df800b0f250f963e483e5194e36126bcca530acd25f64be8c3e8f930f946bc8ca7006e099c1378d870ae617146c48a611a46132c3e480d7021e19c432a896b006e09bc0068d8b03860a3c1448261068e1a0c29e8509094a35ec00a81f7058e363444f88a3125e22526c6c8570c961eac3d4871b125619ec4248987103d362e24883d29b0f35f46c34d89801211e46ba8d229b0f00c400680090772008c0778d229b072b646c1888c92ff25fc2b6c56d10a135e61498d789b0b0d7401b4d838b9e226a6c0c0951ab621126bfc67b0cf2182c6a34d7d84de099c2e24d7b9af619ec3e689611ab6200c5e788449af7201c450881f05aa201c44b88a1119a20d26bcc00d076e)))) (q (q (q (ReplayFast.packedGroup 6 0x39063c28d5d1045360605b8e411b01391e50288a29c8b355c6918a611c8700cc6ba4a239bde2ed45114e3f882a38fa720c68d016d1cce399880a9c7f355c32a84789abb21546ae87f49c7b008c1de4e399c6a218a701ce0310ed38d62758894877b13441608a4a816f02dc1de84f91361372e30786bc877b38e41de8e350b3e372a71cc85700b202dc71a89b11c7213546078e3b8c961eac4a988591b9228cc4214e39951618843b84e37878227a271ac857016e0ef44d88475082a38d42d44d779aee29f421e83d49c6b13546df864b0f56254c42c8e338cca203418f8836816f0ef405b86711c660ed449e4e339b8a13441608df0958b05cc2e44a05949e28145624e1d917e387433b4e31913621cc5e288649c5f10ec1ea4e2d918e38ae57989f9108538a664584cc9c4f210c4f188409c4b210c00d88189c4701340074e21908e13ac41c4d43975a350a70fcdb71046192c3d4892b117e20da70bc1451c2d387628a88269c3735044504e19827a128270bc13d099d2eb65d6886a9c2b37a433b4e138216292a708c07708f12ed61f88bb49c1f0834706c27d048d2ece1f88bb29c17145441d40b7816e1a42704c4cd09a214b453040b78d1602da6fec30518fb0c0409580de97b721c44fe87e4845b1904116863a97070c141818253041116b6070802683eb20ec7018a28816f07d429784cd01d2003c07080b7081e009c02c83bd17b62e0c2e080d7151616b42b985a902b6088414082470632216442b864b0f56254c38d8837060a0c0c12982090dee1b9a5edc52f006631f20facdfd03ea230c1de83b500b212cc70485290cfe364c2e185c5099208045d4800f0072012c01b84791bc612bc01380f502ae047418c885910ae192c3d589530e36208c41b86d50cc619941828301081a0d2c34f8bda9c13230c3438e078c5200da0facdfd00b2348c6ba81f508f138160f3838883eb35d46ef8a4b00a214a4296810f021612bc6ca855f1a6238142d482f1019a07d41c44e058cfe37da700c5d1152937ee6fd88389bfb37f44618e009c0713ac42e4e019b8a37fe6f780369bfb01646ef852d14c213445258023076d37ee18f880e9bf31bbc0c246a38d4604144cd4df7806e070c0074df587d606da6f9c0910689369e6d388209be3043c5254def8b8609a42e44ded859a0b5c3eb4deb907e22fc4154de98c1637464208ae110590ef66e883bd0b492c463148b109bcf24ac4ce4de5806218da6f1c629041a17124ddc0e9001d26be2ef8c6a877b2b2c1de86a5077209842e18cb90c4a050401b43bd959626bc1de89bb004a17241608213196d378631681bf0b35377e3438dd7099537466e88d911a4605041dc80231495376e6c88d23170a11e26ebc43914c1375618f83049b9b127c6dcc047001d364e10985c4970703840748b83004d24760d5891c9aaf132c5c284d097072e0c0074b87869a20920b2cd2302ca2e160a08d7496032c0c3264793908e0d3441942bd857a0d343c94ae981aa0a2c5c280d08f93223c44e88a30f9222cc45a4ac5908e225444d88330c2a22fa3c9c793107d0af615e882a8f272ba442142bd905e2c0457342618d4a0ee420a84ca80b30e8c02c841504c20af43c9839d1aae373456283b30b3a168c1468b871b26008434785069b6f182c30488909b270d1c46e802701ce134c42d85090cf61f343a78785149e0d7401b852710962f144264ac584c21e4c6ab8dcd07360e7400682bd00b213541a383a31b2613e46c18b8706ba00dc562828d1b1e10fc6ed4ba58a12134a5c3cdb51bb51e4e46c826086272e943c04309850e375a15ec26100b210541a382bd073a0e6c6ab8dcd170e15cc18488dd066a375401b844b0f260dec123831309a614246dc47939b6a1e4a5fcc4d30222141a5c3c261057a355c6e6839b073a016420a84d5068e0e8c6c9847109f2112c2d28ddf17f22e1a6abc39d0b9235f4458831309a634ee0a38db68eff1dfc69d886113aa219269dc77f1a76355c62589d511312fe65fc84989bbf0db401b852d0c5611023cbc5670ef21e5c31e4db586da36d26edc31109a5373e10885c8928321ac4a08878857b016415e84f906130c243484dcd828e373a5c3c8f31bbe373428a8b8710dd3766478849a9baf0a4c0cf4da990ee207441989650fd51e7629686270f3935de2948498857b016413089af0ae60c2434888dd06f60af2342c5d1105d0c261b08260857b0c3c184824684c3016415e82611afa1a146bb8d811b51372e6078d709aef00346bb82be9b77130c2e18db3887e18da6d4c68500b226c44acc4f90d211a16130805912b2130c34285c29a572114514881a96bb0aac145807e92b3016413082bf1afa36a427d836b1496256401b4acd986a166a341c2cf11990afe00583f31599098615e857300b210545ae82bf07661a0c1308db3028e34aa6d9c1470a4e00dc6d988dd06c6375a6d9c5a30a0e046408d8d7118cf0ba415542618d0636cc13083471b95098615e8b5d028e01642b98527006e099c1308c6711ba19bc1234db990ae192c3d4892b0cf6216a633cb5d0d0614241a38c6700b20af415f83b3082a141c08d81190ae636e26d9c683057a0afc1d9839b00b22d7426a83a30b3e2fe46a98147050a302429e4bf9828e149c4b5803704de166a15fcb5d028e016415e8da908ea11c43418bf90b3a) (ReplayFast.packedGroup 6 0x1a3c10e868b0c7d087610e8d810016042c31f84ff073a046c26980ef006200cc46e800d0ae6105449e85a907760a045f7463f843a36041ce86570236042c20a8bf88bd31fe44388873104e06ac6b5421d843a1a2c31f45b99336212a128c6b9003e1bfc3c8874704a217a41ef85b88c7f195c08d810b082a37145fc462f8e3e21ca10ec5730cae046c08584150c7e237427f821d1b8a0edc2258dcf073618bc2698441116703ac01b463f8236042c20a88b3004e039c31f48b38cae042c20a8c8c8f931fdc0d588248e3f226462588648caf195c346811b02161c7c27c84fb09aa0e8c3e480b700160e7426980ef00660eec53188590ef621423e4c6570236042c20a871f0ec21e0427c83a31a96336446c821111a11c7622080368caf1c7c2d2463f89a60a4c14a81da857b16741df411b857a23d429585270a521c74085841500b20efc2b980370d1e141c08c811b0c7e319c6b9463f823604545ff825d1ac10af608584f919b213ec238871d11ea14a426284c3082a135402c83a30e3e1d841dc8e73093e002c0068def0c7e168471f865714aa09f471f85090f920af418c8339052e15ac30280951c4a19dc41f854f13a50af66c185090712091c57f8175014225fc3c9866111660af231fc85b14c6142431f48f591ea1a3438e48f591ea1a3c38e48f58216105447a83bf0a72042c20a88f50ec21c7472c800d12b216846d78e6d1b1e35e46924daf8216336472c871d00b223445d98239046a14f409d8d618cae0e224acc10b19b223d428484d515be256442c885b10aa36dc64d885092b3042c26188b10b8e084405b463f8e5a18fc3e548f58e3a042c2618509082a16742d18adf0a72170c38f83b71cd2358238fc3b31cb11c764ac871f0a52016408584c51b5e237472c8e7511ea0e6c28484150746376c38e8e0d0a12192c3d587a90ef224ac6c38e2b0cee18142b54e0d8a123834325871d8e3a2282706c7ab0f521de4495872d1b0d376e1cd85731bb6167c71f8d710686383271fc2691ccd376e6ed88569c7b03141c44ddb8c961ea4495872d10b51c7e085871f09aa0e8c42b884b1896213247ac33511e936be38f8959021613541d18d9d0a521a426ceca571b3a192c3d5893512a628bc71849bd937a1fa238fc9591cb20e6c08584d507460ecc27c85a50b56142438f88f39bc2334a38fcd8311e61c7c3d6871c9af7082c52ac331062d256672c800d0216130c28484d500b20e8c45888d1176637bc3028e75006e14bc09d895914aa32dc11c8235194f0e8c1c482c7194e350e4a088a0994f290c42b4a558a5e142426a821111ba350c33b8ca70f99256608584c31bde2ecc01b852f12b1042e72c800b073a295408584ca9a8b169c6b882851b1d295633884d105820c345f9410b82161a3452a8e59073a2ed40858d450062376c6bd8e3d077d35ee1ce8573076235cc17483391b5d351628483a31cda376c6a28d610b42216c6db872d1c7e20dc42a8d7b0f960bf43c588fd10a135866928d609ceb149c29580369a8b168c6a28d609bb70ecc6ed4e738a560c4a736c43f0c69376e32a8dda9cd3168c7394d79873600341d183b3051a39b252ac10b0d1a39641ce84d101ce0b042848bb502160e8c7348e7513a2360c73b85a110b6298c39688590f9a35e452a4e7793a2360c1d1828710b6216452a8ba70eee1df449587c113f239343304a559112357c52a4e758a120e8c01b843f0a4e39cc2d185a11a9539ce1468d61873600346c7885b07461cb43e687cb14a61e144a98a4f1ce6360c5318d609ce739045a24e699cb20e7426880e7058214245da810b0736003402c83a3076639a41468037087e149c736cd8f1a952e9e5d38ae7103139a61cd83a307660ebc0138d890b4209ec3178dff063238fa6c4c20b0b4e0c34184824704c6097c2cd4ba795ce2dc440049d18ae60ec410ec3311cd2009a085ce59073a132c72c839d001639b408584d105823622085ce6d1cb20e7402c8bb50d220e74160852d006e14a4006800b09a22bbc010821d02162fcc2848ba70b560e6c006800b07460ecc2d48a570c961eac3d4893512a6232c4c589d11c612e9e33f8e7293a318b42cd81a304be071c14b838905ce0b1c5d38a2f1c0613ac41289d10fb939ce13f838903d209c2736ce59073a1344736830d0ce139c640781810fed1c7644c888b0b9e1c72671c671075e338a736ce59073a2ed426880e705820e6c348852d0a5200dc73685a51cdf37842d54ba790ee21a44198ba70fd539b61cd83a30ae60ecc1d88027041639b4316830d0b36097c1234e6d94ae192c3d589351c62254c2d4885904f62a9c18c82468e3b2264445871d15cd39ae1978e6984163832733c2650b35393e2758c9e9bff082c7278246976b0b045da8dfe9ccb09fc7324e3f94c638fc6db867713a71f343e58a5312a62bb44e94e65837209c271fc88f113a38fc4514e638996133420780e7004d39862b68b6f1cbf30dc0074e5d81da003a72dc3150b91396605b829311ae02da72bc8eb001d1f1e4fc86090f8d395621d843f0b35394e39a87f09ca336dc50f4e4f83c609c2726c4eb10c938fe57588b313b1307660e800e8777170c6f78636816f360405b8e3f077514e601a85389aa302e41c44d4b90b621646a58d509c7f1a9471f83b89c97355c23c4e4984ae20fa1ddcd810775)) (q (ReplayFast.packedGroup 6 0x3a0e26a8e391b5e132c2e8860707b61a8a740c6610b9a15f40cb8daa84330e34740803507e239f42e58173043139fe73f838d1d0339a43434af18aaa2bc2555c21d155539fe2d2821d00663674555ccd909aa2aaa73ec3f10ebd38364ab8e0c9cf70d9c3434aab8b52065432587ab12a62aac3304e7987e21dca09cc3c311dd034e09c814301a539de172818b055539ce4438e39144d34ce1f58d329cd30da4733c36b006d396614083889b2336446ce4e4d90d221dc22686c297f71ed45fd847c9c53066466c83829c4f104426947c98f920ac44124c07980e1fe416788269c3f133423e813f1ae936766ce84cc9c1b35f46edc5c502d615f26a5c3f11a9536be726889a9b5b14a40a1813f083a134a6cecd7508f92ed61f98bb48f2300843c840d185d603440f982aa9b1f026c007424b8f0e1e6c3078c57049618f26c4c0db170116be30786390b5e22da6c0cd5708f90e361c685a49af30c6c114829c9acf113459f4d53867a0aac144833d0ce22314143806f16bb1a746ab48dd85ca0cf427c88dd09fe064c5ae4d4b8ebe25026a2cccd19b1350e16682b299ff095c4344ce984ae21da663cb630d85318e22688249893322c25044658ef21c24232872e97f3002403f4b5985ca064c0fb4b4d8a2a2132083c8550c2a19dc0838dac95d7206418f884294a719846358e2093b333644d084cb07d62fe24e5c00d19fd06260c4820f048d250666c8ce886870d0c33848fb864e3122213c23718c510262148b50820f19dc3e5878b12a61f345298c9b187e2bac4ec88fb081208bc0838427169a2d42466c42d09020e5c1e346178f16254c45a862f11f513d6635880c871b0e3442d43a58c2e23321c6c691043a13d41c685eb0afa0e944e58845128202521d2c21d0d220e342f5857d09ea0e944e5c18d032a32dc46e8df4874b0874348838d0bd615f447a84f512821d741d285c907d606dc46e818f1751250619e88cd8332237430c43a582ea17ac3ae8b150b8a172430283eb07e206dc31b84d511ba13e41248221031e192c6c6800f0f561ec43d48095007224d438487871256232c420882110161fcc5448be7054206ac4668103056a04bc56b83a48c2f09042f5819106860fac65b438d90ae350c1428d4309ea1a441c688c71b6e274439683470a12185c2e6866b09960f6c32586a38f561e2c42a85b30aaa214a30bc21d128219c41a0861703c615f230bce2917a50e366a184f50d220e342e686fd09fe231c39685091b6e389404a884110161fcc2aa82d5139619321c6c8c70e5a14241c6867106820cfc6638baa871b1cb44e881331b6e135446e84f90442363471280951082202c3f9855505aa193456b87ab0f622e5449a87871c4e160c35f861716b20e94228838d0d45350e6a1885693971eac3c589cb0995350e27a8e1e928323740ca857c89eb1a444a086fd09fe039c2f584f510ad272e1ed85b289eb231c4e5872c89e713d427989c899e70fcc47a8c45194f134c0888956991b15c42f68957067231be03a82aa98cf155c2c14c4190821fcc4218d6710412fe6452847c97df268466c85b097ab203416688228f2301ec3c84ba781ca133216cc31f0601077616a82d90fa906a60d481dc93c71fcc1678820843b15bc10e49d3863e26e24e8cdb70cf126f62aa8607145e327c64987bf0f821ee422884530f0a1e6c49589e3084619e41aa88ba93433364266497f90b22306275884a847308e4460495986220fb426949418d2201642be85a9032a237462f48f587e60e842e1843d07751e5e4cc86788f23336423e471f899a132c07383e7004d06e60dc80368c7f285444d462f89aa0f6c26540838eba020c0cd45b997fe141a2b9c4a10883027c258441d97d61282203c3250cc90e0e23b8c6f08f908e61f6800e82370fb401b410b804a323205bc28d014d020e120831680b3020c346821d0106042c20a82bd09f61674352811b09a602dc1dc800b01de04d40188033001a1d8466c80590706234411c82351ac10e0e2d0859d0c6a351205bc21d0106042c20a82bd0b3a1a9408d84d30772003427c8cd90ec2168426a83a31cb60a346c4828706120c3418a8d831b1e091c3028273016e198444d888d0a9e1e5a05bc7bf14a62e9c428408381061a2c02c821d0236020c54586871bae163c3158cab021610541c18251016e002c0068037043e134c070813d004e16ac1408bd5052e064c19c82468707016410e811b01062a2c3438dd70c561634655810b09aa0e8c12880b719860ecc6ce4251806e03ac269408382161a4427c8415077e042c34884f9043a020c05b839b09fe046c1ce84d31916002c0778945026a00c4019800d11ba105426a80590746167c6a9828506863484302863511a208d41c48ca7058e386c31f8d428107042c34884f9082a0efc085869111ba0cd417d822109f213fc32f821d0236105426a83a3096615842b9859f051a112c6e283b709a6373c005839b13a20a1c0758037010610742208605062a091c139838304a218bc6988cf3080e219c43a8e1b106226f440d44079ab62c544a087a91256279c42642518716128404288571ab61ec458a87ab0f52232c3cd878b126a18f432085b910961914237880d10460ad4032840704a1195e6c187ac8c7f310432687a91256232c4d088271896209210ec657043a3564085421d8c7e) (ReplayFast.packedGroup 6 0xc7c2ac85570a9a113433287bf0f861d3c3b78bc51d9e25741d6c6930dca1cc475f840307593b464de8ecd90ce3b344224ecf80ca13b42344ecd90ea113444989cd113e1a2c4508e1b167f182c59f4ecb963a3b1c3598b6b1d9301942344ec78bc6060c4854ec599e6222a60cc6d51831059627c816499970cec6654b7b85d62dea675c45d19d534d61598093012234d24c7c3c5131d05960b28ec0999700846654bcf85322f3a6d6c5591b59391623a8e449a3b003468e4ec3801a32f2661c52919852d661408b58857f0afc6224db5828e36d2675c24519d534662278d1899a3106466842bb85aa0aea760c4f908ed10261ff84089b1710ec6c54b5187fe2d42610c475184137c61868df09c2704d4709445d848a11724e6c4eb139a28a275fc44d138215142a5851702a13af61ee83ac9c8f17ac2bc4dad8c1e06b42c24b83807a2e0a4dec68f137933ce2f58bdb8aee3adc2bc43a58bd60e942bc4b2797b620b2548c4130bf9270e548885c937b26f434682f305d235c24dec9c31c82041c32e84a7002a2c9c3468cf3137a0a146d64a858aee2a141d04dad9d5e391a4dec853137a33ce4e18e410d1a2c9c1428dad1d2e26c467949bd8d1a26f45934eaf8512065c753c1ff03f609fc0e64b2790b2270c7208107164e1974253884b1b13362441b4b27938639040838dad120a05b40078051009e256c5934d8989d620346d5831f0f7e1d3c38587db00c60a8c5a4846e938721640838e4113861a341448d8910e2380c43c8e9b050a209a74dc60b107626e445f832106461f343e5878512a628bc33088730b9a179436385790d6a1fe40cc8a090d7e272c2ab800f00721a6a6c4c9c3050a041c720884b1bd2274a4f0c45913c12d0636a84eb0a2a1b5c6c449d38d1a216a4e1ce410ac2274c34689c3112a21a443b881d114635346f2844d168219dc44d8b2d0cdb135433649c3909a203472089d30d1a35c442d88531386041c74d82910c1631dc26a8c45120a06340074c77889a31da74dcdb710aa155475349c39d3620e24bcca2912f2270a74dc31f10c621ac28a860b0cee1f2c4a98e9b1551274e42c8e41020e1a344e98839107637a442449d38d1a3abc4388e03104e204443c860b13a53abe720868d020e3abc4318de9112d3abe720868d020e216c7578de9889a13ac28a8c471bd22792757c80f104a0c7c4ce860b1d5e1f2c26a871b0d7629ca246c44d0e9e26343c286c513ea12342ab8559007623bc34b85890c1e22da75dc19112093ae62f78ca69d6f371475acdef02d61722759c11502913aae0b6857894cb1334269841107ee3aac5324e418d1a2e2e7208852963f225c4388d47089a32542438b8b163d359e45188771a9a359a67fccff10c13ac6024810d00fd3abe434883910d626e44124ead902a173c40c4eab80163a2c2694ea7909a2d346b341f19d4e3332083c1f10d1e041a754c01b102d3a9e025807e820f214c0f8868d020d3a6e6d68baa820f07c474d81071ae53a7666082c49d373a747204e97899a132c5f58dc69c83216474d88509bcb182c4514c978c16223a502c0331bc91e3620c8602820f07c434681f105d2041c502821d03e2325c0f88a05020e0a2410e87911d2e3a9c14285a319b206647548073001e03bc2be83d90b9a2cdc1ed885515e239043c64ea9833233342be4ea7843a255c60641079d3a07c42d38a051d4e3a5c259885110b2041c42d4ea783e20bb475386a504c2016426583af0c0611d46664ea783e23a5c3c88c0f0ec603bc1ec4ea59bd6223a751ca7b0711325e32a8476940b3a740f88c970b463a8c75288a3050a2812752cea3137b0a1442d884b10aa230441185d11379265e4cb89de9d47325c10e8cf399e6303a750cb4d1182327a606c57d11ea06446064c97992e3a7e0f886551d253a7634681f09d37095c42d4e499c92212264bc8591d3607c464b868d111d325e74d81f10d1a15344358c9710f13a6e12b8850953f22246af886f153e279a74cc9fd1b112ba603c82ef09522ba274bc4a31d273a4c24e4107969a041a74ac00b014d2e1e5c388389d2712645f58cc09d230b2440d4cc18996330426941f183e2215a747c3690d0d3a3662289bb099932562758c949d1710e41fb42a9855219c2744c4f91b393a06538867099f70dc434340ef8066002c1f680ef09a5043e30c84cd0482043c01341f183e21a2c1c64cc5902a153440b4ad392a61c6c6d58cfb130d2aae21e84390742003a4f5c033006218ca4bfc62715a5086621e8cc483e307c42d4404d809a27ac2698411099907c60f885a5043a25fc10c81f1155618cc01885a5043a367426a88590c961eac4a98e80955716940f8821d155625fe32587ab12a621644bf8e80955700cc2d2821d1b3a2aac42c4e87821613326d6cc451aef042c65349d9846e23422b9c1f5102107c62d2821910b208741c686270c5216a44ec8e850ae60f643b1864b0f56254c01b8d770afa063400780e9099a13540f84d778b9a255c2dd866101c2135426741f1871a0dac10e85a91d0a199433083190b9a07c42be818d03de32dc1c483eb02a6009a2b9c38d006e36b465383d50ae635da653c3f3188a329c4e549d993b23a160ca8b748433086442c4e838ab21a4a73fca2f1121310662088410c0e210a10cc2191cfe192c74187ab12a616a42d2821d1d01))) (q (q (ReplayFast.packedGroup 6 0x15c419d82ab02322d724cac35707c626f434e8acf1ae22654145828905d2149c32e8491001e0fcc3b183bb076215d419c82ab1842355a4cac2e9132a08746468c0c959f1a3c1f189bd0a120d5c1798a9d0b46129c00a8c671cea09fc0fe81ff0346099413681750b8a17345678d5f1bb60c7c407881f1782393a6edc841109238843058c9e9abf198c3df87b90e1624ac70a886b0fda207c6aec06305452b3e44a88a3103a20cc3f58de50f260b2c567469d8d1e0f8c34e8291051e307600783f3183a191c1de80230042180a34ec2df06ae0f8c4de852b0a4e0a44147869d043a00dc007836307e61d8c24b8d5c8d3b1a741ab828f050a0b7c1f189bd0cba2d4c2498dc51cea0d8c6aec2c504ca2c1e13685ca8d3b0d5c16f83e3137a2a7424982271ce91076728866087c70f8c20e828d0d3a1424542c85b0e5a1f343c28b07104523d625384988d3b1a3c1ab828d1d2e042c1f1841d1716100c1498287033615e410e88de880710642ff43e38d1e0f8c1ab839311ea1424293852b1ab90f8e1ab828d0d1e0a4c1f182950d3a14ac2938d8506ae0a34347829307c60a5434e852b0a4e0cc401b8215001e0c5c1f984c508051a761ab869d1d2d10761ab868f05e60a3420e8d5f17162a742d18293094e124400a8ea7032a235c73a835d1cea2a1413f83b103fa0cc4013826501ce0c5a6e8c81d10661fac6ddc2cb1419357e1ab852b0a4e1424347884b1abb0a4c01b8215052a003c1f988d10b961734302885909d6327c42d441d8d1e0a3447a8b8b06ae0bcc74b868f153a168c14984a7002a10741ae837b039a07f220ec3570526042c14a8ce9014e107425084d3001e039c1cd8507083215da674c033006203ac128821b0822295247ac68f052633a41ab8c87051a3a5c32388f511ad33a61ab82930d1e0a3414a8e9707c61a7628380e70d3a134a2ebc6650cc636bc2eb8d5e99330bdc4ca4c779ce62252633c5a305da3aba5d2c4d31932133219bc67108360cda58fc43509a52c1e6ae88528ecb0f9c19b458b89322fac26543bf882e0efa201ca2318ee13421abc68d08060d5c437887910e21a3c674435788061a3c42e8e030c920d5c0e945638eca27021abc8790d1e21dc43882fb0ac621cc2aa85d1145e1efc3e087b90f0a1e3c4958b0713f235fc129851b0a321b04017873d0e560d5c3618cdb119a162a2b1c68f10ee21e4438860b05260a5400783f318ce17344ab8c9f01ce2e92201cdbb0d1a100c347839310b2216c275844d1ba2205c44385df0ac6277c3ab876b0f961efc3a78b1e9ba31454275860b04ae279459688148807100c6ddc649050e074a67fc5150e59339e1f884d088071a34425868f0806216c2b08db70a2a19dc3e5895310b213ac5968dbc88071a3442588530c92074c2b086ab05260a54673881f001e13ac1c583f318ce17344ab8c950cc2039c2ac87bf0f86134c3a7876f0a122f144ae85450806001a673c64903a60a4c355864903a60a5467385cd18ce003a673c51509d632543ac8581193d31de073895698cf0fcc5158adf0b850e4e1c98862983b0fcc51188f51bde36ec6434c03804600842ff43e38bda0fac6f783bb144636ec1f184d301da30725ddc57d00b215e25d9c731175e268c01b41df8786319a008c6af139200440be81de968313b459fc14f0a8d2c8e3bc89351d952bd601b8731852a1cc24d1c293131f00c429788d711630fcc12847318c52085465786cb87e6172a323c10b0f1912364358bad11462bd42758c92890b024c6f9439399fe21aa0e9c1d310ad0c8e275893512a6268c5e241f58a2e144c27584850122123434987bf0dcd074e0e989bd0a1207d4322868f101a0c8c43188711c6a22543468897072624d44a98563178a277c44383a30b9a303473f43938f960a146e843238d1e21640e981f5101a0a1434689bd15be1a3c29c85550a12191c19188791c0621cc3058c9f0b9a2ecc1dd8ddb116217141f5816b07250c8e42589bd15be14e442d860b10aa37a4750821d0b9a376a0fac9bd0a1207d44318871102e11343468897050a2c8c6e841f583ea20dc142868f0d1a26f4284832310ee21a44518de51066113433b898f0f9a26343c28bbb090e024c04883c311761612191c68d137a2b7c34785390a121b2c43c885d1c06209c674860b1372327c570886f06420c8c2e685e50ba21f344e488730d8a2d8c6ed815b00b23a6a365c68d137a1424425844d167e216a354c74f08d107d64de850910162044346881f0c1619dc3e687cb0fa2254c3b7868f131a203c40e8b4109d61b2a0e9c1f5108a224c43a88671d7e300c2a68555111622640e985390e6217ac5d983bb1b7637d20e9c44d108a142414c868b113e13ac69581d30d521efa601c1f51d9906f617081bc8c8f153442841f59d7e191c42985090a9a1a3434781f5107620e44248e21165a28420fac68d0a12300c43c88770c16287c0fa4c038d1a153414c8095109621442d1885910b613ac3058c76939b05ac2e246a98e9e263459484868c8f3afc28489cd10c621c4420844d0d1a225c39786c50c8e1dac3e587bf0d523b3c3478e35180622524e6cebf0a120a6434689cd10f2182c33b87cb12a615cc67349cd906e212c346868f139a37946b349cd889a273275fc9bd10ce21144498875020e3b442a6855511323b14398c89f09d6) (ReplayFast.packedGroup 6 0x27dc2fc43379b0a1a342d580ed0bae0cdc52e862b11662e9219bc0ed0bae1a3400588bd04a200dc1f3836f01d626841438331050239ca076ccd301da0a1c14a868d051a36142cf852f0a5a070c219862d06da003c6bd83b308fa11dc02984af019601dc063833704fa066c2be841b10ad09f6197827d0711106e284841b09920f9c47b8a5488370a1c6ad8b150f561c243d4898b12c20e8426883c10b220c54138827d004e0fec42c884d101a1fd424382a102ee05f45288d44866f1bf43388765066d03b62968d850d1a16ac0768d9511e503b6669868d0a5e14b40e1836d1af6106c00780ed193630f423b441b8d1a0db46bd8d850b5618b42198de1073e1344073868b0bf2106c198827f1bfe009a6bdccd909ee13146bd4d859b0a3a6c74b8e4e9d370ecc46c4e4f8bae09843528e4e9d2f3614296852f1b2a319a6c2c28d1b0939fe14985771162334438f88d69b0b0a1c6c28a5d0c56175c73f88b3099939fe1b08d850d1a297431589590bae336427b832f006e03ac52a8ba509a608d41cf8ec31ce7291c2578d12948f05545234e518a5e14b434688b10af6319c714819b19a6240c6f8c1bf0a613616728836105261a34297847d08ee12bc06580c700da334c0078ac11b0a13446f883889ca30d8466c84f7098a29541058cd2931f0a4c4c74c8d8a5a14bc6464e4f88060942713c687027e2e942698e09873e16526a2c9e11391263e4c78731006e14b43138d4a931f00cc4c7427b841a09ec13848a7895230b403c82ef1a8a12a417788a700b219726edc6a50b95326e704847c982318946084c8d87a6319a560cc63073e319a15ec3e3057a016247ac3cf11ea2922522c5cd0aee360a513c6250b9503be26984cb022203ba47fc68d016d070e006803707a618b40e145d786da32aa201c62b079a165205bc8ff08060a4c1f1868f016e167414a800f07e6289c160858d03cb042c3c685c2816f02dc47f828d028e100c14982870276051429583e30bae0a5400783f3058207941cd857b0aee2d4c4ab845d05e62ffc1c485bd1581079634785991d860e8417983b1153a0cc428384ad071204640f280cc8baf02dc47f852b08061a3c0198509148a0f041e9839f05821354085878d0b8618142eb4a4591fe100c14988d7144f0fcc1d08d590581288651086768baf216c42c86770f9a1f2c4c68953144e3232201c29307c602dc47f81470d1e04ec2958031080616742eb8a0f1ac208d410d4403816e23fc29583e311b21a3c019850904da0f041cf82c109aa042c2018ddb1b06123442c8d5f153e182464d48ff9c9e0f8c7138a4511fe00da522c3e3016e393c5228e27006e389c2d08e55051a0722522c43b18ce291429e4e4f8d1e0a4c1f18e4f0b3a17e402c80b711b2002c45e80371ca22de429e4e5186ba38fc1d084c907ce2952727c29307c602dc21d82951bc9392641389bd090d10ee21d843f0b290af620b82bc9c4f189410a8df58b9637a61f988d89bcb14f45bc8c669b0b098c12f859684d30994134859692cb2054437882b12ca1f8a5c4c60910a928b65c4888e93e3003c1f9877292b303b451688ea891b2274447854f091923fe1f8862311fd02de14980b712b227c25e4c3cd0741256614a8959001d28b67138a2c93e302dc34ec35f1b0916e6633896b11f2165a184c4cb099a03ac5e48c66816f0f8c14a83090b7200cc1e884990942129c05b45b985260f8c3478309052a16e434e8c871c9237d4266469d852a0f8c6f286471bd116e614a859d052637d45bc84cd13e209b2184c3e30d1e0a54184869d0b720a4c72745d78bae216a727c3e3001e321c45ec3cd117916e601a810b0b3a308472784030af215dc0b48415043616e2727c62305262cec1e6800e8d3b1a741f1868f0612042c2018ddb1b06135442d88591c9e19826edc59d0aee09b41cd88d88d3b0c241f1868f0d3a27c43238dda93e337944ab80e717fe16fc269430987c623ac1848df3001e27c42654a5990e6226c6d78a588baf216418c85d71c9f1ee4566c92b13cf21344f3885493e300d421c8c63086a27c42d08acc9abf393c432430991d60f8c26584cd01d6357c01b8309195d393e439875911350c26347871f073e09b46c4859d061217e47354d5f899a03ac47583e3188a357a724c10b001e2de41d084110a0e2ffc71f821a9beb0a341498b791b8d37ce01a80330236132a6f4cc45195d379634e8ddb947a00da136c5990b2a09b431a4d898b4206fc2cc4d079a0e37da6afc3d31bee189401b4cef8c122192652c54f19dd3236430886f111e35243834c678b3230ac2ca4c63887210d42ca4c218b2e10f42cc4995932a1faa60ec3e7083530363028796951b2a3433d4acf8422255c2e44a85916215dc2098026937b318c41349958fca095c3f148b18af6090c2bb469d91b200c401988b089270bdc54e43e38d1a06e60dc83578d1e2e2a0dcc3e30d3a0d5c4de852b0a4e1424347885b09262a1471582f3153a168c3e684a70e160054633884b132a05d40fd81b91d4d26566c48dd089270d5c1f189bd0a56149c69282df153a124c11380368d3b1a3c4ca83e30d3a0a241458c1c8d3b2654347869d07c626f42848acf16bb205c652881e959f0e4c42c84eb159e31dc5148e48959f1ee44958e1510b5265634e83e3159e35c417482890516265410e8c0d12ae)) (q (ReplayFast.packedGroup 6 0x32c27c81bd09aa38ea0dec287019613e426a828d1046216440682cd0c9e1eac4a98a2f10a9046e44888b5110d032e06580ed02ca132c5f584cd0236162c25084a5027a00dc47884391cf5046e0658165099a132c346868b0236087472286a51bae103c73d84791a6212bc0de8dbf05ce005c70980cc837b06f441b421d81da059426584cd0196046c6ce89eb1935046e47580eb023632ba0e1c6fd004e19c41208578819703b40b284cb17d6133401a803114c2032c2c584a1094a23c41468d9c81970594265803514c200c46ce8165099600d4530868d070613344ac836908fa11dc22f80cb018e09f438f8cae82db01e415541658d1a14a4076852d07b205b40b284d509f2130c59b81c310b2215c6078d0c83870a4c07685290a5a0f640b6816509862cdc46b41bd848e0afa0b2c16d02ca06f469183b301da0874345805103850afe32588590f56254c553885484e3224440b8895059a3802123c859063e2032105c817063e22520e1caef001e300c75541bd82ca05b423e8d570a5a06f400683f7082628ea0dec16d08fa14a43468477095e01b403b8d1102ca355c076800f19a62a1421985a906e206f20b2c16d02ca2dbc1d98c37195d059666982930a521a34076852d07b20db423e8477095e01b40b2800e82db1a34646816d0a5e03b434681c30746348c1238a630415091e0288bf31d022bba0e1c16d0d1a14a41c1868b1b06215c32588370f56254c27a885882db1a346468db50cfe1a340768a6302da0e8c0e1820b9b06215c32587ab0ef2353a0e1c16d1a46039c5b78c3707461a340768caf19c60c5466983af0b9a17f411f82710346215c531864b0f561ec43bc87870ace221c43f888882db334c346852901da14b41ec88d902cb0e8426483e714aa082c5fd802681db03b40b2816d0a52070c19b8a8b1186133470f813f1af616e20e1c16501da14a454588af02db188429485d71a9623b401b416582ca03b429481c30c5618b4123816d19b213e415f876511623304238849c857f03b40b281c30c5618b4123852902da13e43468cd909aa35ec2c68cc30942131c6848a65033215f42e688f282db132c2668dd702da01446ce8b791c31091e2948293052a0a1c5bc800f09420ecc12883e7006e027c73f8bef0b3e106a0e1c16501da14a453e81c3048e13ec58f8cab0b3e0dac5d18594848f29f429484cb099a351470f813f006e35ec631421f81d22e920b2c16509f21a344fb416582ca0afc0768529099613343528d9d182a04f44a2849d079e003c2528e8b004a0a245f74165857e03b40b2852914fa091c184840304c2387c74484d5043e3362184c529048e32ac01b42bf81da0594294868d0bae0a3472781c30c56256415f84d519b213dc27c885706120dbc0758293066229545bc823509421664042813703460e24163864f0f52232c15a8833146620ba184c62b0472240c68342bf85260c220e1c52914b905963468c8d01da14a426584cd0d4a05940e1858d1c3236420e1c5291935059629484cd0bae03ac01b862b14b903b60b281c30ee20cdc0b280ed0ee22a2c15f86211186387c1e98d7b0b291dc60b286210a5a14bc3b88c3d15ca0f4c6fb8d7b18d9070e0b280ed03862a2c457c2bf04c22a2c70f83378c422a2c66c8e7d1956399a0e1c52d0a5e070c0b286210ee2334c076868d115e0f4c19b800b07e627c4268802315dd22be7378c66866f0f4c1cd83371d8105963458a3716ce05940768cab0eca132c26984fb19b2014452588b100660ecc6ca8bab115e30d42cc476598c629842bb8c0315090dde6c18764848f00cc713421f8d0e0d1c3468cab06d60ddc1bd803718c617e42698c8f01ae0024145821f048e05d44598d3d1a1b25546d548af915e003a5b3c16501da1a3451b859f1af6343426a84fb09f22c7c3158b67050a23cc71d88990ba2227a5b3ccd916ce17342be8e29031e2994028829696cf215c27c84d50ec92c7e655868706ce2d9c61a803714962c7c2cd4d0d946e35ec0b280ed0d1a132c26680511c3e367423e84770d0e163c0b6800f095e10cc0658d0c82db00340b68e8b082615f26bdc56f00b135162658035006229846ce4b67806604fc1b98ba509a600341cf8b66946f1a346468a3693ef13544fb4cab86d232aa51bc16509961a941ed868d01da1a2c51b86051937387c3434a379b0635b43d5878b10aa16cc2a7885082cb1a340b28c3d146e323626a84f913ed30f6296852f038639441d98c8c946f0594297852d01da32346338ac1073636020b2ccd30d1a059426a84f901da27dc2cf852d0a5e070c3168a3707a6003c2b5828b10ae356c3d589531b56216251bc9f70766215c4fb88590c961eac4a986611b561734714857c93ef360c479c8570ecb192c3d589530cc221620b2ccd30c5a14b429781c301da1a340b288f307a61d946fb48f3876610cc23e856b073e355a0b2c0ed02ca1a3429685ab0bf2378402c83d3073e3602459cdc1113d0596316852d0a5e070c076868d02ca0cdc6f0856b0b5610cc00787658096014464d443380160ecc1c18296866f362c1cd839f1aae28da076c98f01d908e645e803681db361407685d7066e0a4c2cf82950472336427b8a5d0c56003c20dc28705260ecc01b836f01d6020c52a823b0af908e614a85d7099a08e4459433781da361419b80590d4a) (ReplayFast.packedGroup 6 0x61444d8b2f1111061632587ab0f621e1c4a9860710fe30e40c2888c8837106c44a452f8d161cc424280cb096614b624788688a53145c5a5448f90ca218c32585d10c0e1eac3d889530f161e6c3c38a2f15522bc431e863b03be13bc278822b083e1ac2242c03b1955061632587b10f361eac49a87791356173c2ec815d0c7a074411482790d321c0c0e586ed030910ce28b86a1116e1cdc75e8c4b0a7e08b45b543d78a9e297a1a5c5c5199219ac5d34121873e323a01dccd30d1a00ea058c5a1182100ee2c587310a52032c345803b03a60484058820190ee192c3d58953050a15ca058c58b01621cc429480cb0076074c124850907ae1a2c42c41218b161cc429480cb0076074c345862904921424219883b1c0621dc413864b0f561ecc4b089530e361dbc52886610daa15142a385cd161217141a5812104020c1a219c0b10b161cc429480cb0076074c3458509084309240de83d78c96071e27587ab0f521ecc4b0893513161dbc52889f50e0e2e042a28547084210ca0dec8951066192c22687ab0f521cbc4c585590e0e12145c040b18b161cc429480cb0076074c34582490a1212cc42e886310d220e432580930f561ec43d48961104a254c38d87871316294437386db01620f1435e81bd091627840e38369850a203a0e3c15b01961cc441c886918d628a42e684d5176a2ea20dec129025e0a144c3880e8163121c247864513c202142c38227034e1fda049c64b0f561ea43d9896112a6232c4c5876f14a21b54373862d078a1af4049834b091606f415b403b8196162c34585290c521cc41248509038e21d4433889f09d60da4156856b078214b43df87c30e9e26343b789f507ae15142a3803b024602c42228a5a8a5b0a1469543698196219c275852910ea1134124850910620da43ab876b170227f42a28547012611145188a5101fe1aa21b4c7310a5218a429689530cc217342e28de304ca272c1e98be483b313ac22687ab0f521ecc4b0895313161dbc52886d51d31071e294884d038e162c314850903b215ac1e088c90e0d076632581c70b16032c34586290e620924297852d0a121eac3d887a90f6624d44a987090f361a9c4c5876f0e0e2e041e08be51bc2068c13285c50b9617341f98df703b2277c5c0844d106620144fe809306d20a2c40e4369889a3b3c5b48b0904ea15245e58a3083b3211c710882113c61fcc331854501262bf40ec8b08838f162c065868b06d214a431487310a12217443488390c961eac3d487b312c2254c384898b0ede294436a86e70e4e071c2b583c1090e123c4f08085050a089c162880f0fee0b1c0bb89128e4f032c39888390a52217431482490a5e14b428488250c5a0f045f28de104ca1fdc2e285cb059e17341f98a951bee0a2c407462d891e2c1404980db16122aea2c5c68d0b150e9644c889f10ce21d461c8953074916b632587ab12a616b42aa8c39112916b6226872e8273254c2268c39112a15541468895027220ca1e1c87312aa0f0a264c4c90c95162e42b864b09121a2c264c8550f56254c61c88588913032c4254433824602c4518441b9c6a046a201c64b1c9a1ea21ebc44d09110f0e7018a2f10ed04e648d813910fd0e96303844d0aaa1d6c1e183c50eae1e0c5c0887f11de0a34418426184c2134a1b8c5ad13410d6e01983f1191d0cde44a8817152a210215fcded19461f5213ec89b15e22252130c435073e2e9210ec81d17ce20ca105c20b1081043e44d854f111903be303887f0c7a08a45af40cb8d1a032c42b40ed83322dd2065c27d019603b419b835b06e2041c0778e9304c2192c3d88787021e087401983e509aa336423888b114822142087c0cb04fa03b40838289021e3a4c2528015043a00cc1f2828519b211c441981cd1cd22d644588a7d100a22343028a0a84c3032c13e80ed020e0a240878e93112a087401983e509aa33642388a411162221a10ec0cb006e230c4ad84fb1495043e27c8e8d021d03be1ad868d01960dc407680ef04c20f6432587ab0ef2087415f88510ece303a15fc5df19120afc52042618d1a032c13e835b06e203b4083885909f20e94622826107050dc6143835b866e09f406580ed06e21a2c1ad83d70c4e00dc32587ab12a621641f284d51c650f9662284cd07aa04f449243d786b603b41b8827d1d26129400a868b020e0cdc0658e7b14fa0dac1bd8379006e192c461895b0f56135427d847107ca254c7068009039a07f442c87a30e650d6e1b8868b01da09f408383370ce603bc01b811f0c961eac4a9871b10b2203441b86e7063e31ac51487270b9a177c26a8851099a15e406b8175130e37545f3825306b503be13e80cb01da230c1f880ef09ee0f5c225879c86e3263c065436f8a2e1af219bc27d01960c263148e8e821f13e47448c4504c20ed40878e4684fb1a3442b852f0a5a00dc325827d0f56254c065868b10b20c2426a8cd9098619842e68b10861314a4065868b0c521a341c187a5181d0afe26a83a3070509f6297852d006e032c314827d0d1614bc29684b30c961eac4a9871b10b2203441b86e70dae0c7c5148c6b0db613542e68bb51b26003c01c85c5040237f213ec52f0a5a2bd210ec0ed10a506f60d789e081971a34065885682cb0a0456340cb843a032c27c81bd01da05940838cd909aa21643d685cd1b06091e0cc8578843b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x183c1384151908e2cbc41f40938072032c42e88691072209401b886310c2047c2a6864b0f561ec43d487b312a61cbc3c388cb13161dbc36b81510b0e120c24082b70692024a0a8c45908ae06c40d788bb13c20d1428989370dca160c0a884250a910c2602d803900760bfe7338a8a82df05bc0e4427795160dcc01b424b988a1d8c26a8a3e843b189c52e40ef86c203ba08dcd330a0d03be5d9805b90ae032c345805b01de0f0c08d864b019612cc29687ab12a621642c58daf050a36aa08dc28d01df032c34583c300b600ec07781070d16032c259811a839724c414481cc823714b40e583230235072e201889481df1a2c06583c301961a2c02d84b3039603bc143864b09d611343d5893512a627d461c841b1b7a23ec366866100ba20bc16685e5162e2ee435a411b89d611346c1864b0efe1eac3d887a90ef224d44a9898b13ea30e408d8669017e20bc44481030a52092c4af83a9045e2352077c89b01de22520e5c52d10b9016e0e5828d00b61224142821c83971a2c244805b0396087417f830904ee34dc41742778076032c1678d3704ee2002184c64f0f56254c61c885485ff13ac5208a33111109de2cf8a390d8e1d946018417144908762758d0c840b209c1668810839700ec3458a5d0c5603fe01d83610072032c13b405b891200ec3458039096621dc02d8e7b0c5600dc08f828d108e03fc142881c81ff113444d83090ac203fc16b82d50fd6087440240ff889a193c66e87ab0ab6157449a87090e360db40e584e906de0174235829f06360ff202dc4890d1621dc226803b113600e441982ff050e211c184805b09aa13a427680ff0c0a18ac01b8e69040a0b3c4028ddf1471081608f844d0c9e33743d587a90ab615743c588cb13160e9410285d50b6e0f6c16040ff80b61354065868b0076122443b844d05fe20cc1848687068e0dac734837906fa37cc255864b0f52232c07f82cf19ea201207fc83310ee0ac447381a30fd614c400b8c3080b7032c345803b091221dc22682ff050e20cc4238309113600e41ca86050c5600dc734811f00b60b3c402859f14721b1c60184170a0e377a02dc44d0c9e33744df87ab0f621ea43d9855b0aba24d438d879b1196262c3b789fb074628e4402813907ba0e9457e80f900b603fc181869714da34a21d2c6b513921a6c090809111a50e564198877089a1a1c1a3836b06f20df4255864b13361ea41d188cb1472201400b82cf1862239c3f54309821e2fd217fc833089a226c259881d059a193c3d587a9126a1c2438d88cb1316072c2948309108e1b0c2a7855b0aba0db4274836f0122017402282ff1a850dbe349869b13921b7c102831b060b037c182436d8c9e1eac49a81cb0f661dbc5ca83ad13f50c26065803b00720d8452e862b04ef00dc07584cd02160a4c67440ef8c961eac4a98c3901de20ca05fc3c5017d03be32587b10f36181c22685550f52262c3c3891b03be21fc3d58529036223bc45b8b810dda10cc2e789ab164603ba138c1b118ad087645581c1038e343c48141c7838214c209cc5d504ee18f2090c6bd0d2602445ec40bf8a261c1a026c1bb184100e60658039090a0f8a01cc85700760c2401d8035017e032c09c868b078600c46558e8f190630ac01c8d170522157c06581210962126201cc0cb017e1a2c01d8cab030a04e41e18e8f04c600d40188c2b0c0a041c25981c7043a192c3d587b112a61e1c1388039009a24941e0863f0b061b9c2ab8e8284e31a2c01d8035017e32ac0188e8f0c0a192c6478a610076323c1ed8107148a1a8a10ec8951c72106c416827114821efc44389611262193c16787fe838f218c43488650c9617443d587b112a61e2c3cd87870dce1984578863b142a1d042778395083e0f7a0c2c839108e34dc42140bf851a1a2c01d836d019604e43988185078629f41318035006230ac2eb88550196212c32587b10f0e1eac4a98295187228546b483c1050e249424c80a701820bc405f81f7071205d418c821c830b00ec34580cb0bae1cc424788628273092406584b308fe1a2c24281391126074c398889f1132219c23f83a514ae30e42e885130a2e1f04350878f0e8e2d4457841398966032c01d868b090a04e41b78185020e14bc0e3862919f60c8c226856108fe0924419864b0f621ea43cd898b0a5206f428988b71c9a144c2ab85590d2e02444ff85810865071e065803b0d16121409c84b306de092474786050ae611fc32587ab0f6224d44a9879b0b1638c442186d7038e0f7436a853e8b17254c61c45738b5a226a191c3231351100e44d8555080514be44a83230f563552247c41b0f7e25846aa44218d2a1f921b7c8691072218c124848f0c9618a43d58cfb12a6209437380930a260dba0c2c185089a121401d813901961a2c124864b0f561ea44a9898b0a5e18a467d856b09d62cbc41f882b1832108429485130d7915ae23f864b0f521eac4a98c77111a1534726452f8c961eac2268a630e5d061606584850d1621a401d84b30612123a09cc0cb0d161214398852f030a1584124864b0f5624d44a981391b5e226c3308665038e17942f38afd0a7f145c28988d48273192c3d589530836113432587a913161ec43c385551236181c50a81df089a192c3d4898b0f561ec43c3879b086604e4245441b912a30e444841858492192c3d589530836) (ReplayFast.packedGroup 6 0x29e24f8499028a029a1e2c50f10f90f0e251885f120d029e65f80a708f2002c28083b8808f11ec68980470016241c717849e875b178462943a588c212a449089ac8453137459f41d1921618f4630822903a237e21caccdf10cd0e36551888309ae21a21bcca2d1d490dde63183f686e72ec4583436f828a0c8a001c6a10e7e11345c0848714b6000c1e4436d934e223c43c8bad07ae22721b4c867111621d470d8ca511310d6e0fe81fb050206821a4c97111560d9447c42fd8f561f2c17e433790ce337c1778468864714dc003853c8643064c753430985e201d405c82b885ff001c1c642fd9c56192c45042ef889e113443642b98672396401342b7837e09fc0fe42b39546199213ec035006209fc0fe896b071109de19c8b31004d02b600580ac84970b5c63f421d80f60bbc2548cd501a9086626582c11bc908064108c6b101107d60b88c210b2e18942dd82c1006d079622a8b7683bf19fc34081488323255c2be8199032232dc208802683b313e4287883c839727644e54185830a215a0dec0070a4e12441364123824a048c15941ad8766303a0c2c0ff0a12284c42a41738c9a1ea4495812193f2215208fc64d02372b343d440ff800e216a065c89d1c5a226204dc59f0d8d024e3ec8c731015016e2f28b568077153c6494039873e0f4a003c68d10ae03fc01d800700b6086453e83670076016c00380ff04321a2c065803912b6230c1ad80e5023500e6065868b0076001c02d80ff043200e40c281070126330c1f68499124a048453e837b06f20d1c08f80c10136003c1448d3902e606340ff41739ad2356c56987aa8073001c01d8093124a021407f868b0242016c10c8a7d068e032c01c8d21051234140c28d391ab61eac3d48ad31196350c419409381fe1a2c090803b000e016c10c8a7d06f60df41bc8347019600cc01c83c1086a0f4474f8185023e323c26584d31982002426a8d75039a024c0668017126234e432587ab0f62254c56987870c7e106a090c03b000e016c07f82190d16032c09083f103ca230a090c00701fe032c3458d830242330c1ed81730c961eac4a9878b18ee09f432b8af11b5d05ce02d800701fe00ec10c812119860fb424c8925019612c404d859b001e16540dd85aa82431a2c02d803b086a132c26a837681ff016c01d821d000e016c01d868b06c229f4065843909961354264809390d228cc432405b8076001c02d8039006e1a2c4d1809301fe048408f4167874611ba090c9a30196027c49283e51aee0f5207fc00700b61a2c01d8039006e268c04980ff023f032c2588e9281ff268c065809f124a0f941ea80ef82161e344e54093807600e417f805b800e00ec01c8037012629f402d8632817f24a4325405b800e0714003803b019600e401b805b128a110424c405b80b6001c34580cb09120f3c6078d39030a02fc41782b9113502fe69b88588127050c09f82611249016e34580fe800f00ec065805b01de001c0e98a8b0c42024c1f88e7d0b9605cc65a409380b603bc01d80cb000e074c01c82fe800f016c0038baf06ce001c02d803b007203bc5d7834701961a2c049810706f602fc42e8e0310ee20ec43888270d060ae452087f91022072c43740bf8076016c077868b000e189c01c8baf06f60de40498107068e0fc406580bf023e39f44bf85cb0b9a05ac5d88cb503f20a2458a864f066e15ec3d587a9074624d44658bc50f91047e02d80ef0d16001c0498627175e0de41bd80bf07e2192c3d58953023e13ac6278660823f032c4308a4109aa230a05fc03b020e00e43138baf068e0fc444a88330d06201473e85cb02d62ec40fc40938076016c077800707e2189c5458e7d0b9632d4004835a800f032c34580ef00b600e401d8093017e09dc1b386870c0a080408f810702420c8c226864b0f561ec449a878702ce0a1400341678ab2160c1e0824b1755001e336881d0f0e077c3cd8561189625741ee8006823f21a441c864b0f56254c1b4866d145102fe02d809301961a2c077803900760bfc083811f017e380c43b883b10e2209c15c88110c961eac3d4893512a6232c33286610dce17342bb86c70af20e8c3fc8c0702ea119c0d582fd0c8a059c5b140bf8196016c077868b012602fc01d803905fe047c17f81070645054636a84f3183102fe01d803905fe032c08f8e690076041c090864b0f52262c05f88cb0f621e1c41985610d0e18140ef81510d0634d440282cd103a1b1c75c8c0e82a3192c3d8878703be1ea44c580bf0f3620cc4238349086606f2090c3231129047e42e88691072209401b8863023e192c3d587b10f52254c3c388cb13161b9c090860d1b95048654481df13c2048434981b10692024415b40938d1603bc02d80cb007200ec049827706ce1a1c30281d90c961eac3bc89530f621e6c3c38c7703ea1ea44c5893502a202fc42c84eb178a1b5c51486650cc20c8401b840b0d66272408f88b7035a0a1440a41ad8a9a315c0d68cc683eb21a441c803710c21b5c08f8c5716e61b542ef895f18c231ac13a8df88127032c345809303b3380c43b8a4110dd024e18480cb0d1600e4077864b0f56254c63b87b30ede1ea44c588cb0f621e1c49a8093017e05441b6803709d62f1433286d7023e1984190840b0d6622dc520882b03b216bc6d68d290362077c0fa82b686db032c345856a84e3)) (q (ReplayFast.packedGroup 6 0xa2414280c50dfa0efc063c0d3001e0a1c06383c1073e0da41de864b16260612069cb79018f1654555826c818b05ac03780750dfa0efc0358289001e19ac34582e50d1e034c0628b790742104c15c8309018e127a062c06f02d601d437e83bf0d161a3c0358289001e0a1414380c5006600d411c8b13030a35b2062c2a702d60cf4347806f05ca1a2c33580750dfa0a24069814703ce00dc13f8389018a07da0f3c33d00de05ac34782e50d1619ac03a86fd0512034c0a38287050a00c40aa86351cb2166c17e83c116260cdc1b44147837e079c523803681a701ac007828500ea0b941a38287182e30240a384ab0696166c0f580d312d50d2e1e0839f06d20ef4589836c828f2de42cd814712d50cde0c2864a8317165c6108634830b1ea44958e2b10b501be347816b096201bc065c28b07a60a246d0406f850a1a2c347816b00de0cf4172818501962c4c15581e3050e14741c1864b0f5224ac4c586770cf6369c302834d0b360f0472440cb80a6032a0c2c06f0cd61a2c347833d02d60b940c582ab1d6213346a981848317167c121818b03c60bf633582fd09962a441f985bf0b760d2c00742fd8a72061472a828b006e003c1f982c08197032c3f4883110ea0cdc44088e303c9032e1778b130706192c3d587a9126a24ac4c5867b050e369c5c3834d08d2135c414406f8d16032c0378289050a0a2c6078b7904da00cc21d8a4880df231433582fd022601bc0298c110d1e0cf40b582e50b9a0a2414382a7001e2de46a981f10b2a18142dd83a10746051c1c48273072a1e6431e43958e9e26941ca846f10cd051e0a38a6885fb3044462833d05ca0aac73b82870516003c5bc81f10b32054c0f0855a819719ac345868f067a05ac17280cb118a304417e82ab1cee0a14143828b001e07c40a9811d027e03841c48b130a3a07841c185970c0a286217ec16b0d1e032c60888c50d1619ac172810d00de044c1448287050a0a9c00780ab1aa614d4589851d070607c40a48347134d07c601b8ac112f5032e065868b0d1e05ac17281f11b7e014c51c8287050a0a2c60782fd1b2a09b217ec03318c610ec1e68c8f07422c4c177851d07460e0c17e8e2a87071fb441a887910d60b4404787bc85fb1f343a7846b109507c653881f10bf9032e20b841301962f2460740cb82d617d42f884130d1619ac142868f05ca005415b8037050e0b0458982ef0a3a269417e87cd0e5e032c2a7837882d70b94144828b02d6003c2ac83830a2e0ecc20b860104ee01e415385728a2f0e0c0b58559147217e21c1c16b0ab20a2c144800f05ca1a3c28b8a3914e20e0c2fe8277048601e42b585fc8a2f0b941d9841714e217f413b824300f215ca0b5c285050e0b942d0859f0ae20e8c20b87610b1605ac53882771c8a01e4239868b014e2c4c28e864b0f561ea43bc892b1c56361a0b5c51702d5162e2cf8417077217e461487a502d6163c03c801516b115c62d085710707104c20c83828b0f167c2fc82e50b2216340fb827f18150e0e1458289001e0e845bc83828ae3167c2d0828b050a0a1c14482e5067215c42fc8a710bfa003c13b828100f200545ac859107421a2c2c383f9030a23741c18c490999161e0198c0902b20e222b8c3390b420a2c14482e502d601ec03c88c5004e00541408b59037e164400783a107de00dc348836b15162bfc1c4451d91421fa44408831108a21d428e8455151e2b822acc16b054e0a2403d88c500f201cc172800f0ae615642b84583802a07fa2c0c5bb0b2915ce20b8571804e15ae00a874c8ab33044012841318160e842c9801503f505ae2ac8c1102d6333c2aec2e5199a36fc301416b8ab20b9466685eb118a309c53782ab1cee0a1c145800f02d611f41cd8ddb0b32188c0f08c2b02a6156e08e813f071115661728ccd0ab2156c2ae868b118a309c53782850556047414381ef071204fc1ba45598b3e0b946668625037e156466685f114de166c3b0847c8ab7167c2ad80370c4615746138e77050e0a2c00783ef15f115762cf82e5199a15663c685590c05156e1728ccd02a6231413b878d0ab3105c23e454981c2134229fc86709c22202088c95b07e2149c26581110c462b2c3af88c50f190a0e11a82828a6f355c58d84d08393002c689416982d20722299cbb10b9514be66c8d8084b719dc12d867a8a5b168400d4529882e11da28bc07b1189144e23b8479082e2292279c6fd0ae231ba26ec5df1525132642885cf10a90d16150829d020608cc39242598c8a282433a8682833700940cd41a98bd60962048c7a9119606ac16787b10f0e161415a82b1025e155c2c486bf0d4e023c04883450d261ba40d44491926a2e3a247cbcd0a3a2d1a244c02104223322243c47709860e82242cd010d95105623d841514d5120e43584eb11450186030846887a70a1414489b716f20f4a10ec68f0439120659d8cbb0b3111064558435879e2eaa219c3b308fa11742be4425976a397a1eec5150a1620d4003882883230a2c1448287001e0ecc0c88be28787128c609847907860f7465f852b0931107e41688350c16315210ec4a9043a229c2998c2d082a141220dc0210a09102e3d78876880714544c843e5975a001c177c3e505de21721f2c2ef14ed0f7e33d87cd0f9626344a984870cce21da1eec3c3130600cc65f43d78a1e20a21e9c1450931) (ReplayFast.packedGroup 6 0x17e415b81db03fe0a2c0c98cd9000e003c20481e108fa0e6c2658e6d03c5078666c807b08e6009c45e84491839076e0038281070233640c581e10556303c2048536821f00ec06981a1002a128c2d082f303b607042d0803b0342128c069801505e6076c0d1868f000e087c0ff8175021e22743f6881f111e228c41a83a5059630fc38982b4821f128c003868f021e128c428885512fa279a087cd83113622340878d4d0d59087e01d81a109461684069801505e6076c0dd81a304e60a04003885b101a087c41182cb0fb5087e66c84a30d1e360c411821f0fce2c8428a87c6843f087c15882b5069a023c6e18873052a1f1c00785090e3d087e38b87cd13cd076e121835a809b1684171804c837b0f7441341a185e62df2074c21f09a6076c68940d389520bdc5be40b7894e027c5e8403b80760f8c15c80070d1e216c42c8a9f1b0602dc2a78b8914b102de4258c951099028e2d082e3051e0054026c8cf136608f40d0403b809a0f8c2d082f3007612ac0518583001600240698007016e1a3c0d080250042042c1fb83bc814700ec179804d0012034c1f185a10d1e149c1e880a31b8e00540ff8e87034100ee179827f070e0dec02680d307c6168400380b70d1e0a4401d8b7d037a0e341368037092a03a40a4438d800e1a3c42d882310b2360c1f180b707a2318c2ca8dc70c0a133c26a8797069a20da01dc48d00760e3408787eb07ca20ca1c6c48315d5087e0058033043d013600383e3009a12ac00685a116f2105c6c4859903820e32255c68f000e0f8c6c180d30b4202dc25583c110b612b442c8d5f08d6120e241803a8957360c2cc859503821814246803b14b2120c0878d6710d1120e6c18a9f0a9e37ec241831f192a2042241c7d9101638846b18562809b003c00383e30b4201340dd85970c6a098c00a8c7081a70f8c2d08c1b01a606f425640d3800e0f8c1458c0f001a306c2d0868f190e034c2564409800e0f9c20443e59a9a145a01dcd830956227444783e51146120c01d44ab895638ac3e5895315da043c3f588330a2f374c50088768957353428a882710e620ec701860913710e0e144838288d70b8c5be442985820c8a204c4091c120dda20bc3cf0b29102621c86351d1600c456043df93821f6a1e9c9950fd90efe00d87d8872b189c703438d871a18d40198a48871b2c347364383850a0a2c5bc8cbc814f126424f80a7028a32fc23d4375970e21aa049c821012620e21b8cbc310290db621482070dfe1d14017852108110dae1d9857c86d32c541b5800706d10dae3fd87ef134a0dac402868b06d302541b4436b8f7e136c5148369851a1fca1a5c2eb18dd05362a3814d0a890ce640888130a2a001c40f4337801a3aea196c50f13f1091e2fb82468613021424742fd887e0c8a15cc5a11931099e1708d0a8487003459e42399092255c2f685ef053217342668c4509960dc406b80e50b7616fc1f880370dc6003c1a38e651b3107ee14981f99d362d4a0f9c5c5087217220f8c62315a907be25489d683a33b1c2f181d083d70a1c40641e790b206fe428825710a506762878c9e830b01c40074147988a395a0a1c4db026f1e9c54940d18aae2d6a064c1370239031e3f686090fcd0316121819c80ff10ec6334075806a188c621406b80d61684144807500fe104c659858080ff01ac14482e50b4219740b5807f082e0a2c00783a1079e12b203fc06b051201d4037816b0aba014c1c685cd051601fc010860314720e8c425846f0e9e1efc4278c3b10b101d62d0868d016201bc0b580b70516003c0f883f30582106467c855c80d701bc0b585cd00ea01ac18c833908ba0cb420980c50b4232643468285077a0bbc589838d018e18142ca83c110b60f7c3c986630f7e1ee44c6892b106e2b8472440c7871a21645898a2110b50316035806f0b9a0c6442b864b0f56254c331885880d703140358cf1018a0a9c06883cd073e0f3c062806f00ea255c0b582e50b9a050c30286210c4a16342c9803703f607e4064828112661e341608b13018e216c33b87cd0f9625844a986610c9614fa0a1c0d1018a050c2cb839f079a003403782e5050e172c3af8af9030a161c13f8e3c828703441cf800d037e0a1c57c40d1818a01ac0b5806f00ea255c1df80d10c46166c0dd8a79001d034603780d10b2a166c2d081bf028e00dc1b5869081a305ac037807512ae0efc2dd83a1181d031617282ab018a05540688d0103c50346062815505ca01bc03a82770826333406880350c46302a068ce77006e079c058869115160c8c1458b78818b0b94037807504ee104c1558957199a1e340b585cd01a209fc0f781e103da165c2cc8c21019a035430286210b7a0a1401b8e17092a050c09e831710b60e3458980c50cee26643c941e38b2a078c2cd41e7830a289c01b40d185ca0e2473b80d0830b32d4133835f006d03461a38287077a32d42e586050c420312063c89f1432228a062c85b071a1e5c42c40758046008419d80751a4e180a037c2e5067a01bc06288c50be6055c03a82ab1cee0a14143828b001e1a2c335811d018e0e24670813f06ea03cc1f98a26818f09fc0f781ed03e204f406640c585ca01bc347833d02d61a2c33580c5199a0aac6938e77050a2a4453883bf0516303c1d080c716f207cc2558b9101a10316335868b00de1a3c0b5807500d6))) (q (q (ReplayFast.packedGroup 6 0x140c53786fd03320f761b58c0e87ab178c2b443c389b6101a1dfc50d09b2110c2a243ab997e3a541dc847a874b045c18b423b84760c5a1c6c4e7156d0d8e503899c86b71494626413d86c60d9401b400986b604f4004435b9c4604f407842ff8b3e0bfa192c0751756072c2bc43138b9a067217bc0d304390bb62548c5c859b2eac62283f3087610a2161ceb517750ae60bd821907550ac61f48cb6852f173c2a789f28523142424b8bf10ced0a2e28d81270a8d08e602e82a084331914232420b828a34020e8c01d03a108160038a2283b7076c17f40e394562362039c6210b85003e039800e8103038c007406980d2003a036c06d001d0146028800e8097012c007404f809e003a024c049001d002e005808081e3002c07840f3801603ca055c00b0155002600480f08403078c0fac2850882028a0c7c2e5031d074e4298a1110b506e61468d7083431a3403a85eb0b9a216442d8853109e182c0ce4171961a1262072c04f015502c6411848b011e1f6a03ac5ef000e0a5403882b900ea02c40dc4075857201c414a80070bde255c03a859d01620a2c17b806b05d22534144800f050a0fcc6538219095a005c56e853d0276046406640b185da303a03acc0f07e6329c1e78e751c7e289a038c0070bd60a542f7817101620bb45d5807100ea227c6b781d3103901c60b880b10bde0a541768bab19b2001c4ab859d05ee07d414b80e500e2268423c8d2f059a14f203ac5eb016217bc14a82ed1756001c4ab85cd00ea08f42528837041606846cd82050c961eac3d4895312562674100420b9142350416141a18c9e2a543d4881f1022379c4044075800e02c42f7829505da2eac4ab80f50b9a01d46cc8d65012a2c0c40588210c9a1eec3d587a9064a254c495866115662b5c56484ef11a901d62f780b119b205c42f685eb185207d42f7829501620bb466c817112ae01d400780e500e2268423c84af1b16305463340b182e217ac14a85cd0472082c058889f108a206c43387e9063e13ac03189790f3e21d416982cb1006110441840b1800e17ac14a80b11ade17342f58007052a082c0b8859d016206841588e211072202c3ec866100c61efc3a7829108dd0ac600380b101290a461478b54834335bc14881a1012a2082148c84910d61fb4403881f05a6018c63a41a1812a36341898e211016277c03187bf0e9e1c2c2378b491b7502c62e685eb052a05c410585ef0b3a0bdc4ab80b1006e03840d084ad1a3a14ac65384d3099a24140078bab0b76135408a8175009e32c40a481a3068e0a44434881d10661fac6e882cb12950a4633087bf0e160a4433087bf0e2e0ac43ed82cb10190a4641088090fae209418f8d5c8417082c14a829085ef0fc4311853318410a460038d70841708e40b880070bd60a542f785ed0ac230a440682911146227c434811105ee347432e8d4d10ee02c403a803704161e4c53382cd0cf6135459642cd92ae03842a484cd0b76362c59d407587e201d2148c00710b6212c42b84eb0b9a17ac14a8a530f861dbc3df874f0ac20444426875917ba2ca464a4239800e17ac526420b91560f040e0844110ee100c1a3826683a7228c3c98833059a193c3d4892b119619e41588605034614c20b8c0070bd6293400385eb052a17bc4ab820b04720f8c0e98867113e228442288931036182c275831f144231644dc8509068e20c41488ca71a2e05c40074239847a12a442b420b841608e21abc7931b5108e600385eb052a17bc1f18867113e228442288931036182c275831f144226e42848831194e2eaa105c0070bd60a542f789570b9a336417682390d22082c73a84c08417001c1ab8841112a225c1058d47151a0d345d5882c86af001c42d885906ae20da11cc5ef052a0bb466c80070bd6255c01a869107aa0d6c29c88590bde0a54176895719b21334072800f051e035c00385cd0472210444b8817105a0d3437142398bde0a54176895719b2001c2e6883706ae08e440f435b894634bc1e1828f1b990d5e30583570f96254c27a43578cee22fc28484cd098203942af81bc867703940074313877e1f52176c3f3076614ba161c89f103622844228831069a0c7c546429585720a5447f42b9800e17ac348429592ae039c2f78cd91bd2134213fc5090e5909ce6828d2084db0d4c55a867c8483167c03786c682d705ac04d423d80ee13ec23c421d802e0874574419d89b6067210fc18113dd02de25382f50cba253434781e3016e0a5414988d916f223d418984871c7e016424285f883ff00341e7848083c7129c21a88ac83c316e4610843b058633f20c7c33b07110446253849307c602dc0c98111016200da03ec00710b619740038a9d03c201f41468d7280fb0f8c6bd847708f61ed442a8db700a60f8c66c84d51af62d142aa81e303fe1e1c0ba875d048208f40c787cf19fe1cb433c8509068e041c14a83171ac201f400784c701720e8448383c1102206f448887f883ff36dc6bd83e303c61e1c3e78cff0e5a19e42848347020e0a54197807d0afa08fc6b080b9120e21320f1cdb707c61a3c52789e90782078c2e8841c83c7142428a87810bd107861f1865d1af611ec07f8073050a0a1c1448107001e14242438e2b07821f343c2885513d22d120edc5a7032700ec0038356821f128c4b1403b80761a3c2d080d30342005408782ed193a) (ReplayFast.packedGroup 6 0xbfe0038295051a04ec1af80eb0062020c27c8cd909ee0cbc52a823507120bfc61a82f30d210d8e32c869085ff04ec003803105fe1a446b0818a85ff001c5c5429586be236407583f3058232e466c821114a908ee56c866081072364041829500bd020e1d9800d04760d7c075828701060d5c4d0408391620bfc0414357801a00c466c821b0582283c1f38330847703ac0188293047633644d082c11d3611f446c83e707e6009c10d8117141d08ee74d829301d60d7c14388b10b46020e041857d048a08ea1a8cded12850d3e58a88031d2220c21a1c4a90fb50c9654d8862860b0d8c43843018b46079a16cc7ff04ae1ff2169c7550eda209a151c2a3108a20844248841107e1fcc305891c85470a0c32987ab0f521de44958e15112e322444742839126222c40188a11062182c0d5834d18b505660108158844b231c33b8a8107ae22fc41e40cf82aa027c06740098012127a020c71b117e2b841a68b4314ea04c42188b25005e010401f86ff0e5e29cc183822517ad097612e8282848f0cf40848619199504a6180830701f604a209bc4e1089e177c09b86610f7224ac37589f9074d043e41b8e1d0f9a1f2c38b810f06ad08c62ca8e7900721dca111c4dd10a1082e6328baa834f143c39641619c8e091c2f585771d6a103c6e28a6f0685057e1e7859b0932082c24f4153849a09e20a8c1530239041601482d5127d03f635f81a712ea10bc1e34067805226a202fc29307e61092021ccd9091900a6087871b0e12254c18f8c6b0cca2a9c366840d0052118402184b309ce017c14e82a30d3e1ae436786ff00ce0b5c587405f80861c6c4a9831f05a62a9c366866518d6103427386b90dfe088c25b86f105321cbc612816080870b4c14c8c2500860b644a98c6b0bbe0c7c33286cd154e1c6c07e404385f60a6432f8953021e0b4c63585cd0bbe0c7c33284d50052118420686cd154e1c6c38488811a2a222c6b28bb505fe15e40ba829d0546041434f86b90d9e1bfc03382cb175620c2014c953021e057c169886702a21bdc36d88fb11420c9418f866518d61c6c3848bcf00860a8c231805d00521cbc02f830282bf0c944a982d318d6177c366831f154e199438d82d9069e21ac5e780fd808603f46ea822302be2e6437d404392a631ac2ef831f0cca10343668aa70e361a7c35c82310dc21bc437f872f030e088c0218304869f0b644a98c6b0bbe0c7c332840d0d9a2a9c38d870911f6054435c86db0dee1bc41118029053e0b540c38001060b057c63e402992a623ec18f866518d61c6c231805d0e5e037c095802885b3254c18f82d30cbe199426a8c6b081a17343668aa70e361c2414c82fb053a0a8c16b81050d3e1ae437086cf0dfe019c231805d0e5e00a402f8d97110a13046cd405f869e0d4402f830480530b644c3802900bd0c964a9831f021e0b4c3328c6b081a1b34553871b0e1212cc5d084e70a7e21ac34f86b90d6a1b3c37f8bcf064a0a7415182d700cd0c964a9831f0cca139c635840d0e360c9424a4223863e0c0c6ea825304451256118872e86c715344374325896e116c0af8dd485a7254c18f89230567001c427423184621bbc0b0410f821e274a104c2f31539043e4a989af021d00a601480de821f0b4c4a9831f0ce6199426a8c6b0b9a0acc38482fb1246082400d85a3021e213c255847d076a0ecc19284950af22b7c29c89cc864b0acc4a9831f0cca13544918325109e1c2463585cd095611f438d868514e6035c6914325863e254c491866509aa31ac2e682b30e120c7c42784ab08fa0ecc5d5420992a60c7c339866509e2248c26a8c6b0b9a1c6c43d888715da325c55386cd0dce2ed436d86f717560c7c17d882b1bd629cc1a687cd02520b6438b8ca1035e06c410442d392a60c7c33284d518d61734159829912460b4c43d8aed176a2eac415834d0a5a006c0f7810f12ca0d8c43742d3856616740f7801505660c7c38489530ce631ac2e6859d0af205d414e82c7129e0a8c33284f105f6248c26a840d08c21c6c55386cd0dce1a7c37b86cf00ce0b4c165832515ee1a141668800864b167421483b3167a208c0e083250ff50ace4a989ed0566254c4d78953063e31ac2e683e305f62184214859d0af23adc55442b392a60c7c15944c1976a2eaa255c053054605d45dd41618aca05821c8c3911739125e2b68b6f09a11116222850d0a8912562368bba891b0b0419184ca890f192c493864287ab15dc45885fe8457154c361401183020b5439283d5045615440084485801a110a241c4f90ce111b60c68195004e0cec4d043ff84ae177c6968660874f12ec2ef86610f7224ac3df874f0cee19ec12d8611025622dc3a1846d07fe0e9c1f0446d8ef611b401e8bbc88cb11e423b8077118a338a212c4251b9e3362224c07903590eae2518781093e05141d544438b8a172421c83f4888311dc02c89d6811b023404488b88877119c1d18428843f213c42a87f510a22134264880d08aa153c10f443590aa1a34304885a83ff16740ff4433863e31ca214c59d0aed1076142880c88130a3469242bd981e0e0c1f983cf057a0e82166c2e303820adc166818a880f182457d41ad835a11ea1fbc3f70555019e03380011705100e308851f14850fde2198c0e85530f9415486fd00f606b423e42a988060fdc154440388fa0fde1da834287cb)) (q (ReplayFast.packedGroup 6 0x143c22784eb0e961d3c37587bf0cc2199411984bb01f612e4200867b0cee096c095842b11a901ae035884f10b6143c09b88508393254c111410b886a287c11d406b90b6197c23088ff106e07240e5810b00d610d40e6c8bf104501ae1f1806b0579042e23081c911fe20dc42d80a315c501ae1f188ff00d6303c0858bb4839711841f188ff106e20340e4885b0a5a208c42d89ed0f7e1c2c57084330146276c3ed41c990a2177c4cb407591fe01d41618dc5085105be10084ad08d505a63468408801f0a24007404d850a01320aac2851b49043e02a8bbc820f181418482c4819f0b7c0b28cd905990336132816e8147197c2848071019e028c3468b1307c623fc2ce8765019a0ce40798107085215ec1ea8c030832133c6078c79050a00c40b4818a820f0f8c2ce8289099626c41cd8285090103ce1f1859d0eca23fc3638a391806303c1d8850707790336067868d162623fc41b80a307c61674038865f0eca216c066850900521f2c5b681bd05be03cc0e083491d3903ce346885b019e2c4c47f8da28147028c4e940cf819e14243468b1310b6028c0778287181e0ecc3c888b1150a14ba077c59d050e041a051c0710145033e067868d1625033e06782f300e2064c2d18c69002a059466c8435000e216c19c865f0a122fbc4d083b3076a398c013810f051e0cea067c00710b601c404a8837019e028c071c2930b3a07e2067c155000e025441b828d037a01c442d80cd0a12351c30a81ab019e352414988d907662d4c07182f50cb60722071c00710b6142403880cd02aa025441b8d470c2a0a340de81ab019e352446c83b30aaa01f425485850f06254c3ca85dc819f155430b890c814707346a440718a121a34589885b00e2028c03a82ff01c6072c75a883707d6303c236809480e31a3458988ff07c607b406780710b3a2f6a067c5090d1a216c58988ff106e07b419c80290f960f8c324865f1a9203bc6d289af0b421ee438c8bab037a22fc0798605019e165a079c68d1626216c47f8837063e0d3407941ed8a121a34589865f181e0f8c47f80ef0e22311403a859d190a15da051cd4903da20dc3398b130cbe14242ef80a3181e0a141f98c45037a135427b834d181a1dca051cd490ce62c4c0f681fd0bbe20dc32f833900520c7c63587cb0f721c646d280d30b42028c0de834d117e03cc30284f7046107b63398b130a1223fc4a0821103da07f612b8d4683db23641f982c1144e09420e6c2571a8e177c3398b130a12033401d8155039a20dc14383390e6a1ddc3be87890f82101c3178660839b095c6a38673162600ec06684350a12025430b87cb050a3872077c0ef1889042e08589ca831f1be445b4155818a1fe2079c6731626142435d8302819f191c0858bb102a9033643980c58a2a142c159885a8123024432840b98d1e1a2c067833d050e02e433585eb118a17c42f9807b050a0314123834b05ce2dec0ab8235181e34c423e80cd073a07b40c78c09027e098407940c580f616942e68015040a11f41dc839b073a0034062847905ca12bc106838703fa0dcc0e6420d823a09f44788af91b661282102c07b055611f423c8c0f058e0b941c283a3073612bc08e82a311e2260205cc0cf050e0cf4345868f090619c41078a6f07ca098c11b820d050a07340b6801516b2216c05c8e150f9a25845808224817302e4102416d85ce05b2131c0cf067a19c453784d509061a2c60785c50b921814502839d087200dc6be8e0f04c60a9c152847b0712052c5f484a516261da433b885a844b0a0c4224205844a215a067c68f10ae033c199820506ca213a102c4f9021237a449c40cf8d1e033c102885705e2213a102c0cf052a1a3c27c82050ce2173442b8837101a192c3d587a912561ec43cd870906fe0b5c3ed437f979e1c3c5588ad70d7a1c041bf863d0c16214a1bfcd7902a508163378c27040a24f21b2c2f1019d0cc619f838106fe3142178cca910a50a56345885b00da214c3478857169a286a102c3eb0409033e345885a8173182c1e2406d8d16129414a80b914de140427c866f00da08446e7844319660fbc198849881730a543458c5f00db35c405c867108ee11e449e83af081e2b1403640b985e210943458a6f0a02083c3378281019e11d403683cb06ca00dc29d8d7d1bde396465980b909350d96523836514cd0f2e1e58a78819f0bc466b80cf085e0e6c4568a66885f363c221820d006e2a1c24e442589f208f4725810907d624f220dc33d00de19c2107c50114de13e41078484881b0b540c0875087cf259c19143d7873e0f2c1dd43a7874223621b1c93d1a7d0d7e5708b6116850d5e46f84a908910cc6507853a85d701e4537866f05d50cbe012841a85ff01d45dd42c380ea0b0a175c2eb16610b0631185ca852b19ac70888c4806b00d461a8c2084c313e4246424380f20bac0cb83f6837706ec121423580ee04720a2c145136d055630285c5086a2e3209dc605038e36da074ce7504c21e02041c8d9001a020c0758007050e0a5409d828d099a098427c823502aa03a434880070caa064c65e8b8a846b0d7c14380eb0276133427b8a55134208d414a800709f200cc2698a61065e236400681490712030c1b180e88187030c05d847a82770a541af828711b20034075813b05fe0b0424b83e708fa11dc1ab833114aa008411a8c0118b9) (ReplayFast.packedGroup 6 0x27e010868f0c05005e0d0824711b20a1c00b85bd062e091422e88db013e0ebc1d98602813f11f423b811705d9005e12388d90526005c05680c308f611f402484a9013d030e1d780c3004d027e02f8859001201c414680e5050e0684302824709aa11c4282832f11be0fa46f783a7087a0f64310885b013e052c4b640ad848e068446c805f002e0a1c62e84a9015a035410882150b82009c1d783a70d1a10f40f7858d0c6d035618b85c912120e7423b40ad88ca01263378a8314dd005e12381a111b200241468017022e046403b8113062e070c33880e5042a170405683b3009102b612381a100120e9c21e83d9006e18841314017848e068446c8017073a17045ff847c802f068446c80090b920c2c00b80ad00e60e5431383d9074211c40a840ad80120a3412381a1002e12a407285c904aa213c1858def0c0a216c29a8b13015a19c408e8859029619dc12e87d08177095c24740ad88e204541d381491201005e12381a111b2172412a8def0042002423c80dd14de045400b80498092027e42d8535029200dc31181e68093077c1ca401780120a3405680ab00661a3417a865d01aa005c2d083ba8013068414680bb0012236425187b500460ecc1ce839b075637bc24f8499047a05c404f843f0a75002646c829301760024013824f009206841d783e9050e0e9c1e58def197231741e78037013e241c09581f8809301241f48e5a801302ec251800908ee030e46c839d1b9d002612384a30176002419a8211004a236446885048013084418b88d91b9e23441cf80088177128c0d0824704ca16f4675828711b20c5c1288027118a08fc05d826108f6117c19784c5120e030c6a8426189460e6c24c84c5065d02ee251847714d60e6c22f849f01763542128c02117fe144a0d0c25104aa23640d084a304c1099620c852884c714d40a4425d8ede25a20d0c251062a2364143824704aa0854146868f0d1a14d413084a901ca09742398c5d0046044c0a4803707de170c1d383cd03421dca12ec28d048e0944108825511b2098425480e50d1a14d418a821504ba11f413185c307d20fbc0138eb3006d098e123825d08fa0a34128821104aa236413084a901ca1a3429a868f062a08542df8419074e009c08a8149006e0f340d0878c84bb097446c42618d1e1e9423b87b7083210442e1425d8d1e1e9212bc08f0685095610a82110106336401b831512cd09466fa825504a2091c14388d90b960e7423b84a918ba117c1d24255848e2ffc12b85c5118a1412128c25504a2095e20c84110b8d0946123825517fe094212ac47d1d36376a128c8d919921e94282847c848f0c4446c836110b61a3c42c869d048e213c1f7830f0b9617243028312849f128c20a42478d3a339c1f88cd909a6078c73e41db8b4616840ed423790b6136c287810a84631a3c42c806b1095089623b82ed08f9086e0c08a17081a0a7408183ac836706cc0b18005139d010648f804100022c92106c66b0419083e338820d8b8a084453741f186c22a2a0f4c3cf0b36105c0f48e04827b09741c4412997c204a2052c1c103e204f45e98bab014a34046814205868e1a7456881f0840316142c48557078d07fe4e485d304e907f630685ae80af111c02b41f9887e281429d41f59caa0dba0f6cd1b0931078e1378d3a83a724b45b641cd82060ca20e5c2690435070e5da88d8837f085401b416f9d3611f20b4ce9b117a23620a1c3b31cc104de23c847700ee0ed40e1412b8c522c3200ec01d077e2dcc2f0844709b2121c2a2824f0a2209e4017c02f0e09044626d8a1c81f71ecc3b787a912560a2a06ec8a911b100e66318038813b06046dd4097916e025c469406b8d1a01ac04e811101ba0a3407d40dd81ba028c04e81d2822306fc42d40fb88c2037404e83e305de03ec2758837012a168c623409d80d6118407d809d037103061468836813b0b8c5be81c10b4204441628c2102de027406082b7006d04462d081c1184204f206ec0dd01f70a1403540f3901a018c3ed40dd81ba05a403540dd80d6216c32f846101ba03cc0fa83e3109e143c429880d0fb6182c4708d1881e701ac32f846110b6078c253811107fe124c42840dd90b603740f184a70926079a06ec7bf0e9e11840fa83e3109e01d63ed8d19101901ae230806b01ba213c03a88ff106e0f8c2ce885b09d6197c21a80f3148a1e5c07cc34d104503ce07c80a308c201ac06e884f00ea10d41f1859d11fe20dc42d84eb074603cc04a8dc919321efc3dc874f125611bc45f8d1f0fad03ce42d80f901461424230806b01ba213c03a843507c6167432f876511fe20dc079833703fe12041db89b107a20fec26789bb006e09240e6851b0a3213ac3e589530cc2199436b823311a903e6230806b01ba213c03a843507c6167447f883710b6197c27580f91c5628843e5831f12a636f4079838280eb01d41f140f989d62bcc3e58c4712a636c433040dd89d6216c06e87cb12a61984287844f0e4212e42008665046612ec07d806b0ac203e41c783fc81f303743e6874f04a9037642d850f089e01ac275813701ba119c1d1885b0cee18143968e15034215dc2be85c50b460a1c3ae40dd80d604dc22784eb01ba173421d40dd90b6143c12d86770cf6113c2758a9302861ee421586eb097604ac45b86dd10462b84234803d807a03e406e413790b6)))) (q (q (q (ReplayFast.packedGroup 6 0x192c05f8bf514361ec4228844d08a610b428d878702b906ee07285c2835f039c09a41ad88aa2fdc12d835b0e1a2f2c48b41a185320b5404f406b80d60b5c3f68c2f0fc901ae03582d70fbd067e455859f1b2a15da08cc119025506761e783a0832707045e94191873e0c720c5c1c10315063e2be83151b8a02da023c253008d06161d9857682e3167c561416981fe05a20b7c3db018505a6077802681c703a4071803680c313b4030400f894a128422f83cf001d05960618b850269058e5b78a611c8604aa0aec3c70e761cfc34b8dad0d41055616b883700521faa0a8c98b1256113428a89f50a460d6c12d861a803300640e8414b879e0f5a069cdf101a500860108ace828f12cc1fc414589660fd20a1c4b30a6904d6268884e8257133442741199cba213a08ac33b109d042e261884e820f0fb442740ff89fe213a07ec4c7109d0386070884e81cf039c42740eb81d6213a078c4f9109d03be27e884e81d314ac42740e587e2213a071c527109d037e1f9884e81bb0fac427400d801a0f3c65e4005800a03f2048c2cf0121036617d8e1481ab00941b140d3838e09ca02cc42100b1033e1728276818b0b8406240cb97aa01f204fc369013d031605080ba8187132c42740bb83820b145d583cf1a06078c25040b789a6213a058c07b0075001e003834e815b001c55240a3800e1e8204fc0071005023e00382f88107001c348407d800e215a038c007095d01ae003887480d3001c258405f800e16a202cc0071125015e00385a4809b001c2d540398072165201dcbfd08f900ae003818500d212c2004cba31a41001e118868d000e2134251885b00560ba4347895110b200ec42981e70c1608243fa804d0cee1f343e587cf0f0a1e6c35f805700b2213c26d872112a6002441b86d50dae1ad422d84bb01a2036202cc4a305d206b403d819100f90136284850f01de213a01dc007109a216c01582e912a2128c2d0803b019500ae003884d101a1a3c0158951001220dc00d852d060100ae0048837101a1a3c42c80290f961c54003884d058e0d7c5a740078d1e001c015868d10b6016442d82df08fe034c2d081c1037600544da804d019e0dec0e38107109d0166003800902a900ee00488370d1a00ec04a402b90a621640038009106e1a34142885b101a182c01487cb13c9001e0628009106e208c003868d0d1e216c42c834d0cf61f2c014880d0076087412181e6800f208c0048837018a1f6c0478059109e001c347885b10b20d3433d89190f9a1f2c38b898d12a61c6c650848b08b2115c37386d70db61ce44f081af02c60f24183802b01bd01660048837178e26343e6868d133a216a021c499028a127a01dc28505ed0026021868f10b2028c02f803b051a002421a868d10b61cb43e687850bd21a3c42c868d0012010c01d885b01461cb43e5895303d62ae402c87cd051a208c366806b09aa13bc26d884f00e205bc02980830fb60bd4254807c8107263438b870b015e023c1658b0501620ad415086b5072e11640ae869a80e31a3c42c8009008600ec346885b01461cb43e5895303d61b3402c87cd0e2e017c146882314c617e416c86c5013e0b2422c845707a6023c35a82b5034a1a6a035c68f10b20024021868d10b6028c550885480bf08c40f582990086002402f84a9002a1a3c179868d10b601c4041819303b605941498cd90286336423e80b717dd017e355803b0cbe0824720405980d6002447f8a98808f063c10340438086128c11840438d1e017c01d885900d6010c3468392808700ec02f868d051a216c0048d830bf2216421a80ad1046010c427804703de0a1c04f82d900b22d7426a8cd90592335c3cb86610442014c1aa87c10f3e1e6c1938274808f020c01d828d050e23644db849f0736011a021c009008502b6347885900be002456c8435032602b202fc2310946236400683b317c61ed402f80c30d1e02ea061c02504ca0d5a05dc03b0012141417a807c80bf128c46c83b308f61ed41438c5c8077017c11882870076038a02fc68f00bd02b6427868d033a216a02fc28700be002401d80ad000e087a056c05f10b2028c00485f910b6042c26a80ad046e213a056c287007608c41468083013e02b423e85dd016f117c1f340ad8d4a016401a848c813f12a4220405f813e213c143803b04620a4c0cf80090d1e17e404184a3051a02dc02f845f197e03a424f8e6b079e33647308476813f1a34004868f008708dc42c403b8b4208c406980090d1e0bcc346895116fa216c00a803b0eca05940388169008501c60048859014610d433b87cb12a6213c0388873081628ba038c28d0176208a01dc2310b420bcc4a8828d0d1a216c004868f10b2028c21a86770f96254c5be8823007608ec42780bb0815017e251824f08f60ee41cd83aa80131a3c42c806b0012212a00bc0cd04d60c5a004c8d9002e091c18a80710b920e740048bff03ad002600b831500e217241ce83e907b6017c14380d7044a213c00481a10c0a1354282868910b62c4c25e86c90ced01c61238017062a027c5ff88c50832173400481a10c0a216426a80710a0a327c07f409f850e005c04f847d08ee0434176409f802e0c3414382930012068412383af0766027c013823f015a11e462e81ef1ac204d406180f0815b005c1868247095229ec05640c385fa051a056c6590711) (ReplayFast.packedGroup 6 0x7432587a90096012405387b10f361eac3bc81cf0afe013c2e686710283008c49e404f8196232c4958823009e352470584230e1e320409886c118c22e5a027c98b12562b846d3404b803a0124053804b01fe03bc4628027127a0a040c4804e826b037c0a583a08217126424e8beb01eb23c405b404f94ce013c05680e3021637ba025c01d0092029c02580f4822711fc3d4892b0eda22fc1a6850904a503d632587a9125601a4069c0510a123852028c0c302562fac6ec404b803a012405380cb0c961ea4465892b00d2073c2bf8023127a299c338810901ea20dc130804b02b62ac4065870f101a2b5c36086f30c3e06d418d8c810f8a1f5a025c5f300a2012c0e88135023a038c2df85bb06fa2aba053c07501fe03bc46280270422050203ac33301a50126425864b0f5624d403a403b8a1e38aa00ec1cf04d609cc065864f0f5224ac0a4804914ce007401d80f10172041c0a180e91b16038c6808e3f155d0076065864f0f661dbc3d4892b0f621e6c3d587090806029c415882110121f5c00e8753001e2ccc0c1831b06a1029e28780cb0eda20da024c26b017209cc0a480cb0c9e1ea4495833311b20f3c05381130cd611c410983cb0a121a7425088f10091044e13580b904e6052419980cb0c9e1ea4465892b0f561de462f81090b9a0434411840311b22b241028131116e143c52186051a0607a40d18113056a11f41d1885103de021c3ed41ef977a159a0a4c0cb0c9e1ea44c5892b00e202ac0a4816581e2050a0a4c0cb18aa252433a88230eda07ba0a1c47708f21a940b240ab80e20ccc0868c551292050c302834709120834107851308ee11e4084826517fa0c5c352811308960e6c055814904290436199810c84e709ac05c833d05ca106c26a80f114de192c3d487b312561dbc62a8949068e19d44c98e5884d709cc135811f8196047a139c26b019609ca13bc0f1020d09ce32787a9125609cc078827590aa182408b427390aa09be4fc85090a1e041a135c64b0f561ea43c5892b050e38ac1bc850f03bb21540788122813f077404f42698fca2c643f1426396da2022130c375128e20920efcdb710ca218c1ba882503be24ba0e9c0cb1032202440581d30c9d09564008b6d0fe104ce0658817101233145e08585125e286c099825480bb197c02e8239053e08bc195416f90ca0dd45c9412393f205bc20340cd889e2af204bc697012d026e28881230a8d025e3688096806b143401a40738c4201cc04d85c5019a2f941cf8c0e83a3074409580ff004d09762a6864f0f5224ac3d5861d05722fd45db88b6807b113c49a803c847b1de411e854f05722d8c397417f8a9e176c0bf403d8e4211a401e87e082ff05fc2b44257976e1cba12accdb0e5d08f62ec823c84a71eac3d4892b11962d0c0208085015e02b20e8c0ef03a109462f585c50b861d746e2829a83c734640f18546849f0e64474424d8f161de44ea8b51080d091e1968818848b22dc11fc61f176e3b3a01cc7a912561ec43cd87ab0f1600e211dcbbf0672290a0fcc23b03f208f631889c88477113c2718ec8846f3aa44204231916e1af435983ad0752322201cc2b90071075e0eb8baa842f28f41498d21029623620fcc44f09bd05ee5de8bf482a7054c37e40478ad2060c0bd8855007327e45c98609084604cc023400983f2188401c88ed042e0714004422d9d3628d201cc6210b8a01cc01c87490b3e2f943ae80cd03f70dac5d540b580be07ea02ac055010e02d2105c20b1bb9084e33b8605041d082e147820a820f084c09580c3094a041a112c07108be067423b407781ce067423e847700ee01c210fc81510323ab4573421d81ce1bf210ac5bd042a1c72109c6b7018504de23b8137076a15bc672410788be041a023c04711f90786280816303c211e20b1c16308f107be3ec81e51075067609a8b6f0255058e0b2816308ed051e0ce8147006610dc524416f8a1205ba0f0c0dd02c900e60398621007106de28484a1019323c406489b6822f143c5214037946a05c41da8a6f036d00d628888b6804b009c5378479022e19c2011c025004604244628333006d003e4a480f1006a24f419983410cf619e44b78509018604ac20780dd191611dc23e8db7001e04fa01ac0350cf5046609a88f7062d043607880d3821207bc0d74035929203c433885090a2a030c09584130232064409f81e10dfa043423e89d1073a29846eb856f01a62eac01a41e181e204ac0618a710d4a11dc23e84a508be0a1c645800f13a104fe5c98872823303c40848619021a041e352847c807703c41a38673007619ec28480c3025604fc6ba847d08f2103c3528071127a186433889d114c215bc0f08c08807703c462f869d06ba00ec0388479050e117c0958437026900ee07880e3018604ac08380e7050e046437e8c7b0075082606e85c883e7065c1ee41db81be170a0a0c1f301f900de0dd80dd196e04d40618141006d03f61088dcf0d3a03f452a40e18282038409f80c31cb2076a103c4ed09d21c920fcc2150c5217120f7c0df11b107ae3098bde83cf2b245598bdf0ced078e5648ab30cee184451841bb8c4606ea0efc64b0f621ea43c3892b1ad60abc33c41db81ba009a01bc0370426289a0ebc0df0269054e073812a805f146c28c86750c8208b4126802f02a5074606e80c28387142471540bf8c16)) (q (ReplayFast.packedGroup 6 0x32c32687ab0f521e2c495827503ba212c01e882f0072202201ec2fb0c9a1eac3c587a9125609d40ee884b0c9a1eac3d4892b15ae2b2455986bd0d4222dc3918747003a093440c4027918a317c0dd80ef01fa009a00ec709126a0ae45db8ecf17ea01745de400d801a0a1c065400d904619343d480a705f6001400c884b050e003200cc7a912561eac287803c801b262c4958333021a01b4287821314360a4c462866b02ae08d4040884d071606b2002c01d16060034002801912760de200cc00d000a0074581864d0f561ea44958e2b15ae143c00c882f10422e4c1268743180900660068005003a2c0c32687a9125638ac28d85150a1e2b5c3d58ac90d421d1c126884310e60d340078112800b003400e8b03013a0014415883f0ca60d343d4892f1256221c57080a31a91001600e800d013a2c0c32687ab0f521ecc3bc892b13161dbc02388210fae1c3c5588ad70d7a1b0439e8045104a00140de82d3104e26f45a08a1b0e1a0eb41274005960619343d4892b15ae2ac438786c10e7a22dc3eb87f10f621e1c3cd87ab126a1de423f80a3105a182c4978973000a2dcc00c8bb700c22cca022c047003a2c0c32687a9125600344108ad715621c3c45b86bd0fae1ecc3b7898b0f561de404e833d009206f4413805701e219c408485cd0be601ec56d847d070a0e8c08e856703de035c3228bed0112011202bc98b045211545e383ad0456022404681d503dd012619e80ab0a12143c07880b0808f0074581864d0f52262c465892b0f56003404e8049008e052c70e8c8116860d344ce8ab1008207ac4e180870ff22ef40d28256808f2c0c32687a9119624ac3d887870f361eac49a877908fe034c28d85190146011c02b870f16ca32045a1834d117e010445b87ff034a021c5db817a81a72c0c32687a9125602aa01ec4d71566079c36e803c80930074581864d0f52262c465892b001a0274564800f15ae2acc1a688b70fe61f640698e0b10762c144fe877508ae116402440d3867a02ac28481d90a1e02c633881090186037c05840ab9c2a028e0268382813b2c0c6ad80950f561ea441f880b10421fcc3ec8c910e1224ac465808b04962b5c56486bd015622da006c287001901260d28696801b00746ad87ab0ef20034024882b105e394c4044049803a356c3d5800d0f661dbc3d488cb12561ec43cd8709126a0bec58180491096012c28d8519013a28b444487e3102a1ff433c806302720d4c15d8244813b1ea449587ab0f161de404e8bbf1d5a206410f87ef06e22b242d989f30b6a05fc0bc836c813b1eac3848039100202743f34049803a356c3d58779001a1ea44c5892b0f161c241998b03001e028c11d8049111235244fc4049809203c433881230b9a20043f38873142e145432289fc8147028c5168889150203c413740a3801e0d1c199804901e219c409185cd14e20464400881916e2117c4ee404986aa0d4c28782470806045c4fc81e70d7a031c400840d021e086a006c287003a003406c80d3003a003432587ab0e12145402483391a9221743fc809d0fbd0126069801d0c961eac384850f011e2c0c3d88787126a0bec32f80eb02361f8c40a87fd0092080c5068887045e0964051411b81d6034c00e864b0f56143c0478b0302361f543e9818100920864134411b81d6034c00e864b0f561c242878519011e1ea449587b10f0e2b2408d809d009204ca08dc0d3003a146c287808f16061fbc12e80490ffd03ae069801d001a143c04787f7009217ec43183250de9034e143800d003a034c06cc82b104a20243eb87f100c61032069c01d001a192c3d587091606036406940a3840e2702024c3331606081414980170146189468080e301d6012446c4017986a097c751801681b3214440687db013a1fd2069c64b0f5224ac61988cb0f561c24430880f0fee1f74738824b02622b5c0f386bd01572ef410d400d850e00746ad87a9125602ac00e804d0172003446c40cf96ca32045a1834d0251015e41f88210fb22104305827118ae006466d8061046101460a5887316da06f201cc7ab0ef2173c31880388097032c32f89f9105e1f9c40c826d0f8a28345a0822f040e0532024c0df016d011e3278825022620e200ec01d0c9601a43d4892b0096011c1438e2b0a12143c28a884d009203fc07780cf183e2fe46dc80ac8093106c0284047803a192c02587a91256032c0238e2b0a361454411884d0c96044c41b4047803a012402582fb1096011c027c11b0c95011e32587ab0ef220343d4892b0f621e6c3c5893500d2013c26a80ef07be011c28480ad093223c40c880b6808f19142648677008e28b2027c64b0f561ea4495878b10aa048c428404b803a192c3d4898b1256012c027814300ae052c70e86050c1601bc6a380d880df01bc0ed8c0e80af050c027804b05ca007432587a9125601a400a813500ae034c07f80ef019e009c5fc8320826b01bc20d8d59026a303a0a1c04f0c9620dc3d4892b0a1e2b8a027c2870097007432587b30ede1ea44c5892b0f621e6c3d58779039e0124053804b009e050c26a814b1c3a1c3c56b80fb0c721af45ee854b10de1f7c0a783ac8297382c6d34143839e007432587a90f561de43d8879b002a0124053804b009e17340a180570295056e70e80d90cea35fa0a5c3310ce1013e4958823009e05265b288368287) (ReplayFast.packedGroup 6 0x142400280cb0c9e1ea449581a7004500be4298149104500ae199812b043a19c2011c06902150046065864f0f661dbc3d488cb12561eac38480228017000c002847f0196073c32787b10f521ecc3cd878712561b64007885513f22b5c28d802f0a86214c40688230fb6015450a815d072e2452002c0030196001432787ab0f521ecc384892b11961dbc008800a80472bcc00ec04b1095002e00280cb0c9e1ecc3b787a9119624ac3d587090002167c001801d032a05a4011880903a6203c5df88bf0666317c46c804b0dfa002c1e781b68047000432787a9125600740ba87ab0e120a74150831900a619c437e85f5019202b428480e900fe38ac0c881ae803b15e42bd85f70dfa05a40ce88f101ce070c05640198196193c3d9876f0f52232c49587ab0e1200462878a8115e6012c67740058002167c00180cb0c9e1ea4495800f068e00140c6819503960654537818d006e1bf42ba834108ee11f422f802b062e299a002c5790af617dc2fa8cd107660ddc74d8e2b0a12143c06140038002000c05c80cb0c9e00140088175032a004a002c7a9125620244078bc1117e0012009c0cb0c9e1ecc3b787a912561eac384893500020a7415083190206186426a81691502143c20f81e30bf5004600080b90bd60a6c0348dc50776170c302843f087a045c07a849a800717ac2cf80371c8e05d400180cb0c9e1ea446588090faa203c002808b0225001600c80a71015000e065864f0f561c2415080f3109500060028285000a00040018011145a2224146883f012a003444380131a92286a009c0a1044e192c54087b101c61e1c71b84a08023000c0008005055a004404a81cf001a36dc53180130c962a043d587b10f521e2c3c3892b0e1e2ac456b872d0d821a8428a8d470de61d1c43981b312e5004e05082270c962a043d880e300450036062804e800721440008005001a004404a8013015e0ab432587a91256262c3878ab115ae00c400e80030a2a351c18280be8007286c00188708063192c3d880230a1200c2011c0a10f0e12841e08040803b1ea44958ad70e1e2ac4360873d0f621e1c3d585fb10c60c9433b8977119a1cba009c0c50c961ea4495898b10962d3433d8347032602145c0884c80230304002400d800a0004146864b0f5224ac0078347001a025405c81c103262eac1338d010416377413d839b14de3442006c00100da192c3d4892b001e00141468ad70f661dbc4c587ab0e120b74156865f1016382c41d8a1b04b621044c4800d024e0d6c0d08d9f080a19141a289f2801b0034078802317560a3c49e80df03ae030c70980e1150e0c8a006cc55155a18141e08ddc80030014156800d00221f8c40a8861003a1a543d986d90f5224ac3d58709126a0b5c0318bcf0e1e2ac456b88b70d7a1b043e28a0d0dda1abc369831b030e05440008099002500460068011000a192c3d4892b0f5624d43bc828d15ae20dc3878ab1116e1af43a180490072011416b87e703f2093201cc64b0f5224ac5588ad70e1e22dc3a187ab0e1224d40238b7f007208f43f340499032091c126404790ca33bc08b824c8023003432587ab0e1200140088095051a027c6cf8d8d0fb228344054011800a00341468010808b1f7416b880e80732dfc03187c506362e6a008c64b0f5224ac00887b10f0e01041e080690c961ea449580110072145428d8a7f1c160ce46a3885d0fbe1c3c16b825c808325dc42940398c961ea449580110063286c4294011814a2d34052828f051a070433b867b0c0a0d1c2cd81930e9232b457c400d801a1f8c40a86950f5224ac008888913f2142428782771a910076146883e801b0034008801d013e389404a8d9f052d007601c801d006200740088db70c962a043d480f1125609fc083401d8022013c00281c105b602ec32587a9125600745d54039802219343d587a90f1624ac01c81a703b900e6008864d0f5224ac0078347000a07040c98bab13ce00761488d030c0a2a0413b4011801a004404f801d017100c6035880c803b0014052864b00e21ea45d5892b001e0d1c0c980a90062082c3028a8102c900460068d710c9a1ea4495800f068e003400280b9014a064c0388bab015200c41058605022e0592006c28d000b00340088005118e0de2002c0111056003441f834d000a02bc01c801d0c9600f44d387ab0f52145428d892b11963a945b286050082221c03782cf0ff900e6008882b001a20fc00280cb007201b4325876d0a36044a01ccd490ed9004600680110c961ea44958823106e2db442a4011904600340088005003a192c3d4892b007200f4167883716ca267445f860510a601bc02683830ff10076173833d00f205b405c801d181e2b6c213804d1d8617cc2e483830e9100e6002800d104619343d4892b11961eac0578ab3106e0d344ce8041117d007605c82eb0835004600680cb0c9a1eac3d4892b0e1200e40088821101220945bf870f15622b5c15c861f0636060c14e401180720014057800d019619343d587790e121ec435389350cbe007404a8d9f1b1a1fcc4058be7043208e458e8ecf0021007600680cb0c9a00e401e81cf0c9a1eac3d488cb12561c6c56b8ac902621af445b86c10e461b7437980cf1016007441c403d8f5224ac287894915c200641ba4039801a032c32687a91256003c07c8836801b2144143800d05f6))) (q (q (ReplayFast.packedGroup 6 0x565e3899f16562612009c8ed037e1712008c85100160acc32687ab12a61374002400f8bca139450e400d80ce20da005c001010500160008858800734a4472400180fa1a2c42d8005050a00040018005001a002c32587a9125600741438e2b0a12145400c802f05ce0cf468d81ed0706128427980bd0ce20aac0cc8168801700340018005067a000412081971a4e0a1c121834b00a6192c37e81df0f5619c42be893500150036001800505ce0cf405780010c320aa426a864b0f5624d4006816901da06641d182ab00a611bc425400d8c961ecc3b787a912561eac390850f01f6212c12d85470fc203dc2228a30800b00440dc80050022003c00180010026003401b40138bd6004c0128033004d004600b8095106e203400b80cb000a193c3d4892b0022005426a8121000602bc3d587090a3614643fa8515001e05a411088cb10962e5400d882315922364584838b00ca0aec04b401b8f661dbc3d8879b0f561c2459a854b14620194080829e8033209c4398b6d1075005e00880cb000a003c000864f0f5224ac00b8e2b0a1200bc00c81690bee05c200cc59f1a3a04ac0618dc5150a299c08a40178196001432787a9125600440078001002a05a4335819501aa21544fc8509031d0056065864f0f5224ac008800f002e0002008c001001e032c0028011012a20dc009c5eb00ea05a407780208023029c679864f0b3e0042002c001001e001407880030026058c252804e802703c462f81370dfa129403b400581e2001430c893d076a03740d4400f8026003c13a8a8103422efa007c00f0026000400d82508027000400980310026032c13a4013800217ac015850f019600042f5800f0c9e1ea449586770c0a170c6e2829b1d0a28d40ba80131781003e00a800f04ea068459c8818801f000400c80150bd6003c3ae85c5003718145404019819609d400a80010bd6356c3d4892b18aa18142e2875d05360ed449e820f1ae1005600080050062032c2878001000a05ca001c003050a005404a80c10005005600080030036006400a8023006f215442588530aaa02fa018c13b1501006e00c80030002006c1468d71051a17ac16d80250bd600540188619006705a407f80ef1d0a37141db85c30776281421f8c79016d00c649e833f0702082406e8bb11d6a07da00dc001003200c404f801a8063000400185eb005700941784027851a17ac30c893d067e2eac14782b0804b071c0528623033d006600082a9004e027c0008003004a0a3407880191756193c1d987a908fa24ac22f812b0a1227e47124027918e009400c80010006005401180f10e5a14245d5812b076616c2012c025013e143c00c8172804b143c00c8003000204ec50c402385b6167c15b818a8033000c00085eb000a0aa4007875d003208240788540803300042f580050552000c007875d0b8a181404f8116801f17ac0fd400b89aa059a001c0031606003c32787ab0f621ea449a879b0f0e24ac4c5800b00320a1c715816f15ae145428d8025004636dc62089d10e1e095460288bf0d7a1f5c416882f0d7e04e45db806103fd00960288e2a8047346c013401d850e00ea00cc00b067a003c0018b030c9e1ea44c5892b000217ac30c8019050e05a40b081991c1e303c61a81db0c0a01a402f815f1c3a052a00cc00b001e000c581864f050e00f4411400b801e000c581864f0f661dbc3d488cb12561ec43cd87ab0e12000432f8095004a006400e85090a3614640118515037a04fc19c883b10e61f7c3fc885d06a619d40318c731b7604e415d800b116e05d41038bb70921008e00780031606193c3d587090f5224ac46587b30ede0254012801d0a1200640118025001e000c04a8b030c9e1ea449587ab0e1224d40158e2b03a6363441087d90fe62b5c28d8a0d159222dc0be8177047d00ae46c83cf004f01a40214019804a003c00c40258006003c04a80010bd60094581864f0f561c24015816901de00843f987d91016208426a87b10f0e24d40138d8d046e182c0d585850c8a2702010c0fd01ca0082015c61900ea0c640494027812a009c0498d8d10161f6418c8a0d00c618640ba84d502ce0a6a013c07501fe009a012c001001e000c581801b8c9e1ea4495850f0cee1814128400f80020aa40018b030c9e24b4007802500062c0c32780710f52262c00d80f1044a11e200dcc550c12031c41781e510e5003e012800316060004007803101e2193c3d887a90f0e24ac42a89f90a1200ac611801b04c500c6007802500062c0c49d81a6801f00940018b030002193c3d4892b001e03c400b8e2b0a1204ac061845f11e211f425083d114c1005e01585090241003e0018b030c9e1ea44958025011e003c2878117068e38ac30283330526005c68188d8804b000c01880011ab61ea44958071001e0d1c012810d01e207842a0402580e217ac0478c550c0a17142e1875d05360dac1da893d028a009409e803302b100c605c8003000217ac04a803101e2050430c40319606045c3028217106d000e000800304820a1c32580118f5224ac017400b8cd6054a001c00b0006047a005c00301960004002864f0f561ea4390892b1316002c00880a702b6052a008c50f019a286c593400b800a167c00580a719e5002e2f5850f18aa033430285c3157e0f6c49e80b3097100162f580370171000e001800b0022) (ReplayFast.packedGroup 5 0x760f980008007136c36b844510a6208c3fa86b30005002641c805b0011006e0c28c0e802b212c460844f0921004e00582b30c9a07243d5401180020b940cb83f700f6255c0f9400d850a0002004c007174207345cf40078532000603e8005000e002c40680010196003400080cb003e001c005880d0c9e1eac0148953126a00441598a930b9a002400d8361121e008c54b8d1910ca1884009400985662a4c2e68837056623641498009045a0ecc1b5819b028d000600f800b101a001c0108001001b193c3d589530d9a0acc1c687b30ede1ea44c580290e42004426d8a93152e00342e685e5003a272436d80148043002c0e28006803f002c4068007015e0084065801f004202bc00580238196193c3d58953101a1b34159838d0f661dbc3d488cb0052001c5498a970bca1acc0118249161a21540f888368047136c22288b7006a151c06d81251a86208a010c007001620341b381c5004206840e081931a1e33dc0fa8e7a8043001c00581c5015e203400fc2b30c9e1eac4a9838d0f661dbc3d4898b00521c8400884db07862a4c2e6800d152e009c00ec873001220ea006c38d09b60f0c5498a97088a179400f89c90e8e1b6c012801510b9001e002880d0042003400e82bf0022002c15980070ffe1f9402c81050f56210449a8d19016a218a003c00d003a008400582b309b619cc15f80110c9a003c50e89c70f561ec43d487b30bce1744193831f0e421e1c465876f088a007c34f86b50d661d1c37081fd004a001c0118a8901a2026c22d802b0d350086005880d0566073c006801d057e00442b084db0042193c3d587b10f521ecc4a987090e4200a43c3898b0ede2ae43668a93152e11142f286b9003e1a7c35a86b30de21d1c370801510e2209c0fe8a8901a2116c0c383e1025a0a82010c853003a11fc00582b309b6203400682bf0c9a003c50e89c70f621ea43d985e7064e1e1c465876f088a1acc4e4873b0041007600e880d001a00061468000803b002c146880d0566136c00e400790421fcc048800680570f8445b84bf007e234a011c0b51049001e003864d0f52232c3d887870f5620843f980d10d72007c0d586830e561cfc15a812f0e520d642c4802d078d0036002800b101a0acc00680cb015e136c32787ab0f621ea43d989530f0e232c4c5876f071a2a4c1e185e5003e1acc4e4873f00462134013c50b01b62f1a012c64f0f561c8449a844f19da119c096839107c1008e23f844510a600860fe88230402026c0d886bc803b271441b400d901a0a340068004800300044d4401b803620e43ec844f140500060008154803700047104019800220ca00bc0010fd5)) (q (ReplayFast.packedGroup 3 0x2c159800709b6003c32587ab126a254c33283191a4e014c5cf884a800f0004006800f02d6090c00880030026001c00582b30c96002416887da801f0014007864a802b1fd41678822802700641688016800f1f94168882c8007001400380030026193c3d5895300160acc08885cd083a00540398000802b2a5c42a400f8f56254c11182b3001500263d5878b12a620bc3428a2f0aaa2bc425a8b0a8007001432687ab12a6002c159801b15261ecc3b787a9119624d4491800d046600240078003000219343d5895300160acc00d8a93002617340cb80148037000432687ab12a6004c00582b31526173400e805f0035) (ReplayFast.packedGroup 0 0x7d00020a1c0028003001a0052002c0050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460671 : (runProg 6 (evenMask 217) (s2460671,get4 s2460671 0) p2460671).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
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
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h36 h44 h48 h52 h56 h58 h59 h61 h96 h100 h105 h112 h113 h122 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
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
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R (R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123) u125 125)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3915 u36 36) u100 100)
  have u66 := (R (R Z3916 u36 36) u100 100)
  have u3 := (R (R Z3955 u36 36) u100 100)
  have u67 := (R (R Z3956 u36 36) u100 100)
  have u8 := (R (R Z3991 u36 36) u100 100)
  have u72 := (R (R Z3992 u36 36) u100 100)
  have u25 := (R u89 Z1216 89)
  have good : Claims4 f s2460671 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4043,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1004,(R u6 Z1915 6),Z2804⟩,⟨⟨(R Z471 u66 66),Z4137,(R Z471 u66 66),(R Z471 u66 66)⟩,(R u96 Z1200 96),Z2181,(R u128 Z3246 128)⟩,⟨(R u6 Z647 6),(R (R Z1450 u25 25) u61 61),Z2372,Z3545⟩,⟨Z860,(R u128 (R u96 Z1628 96) 128),Z2606,Z3784⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4063,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1057,(R u7 Z1965 7),Z2843⟩,⟨⟨Z510,Z4166,Z510,Z510⟩,(R (R Z1293 u25 25) u58 58),(R (R Z2222 u105 105) u123 123),Z3328⟩,⟨(R u7 Z688 7),Z1490,Z2398,Z3596⟩,⟨(R Z896 u66 66),(R (R Z1687 u105 105) u113 113),Z2682,Z3835⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4084,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1100 70),Z2005,(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨Z562,(R u89 Z1362 89),(R Z2302 u61 61),Z3385⟩,⟨(R u71 Z727 71),(R u96 Z1523 96),(R u48 Z2439 48),Z3661⟩,⟨Z933,Z1746,Z2742,Z3877⟩⟩,⟨⟨⟨Z434,Z4116,Z434,Z434⟩,(R u71 Z1144 71),Z2117,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z610,Z1409,Z2335,Z3446⟩,⟨(R u1 Z802 1),(R u96 Z1564 96),Z2541,Z3737⟩,⟨Z978,(R Z1875 u5 5),(R u56 Z2765 56),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4048,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1027 u5 5),(R u6 Z1923 6),(R u56 Z2808 56)⟩,⟨⟨Z478,Z4148,Z478,Z478⟩,(R u121 (R u89 Z1251 89) 121),(R Z2192 u44 44),(R u128 Z3291 128)⟩,⟨Z656,(R u89 Z1455 89),Z2382,Z3564⟩,⟨Z872,(R u96 Z1634 96),(R (R Z2619 u52 52) u59 59),Z3801⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4068,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1069 6),(R u7 Z1973 7),Z2847⟩,⟨(R Z522 u67 67),Z1312,Z2265,Z3337⟩,⟨(R u7 Z697 7),(R Z1502 u32 32),Z2420,Z3610⟩,⟨Z905,Z1710,(R (R Z2698 u100 100) u120 120),Z3858⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4089,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1110,(R (R (R (R Z2062 u72 72) u100 100) u112 112) u120 120),Z3052⟩,⟨Z568,Z1377,Z2317,Z3403⟩,⟨Z735,Z1545,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3699⟩,⟨(R Z945 u67 67),(R (R Z1769 u3 3) u36 36),(R (R Z2751 u113 113) u125 125),Z3881⟩⟩,⟨⟨⟨Z448,Z4121,Z448,Z448⟩,(R u71 Z1152 71),(R (R Z2140 u44 44) u58 58),(R (R Z3184 u58 58) u64 64)⟩,⟨Z619,(R u96 Z1414 96),(R u48 Z2340 48),Z3472⟩,⟨(R u65 Z821 65),(R u96 Z1569 96),(R (R Z2563 u52 52) u58 58),Z3758⟩,⟨Z986,Z1884,Z2778,Z4029⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z4053,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,Z1039,(R u70 Z1940 70),(R u56 Z2814 56)⟩,⟨⟨Z490,Z4153,Z490,Z490⟩,(R u121 (R u89 Z1258 89) 121),Z2201,(R u128 (R (R Z3311 u112 112) u120 120) 128)⟩,⟨(R u70 Z668 70),(R u89 Z1466 89),(R u48 Z2386 48),Z3570⟩,⟨Z880,(R u1 Z1649 1),Z2630,Z3816⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4074,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1076 6),(R u7 Z1978 7),(R Z2854 u120 120)⟩,⟨Z528,(R (R Z1344 u25 25) u59 59),(R (R Z2275 u100 100) u112 112),Z3372⟩,⟨(R u7 Z704 7),(R u96 Z1510 96),Z2425,Z3632⟩,⟨Z916,Z1725,Z2713,Z3862⟩⟩,⟨⟨⟨(R u89 (R u65 Z411 65) 89),(R (R Z4106 u36 36) u100 100),(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,(R u7 Z1122 7),(R u57 Z2072 57),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨Z577,Z1385,(R (R Z2327 u105 105) u125 125),Z3424⟩,⟨(R (R Z760 u8 8) u32 32),Z1550,(R u57 Z2496 57),Z3713⟩,⟨Z952,Z1789,(R u56 Z2755 56),Z3885⟩⟩,⟨⟨⟨Z454,Z4126,Z454,Z454⟩,Z1158,Z2154,(R (R Z3209 u122 122) u125 125)⟩,⟨(R Z628 u69 69),(R u96 Z1418 96),(R u48 Z2345 48),Z3495⟩,⟨(R u89 (R u65 Z832 65) 89),Z1578,Z2580,Z3763⟩,⟨Z992,Z1892,Z2787,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4058,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1051 u69 69),(R u70 Z1951 70),Z2820⟩,⟨⟨(R Z500 u3 3),Z4159,(R Z500 u3 3),(R Z500 u3 3)⟩,Z1269,(R (R Z2217 u105 105) u123 123),Z3320⟩,⟨(R u70 Z677 70),Z1481,(R u48 Z2390 48),Z3589⟩,⟨Z889,(R u1 Z1656 1),(R (R Z2644 u113 113) u123 123),Z3828⟩⟩,⟨⟨⟨Z368,Z4079,Z368,Z368⟩,(R u70 Z1091 70),(R u71 Z2000 71),(R u56 Z2862 56)⟩,⟨Z554,(R u89 Z1350 89),(R Z2297 u61 61),Z3378⟩,⟨(R u71 Z720 71),(R u96 Z1518 96),(R Z2431 u112 112),Z3642⟩,⟨Z925,(R (R Z1742 u66 66) u100 100),(R Z2726 u61 61),Z3873⟩⟩,⟨⟨⟨Z427,(R (R Z4111 u36 36) u100 100),Z427,Z427⟩,(R u7 Z1129 7),(R u57 Z2080 57),(R u128 Z3097 128)⟩,⟨Z590,Z1395,(R u48 Z2331 48),Z3437⟩,⟨(R (R Z787 u72 72) u112 112),(R Z1558 u32 32),(R u57 Z2503 57),Z3719⟩,⟨(R Z973 u52 52),(R (R Z1797 u67 67) u100 100),Z2759,Z4018⟩⟩,⟨⟨⟨Z463,Z4131,Z463,Z463⟩,(R (R Z1184 u8 8) u32 32),(R (R Z2166 u105 105) u122 122),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u6 Z638 6),Z1425,Z2361,Z3519⟩,⟨Z849,(R u128 (R u96 Z1620 96) 128),(R (R Z2589 u113 113) u122 122),Z3776⟩,⟨Z999,(R Z1902 u69 69),(R Z2800 u120 120),Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4045,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1009,(R u6 Z1918 6),(R Z2805 u120 120)⟩,⟨⟨(R Z472 u66 66),Z4138,(R Z472 u66 66),(R Z472 u66 66)⟩,(R (R Z1212 u72 72) u120 120),Z2185,(R u128 Z3247 128)⟩,⟨(R u6 Z650 6),(R (R Z1451 u25 25) u61 61),Z2374,Z3546⟩,⟨Z863,(R u128 (R u96 Z1631 96) 128),(R (R Z2615 u52 52) u59 59),Z3786⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z4065 u36 36) u100 100),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1063 6),(R u7 Z1967 7),Z2844⟩,⟨⟨Z516,Z4167,Z516,Z516⟩,(R (R Z1294 u25 25) u58 58),Z2252,Z3331⟩,⟨(R u7 Z691 7),Z1491,Z2399,Z3598⟩,⟨Z898,Z1693,Z2688,Z3837⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4085,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1102 70),(R u48 Z2013 48),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨Z563,Z1365,Z2304,Z3386⟩,⟨(R u71 Z729 71),Z1525,(R u48 Z2444 48),Z3663⟩,⟨Z937,Z1760,(R (R Z2747 u113 113) u125 125),Z3878⟩⟩,⟨⟨⟨Z437,Z4117,Z437,Z437⟩,(R u71 Z1146 71),Z2124,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z612,Z1410,Z2336,Z3454⟩,⟨(R u1 Z804 1),(R u96 Z1565 96),Z2547,Z3739⟩,⟨Z981,Z1879,(R u56 Z2766 56),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4049,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1032,(R u6 Z1924 6),(R u56 Z2811 56)⟩,⟨⟨Z480,Z4150,Z480,Z480⟩,(R u121 (R u89 Z1252 89) 121),(R (R Z2193 u44 44) u59 59),(R u128 (R u96 Z3294 96) 128)⟩,⟨(R u70 Z661 70),(R u89 Z1459 89),(R u48 Z2383 48),Z3566⟩,⟨Z873,Z1640,(R Z2620 u59 59),Z3803⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4070,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1071 6),(R u7 Z1974 7),Z2849⟩,⟨(R Z524 u67 67),(R Z1321 u122 122),(R (R Z2270 u100 100) u112 112),Z3339⟩,⟨(R u7 Z700 7),(R Z1505 u32 32),Z2421,Z3611⟩,⟨Z907,(R (R Z1715 u2 2) u36 36),(R (R Z2699 u100 100) u120 120),Z3859⟩⟩,⟨⟨⟨(R u89 (R u65 Z402 65) 89),(R (R Z4102 u36 36) u100 100),(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,(R u7 Z1116 7),(R (R (R (R Z2063 u72 72) u100 100) u112 112) u120 120),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨Z569,Z1378,(R (R Z2323 u105 105) u125 125),Z3413⟩,⟨Z739,Z1546,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3707⟩,⟨(R Z947 u67 67),Z1783,(R (R Z2752 u113 113) u125 125),Z3882⟩⟩,⟨⟨⟨Z450,Z4122,Z450,Z450⟩,(R u71 Z1153 71),(R (R Z2141 u44 44) u58 58),(R u128 Z3198 128)⟩,⟨Z622,Z1415,(R u48 Z2341 48),Z3479⟩,⟨(R u65 Z824 65),(R u96 Z1570 96),(R (R Z2565 u52 52) u58 58),Z3759⟩,⟨Z987,Z1886,Z2784,Z4030⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z4054,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,Z1043,(R u70 Z1941 70),(R u56 Z2815 56)⟩,⟨⟨Z493,Z4155,Z493,Z493⟩,(R u121 (R u89 Z1260 89) 121),Z2203,Z3317⟩,⟨(R u70 Z670 70),Z1468,(R u48 Z2387 48),Z3572⟩,⟨Z882,(R u1 Z1650 1),Z2639,Z3823⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4075,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1077 6),(R u71 Z1993 71),(R Z2855 u120 120)⟩,⟨Z538,(R (R Z1345 u25 25) u59 59),Z2276,Z3373⟩,⟨(R u7 Z706 7),(R u96 Z1511 96),Z2427,Z3633⟩,⟨(R Z919 u3 3),Z1727,(R Z2721 u61 61),Z3863⟩⟩,⟨⟨⟨Z421,(R (R Z4107 u36 36) u100 100),Z421,Z421⟩,(R u7 Z1124 7),(R u57 Z2074 57),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨Z578,Z1389,(R (R Z2328 u105 105) u125 125),Z3425⟩,⟨(R u96 Z768 96),Z1552,(R u57 Z2497 57),Z3715⟩,⟨Z953,(R (R Z1794 u67 67) u100 100),(R u56 Z2756 56),Z4015⟩⟩,⟨⟨⟨Z457,Z4127,Z457,Z457⟩,Z1163,Z2158,Z3211⟩,⟨(R Z632 u69 69),(R u96 Z1419 96),Z2346,Z3501⟩,⟨(R u89 (R u65 Z835 65) 89),Z1579,Z2583,Z3767⟩,⟨Z993,Z1895,Z2788,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4060,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1053 u69 69),Z1952,Z2821⟩,⟨⟨Z504,Z4160,Z504,Z504⟩,Z1286,(R Z2218 u105 105),Z3321⟩,⟨(R u70 Z679 70),Z1486,(R u48 Z2392 48),Z3591⟩,⟨(R Z892 u66 66),(R u65 Z1670 65),(R (R Z2646 u113 113) u123 123),Z3829⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4080,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1093 70),(R u71 Z2002 71),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨Z556,(R u89 Z1351 89),(R Z2299 u61 61),Z3380⟩,⟨(R u71 Z721 71),(R u96 Z1519 96),(R Z2432 u112 112),Z3644⟩,⟨Z928,(R (R Z1743 u66 66) u100 100),Z2729,Z3874⟩⟩,⟨⟨⟨Z428,(R (R Z4112 u36 36) u100 100),Z428,Z428⟩,(R u7 Z1130 7),(R u57 Z2081 57),Z3098⟩,⟨Z599,(R u96 Z1406 96),(R u48 Z2332 48),Z3441⟩,⟨Z792,(R Z1559 u32 32),(R u57 Z2505 57),Z3721⟩,⟨(R Z975 u52 52),Z1852,Z2760,(R (R Z4020 u36 36) u100 100)⟩⟩,⟨⟨⟨Z466,Z4133,Z466,Z466⟩,Z1190,(R (R Z2167 u105 105) u122 122),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u6 Z641 6),Z1428,Z2362,Z3521⟩,⟨Z854,(R u128 (R u96 Z1622 96) 128),(R (R Z2591 u113 113) u122 122),Z3778⟩,⟨Z1001,Z1905,(R Z2801 u120 120),Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4046,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1013,(R u6 Z1920 6),Z2806⟩,⟨⟨Z474,Z4139,Z474,Z474⟩,(R u121 (R u89 Z1246 89) 121),Z2188,Z3257⟩,⟨(R u6 Z651 6),(R (R Z1453 u25 25) u61 61),(R Z2379 u112 112),Z3550⟩,⟨(R Z866 u2 2),(R u128 (R u96 Z1632 96) 128),(R (R Z2616 u52 52) u59 59),Z3787⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4066,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1065 6),(R u7 Z1968 7),Z2845⟩,⟨Z519,(R u89 Z1297 89),Z2253,Z3333⟩,⟨(R u7 Z694 7),Z1499,Z2401,Z3602⟩,⟨Z900,Z1698,(R (R Z2694 u100 100) u120 120),Z3840⟩⟩,⟨⟨⟨(R Z391 u25 25),Z4087,(R Z391 u25 25),(R Z391 u25 25)⟩,(R u70 Z1103 70),(R u56 (R u48 Z2019 48) 56),(R u57 Z2926 57)⟩,⟨Z564,(R Z1373 u123 123),Z2306,Z3388⟩,⟨(R u71 Z730 71),Z1526,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3668⟩,⟨Z939,Z1763,(R (R Z2748 u113 113) u125 125),Z3879⟩⟩,⟨⟨⟨Z440,Z4118,Z440,Z440⟩,(R u71 Z1148 71),Z2126,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z613,(R u96 Z1412 96),Z2337,Z3469⟩,⟨(R u1 Z811 1),(R u96 Z1566 96),Z2548,Z3741⟩,⟨Z983,Z1880,(R u56 Z2767 56),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4051 u36 36) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1034,(R u6 Z1925 6),(R u56 Z2812 56)⟩,⟨⟨Z481,Z4151,Z481,Z481⟩,(R u121 (R u89 Z1255 89) 121),(R (R Z2194 u44 44) u59 59),(R u128 (R u96 Z3297 96) 128)⟩,⟨(R u70 Z664 70),(R u89 Z1460 89),(R u48 Z2384 48),Z3568⟩,⟨Z875,(R u1 Z1644 1),Z2626,Z3805⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4071,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1073 6),(R u7 Z1976 7),Z2850⟩,⟨(R Z526 u67 67),Z1322,(R (R Z2271 u100 100) u112 112),Z3341⟩,⟨(R u7 Z701 7),(R u96 Z1508 96),Z2422,Z3613⟩,⟨Z911,(R (R Z1716 u2 2) u36 36),Z2700,Z3860⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R Z4103 u36 36) u100 100),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1118 7),(R u57 Z2067 57),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨Z574,Z1379,(R (R Z2325 u105 105) u125 125),Z3415⟩,⟨(R u48 Z746 48),Z1547,(R u57 Z2490 57),Z3708⟩,⟨(R Z950 u67 67),Z1784,Z2753,Z3883⟩⟩,⟨⟨⟨Z451,Z4123,Z451,Z451⟩,(R u71 Z1155 71),(R Z2142 u58 58),(R u128 Z3199 128)⟩,⟨Z625,Z1416,(R u48 Z2342 48),Z3489⟩,⟨(R u89 (R u65 Z826 65) 89),Z1575,(R (R Z2567 u52 52) u58 58),Z3760⟩,⟨Z989,Z1889,Z2785,Z4031⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z4056,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,Z1045,(R u70 Z1949 70),Z2817⟩,⟨⟨(R Z495 u3 3),Z4156,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u121 (R u89 Z1261 89) 121),Z2205,Z3318⟩,⟨(R u70 Z674 70),(R u89 Z1471 89),(R u48 Z2388 48),Z3574⟩,⟨Z884,(R u1 Z1653 1),(R (R Z2641 u113 113) u123 123),Z3826⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4076,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1086 70),(R u71 Z1997 71),(R Z2856 u120 120)⟩,⟨(R Z550 u44 44),(R (R Z1346 u25 25) u59 59),Z2281,Z3375⟩,⟨(R u71 Z714 71),Z1516,(R Z2429 u112 112),Z3635⟩,⟨(R Z921 u3 3),Z1736,(R Z2722 u61 61),Z3866⟩⟩,⟨⟨⟨Z424,(R (R Z4108 u36 36) u100 100),Z424,Z424⟩,(R u7 Z1126 7),(R u57 Z2076 57),(R u128 Z3095 128)⟩,⟨Z579,Z1390,Z2329,Z3427⟩,⟨(R u96 Z771 96),Z1553,(R u57 Z2499 57),Z3716⟩,⟨Z962,(R (R Z1795 u67 67) u100 100),(R u56 Z2757 56),Z4016⟩⟩,⟨⟨⟨Z459,Z4129,Z459,Z459⟩,(R u56 Z1170 56),Z2161,Z3231⟩,⟨Z633,(R u96 Z1420 96),Z2348,Z3512⟩,⟨Z845,Z1586,Z2586,Z3773⟩,⟨Z996,(R Z1900 u69 69),Z2796,(R (R Z4036 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4061,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1055 u69 69),Z1958,Z2823⟩,⟨⟨Z506,Z4161,Z506,Z506⟩,(R (R Z1291 u25 25) u58 58),(R (R Z2219 u105 105) u123 123),Z3323⟩,⟨Z682,Z1487,Z2394,Z3593⟩,⟨(R Z894 u66 66),(R u65 Z1673 65),Z2675,Z3830⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4081,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1095 70),(R u71 Z2003 71),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨Z557,(R u89 Z1359 89),(R Z2300 u61 61),Z3382⟩,⟨(R u71 Z723 71),(R u96 Z1520 96),(R Z2433 u112 112),Z3645⟩,⟨Z929,(R Z1744 u66 66),Z2730,Z3875⟩⟩,⟨⟨⟨Z431,Z4113,Z431,Z431⟩,(R u71 Z1139 71),(R u57 Z2083 57),(R (R Z3102 u122 122) u123 123)⟩,⟨(R Z601 u5 5),(R u96 Z1407 96),(R u48 Z2333 48),Z3443⟩,⟨(R u1 Z795 1),(R u96 Z1562 96),(R u57 Z2506 57),Z3733⟩,⟨(R Z976 u52 52),Z1858,Z2761,Z4021⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4134,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u96 Z1191 96),(R (R Z2168 u105 105) u122 122),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u6 Z642 6),Z1430,Z2363,Z3522⟩,⟨Z856,(R u128 (R u96 Z1623 96) 128),(R (R Z2592 u113 113) u122 122),Z3780⟩,⟨Z1002,(R u6 Z1909 6),(R Z2802 u120 120),Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4047,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1025 u5 5),(R u6 Z1921 6),(R u56 Z2807 56)⟩,⟨⟨Z477,Z4147,Z477,Z477⟩,(R u121 (R u89 Z1249 89) 121),(R (R Z2191 u44 44) u59 59),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u6 Z653 6),(R (R Z1454 u25 25) u61 61),(R Z2381 u112 112),Z3563⟩,⟨(R Z868 u2 2),(R u128 (R u96 Z1633 96) 128),(R (R Z2618 u52 52) u59 59),Z3789⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4067,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u6 Z1067 6),(R u7 Z1971 7),Z2846⟩,⟨(R Z521 u67 67),(R u89 Z1303 89),Z2259,Z3335⟩,⟨(R u7 Z695 7),Z1500,Z2419,Z3606⟩,⟨Z902,Z1701,(R (R Z2696 u100 100) u120 120),Z3854⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4088,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1105,(R u56 (R u48 Z2025 48) 56),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61)⟩,⟨Z566,Z1375,Z2311,Z3390⟩,⟨(R u71 Z732 71),Z1534,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3670⟩,⟨Z942,(R (R Z1768 u3 3) u36 36),(R Z2750 u125 125),Z3880⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4120,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u71 Z1150 71),(R (R Z2138 u44 44) u58 58),(R (R Z3182 u61 61) u64 64)⟩,⟨Z616,(R u96 Z1413 96),Z2339,Z3470⟩,⟨(R Z814 u25 25),(R u96 Z1567 96),(R (R Z2562 u52 52) u58 58),Z3756⟩,⟨Z984,Z1883,(R u56 Z2768 56),Z4027⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4052,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1037,(R u70 Z1938 70),(R u56 Z2813 56)⟩,⟨⟨Z484,Z4152,Z484,Z484⟩,(R u121 (R u89 Z1257 89) 121),(R (R Z2195 u44 44) u59 59),(R u128 (R u96 Z3303 96) 128)⟩,⟨(R u70 Z667 70),(R u89 Z1465 89),(R u48 Z2385 48),Z3569⟩,⟨Z878,(R u1 Z1647 1),Z2627,Z3806⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4072,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u6 Z1074 6),(R u7 Z1977 7),(R Z2853 u120 120)⟩,⟨Z527,Z1327,(R (R Z2274 u100 100) u112 112),Z3351⟩,⟨(R u7 Z703 7),(R u96 Z1509 96),Z2424,Z3620⟩,⟨Z913,Z1724,Z2707,Z3861⟩⟩,⟨⟨⟨(R u89 (R u65 Z408 65) 89),(R (R Z4104 u36 36) u100 100),(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,(R u7 Z1120 7),(R u57 Z2070 57),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨Z576,Z1384,(R Z2326 u125 125),Z3417⟩,⟨(R u48 Z752 48),Z1549,(R u57 Z2493 57),Z3710⟩,⟨Z951,Z1786,(R u56 Z2754 56),Z3884⟩⟩,⟨⟨⟨Z453,Z4125,Z453,Z453⟩,(R u71 Z1156 71),(R (R Z2143 u44 44) u58 58),(R u128 Z3200 128)⟩,⟨(R Z627 u69 69),Z1417,(R u48 Z2343 48),Z3491⟩,⟨(R u65 Z830 65),Z1576,Z2579,Z3762⟩,⟨Z990,Z1890,Z2786,Z4032⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z4057,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,Z1048,(R u70 Z1950 70),Z2819⟩,⟨⟨(R Z496 u3 3),Z4157,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u89 Z1263 89),Z2214,Z3319⟩,⟨(R u70 Z676 70),(R Z1478 u125 125),(R u48 Z2389 48),Z3575⟩,⟨Z886,(R u1 Z1655 1),(R (R Z2642 u113 113) u123 123),Z3827⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z4078 u36 36) u100 100),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1089 70),(R u71 Z1999 71),(R Z2857 u120 120)⟩,⟨(R Z551 u44 44),(R (R Z1348 u25 25) u59 59),Z2283,Z3376⟩,⟨(R u71 Z717 71),Z1517,(R Z2430 u112 112),Z3641⟩,⟨(R Z924 u3 3),(R (R Z1741 u66 66) u100 100),(R Z2724 u61 61),Z3868⟩⟩,⟨⟨⟨Z425,(R (R Z4110 u36 36) u100 100),Z425,Z425⟩,(R u7 Z1127 7),(R u57 Z2078 57),(R u128 Z3096 128)⟩,⟨Z580,Z1391,(R u48 Z2330 48),Z3433⟩,⟨(R u96 Z777 96),(R Z1555 u32 32),(R u57 Z2502 57),Z3718⟩,⟨Z963,(R (R Z1796 u67 67) u100 100),Z2758,Z4017⟩⟩,⟨⟨⟨Z460,Z4130,Z460,Z460⟩,(R u56 Z1176 56),(R (R Z2164 u105 105) u122 122),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u6 Z635 6),Z1421,Z2360,Z3517⟩,⟨Z847,(R u128 (R u96 Z1617 96) 128),(R (R Z2588 u113 113) u122 122),Z3775⟩,⟨Z998,(R Z1901 u69 69),Z2797,Z4037⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4062,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R Z1056 u69 69),(R u7 Z1962 7),Z2824⟩,⟨⟨Z507,Z4165,Z507,Z507⟩,(R (R Z1292 u25 25) u58 58),(R (R Z2220 u105 105) u123 123),Z3327⟩,⟨Z686,Z1488,Z2396,Z3595⟩,⟨(R Z895 u66 66),(R u65 Z1679 65),Z2677,Z3833⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4083,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1099 70),(R u71 Z2004 71),(R (R u56 Z2883 56) u64 64)⟩,⟨Z560,(R u89 Z1360 89),(R Z2301 u61 61),Z3384⟩,⟨(R u71 Z726 71),(R u96 Z1522 96),(R u48 Z2437 48),Z3651⟩,⟨Z931,(R (R Z1745 u66 66) u100 100),Z2736,Z3876⟩⟩,⟨⟨⟨Z433,Z4114,Z433,Z433⟩,(R u71 Z1142 71),Z2086,Z3158⟩,⟨(R Z602 u5 5),(R u96 Z1408 96),Z2334,Z3445⟩,⟨(R u1 Z798 1),(R u96 Z1563 96),Z2511,Z3735⟩,⟨(R Z977 u52 52),(R Z1874 u5 5),(R u56 Z2764 56),Z4022⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4135,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u96 Z1194 96),Z2170,(R u128 Z3245 128)⟩,⟨(R u6 Z644 6),Z1431,Z2365,Z3524⟩,⟨Z858,(R u128 (R u96 Z1626 96) 128),Z2594,Z3782⟩,⟨Z1003,(R u6 Z1912 6),(R Z2803 u120 120),Z4042⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460671 ok2460671)
