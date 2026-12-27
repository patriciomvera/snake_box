import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 69826371108926) (lf 286725) (lf 286725)) (node (lf 2066251531580122365960) (lf 125356808634426) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 17114325151) (lf 139103053766861)) (node (node (lf 1812127763) (lf 3211559) (lf 1812127763) (lf 1812127763)) (lf 7449468971) (lf 127008023109831) (lf 59930162274341)) (node (node (lf 119307817394325) (lf 3219847) (lf 119307817394325) (lf 119307817394325)) (lf 103915996881045) (lf 1695823) (lf 9150634525732254580904)) (node (node (lf 14966579351) (lf 16643981329) (lf 14966579351) (lf 14966579351)) (lf 34638710399019) (lf 51682885648454) (lf 69826438324303))) (node (node (node (lf 79791760605864921497911300) (lf 3187075) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104984289417) (lf 139651399532616) (lf 128104984289417) (lf 128104984289417)) (lf 1548449) (lf 6376054815)) (node (node (lf 83418980732527781374738436) (lf 3178813) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1369121227842879504) (lf 114912455614601) (lf 1044961022799544484)) (node (node (lf 120409073885339) (lf 1966085) (lf 120409073885339) (lf 120409073885339)) (lf 279253966913847318) (lf 16040714443) (lf 495454789460115498)) (node (node (lf 3422871587) (lf 128653061865496) (lf 3422871587) (lf 3422871587)) (lf 855787295844155546) (lf 136903762043081) (lf 131407411994799))) (node (node (node (lf 1679517) (lf 3260685) (lf 1679517) (lf 1679517)) (node (lf 129205167038635) (lf 138552827412566) (lf 129205167038635) (lf 129205167038635)) (lf 55531042086981) (lf 1144036915530088654)) (node (node (lf 47830836371475) (lf 3260743) (lf 47830836371475) (lf 47830836371475)) (lf 3557187603) (lf 120410416455883) (lf 128108608413863)) (node (node (lf 6241624093) (lf 15435874311) (lf 6241624093) (lf 6241624093)) (lf 31339772715033) (lf 1080978823360086160) (lf 68726792478765)) (node (node (lf 99517413531813) (lf 136350717116456) (lf 99517413531813) (lf 99517413531813)) (lf 16980091067) (lf 423388948615282714) (lf 16175177937))) (node (node (node (lf 1695903) (lf 3277079) (lf 1695903) (lf 1695903)) (node (lf 11879686315) (lf 16108011622) (lf 11879686315) (lf 11879686315)) (lf 47834058006599) (lf 7181475939)) (node (node (lf 13745439023113) (lf 3318163) (lf 13745439023113) (lf 13745439023113)) (lf 29140480991253) (lf 6241787981) (lf 136904835915977)) (node (node (lf 4228128799) (lf 13422362641) (lf 4228128799) (lf 4228128799)) (lf 101717107875993) (lf 50583239688212) (lf 132507057823949)) (node (node (lf 56628003266595) (lf 102266795671606) (lf 56628003266595) (lf 56628003266595)) (lf 34638576148511) (lf 8389369947) (lf 136904768684216)))) (node (node (node (node (lf 73733) (lf 140203706269886) (lf 73733) (lf 73733)) (node (lf 252227970163572744) (lf 136351925076026) (lf 252227970163572744) (lf 252227970163572744)) (lf 140200551866543) (lf 1135028616763703500)) (node (node (lf 5570256915) (lf 3195179) (lf 5570256915) (lf 5570256915)) (lf 11879702699) (lf 40136939708425) (lf 486444291670442020)) (node (node (lf 7969822190145161576596) (lf 10200743941) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 846776247694688404) (lf 5302214727) (lf 61030211084387)) (node (node (lf 2214846489) (lf 17046683665) (lf 2214846489) (lf 2214846489)) (lf 279256166205636650) (lf 122610110881991) (lf 13503516619794991923246))) (node (node (node (lf 109962438246537) (lf 3252619) (lf 109962438246537) (lf 109962438246537)) (node (lf 8560118005452542083208) (lf 126458065109076) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 855787295642878112) (lf 69825364451415)) (node (node (lf 117110136316053) (lf 3211583) (lf 117110136316053) (lf 117110136316053)) (lf 11879702697) (lf 128107668906181) (lf 61029808365639)) (node (node (lf 119859250954395) (lf 139271) (lf 119859250954395) (lf 119859250954395)) (lf 101717107859607) (lf 8781650092566125297862) (lf 130307900137643)) (node (node (lf 24741763391523) (lf 139648178307096) (lf 24741763391523) (lf 24741763391523)) (lf 33539064504365) (lf 119311307448473) (lf 140203773452463))) (node (node (node (lf 385041) (lf 3211535) (lf 385041) (lf 385041)) (node (lf 128655344107691) (lf 128657491050586) (lf 128655344107691) (lf 128655344107691)) (lf 13758963909) (lf 1144036915261587614)) (node (node (lf 84023517438318590189256710) (lf 3244363) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3959840803) (lf 129207314784459) (lf 1071984270166999206)) (node (node (lf 12684861595) (lf 16912449543) (lf 12684861595) (lf 12684861595)) (lf 66524279119913) (lf 5704933395) (lf 13429788191944845393964)) (node (node (lf 98967590600869) (lf 102266661453876) (lf 98967590600869) (lf 98967590600869)) (lf 139100906021037) (lf 122610379350219) (lf 16175145137))) (node (node (node (lf 139273) (lf 3277083) (lf 139273) (lf 139273)) (node (lf 11879686309) (lf 16108044394) (lf 11879686309) (lf 11879686309)) (lf 12027664488512367419398) (lf 7181459491)) (node (node (lf 252219172996694036) (lf 3195245) (lf 252219172996694036) (lf 252219172996694036)) (lf 270246767524986916) (lf 7315628109) (lf 132506789388489)) (node (node (lf 6375596059) (lf 14362001425) (lf 6375596059) (lf 6375596059)) (lf 12416622745) (lf 121510330671253) (lf 139104127590605)) (node (node (lf 88859811084653856798556166) (lf 119858981978166) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216672815) (lf 68725718605853) (lf 8389492796)))) (node (node (node (node (lf 73735) (lf 2089209) (lf 73735) (lf 73735)) (node (lf 128104447402149) (lf 117661166649416) (lf 128104447402149) (lf 128104447402149)) (lf 9371806279240076607646) (lf 1135028616360984732)) (node (node (lf 46730922074131) (lf 3211569) (lf 46730922074131) (lf 46730922074131)) (lf 11745452199) (lf 360328107062231048) (lf 128108474425509)) (node (node (lf 1269787) (lf 12482723845) (lf 1269787) (lf 1269787)) (lf 34638441930775) (lf 7449731143) (lf 59930565173291)) (node (node (lf 10805829785) (lf 100065759117336) (lf 10805829785) (lf 10805829785)) (lf 103916399648939) (lf 122060287959238) (lf 132507192090799))) (node (node (node (lf 368669) (lf 3326211) (lf 368669) (lf 368669)) (node (lf 58827831877675) (lf 138552693194836) (lf 58827831877675) (lf 58827831877675)) (lf 1663175) (lf 69825364418591)) (node (node (lf 116560313417877) (lf 3178821) (lf 116560313417877) (lf 116560313417877)) (lf 132503030833321) (lf 8560226109437932765320) (lf 60480052543526)) (node (node (lf 1946378261) (lf 12080021511) (lf 1946378261) (lf 1946378261)) (lf 855785096552530070) (lf 5436448841) (lf 1071986469458493610)) (node (node (lf 29140078370853) (lf 109962437656616) (lf 29140078370853) (lf 29140078370853)) (lf 68723570860061) (lf 977398781112287384) (lf 9372026984762365821102))) (node (node (node (lf 385055) (lf 3326223) (lf 385055) (lf 385055)) (node (lf 4094009387) (lf 139652607492186) (lf 4094009387) (lf 4094009387)) (lf 15369609413) (lf 6241787937)) (node (node (lf 118209782161559) (lf 3342673) (lf 118209782161559) (lf 118209782161559)) (lf 12550840499) (lf 15772377291) (lf 1071983720075411622)) (node (node (lf 14832378013) (lf 11274616849) (lf 14832378013) (lf 14832378013)) (lf 11511308765289750265880) (lf 12470404365078758055954) (lf 132507057873101)) (node (node (lf 1026919682631073957) (lf 119858847760436) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 16980091061) (lf 122060556427466) (lf 679987))) (node (node (node (lf 1187977) (lf 3277089) (lf 1187977) (lf 1187977)) (node (lf 15906349229) (lf 16644964472) (lf 15906349229) (lf 15906349229)) (lf 14430052551) (lf 1876195)) (node (node (lf 88520954929301) (lf 3162479) (lf 88520954929301) (lf 88520954929301)) (lf 270246767524872212) (lf 15906480331) (lf 128108474212521)) (node (node (lf 10805829787) (lf 15301640209) (lf 10805829787) (lf 10805829787)) (lf 136901614280857) (lf 118761551593620) (lf 8855504637150434525356)) (node (node (lf 127005875314855) (lf 16107618358) (lf 127005875314855) (lf 127005875314855)) (lf 12819325111) (lf 8389369933) (lf 16980484317)))) (node (node (node (node (lf 1122313) (lf 2072817) (lf 1122313) (lf 1122313)) (node (lf 128104447402121) (lf 128656283091016) (lf 128104447402121) (lf 128104447402121)) (lf 1564833) (lf 8523604059)) (node (node (lf 46731190542357) (lf 3178809) (lf 46731190542357) (lf 46731190542357)) (lf 16040452263) (lf 43985364615176) (lf 130307497435301)) (node (node (lf 10404224882845128286226) (lf 14630469637) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638307581975) (lf 14966989007) (lf 495455339820105802)) (node (node (lf 2885984291) (lf 117657945423896) (lf 2885984291) (lf 2885984291)) (lf 105015911211163) (lf 122060220711062) (lf 140203907735759))) (node (node (node (lf 1286289) (lf 3227913) (lf 1286289) (lf 1286289)) (node (lf 10994736874783114616866) (lf 126458199326806) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1613893) (lf 140202699612367)) (node (node (lf 30238650343447) (lf 3342661) (lf 30238650343447) (lf 30238650343447)) (lf 1466419) (lf 1663051) (lf 131407277777123)) (node (node (lf 4093911069) (lf 14227767303) (lf 4093911069) (lf 4093911069)) (lf 1515577) (lf 132505178595529) (lf 68726792478821)) (node (node (lf 88253503491431971867082756) (lf 125355600674856) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 11658900734477227884572) (lf 1794139) (lf 132507192107217))) (node (node (node (lf 1302673) (lf 3277077) (lf 1302673) (lf 1302673)) (node (lf 7315267629) (lf 136354743648356) (lf 7315267629) (lf 7315267629)) (lf 125908377215173) (lf 6308888608)) (node (node (lf 117659959230615) (lf 3277139) (lf 117659959230615) (lf 117659959230615)) (lf 31339638579237) (lf 5167996997) (lf 128108608659625)) (node (node (lf 8117414157133615939732) (lf 12214255633) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614297269) (lf 46734814781461) (lf 130307900350637)) (node (node (lf 30239724216359) (lf 16107601972) (lf 30239724216359) (lf 30239724216359)) (lf 139100905971869) (lf 122060489179290) (lf 2039929))) (node (node (node (lf 1543675923) (lf 3195173) (lf 1543675923) (lf 1543675923)) (node (lf 4228259887) (lf 139654620758136) (lf 4228259887) (lf 4228259887)) (lf 127008023060679) (lf 1876069)) (node (node (lf 88520954929289) (lf 3309935) (lf 88520954929289) (lf 88520954929289)) (lf 103915996995733) (lf 14832738501) (lf 136904835670185)) (node (node (lf 10671579287) (lf 15704342545) (lf 10671579287) (lf 10671579287)) (lf 136901614182553) (lf 52232641470535) (lf 1957999)) (node (node (lf 126456052383911) (lf 109963645616186) (lf 126456052383911) (lf 126456052383911)) (lf 12819292335) (lf 105181121517887267174711324) (lf 69826438225983))))) (node (node (node (node (node (lf 286727) (lf 17114718431) (lf 286727) (lf 286727)) (node (lf 252227970163589156) (lf 126456320278586) (lf 252227970163589156) (lf 252227970163589156)) (lf 105015911309487) (lf 139103053766813)) (node (node (lf 3422740499) (lf 3227943) (lf 3422740499) (lf 3422740499)) (lf 4228243495) (lf 1035945575865450695) (lf 59380406698052)) (node (node (lf 119309428007061) (lf 57349) (lf 119309428007061) (lf 119309428007061)) (lf 846777897163571364) (lf 5436465223) (lf 9150666052579047833768)) (node (node (lf 14966841503) (lf 16644186232) (lf 14966841503) (lf 14966841503)) (lf 34638710399003) (lf 51682885648406) (lf 69826438324271))) (node (node (node (lf 110512261243017) (lf 3195139) (lf 110512261243017) (lf 110512261243017)) (node (lf 6789194545579406164104) (lf 117661971955796) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1515697) (lf 8523604047)) (node (node (lf 83418980840616371454885892) (lf 3277117) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 97318524526761) (lf 128107668906183) (lf 1062975421309026468)) (node (node (lf 120409073901723) (lf 16643981317) (lf 120409073901723) (lf 120409073901723)) (lf 279253416822489110) (lf 14966972615) (lf 131407546245347)) (node (node (lf 6644129827) (lf 16107372568) (lf 6644129827) (lf 6644129827)) (lf 846779546229620890) (lf 119311441666201) (lf 140203773485263))) (node (node (node (lf 1679533) (lf 3293453) (lf 1679533) (lf 1679533)) (node (lf 129205167055019) (lf 139652339056726) (lf 129205167055019) (lf 129205167055019)) (lf 11953868503918762827780) (lf 1004422578034032798)) (node (node (lf 47832446984211) (lf 3342663) (lf 47832446984211) (lf 47832446984211)) (lf 3959873587) (lf 129206509478091) (lf 131407143526567)) (node (node (lf 3394471143134332141588) (lf 15704342535) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 66524279136297) (lf 1080978823225868432) (lf 68726792429645)) (node (node (lf 125905692598437) (lf 138549740404776) (lf 125905692598437) (lf 125905692598437)) (lf 103916399665325) (lf 423388948615217178) (lf 16175177905))) (node (node (node (lf 1695919) (lf 3162395) (lf 1695919) (lf 1695919)) (node (lf 11611234469) (lf 136354877866086) (lf 11611234469) (lf 11611234469)) (lf 56630151028807) (lf 6778806307)) (node (node (lf 18143619768329) (lf 3228003) (lf 18143619768329) (lf 18143619768329)) (lf 33538930286629) (lf 7315529805) (lf 136904835915945)) (node (node (lf 6375612447) (lf 13422960712) (lf 6375612447) (lf 6375612447)) (lf 136901614297257) (lf 121510599237829) (lf 132507057823917)) (node (node (lf 56628540137507) (lf 109963377180726) (lf 56628540137507) (lf 56628540137507)) (lf 69823216705591) (lf 6241869853) (lf 2072701)))) (node (node (node (node (lf 172037) (lf 17114833145) (lf 172037) (lf 172037)) (node (lf 97318121824421) (lf 138550948364346) (lf 97318121824421) (lf 97318121824421)) (lf 140200551866527) (lf 995415378645057692)) (node (node (lf 3025491222364862709779) (lf 3244331) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 11879702695) (lf 44535120453641) (lf 59380406452260)) (node (node (lf 7969822186296669536392) (lf 11274616837) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 846777897163456660) (lf 6375989323) (lf 61030211084363)) (node (node (lf 2214830105) (lf 17046839422) (lf 2214830105) (lf 2214830105)) (lf 279256166205636634) (lf 122610110881943) (lf 13503584176538449985582))) (node (node (node (lf 237585) (lf 3260675) (lf 237585) (lf 237585)) (node (lf 8560118009301034123400) (lf 128657088397396) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1630405) (lf 69825364451407)) (node (node (lf 117110136348821) (lf 3277119) (lf 117110136348821) (lf 117110136348821)) (lf 132503030849705) (lf 128107668971721) (lf 56631493189671)) (node (node (lf 119859250970779) (lf 1187847) (lf 119859250970779) (lf 119859250970779)) (lf 100617327796375) (lf 1712209) (lf 131407411765419)) (node (node (lf 29139809902627) (lf 98967321215016) (lf 29139809902627) (lf 29139809902627)) (lf 33539064504349) (lf 136903762026649) (lf 9372026984762366017742))) (node (node (node (lf 647185) (lf 3244303) (lf 647185) (lf 647185)) (node (lf 128655344124075) (lf 16107913306) (lf 128655344124075) (lf 128655344124075)) (lf 14295834821) (lf 6376104017)) (node (node (lf 84023517546408279781031942) (lf 3342667) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3959840787) (lf 14698537163) (lf 8781695141208057757862)) (node (node (lf 14832345243) (lf 17046683655) (lf 14832345243) (lf 14832345243)) (lf 66524279119897) (lf 6107619411) (lf 13429788191944442740780)) (node (node (lf 125355869667493) (lf 109963242962996) (lf 125355869667493) (lf 125355869667493)) (lf 139100906021021) (lf 122610379350171) (lf 8892402629997261095088))) (node (node (node (lf 270353) (lf 3178785) (lf 270353) (lf 270353)) (node (lf 15906250925) (lf 136355146301546) (lf 15906250925) (lf 15906250925)) (lf 12027736546106405347334) (lf 13060772241828668530722)) (node (node (lf 252215324504653832) (lf 3244397) (lf 252215324504653832) (lf 252215324504653832)) (lf 270246767524986900) (lf 14027432139) (lf 132506789388457)) (node (node (lf 4228112407) (lf 14362484822) (lf 4228112407) (lf 4228112407)) (lf 16711622837) (lf 120960776315076) (lf 139104127590573)) (node (node (lf 88859811120685952352403462) (lf 125356540198966) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823216672799) (lf 6241820749) (lf 8389361724)))) (node (node (node (node (lf 188423) (lf 2089201) (lf 188423) (lf 188423)) (node (lf 97318121824393) (lf 119860189937736) (lf 97318121824393) (lf 97318121824393)) (lf 1564861) (lf 1826911)) (node (node (lf 46731190509587) (lf 3244337) (lf 46731190509587) (lf 46731190509587)) (lf 12819226795) (lf 360328107062231048) (lf 130307766132933)) (node (node (lf 50031738724379) (lf 13422362629) (lf 50031738724379) (lf 50031738724379)) (lf 34638307680295) (lf 7449862223) (lf 59930564976683)) (node (node (lf 10805813401) (lf 102264782405656) (lf 10805813401) (lf 10805813401)) (lf 103916399648923) (lf 999917878962077846) (lf 140203907735783))) (node (node (node (lf 630813) (lf 3350935) (lf 630813) (lf 630813)) (node (lf 58827026554915) (lf 139652204838996) (lf 58827026554915) (lf 58827026554915)) (lf 1859783) (lf 122610245099727)) (node (node (lf 1237015) (lf 3195205) (lf 1237015) (lf 1237015)) (lf 16174686381) (lf 8560262138234951729288) (lf 56631426072614)) (node (node (lf 4093878299) (lf 12214255623) (lf 4093878299) (lf 4093878299)) (lf 828762948696850582) (lf 12396576851988690042896) (lf 1062978719843958954)) (node (node (lf 55528357437477) (lf 116559507521576) (lf 55528357437477) (lf 55528357437477)) (lf 68723570810925) (lf 1117012018962530456) (lf 9372026984762097385646))) (node (node (node (lf 647199) (lf 3178773) (lf 647199) (lf 647199)) (node (lf 7315234859) (lf 126459138850916) (lf 7315234859) (lf 7315234859)) (lf 15369674949) (lf 6308986960)) (node (node (lf 118209782210711) (lf 3162451) (lf 118209782210711) (lf 118209782210711)) (lf 12550856883) (lf 1053962173398221003) (lf 132506789404901)) (node (node (lf 12684861589) (lf 11275477032) (lf 12684861589) (lf 12684861589)) (lf 12416639157) (lf 1744981) (lf 132507057873069)) (node (node (lf 1368103) (lf 125356405981236) (lf 1368103) (lf 1368103)) (lf 16980091053) (lf 122060556427418) (lf 6577340466))) (node (node (node (lf 1319057) (lf 3293473) (lf 1319057) (lf 1319057)) (node (lf 8707709976289488486564) (lf 16913399932) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15503794375) (lf 15772475619)) (node (node (lf 84122774184073) (lf 3211631) (lf 84122774184073) (lf 84122774184073)) (lf 101716973740197) (lf 14027432133) (lf 136905372803273)) (node (node (lf 10805829783) (lf 15302008932) (lf 10805829783) (lf 10805829783)) (lf 12416524441) (lf 120960574849172) (lf 9298240007368015970476)) (node (node (lf 127005875364007) (lf 136351656640566) (lf 127005875364007) (lf 127005875364007)) (lf 12819325103) (lf 8389369885) (lf 16980353213)))) (node (node (node (node (lf 40134926082057) (lf 2040049) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121808009) (lf 16107765832) (lf 97318121808009) (lf 97318121808009)) (lf 1548473) (lf 6376087583)) (node (node (lf 46732801155093) (lf 3211577) (lf 46732801155093) (lf 46732801155093)) (lf 16040583343) (lf 114912455614661) (lf 1062977070778040516)) (node (node (lf 10404368998033204142098) (lf 15301640197) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 279253966913945638) (lf 16040730831) (lf 495455339820105770)) (node (node (lf 3422855203) (lf 119856968712216) (lf 3422855203) (lf 3422855203)) (lf 102816351084699) (lf 119311441764553) (lf 140203907735727))) (node (node (node (lf 1417361) (lf 3178765) (lf 1417361) (lf 1417361)) (node (lf 10994736881380318609451) (lf 128657222615126) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 46734412161093) (lf 140202699612319)) (node (node (lf 47830836387863) (lf 3162439) (lf 47830836387863) (lf 47830836387863)) (lf 3691421747) (lf 1486237360290627659) (lf 128108608643239)) (node (node (lf 6241394717) (lf 14362001415) (lf 6241394717) (lf 6241394717)) (lf 31339772813353) (lf 132505178579145) (lf 59930565189709)) (node (node (lf 88255274378863047984037892) (lf 126455112319016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12685107381) (lf 52233044189259) (lf 16175194345))) (node (node (node (lf 1433745) (lf 3162391) (lf 1433745) (lf 1433745)) (node (lf 4094009381) (lf 138553766936676) (lf 4094009381) (lf 4094009381)) (lf 125908377247941) (lf 6174670880)) (node (node (lf 117659959279767) (lf 3342675) (lf 117659959279767) (lf 117659959279767)) (lf 31339638579221) (lf 6241755211) (lf 136905372803303)) (node (node (lf 1302559) (lf 12215001142) (lf 1302559) (lf 1302559)) (lf 12416639145) (lf 50583239802948) (lf 139104127639757)) (node (node (lf 56628003282983) (lf 136351522422836) (lf 56628003282983) (lf 56628003282983)) (lf 9298010295745849426076) (lf 1810525) (lf 16712016089))) (node (node (node (lf 1812111379) (lf 3227941) (lf 1812111379) (lf 1812111379)) (node (lf 7449485359) (lf 139654889193596) (lf 7449485359) (lf 7449485359)) (lf 14430101703) (lf 59930162520133)) (node (node (lf 119307817394327) (lf 3342703) (lf 119307817394327) (lf 119307817394327)) (lf 99517816152213) (lf 15906480325) (lf 9150666052579048063176)) (node (node (lf 12819095707) (lf 15704662122) (lf 12819095707) (lf 12819095707)) (lf 9150418326558640242840) (lf 52232641470487) (lf 69826438324327)) (node (node (lf 126456052433063) (lf 116560715481146) (lf 126456052433063) (lf 126456052433063)) (lf 12819292319) (lf 121510733455565) (lf 8523726942))))) (node (node (node (node (node (lf 286739) (lf 17114718399) (lf 286739) (lf 286739)) (node (lf 252224121671548936) (lf 128655343566906) (lf 252224121671548936) (lf 252224121671548936)) (lf 105015911309471) (lf 139103053717709)) (node (node (lf 5570224147) (lf 3309863) (lf 5570224147) (lf 5570224147)) (lf 7449468967) (lf 1646665) (lf 59380406698020)) (node (node (lf 6789122479188201341064) (lf 139269) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 846777897163571348) (lf 6376005711) (lf 9150666052578913616040)) (node (node (lf 8191210140627843104918) (lf 16912449553) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064487963) (lf 47834259308566) (lf 69826438291535))) (node (node (node (lf 92369178460297) (lf 3219847) (lf 92369178460297) (lf 92369178460297)) (node (lf 8560118009301034123428) (lf 119860995244116) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1515681) (lf 8523603999)) (node (node (lf 99516339658901) (lf 3309885) (lf 99516339658901) (lf 99516339658901)) (lf 11879702701) (lf 128106595147913) (lf 1062977070777794724)) (node (node (lf 102265185861787) (lf 16912449541) (lf 102265185861787) (lf 102265185861787)) (lf 101717107957927) (lf 16040714439) (lf 131407546245323)) (node (node (lf 3615787041520735256611) (lf 136349643374616) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 855786745484361882) (lf 136903762043033) (lf 140203773485231))) (node (node (node (lf 112161730035856) (lf 3326221) (lf 112161730035856) (lf 112161730035856)) (node (lf 102266259734699) (lf 125358956118106) (lf 102266259734699) (lf 102266259734699)) (lf 11953940561512800755716) (lf 1144036915530088606)) (node (node (lf 47832447049751) (lf 3162443) (lf 47832447049751) (lf 47832447049751)) (lf 3691405347) (lf 14698520779) (lf 131407143297191)) (node (node (lf 10805813403) (lf 1966087) (lf 10805813403) (lf 10805813403)) (lf 66524279136281) (lf 5839167571) (lf 68726792429613)) (node (node (lf 125906229469349) (lf 139649252048936) (lf 125906229469349) (lf 125906229469349)) (lf 103916399665309) (lf 414381199000682522) (lf 132507057660081))) (node (node (node (lf 113261375897744) (lf 3195163) (lf 113261375897744) (lf 113261375897744)) (node (lf 12684992683) (lf 138553901154406) (lf 12684992683) (lf 12684992683)) (lf 56630687899719) (lf 7181492323)) (node (node (lf 18143619751945) (lf 3309923) (lf 18143619751945) (lf 18143619751945)) (lf 33538930286613) (lf 6241755205) (lf 128108608430249)) (node (node (lf 2080595991) (lf 14227767313) (lf 2080595991) (lf 2080595991)) (lf 136901614297241) (lf 121510599237781) (lf 139104396091597)) (node (node (lf 56628540203047) (lf 116560447045686) (lf 56628540203047) (lf 56628540203047)) (lf 69823216705583) (lf 68725718605909) (lf 68726792364093)))) (node (node (node (node (lf 303109) (lf 17114833137) (lf 303109) (lf 303109)) (node (lf 101716168335525) (lf 139650460008506) (lf 101716168335525) (lf 101716168335525)) (lf 140200551833775) (lf 1135028616763703452)) (node (node (lf 1220629) (lf 3309867) (lf 1220629) (lf 1220629)) (lf 12819243183) (lf 44535120437257) (lf 130307766132963)) (node (node (lf 7969822190145161576584) (lf 12080021509) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1499191) (lf 7449731147) (lf 61030211084331)) (node (node (lf 10625473221738958618640) (lf 92369177608216) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 270248416591036442) (lf 119311441649815) (lf 132507192090855))) (node (node (node (lf 368657) (lf 3293443) (lf 368657) (lf 368657)) (node (lf 8560118009301034107016) (lf 16107864148) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1663173) (lf 69825364451359)) (node (node (lf 98966516727957) (lf 3309887) (lf 98966516727957) (lf 98966516727957)) (lf 16174686383) (lf 8560262142083443769540) (lf 61029808136231)) (node (node (lf 1286173) (lf 10200743943) (lf 1286173) (lf 1286173)) (lf 105015642742935) (lf 5436465229) (lf 1071986469458690250)) (node (node (lf 55528088969251) (lf 100066832859176) (lf 55528088969251) (lf 55528088969251)) (lf 68723570860085) (lf 136903761928345) (lf 9372026984762366017710))) (node (node (node (lf 385031) (lf 3260687) (lf 385031) (lf 385031)) (node (lf 1417261) (lf 136354072559706) (lf 1417261) (lf 1417261)) (lf 15369576645) (lf 6376103969)) (node (node (lf 100615985504407) (lf 3178833) (lf 100615985504407) (lf 100615985504407)) (lf 92484965266054652776169490) (lf 15772278987) (lf 1044962122311188646)) (node (node (lf 10805813397) (lf 10200743953) (lf 10805813397) (lf 10805813397)) (lf 66524279021593) (lf 5839151123) (lf 132507057873125)) (node (node (lf 125356406538405) (lf 116560312827956) (lf 125356406538405) (lf 125356406538405)) (lf 12685058221) (lf 121510733373595) (lf 811091))) (node (node (node (lf 401425) (lf 3211553) (lf 401425) (lf 401425)) (node (lf 12684992677) (lf 138554169589866) (lf 12684992677) (lf 12684992677)) (lf 12027736550504854511622) (lf 15504023779)) (node (node (lf 252219172996694024) (lf 3309933) (lf 252219172996694024) (lf 252219172996694024)) (lf 252230719546621972) (lf 13758980293) (lf 136904835899593)) (node (node (lf 6375596055) (lf 14630469649) (lf 6375596055) (lf 6375596055)) (lf 101716973658265) (lf 990910679573102740) (lf 9298240007368016167116)) (node (node (lf 100617059377319) (lf 126456051843126) (lf 100617059377319) (lf 100617059377319)) (lf 11732412989545260630046) (lf 8389369941) (lf 68726725247036)))) (node (node (node (node (lf 319495) (lf 16980582641) (lf 319495) (lf 319495)) (node (lf 128104984289447) (lf 125357748158536) (lf 128104984289447) (lf 128104984289447)) (lf 1564857) (lf 6376087639)) (node (node (lf 46732801122323) (lf 3309873) (lf 46732801122323) (lf 46732801122323)) (lf 16040452267) (lf 40136872591368) (lf 130307766132901)) (node (node (lf 50031738740763) (lf 14227767301) (lf 50031738740763) (lf 50031738740763)) (lf 34638307680279) (lf 14027448523) (lf 61030076801099)) (node (node (lf 725166411895472272) (lf 109961363914776) (lf 725166411895472272) (lf 725166411895472272)) (lf 103916399583387) (lf 122060287959190) (lf 132507192058063))) (node (node (node (lf 630829) (lf 3178761) (lf 630829) (lf 630829)) (node (lf 58827831861283) (lf 119861129461846) (lf 58827831861283) (lf 58827831861283)) (lf 1859787) (lf 140202699612375)) (node (node (lf 30238247673875) (lf 3227973) (lf 30238247673875) (lf 30238247673875)) (lf 16174686377) (lf 8560262142083443769480) (lf 60480052314150)) (node (node (lf 6241361947) (lf 12482723847) (lf 6241361947) (lf 6241361947)) (lf 855785096552431766) (lf 114912858317001) (lf 1071985919098699946)) (node (node (lf 55528894308389) (lf 117659019165736) (lf 55528894308389) (lf 55528894308389)) (lf 68723570810909) (lf 1117012018962432152) (lf 9372022478413690945710))) (node (node (node (lf 647215) (lf 3195157) (lf 647215) (lf 647215)) (node (lf 3288703013) (lf 128658162139236) (lf 3288703013) (lf 3288703013)) (lf 117111747322053) (lf 6308986912)) (node (node (lf 100066162573463) (lf 3195219) (lf 100066162573463) (lf 100066162573463)) (lf 102266796671155) (lf 1679437) (lf 136904835916005)) (node (node (lf 14832345237) (lf 12080021521) (lf 14832345237) (lf 14832345237)) (lf 101717107974313) (lf 51132995625029) (lf 139104127639781)) (node (node (lf 30239321546787) (lf 126455917625396) (lf 30239321546787) (lf 30239321546787)) (lf 16980091037) (lf 999920078253801626) (lf 1859763))) (node (node (node (lf 1450129) (lf 3326241) (lf 1450129) (lf 1450129)) (node (lf 1433647) (lf 17047617662) (lf 1433647) (lf 1433647)) (lf 118211393167559) (lf 1892579)) (node (node (lf 101715094462613) (lf 3244399) (lf 101715094462613) (lf 101715094462613)) (lf 101716973740181) (lf 14832771277) (lf 136905372803241)) (node (node (lf 12819112095) (lf 15435874321) (lf 12819112095) (lf 12819112095)) (lf 16711622825) (lf 990910679573102740) (lf 9298226494919463764140)) (node (node (lf 100067236446375) (lf 138550679928886) (lf 100067236446375) (lf 100067236446375)) (lf 12819325087) (lf 68725718556749) (lf 139104060407996)))) (node (node (node (node (lf 79790579942186610048679940) (lf 139654890193136) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104984289445) (lf 136352864600136) (lf 128104984289445) (lf 128104984289445)) (lf 12685025441) (lf 6376054863)) (node (node (lf 46732801187861) (lf 3277113) (lf 46732801187861) (lf 46732801187861)) (lf 8781505959783715651750) (lf 119310502125765) (lf 1062977070778040484)) (node (node (lf 102815008792731) (lf 15435874309) (lf 102815008792731) (lf 102815008792731)) (lf 279253966913945622) (lf 13893198023) (lf 495455339819909162)) (node (node (lf 6644080675) (lf 125354526933016) (lf 6644080675) (lf 6644080675)) (lf 855787295844221098) (lf 136903762043093) (lf 140203773485287))) (node (node (node (lf 1679505) (lf 3195149) (lf 1679505) (lf 1679505)) (node (lf 102816082665643) (lf 16107880534) (lf 102816082665643) (lf 102816082665643)) (lf 55530505183301) (lf 140202699579599)) (node (node (lf 47832447000599) (lf 3211591) (lf 47832447000599) (lf 47832447000599)) (lf 3959857203) (lf 1486246156383649867) (lf 131407277777095)) (node (node (lf 4093878293) (lf 14630469639) (lf 4093878293) (lf 4093878293)) (lf 31339772813337) (lf 941365585509941392) (lf 59930565189677)) (node (node (lf 88255274414894044026257412) (lf 128654135607336) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 12685107373) (lf 51133398278171) (lf 16175194321))) (node (node (node (lf 1695889) (lf 3211543) (lf 1695889) (lf 1695889)) (node (lf 7315234853) (lf 139653278580836) (lf 7315234853) (lf 7315234853)) (lf 1026937276964864197) (lf 1859683)) (node (node (lf 1253401) (lf 3178845) (lf 1253401) (lf 1253401)) (lf 33538661834789) (lf 7315497035) (lf 132506789404873)) (node (node (lf 2214846491) (lf 12482723857) (lf 2214846491) (lf 2214846491)) (lf 12416639129) (lf 50583239802900) (lf 139104127639725)) (node (node (lf 56628540153895) (lf 138550545711156) (lf 56628540153895) (lf 56628540153895)) (lf 1564735) (lf 6241869909) (lf 16712016057))) (node (node (node (lf 3422724115) (lf 3309861) (lf 3422724115) (lf 3422724115)) (lf 3154468903) (lf 15503843527) (lf 59930162520101)) (node (node (lf 119309428007063) (lf 3252619) (lf 119309428007063) (lf 119309428007063)) (lf 103916265447573) (lf 15906611405) (lf 9150666052579048063144)) (node (node (lf 14966579355) (lf 1966097) (lf 14966579355) (lf 14966579355)) (lf 1531963) (lf 47834326425623) (lf 61030076833871)) (node (node (lf 1384489) (lf 117660227125306) (lf 1384489) (lf 1384489)) (lf 17114325175) (lf 139103053766869) (lf 8523726910))))) (node (node (node (node (node (lf 1161947396767268868) (lf 17114587327) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 252227970163589128) (lf 16107651130) (lf 252227970163589128) (lf 252227970163589128)) (lf 140200551866551) (lf 139103053717661)) (node (node (lf 3422773267) (lf 3162411) (lf 3422773267) (lf 3422773267)) (lf 7449600047) (lf 44535120453701) (lf 55531914428452)) (node (node (lf 7969714099905612644488) (lf 1187845) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 828761849185206420) (lf 7449747535) (lf 1925227)) (node (node (lf 1318945) (lf 16912621692) (lf 1318945) (lf 1318945)) (lf 33539064422427) (lf 51682885550102) (lf 69826438291503))) (node (node (node (lf 109961364504713) (lf 3227907) (lf 109961364504713) (lf 109961364504713)) (node (lf 8560081976655523119240) (lf 125358553464916) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1450145) (lf 52232909938767)) (node (node (lf 117108525703317) (lf 3162431) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849709) (lf 128107132035269) (lf 1892455)) (node (node (lf 119857371906203) (lf 17046683653) (lf 119857371906203) (lf 119857371906203)) (lf 101717107957911) (lf 16040845519) (lf 131407546245291)) (node (node (lf 1351717) (lf 138548666662936) (lf 1351717) (lf 1351717)) (lf 1548349) (lf 136903762026697) (lf 140203773452495))) (node (node (node (lf 253969) (lf 3162383) (lf 253969) (lf 253969)) (node (lf 128654538801323) (lf 126458467762266) (lf 128654538801323) (lf 128654538801323)) (lf 11953940565911115702276) (lf 1144036915530023070)) (node (node (lf 84022336846697872777953286) (lf 3195211) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3691405331) (lf 15772262603) (lf 1071984270166999238)) (node (node (lf 10537361557) (lf 16643981319) (lf 10537361557) (lf 10537361557)) (lf 31339638497305) (lf 6107603027) (lf 13429720636300764741676)) (node (node (lf 125906229502117) (lf 100067638165556) (lf 125906229502117) (lf 125906229502117)) (lf 139100906021045) (lf 423388398255423514) (lf 16175145169))) (node (node (node (lf 1187857) (lf 3244315) (lf 1187857) (lf 1187857)) (node (lf 15906218155) (lf 139653412798566) (lf 15906218155) (lf 15906218155)) (lf 56630687948871) (lf 6913024035)) (node (node (lf 31338296188937) (lf 3178861) (lf 31338296188937) (lf 31338296188937)) (lf 33538661720085) (lf 7315497029) (lf 136905372803301)) (node (node (lf 4228112411) (lf 14228267092) (lf 4228112411) (lf 4228112411)) (lf 12416622761) (lf 119311307415701) (lf 139104396091565)) (node (node (lf 88858040197222780681601030) (lf 117659958689846) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823216705567) (lf 68725718605901) (lf 8389492828)))) (node (node (node (node (lf 565253) (lf 2089213) (lf 565253) (lf 565253)) (node (lf 92919941079177) (lf 116561655005256) (lf 92919941079177) (lf 92919941079177)) (lf 140200551833759) (lf 1135028616763637916)) (node (node (lf 29138736029715) (lf 3178801) (lf 29138736029715) (lf 29138736029715)) (lf 16040468655) (lf 43985364631620) (lf 128108474425541)) (node (node (lf 7969822190145161560200) (lf 12214255621) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638441930791) (lf 6375989319) (lf 59930565173323)) (node (node (lf 10805829789) (lf 98966247473176) (lf 10805829789) (lf 10805829789)) (lf 279255615845777434) (lf 122609976533143) (lf 132507192090831))) (node (node (node (lf 630801) (lf 3318163) (lf 630801) (lf 630801)) (node (lf 1400875) (lf 136353669906516) (lf 1400875) (lf 1400875)) (lf 1859781) (lf 69825364418639)) (node (node (lf 116558702772373) (lf 3350935) (lf 116558702772373) (lf 116558702772373)) (lf 11879686313) (lf 7969930299079227113608) (lf 60480052543558)) (node (node (lf 2214830107) (lf 11274616839) (lf 2214830107) (lf 2214830107)) (lf 855785096552530086) (lf 5436465225) (lf 1071986469458690218)) (node (node (lf 55528894275619) (lf 102265856147496) (lf 55528894275619) (lf 55528894275619)) (lf 68723570860077) (lf 1117012018962530504) (lf 8855513644349823500462))) (node (node (node (lf 647175) (lf 3293455) (lf 647175) (lf 647175)) (node (lf 3020251173) (lf 138553095848026) (lf 3020251173) (lf 3020251173)) (lf 14295867589) (lf 6376005665)) (node (node (lf 118208171548823) (lf 3211601) (lf 118208171548823) (lf 118208171548823)) (lf 12282405043) (lf 129207314800843) (lf 1071984270166769830)) (node (node (lf 12684894365) (lf 10201735192) (lf 12684894365) (lf 12684894365)) (lf 11511025036863824265240) (lf 6107586579) (lf 139104396091627)) (node (node (lf 125356406571173) (lf 117659824472116) (lf 125356406571173) (lf 125356406571173)) (lf 12685058205) (lf 122610245001371) (lf 811059))) (node (node (node (lf 663569) (lf 3244321) (lf 663569) (lf 663569)) (node (lf 15906218149) (lf 139653681234026) (lf 15906218149) (lf 15906218149)) (lf 13893181639) (lf 15772459235)) (node (node (lf 252219172996677640) (lf 3342701) (lf 252219172996677640) (lf 252219172996677640)) (lf 270245118056103956) (lf 14832738507) (lf 136904835899561)) (node (node (lf 6375858207) (lf 14630920282) (lf 6375858207) (lf 6375858207)) (lf 136901614280873) (lf 120960776315028) (lf 9298240007368016167084)) (node (node (lf 127005338443943) (lf 128655075131446) (lf 127005338443943) (lf 127005338443943)) (lf 11732696719070832476190) (lf 6241820701) (lf 68726725247036)))) (node (node (node (node (lf 581639) (lf 2072825) (lf 581639) (lf 581639)) (node (lf 128105521160359) (lf 126457259802696) (lf 128105521160359) (lf 128105521160359)) (lf 1564849) (lf 6376087631)) (node (node (lf 29139004497941) (lf 3195187) (lf 29139004497941) (lf 29139004497941)) (lf 12819226791) (lf 43985364631560) (lf 128108474179749)) (node (node (lf 50031738707987) (lf 14362001413) (lf 50031738707987) (lf 50031738707987)) (lf 30239992635415) (lf 14027448519) (lf 61030076801067)) (node (node (lf 2617548835) (lf 116558433779736) (lf 2617548835) (lf 2617548835)) (lf 105015911276699) (lf 118761685827734) (lf 132507192058031))) (node (node (node (lf 9887797121271134814212) (lf 3211529) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994520702001000833058) (lf 125358687682646) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 124258371551428) (lf 122610245099679)) (node (node (lf 47830433718291) (lf 3260741) (lf 47830433718291) (lf 47830433718291)) (lf 8855234388183685070992) (lf 8560262142083443753096) (lf 495452590436827174)) (node (node (lf 2214830101) (lf 13422362631) (lf 2214830101) (lf 2214830101)) (lf 855784546461073558) (lf 132505178595533) (lf 1941613)) (node (node (lf 55528894341157) (lf 119858042454056) (lf 55528894341157) (lf 55528894341157)) (lf 11658617006051033448476) (lf 1117012018828214424) (lf 16175194349))) (node (node (node (lf 9961593105864873607174) (lf 3227925) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094042157) (lf 16107995236) (lf 4094042157) (lf 4094042157)) (lf 125907840344261) (lf 51683221176352)) (node (node (lf 117658348617879) (lf 3227987) (lf 117658348617879) (lf 117658348617879)) (lf 1482805) (lf 5436448843) (lf 128108608659657)) (node (node (lf 14832607389) (lf 12080783412) (lf 14832607389) (lf 14832607389)) (lf 101717107974297) (lf 51132995624981) (lf 130307900350669)) (node (node (lf 56627600613411) (lf 128654940913716) (lf 56627600613411) (lf 56627600613411)) (lf 139100905971885) (lf 120960977551514) (lf 1851570))) (node (node (node (lf 1712273) (lf 3178789) (lf 1712273) (lf 1712273)) (node (lf 3288719399) (lf 138555109113976) (lf 3288719399) (lf 3288719399)) (lf 127007486189767) (lf 1925347)) (node (node (lf 119307280507029) (lf 3285391) (lf 119307280507029) (lf 119307280507029)) (lf 103915996995749) (lf 15906513101) (lf 132506789159081)) (node (node (lf 14966595743) (lf 15436226662) (lf 14966595743) (lf 14966595743)) (lf 16711622809) (lf 1761367) (lf 9298240007367613317292)) (node (node (lf 126455515512999) (lf 139650191573046) (lf 126455515512999) (lf 126455515512999)) (lf 17114325179) (lf 68725718556701) (lf 2089087)))) (node (node (node (node (lf 79791760533807327459983364) (lf 3162371) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104447385737) (lf 138551887888456) (lf 128104447385737) (lf 128104447385737)) (lf 1548465) (lf 8523604055)) (node (node (lf 83417800140907063963435012) (lf 3309881) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1450033) (lf 119311039013063) (lf 8707908163813707907236)) (node (node (lf 120407194837147) (lf 15704342533) (lf 120407194837147) (lf 120407194837147)) (lf 252231819058266134) (lf 14966972619) (lf 486447590205374506)) (node (node (lf 2886000675) (lf 126454038577176) (lf 2886000675) (lf 2886000675)) (lf 855787295844221082) (lf 119311441764505) (lf 131407411994831))) (node (node (node (lf 1417373) (lf 3244301) (lf 1417373) (lf 1417373)) (node (lf 129204361732267) (lf 136353804124246) (lf 129204361732267) (lf 129204361732267)) (lf 55531042054213) (lf 140202699579551)) (node (node (lf 30238650327059) (lf 3227975) (lf 30238650327059) (lf 30238650327059)) (lf 3557187619) (lf 13893214411) (lf 131407277777063)) (node (node (lf 6241361941) (lf 15301640199) (lf 6241361941) (lf 6241361941)) (lf 66524279136309) (lf 1080978823360118928) (lf 68726792478797)) (node (node (lf 88255274414894044227608580) (lf 16107503656) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 12685107357) (lf 423388948615282762) (lf 16175177961))) (node (node (node (lf 1433759) (lf 3227927) (lf 1433759) (lf 1433759)) (node (lf 7315365933) (lf 128658296356966) (lf 7315365933) (lf 7315365933)) (lf 1630279) (lf 6913040483)) (node (node (lf 18143619768341) (lf 3342685) (lf 18143619768341) (lf 18143619768341)) (lf 33538661834773) (lf 5436448837) (lf 132506789404841)) (node (node (lf 2214846487) (lf 12483436602) (lf 2214846487) (lf 2214846487)) (lf 16711622839) (lf 46734747664404) (lf 139104396091621)) (node (node (lf 30239724199971) (lf 139650057355316) (lf 30239724199971) (lf 30239724199971)) (lf 34638576148527) (lf 6241869901) (lf 16711884985))) (node (node (node (lf 5570207763) (lf 3162407) (lf 5570207763) (lf 5570207763)) (lf 4228243499) (lf 15503909063) (lf 55531981545509)) (node (node (lf 88520954912905) (lf 3187075) (lf 88520954912905) (lf 88520954912905)) (lf 101716973625493) (lf 8707854109071898132676) (lf 8855486620552901755048)) (node (node (lf 12819095703) (lf 1966225) (lf 12819095703) (lf 12819095703)) (lf 34638710399027) (lf 52232641372183) (lf 61030076833839)) (node (node (lf 22542605918217) (lf 119859250413626) (lf 22542605918217) (lf 22542605918217)) (lf 17114325167) (lf 121510733455517) (lf 8523595838))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x20360d3882512ee01d403886df044e07c4406895a905f02f42c2480d8cf220344c5881912f61a043308679120e01dc03a8067007a00ec4c387750fce1fa42f987cb09ca096c3bc80370e361ff454c8843033209fc11b882f1119203603b8075007a00ec3c9880d0eea1f2a600c31f05763002603c8530145220e05e831e904b20944bf482985760c72412c1a712f619846038957035e06dc409898b0ef607f4495890700ea01c403386b10d5e074c11386f712c6118c3fd87fd050605bc02b88491096209441488231112231c441800703ce0b041f187d3046e153c604c7210e36137425d4c0792f60d9c330807500e2088c0e986b10ef63016409898a9807025c1754b5381362d4a600c36712ad2ffe37286c697fb184c2e94bfb907600da5fcc80f13152fde03a807306720cfc21483f112b52fd63e5897e97e7204c4bf4bf1845607c44ad4bef813615725f6c34d12a52fae21f868297d310e42584ab390422aca5f3c4650b012f9604d82ea97c7015c3c4884f11c223e2462c8ff11892f861ad8bdf83e208aa598c3d516612f7627b84f30d352f6e1ad832e977f12045df4bd988fe2f5c36385990f2e1e54069806497af11fc5eac6c70d9a1e5c0fa4bd38cda1a825e8c347179f006c0774ac18c062b025e6c3d106092f2e23b86c69793167c2cb4bc7889a1a825e2c1c117870abc1164bc18f6e1b1a5dfc7950d8d2ef639b869a97771b7c3e54bb983a61b425dbc6150ca92ed61f18b689767247c39c891a976319cc3634b8d83a60cca59bc5a50fc12c465d8891c892302cc5888923092202f44878b3706962e344864bb19652246a5c6cb3907ba2e325d7c05707da213447b88aa96af074c35a4b37892202f448780b3166e249c1fe8b39121a0034005800905da0ae4198833706b6074c5ab4b37801a002c5d78b3712192ebe59c8bad87ba2da25d5c665174b11943574b338cde1f5a248c0b31622248c2488b33121e0d2c006800b166f2c6c176891105722d6c1f8835b066e242c0e98b3696672c44491834b160300340058b9689232c444918b01121e02cc4868b39059e0d4c1998491069a242c0f8891d08262ca459944919602243c059890d122e2ce41fe892707ba002c00487ff092203ba5bbc50516ed2c0648b8b0116c32d844924b01974a2c025d4c2a908512d26007800b16912e9e16883bb06052e9648687f70012002c5888923068a03bc0c387e30166003440e84910ffe0f7418c83e312220eec5ab8ba386ce0ad42144491801e002c00486130c9e19342b089150b2a16642cd845f092120ce02b883310a12e861d6838a973f152c30a85c0973b1f543974b9b8f0a1fea5ccc6130b312e5e15d82ec972b0d643f04b938ec201125c8c74d0f952e3e1e8830296eb116434d47658eca2dd25c6cb69124e2e2e1fe8b389713197c3574b878cbe1aca5adc3f116b52e160f886c897070b4c203839e892312444894b818cda2dfe23c86c696fb002c00480ee96f70a5c0324b798c4619645bbc5070ff52dd63b3804496e70dd43f046b78ef61ada431c8ff10c52dc637c8b2c96df1ffc28987fc96db18f40324865920221925b5c2d307820e7a5b4c61f0ffd2d9e338845316cb12fc21b4b638ff60a1c1f64b61903224825afc5810a221fea5aec3c7073d2d6e169833096b30c043514b57840a242a5aac00f00162d4e2a2855e96a30b3c1ac8330969f18cc26785d8969b113c2b54b4b8ed601125a4c5ed0ac12d1e30987fa968b16743f04b4388260c0a582c00f00162c125a0c6d50fc12cfe1fb8a9c967b18643ff4b3b8c26165259cc2cf06a60cc259bc00d0012081259ac6370b312cce48d81c506052cc61e98044965f0b3c1aa8332965b0dbc3f04b2b86ce07141124b298cbe003c0068686964f18d42cc4b258bc21faa591c4630d5d2c8632f8686963f23f44414b1d85721f4a58dc2bd1633003400582ec962f11e45814b1588b212da589c9231623206c4904b0f88ce160428986ae961b11e43664b0b90962c2647e88be8c4f152c31384670b012c1e22f86ae960b151c2af4b038b36165a580c9271026248257fc00f00121254281849895fb0af41d682e895f70aec19d82ec95f310fc3434af78cbe1a1257ac1570c1e13bc27e873295e70f340224af18b3a1652577c6a10d3a13ec3b1804495cf14945734aed8f5214940324aeb8f1a1cd2574c6610e721c62573c29b00c92b960908123098a132c022823d00c92b8e278826700892b861c985d295bf08f41d04add887210da56dc0c501862a4256cc08d0ab92b5e1748ad5834e1a8a569c40b0c7e2022568c08d05d92b3e1fa839e959b117c2944acb817a0c72564c43f0ab52b1e0ee831a958b19cc3eb4ac38d461a6c37781c89553001c0db8aa8958318040224abf87962a8a55ec72f0e6a09c4278804495771e943d180649573212455bc037156b209441e4ab3903e001a558c67709a21cca557c6770e692ab604e8aab800e2aa601b881f11fe20ea553c84711fe2332552c83311a12a8e3ae875b00892a862678a9f8c72174254ec2d107760e7a54dc7d515052a661f187fc952f11e42c84a9588de2a4e26584369523078c0f28a8f800e2a3602b882312022122545c84900ad2a26217842d0e592a1e1b0810c950b03442cb4a8383e21b32540c0a90ae129fe0e286a094fb051c09280590089) (ReplayFast.packedGroup 6 0xb3c3eb4c5b98fe316c4ad4b1580ee01c458a4cb38cda071436c86a099631b6434d4caf86321ad2656c84b00ad32ae232858499531b4c34d4ca781660412546c00703b22a32652c039007a30d43074ca38dd6254a650c057109a23dc438818c97e30d345f88952993f12bc4b14c9d8bb61f9a64dc0b3063932662688ab10736176264bc7370fcd32560da8952992702cc2c34c918a96312262ccc5912fd323e1d687ea991b32242144c5990263162645c7d5073d32261d387ea98b33164643c05d00b21922642c65f184931e63d9872c98db0b441cf4c5998f2017402c86470b961724636895b18b2261c4c586130bb6321420a841b00b600ec3fd87ff0fce1de41f1873712be0e7c1d087d50e5a091a642cc7918b2261c4c586130bb601d403987ff19071fac640c3dd181531fe039807106720cfc1a28957129e167c63ec0a9021d31b663c8c59130e262c30985db00ea01cc02e80590ffe1fac1ee83a70c8e10a42e5835312ae0eb4636895e98f70fc44af4c5998b2017402c85fd0c8d31e601c803d0c6a203c3074c7785a60e72621c45f188531ce0468c7298eb03445e44c73887215c2638c1b515ed31be21c84ae98b330d462c4c6d85a60e7a635c7790ff531a639b868296172c2c02b4c678b421f82632c09b05d9318e32f8c6183ba1ac262fc0d106ba043262dc07300e20ce41a58c5a98bb19cc3964c5b929e03440864c59807a00e43084c57826e195262ac03b0391314e2a28be698a310cc21784b0989f19b43eb4c4d836a0bc2625c1b51641312605e8582988f1de43e54c458a8a156a621c7790d5d31062fe85d0987f0f743ff4c3d874e1fd261dc5450ab930e60c4865897e301d40388339068a2fc2619c6610d0930be3bd86ae9843187c3fd4c1d8a8a17b42ae4c0793062c7640d897e904b0d641678302903f1194359481580ea01c40f88222901b0f044af47ed8ef61ac217ec97b0cc220344a981b512ae1fb440a881f074e0bf41e889870e721a0c61987ee9043176c2b9481f901a254c40a81b512ae207c1b4894e903f20944068953102a0ce43f68553036a255c0d681a712f61984495890718420c2415c82cf163a256c2a680bd063e001c60e81ff103e03b44108137180d3086412880d12a620540da8957011a307405e8c20985b10f43414c1d867203ac0ff835312b60c7c3e885830c3e304e5f9898a902b1fb440a8983104a15dc4068953036a255c0d38c1d129e0d34609830306160ae4167808d12b602f418f81ff01d5304e1d3880d12a606d44ab83d118253076039807100b202a41838105059e036a609cc2d12f51fb64bd880d12a606cc0d681b512ae20544128967183619844b38545163a15dc0d385b3183a156c2ae8681011a0c1c1848c13074e1fb44c34c1d8cc2151458e892b120e019c2f685ef130e00dc41d8821103e304c18183c7000e257c60cc2cb0fa5304e08183570612304c4ad4825901a254c0da895712d630641b4896b183220344a981ad036606d40d3897b183a259c412898718531ce460fc5ed0fcd20960d3880d12a606d40d981ad12d6306460e8039015e25ec4068953034e06d40d981ad12d6306460e8967129e255c33c8c29087220942ed8c1e985320344a981a7036a06cc0d6896b183230744ab86791852307e1e8803d0076307a614c80d12a606d44ab897b034e198402c803d0072182c61485c908620f4418482cf184f03542cc4c1d929e25ac4a989570b36258c00d897b185e309c2b38c1d186f261c61ac81912fd307633087390fce1a0c2728c1c984f25ec3308309184e261c39c87e70d0630ce2ed84390ae5309e4bd8661184e10e42b1868318631cdc3fa4c2780ba00f42b98c270bfa134a617c3a707a230b64c38c2b8e721fa2614c953184e1fcc1844c278faa0b3c4ad843708be11fc4bb8c2583ba1aca610c35312b5307619c892b120e019c3f385db0be615cc01b808d107603ac410881f000e0d4c05a895a983320344a98815130606d44ab81ad0366069c4bd86611256241c0338c1d130e1ce434184391842253c1a68c190b36258c00d843d182a1f9c3f480370bb60e9c41d85730606208404682cf103e03ac4ad80b5000d3066610896718320e9c2f687ee9843168c2cf896317d6259a60ec80d12a606d44ab81ad0366069c4bd892b120e019c60e894f0b46167c4b18967087e306c610808d0ac2157c2f78c238a922aaa610c3d1061530764068953036a255c0d38679183a0f4401e803b0616159460fc7f510321dc260ec0dd036a255c0d383d11831306e330873b08821a0a60cc039181f02bc18548258cc21a0c2b0873b183120564bd8661104a1a0c39c8987102a25fa412c80d12a606d44ab81ad0366069c4bd86611256241c0338039181e25ac41289630b4e16b44b3894f0882151460c855d0bde00dc41d8821103e001c0578b1d060e0d644ad82c70fa53066495890700ce305e0488099155520966078681101a254c0da8957035a06cc0d3843d12fe1f7c4b58c1712f619844124c179256241c033854d000e207c410883b006e305440a8986982b17cc3f34825963a0c0c1d388151049304e1e3895f18230b0c3e94c0f8b4216744b1843f12cd2036406897b12fe19843418739181b20644c3480d901a25fa411c9011045300619c8c0095732ae402b4c0b874e10a2412c7e9130d)) (q (ReplayFast.packedGroup 6 0x17845158779144a2d1c26485d09aab1214214818708e22de42cc86130ff61ffc32c86550f0e0fac2708aa78a662a9c02b4d5384820e825b6cad316da20226a8c6f71459353e30c87fa9a9b0e7c69c84289a970b441ce4d3b8df21f8200cca231a761bc455d89e51a86273415d80b31a96265c19e831f03a6351c51682b5045610a400c818701d9352e6a189cd0de2168c01187e1145e0cfc15d831f03a608ac1148427034e2b440874d49889a1a6a6a3c3a7083e351a6a1c1c5174d34ee55d89e5144e34ec5178d2f1466197c6a18997068a28b46a286f7056a2aec4f28d2d08521de41d383bb0d621ff44e681d30626351e17481a7044935160b980d49a87289c32f8a230b46008c51682b50dee08b40d384710966350621c86869a7f11c42c84d3d8c6a202269dcd19144534e60b88145032934de30f85809a6b061c32c4d299a521aba699cba713992aee55d8d279a3a28ba68cc6f918cd2aee6938a2306b60b4c19781d303e228a45ad80d312ce07b40328abb14663464358865f0cca289c5998a2a9a63133421b4d1986b60b4c19781f114521dec68c4abb92ce18f455d4d279a4e28cc697c81314592aee404877915761ac43328a2a9a57152c5124d2786b60b4c19781f11452074c5ad80b31a4e283c23286b31a531f342c24d2792ce0b4c1ad8b5b065e07b4693877903e228a4516877b14560ad469489cd0aee1f6405986f71a56265c2d9834b0c3e161c22f8d2d030e03b432c80190a5612d2696c967085220641d383bf077a28c43f480450e6e14ec3e54d2b8dee0b4c1ad8b5b065e07b415a8d290046340c33b822d00ca11bc69185390962090422681ce9a530eec54e8429073a05e40a282410cee019426680450ea21cb2693c35b05a60cbc0f88a2905a60cbc0e986b10cba1f5a692c4570d35348e1d2839d02922af2690c339067e27345c9c3bb08511dbe39b872e8ec71d8c5c9476d8eda010c3b748bb91fe22ea68fc4430d15347640d8a2c9a3707c41974d19997e28aa68bc2c307c60e2a68ac041007e1dc2689c4650b0d344642088f710e220ec47f88470ffe1fec14383eb00ae2de4288818d1a1f02f42c34ce58be633943f54d0d87d618c43ff4d0b8c0e18140224d098c3a196428185809a0f106c209832e894b12942cb4d05860e0c0c0a980ae9a070fec06683309a030ae43eb4cff8a8e2b2267ec2bd0576278267dc59d0add33e60bf859899ef197c3308a5e99e723fc4234bf997f225fa674c3f710112fe66028b0f130e25cc5f68067120e176c30f87eb0fce194c32a8c2116d204e412f87390e862ddc14380370f1220ec478c8ff11e12c3e4b98b0f163a32945f685fd12ce15142bb807700e2176c2ad8ce9087210fc2d98963095e117c5fc858099d32fb465285fd12ce15142ed855b087e15746748bf98c3e2fe2674c0dd1256019c2c085830ca61954281815f026e11ac45f88fd10de0632587cbed194a17f44b385450aee2c744b98c591256019c48385db0cbe33a42d980dd19e615743578b0f0d6616142c0828515b601e43108cf580ae031c42688f710c133ce22f8ca50bfa2c745f685770bb6316467485af0b661a9c4b3854500ee01cc038880f1316187c2ad8583087202cc258855d011a04141b988190df933c615e82e899d325cc4b38cf11316197c2a2892b00ee01c403380590072241c2ad8439087e327c4b184af161e1acc2c281d301662b6c218895b0bb233a40928407066d33c62a2861f0ab610e464f858099df0aec5654ced8e721f9a675c1d30d65327e03b807108be119464f4b9180ee01d43c68b9099d3333c66fc4310bb133563e8855c97db301c4b58c3517d933062cd8a9697db33546608bf31316261c4bf8ca5007200f42ed86110fd60e9c3f38737067201dc03a807308520f741f887fd12be1de464787cb12ae0b3c66f830512ee02a436f8bed129d33564c385db17e6262c3f583a70fce1cdc6608ca5007200f43088ce912ee337c4ab8c8f12be0b4c1f8839d0fae016c01d8cd499bf01d4039835308520f7466f87fc99d3176c5f9898b0fd60e9c3f3873712fe316403b807500e633a44af8c8f12ae0b3c1a98429060a0f74046856501521ff42ca8a97129e1de4059896301d61f2c00d86df12a533a639b8ca505a60fc4673839f12e6173439c8cb50cea25ec3dd872c9983261c01c803d198218444bf85db0fce1cdc6528ce712e61ce465a897b0f7619cc66d4c9b87ba326a673c66d0da63386229869a9983256c5f9898b130e329462c85db12ee33841ee83e312be1f9c3f58737074e339c4b98ce91982197433287d7193225ea674c7790ef625ec3378cda99cf097c1d3895b07d20fac1ee892b00ce241c32f874319821e143fc80571092240441e803719cb04e432a4cc180ea01cc214895b0d621abc0ee845f12a616641b98cc099c719943bd8c6099c325dc5f9898b130e32942ed87e70ffa1cdc66fc7790ef625ec66ec67719b713443964cd98166166266bc7d91039335633b824699a7016401c812499a3026c2b04ccf80b200e41698124999b19b463f4c2788fe309a665c2d30fad33260e98bda998f10fc2b04cc586e610a2661c3dd0ff9330602c80d4992b32541764cbf8cee1f5a65ec1b505d932ee03b8071089612da65cc2d50fad32de083894e996b01dc03a87370e721f2c3c6897a98ff) (ReplayFast.packedGroup 6 0x211e13382469077122c2c340199576279468e8a2f0032283c51682b5102620645198a3115ca0ce41b98367132e273441d8d83057635ec0fe8965122a24e442387fd0ff60fa431180571092240441e88791b0a362c3f583b3006e138c273865b0932038c072831f05da065c0dd4847857635ec51688b3108e188c28385110ca6125c3f280e505d5211e15d8d7d0ef21cdc6c18a2d12ca245449c80571092213c48088e1107a23e46c28d8b144e1fac37583b30f9600dc29584e70e7e194c24787890ff21ab418d483b9af6259448a89391afe20ec47f88471a221ff43fd83e90c46015a688c91512ca35fc41d88ff108e1f9c15d8d7b12721de44598d7d0ca2015c3c285110f0228a424b8a2b0dbe19cc0718d2d0d912b9655d89e51a3a28bc516881914620064507881314660ad44b2891512722b945118c210c3e33946888d89139a0aec19f88b31afe061c6c58c8c9b1328b44098a331576279440c8a310032283c5728a2316d20fa44b289390c3e33946888c211af624541dd8ba31a86061c5138b790cb2361402b85310fd2213c01b88e104b623e457b86850cc21e22572cabb13ca34745178a2d102628cc40c8a311af60ad44b28915127236243fe87fb07d2188c02b8849120220f457289cd05760cfc6c18d7f1b161fac1d98037074e138c2148d8d830e196a6c5c5f10fca00dc6a6c25d05d12b9615a8abb13ca259c1dd82d11746350c6a68a9d073a289c14a817115ca1ce4032878f1455362655d89e51a3a28bc5168813146620645188019141e35ec15a8965122a24e43bc8d4d139a0aec19f8d7d1b0622cc0c38429074e1fa43f582eb05d217c4328825d006e20ec42088ff11ee211c4388057031a144407284969167360c15d833f1afa1de46bd81fd12ca245449c8b7900ae2124423890111fe20f445988351afe1cdc6c28a270dd61f2c29586590cb61fe42f887e51b0e0c7417580e10039361e22384989b0b1d0c3a280369b0717cc6c0c3b50fd535fe3f487e7076a0ecc2f880369afb0a1c142831a9af70fac6bcc6250ffd353615a8abb13ca259c1dd82d11746350c0c38a2716f22b9439b873914562e746a68243032201942668d778cee1cb2572c2d10776259449c89670fce176c2f885e1144a353454e839d03222b9411785d10c2618cc3ff806507d20fac12180571456212433089010e3e231c25d4d758ce61b426b9c097076a0baa6b7c13f05d535463e8831e908700dc470884299b318a42a5858099171f343414b818bc228925b6c2bb017a0cf418f4ab585a21f5a425c5f10fcd208e37787e08847336418f43199046001a00ccabb13ca00641b389cd05760dcc4cb83390846289c378884b00320dcc4cb8abb13ca0d9c4e683390846289c3788a23156a0aec24281fd12ca245449c8b6d145234bc51987fb0ffa189431183e900ae2e04423831911fe20d401080eb011e2a425c0c31f0d6a02cc22f8b990ff52db637884790cda1b340e981ef16d92ad63bc8d2f146628b455a8b8114512ad63bd8a2b117f19bc3a68d488847006419c8abb13ca0d9c4e682bb06e6265c6a88423109702f418f831d109634bc6108a3290a300dc55a88909097074c05e87791a5e28cc3fc858708be1ab442844239aa2006419c8abb13ca0d9c4e6841b08460aec1b9848512ca24e45118a2d102620645198a311ade1ff43fd8d4f07d20fac3098623144a015c42588fd117e35c451484790b3202cc18f80d503a6048c64586cc9ae3197c23486ae9adf12144b289150ef235c451484790d8e19743398a2b0e7235ba6b8c779090a259448a893912ce197c3c287870ef628ac6b787370e861d143e5853b0a722e74121824100ca01140ad812d15712e765ce839c9adf1fa43f38683076a0ecc6b6c5f11ad700dc221883f116b23f445a4d69874e359e04682ea9acb24044594d578ef21fe46ab4d6388be161a6b0c1470161355e2c3845f0d95355601181048033355400c4d4788be1b1a6a2c5e10fcd34862ed865490a31b3c51440199576279400c8d5110a20e9c1dd8421139a0aec68e8a2f1a420ba46a381a703a608b418f8023154b02f44cb48519576279400c848512ca24e421481871a5e28cc51688191462308430f8b791a1a2da414386590caa015c2f88851154a14ca34fc79d1011006655d89e51446006451484790dca1a7c3368d4318ce1b3436389cd145e074c0f7877905760cfc5b6c967063e02cc2cc8b6d168e28ca34fcd550d3d2db64018b6c9a5b074c18f469f944e288c00c8a290dca11e44b38d2f14661a7c6a28d57146228b46b083a7084230ac696878d145535863728479085235343ea86cd177e16640f7817700c9355e4b383c11a9a1f5436385990ef22d1a6a2c96714460064514869f15761b946ab8a31145a351469684290f1a0e9c6158a2a9aaf0f046a284288d3f1b9423c85a3004608ac25a81ef0b2e1644067851900c9006651180190d3e355a6afc1e30cce1ac234fc69f1aab0ad4516469f8de2350c4e68abb13ca0aec6338a2f067e259449c89671a5e28cc5168d55074e0efc21083bd1a8e0ba43b18d2d008a074c0d3877908ae1ac432e869e9abb13c43b94d57944e006455d89e5144635446978a33145a0ad46ab4d5b8c3235663bd87fa9aaf28b440c8a3112ca24e44b38d55074e0efc21083bd0fd630ac0228d2d0bb6))) (q (q (ReplayFast.packedGroup 6 0xbb4046856f18e6176c3e685c09cdf1d2401b88ee9cdb25d44a08ab89cd706d4639c68718e60bb2734c59f1ccf03442ca4e65831a196a731c1db03ae2a3a730c189116622c272fc59f0ad539762ef8e5b8a62194a72cccc1162e2dfc29381810c8d395e350869b04de07225eecbdd0a79395606883309ca70ea40d882e89ca30824103819703d5393e2a78115151d39362ee855c9c970f8c18e4e498cca1f4a723cc4913e1391633686d50d8d1c5622984368cd70d2458d87ff07ca0f9c3fd87cd0b02160c71980170d52144471b8cad03561c543354e438cda1a6a71ac5170a791c5641387151c6939063428a8b0e762ada71fc3e707ca2ae271ec7d5066138ee415885890a321441504117822e2aaa71cc857107d38de0b58e33002e0f943fd8511108222cc42c88711c72170432a81131c6d38e615e85e30bbe2fec1d482ef19e201e41a380a09c6f0e0c0c6834719e138d604085c69617005c1f287fb0a222c2c2354e3380de01ac32c496f92de0192718c445000e22e2716c5030aba156c04a848709be38b2717c2bd0fa5386e70d8118825f057c040812f023138b622288b111762acc333846a9c57217c6564e29831a20c44384509802e142423580071185389e2f58e258882156a711c65f0fa538864e88615139d387e512861514453876435818c9c3721945454e198a96160a70bc65516f217ac55c4e159c2a0d0c1a489c69c2b26ac19f89ac9c233844709c6190c3e28d2708ca430c2a2942707c2c30635383611f87309c1715c4704c42b0b2d381e2f08a4c9c0b18f431f80649c07146429184b49c0302ac1e783049bff37fc4d6834d132137fe1a28343131937f621685d69bf727bc39c89ea9bf30d3400d82089bef05dc0ca4df58ec6011422d86a29be727cc5048dcd14f137c6572872c9bdf114c6f6857118b217fc2da87630dd21a6a6f6c56f0ae6112c2da4deb80c6147c6f4c73511c609126f3c6dd0d8d3796291851f086d378e28c85408fdb19943f64de18bc229226eccdd91bbf29bc39c8a5c9bbb37344f84ddb82fa04926ecca6f1ba629726ebccf71bab1ce43414dd38cc21a0a6e8ca690e72295a6e7c66f17ae36da6e6c3e30ffd372e52e89c514ce32144fb4dc98c82149c323805f03021ecc35e85969b8f149c3d9864580be1922320c64500c219026e2c7bb0f7e1cb26e1c18101ad370622584ae9b7f060406d4dbd8cea1b1a6ddc1cb061500a603880289b7304942eb4db78cde114c26885730e5a238c2eb875714f936d64cd80bd13d136ce6d8860f0ad536c62b881550ad52f5e62c85fb17ad36be216844f1b4d36b636486d109461c126d5c7d30d6636a62be831e9b4f1cb447187769b4b114c2b54da38e5e23843514bd9836a2bf25ebc5c90bfe238c0224b6b860e0c1413681ca9203169c47fc6e10fc123f6337845311ef134421b48e98b4e239637687e091c71cb4133873491c3098c0e448db83662bda46cc67517b1235e33a8bd6915f0fc45b5401f80d2007a00ec069003900860348020803f004400f401d80220072010c011004100de4578036800f22bc0034875915e21d202bc8e100ad20b6470882c90e72384439484191ee2102418c8f7106120ae47b882a918323dc46048b791ee22da335c8fd0cd5211647e8844904f23f4413487b91fa21ea42fc8fd10bd215e47e8856907323f441c48979202225a166c9010599235648088e8918f240446348899202222243cc90110f121564808854909f23fc42748a791fe229a443c8ff110d21fe47f887e90b723fc42d466b91c619aa469c8e50cd5154646c8550912f23542a8484f91a61542426c8db0aa1211646b8550859b225c1664057909e015a420c84d00ad00de4228036907f20fc01b4831908200da003c831000d20b64168006905720ac0034827904e001a56dc01315b52a4600a8a908d6f199435b4d0386ba340a5aec2d116b92c0619f8b008193004c06442a180da0a82575c67315d50636035818c8143002c05040a38016028a0dec00d037906e600681b8837f00340df41bb801a06ea065c0130195031e00980c683d300540f441e7802a079a0f5c01503d511a600b846888db005c236446b802e11aa222c00f0889110e0078442888f003c223401f8012007a00ec009003914ce037853280430024010409f8016027a6d0c6ed18cd367e13181ce9b3b0dac5d34d4386ce350a5c8c6d31721150603b85408a8701dc2a1453d80ee14f229fc0770a7d0ade03a82b6832b01cc0ca4d3980e634e26cdc2d31a353666011810c9a6714d42574aaf89021b4200cc01907ee28cc1ee8aaf144e34cc3fe4aaf80320fdc5198a2d155e1b7c4b383f307ea01941ee866d1b3134ce00c83f7146628b440c8a31155e1b7c4b383f5082a0fcc03283dd1a6636665df8b69144534ce00c83f714660fc44f28965122a24e432e867314561e0c39c86851af6069c41e8d329b2f074c18d4d95899e19cc3cf872c955f006451483f71466259c1f983f500ca0f743fe8b690ffe1de43bd8a230c3228ac51284cf169e0e645574d93841e12c26c8c3e90ff9363e011810e9b17231425d4d898e52175a6bfc1c30d39212610586c8907b360c3c080571092240441e8d7f0e821cfc01b4d85889a10da696c17d073d34462a58a2299e7023c0744ae58ea21d4c0224abb84820e72459ccf300ad) (ReplayFast.packedGroup 6 0x3c964368a8b031a3c8e29786589e4303445e48f1f885615aa78ece6901a218dc3198331066a1f54397829100c936de1f189f3134a3c6c4c0894712460f941f383ad06fa339477d8c8f0fd21fec2ed85f10ef220f455b8a6b0e8a36dc52c4f1b8c26187c7348a3e9e33188c75c8b770be238a432c4edd8e2208e2248c00b001212440754cf387ca0f8c1f382bd0c46187c326884115162df44348861156e094c1c6811b1dba33ca78bc4590d493bfe64785db1dfe3c5615e83ad12ca3a544b8806900de0bac046857308721164789c49912c13bfe15e8b191dfe323c2f883ad0fd2360c1f283e70b720af47898013000600447298f0301da210c1c6864d111a1fec38682389e2716e4782cc8f0be2360c1f283e7057a0eb46788e531e0606ac55b8843071a2a2c4468623047220f43fd4eff991e17c46c18f051dfe24b44848f0787ca0f9c7834f05857a187c7888b191e093c4600b80130b0d3c1664785f11b063c12787c4590ad53c366788e531e1706ac5554f058c3e0f941f38f049e13153404085829dff323c2f88d8307ca0f9c77f891712763c1e7298ab71516188c77d4eff991e176c1d68f071dfe24e474a859f1b4a24fa783c9151d2a167c6d2891a9e070af472982eb106201ec434811a9dff323c2ed83e3057a0eb478183e707ca360c64785f11dfe3c1677d8e53156d3c0e4f2859f1ace15ba780c0050aa13bee4368efb15153bfe1f283e70c26188c7348a8b145e3a1455b4efd8c463bee5bb818d0cb13be60b086549def1c5c11c4b5f8c5e2d7a77ac5110b013bce3178b9a9de317b46474eb98c463ae2049c8b315163a1c76f855d0ab611045fd809306313bbe21f84949ddb1b745bf4eeb9dbe156a774ca8b1d0e3ba476f855c9dd3024418c4ee7918e2a2a772c4790b313b8e33183189dc3187c7454edf8a920c6276ec08101953b6e337869c967702cc59d4ec39ca635c40d58ec71d860f9c1f287f91c2d3b662a28a429daf03447694ed59d76166431980649da7168c23c85969d7712040324e179d76063470b4ed1857a0bb404d80951ca635c458c87fd0ffe18943118ecb1d8222cc545883510d6223c5fd88651d0e063408d865b071e14c40cf801f05420802767c06900da0822766c43f0ab61f3457c4ecb84f60a141014ec985022ae2469c8d30fa53b1e3ff86230c4a1ff46b881ab001a0af476381b1035606d400682bd0bd63a1c740884315161f4c3c1878711a53b1e75f882b104e21a4656811b05020e3a762c8b315162fec74384410ac13b0e3fd87fd0c4a188c1f28ec1995a2a2c74388271d7f152404a855c9c570c746be8e2b01913af62ad865d08721a8a75dc86b10da22cc7438eb996ee194a75bc4870cb13ad61bb835f13213a2e2a285829ae30af41d5809d05d5124e3bc8df9003609ec1028a8b03a62adc368843d0a62117c24941ff9462270c53b8d710c3e188c312861306923a1415e8e8b0ff207fc1d582eb02620e2a0ffc7791482270c53b8349124a26144a48a3103fe0bb444b89f5063a0c6c6be807903a607745458a6510aa2adc3368cc10da2028450f845f01c23ad244bc2ed0ef2290451885b91cd2269c047889714da19bc268872d1d671d345394897948226144a48a310f063acc5458669112e1f4a0ffc779138629dc1a48925130a25240d381ab1d5e27d418d8d7d03a607740ff8a8b14ca2adc3368cc10da2287c22f8eb58a62125a757c9c31d5e3ace73489a7061a26144a4877b0f06299445980571982223c4428a1f054207ac758c01b040d3a2e52089c314ee28c41a48925130a252415e87fd15320f944fa8a8b1cd2269c74582e905d606ac04783189d5b03941034e8b94822a644fa8a311cd2269c4c289490ffa0f9454589c314ee3a141a48925057a16e41d5838307022adc75682ed011e3a2c536866f09a21c5418c889708fe1f4c3338a649d173a2c7534ead857a069c1738ead1d5f29b4337845309a21c5435086a308fe11c43a687029d5b24944c289491d4e1f343328e8b14ca022c755c0b31d5311fc2cc4ea78e3613743904d718c3e290431186250c26270c53b83491d0a24944c28949057a296c0da8e95075635c43bc8e411ce629b453286731d4e27d46be8be29d4f330450f8e69134e006c23f8bb9040935c6520898512921ff454c83e513ea22cc419888f118639a415089a71bf2287c6b88cc114c93a6e5188925130a25242dc87811d362a2c45985ff156e21ac75185729d4b1de44e18987034e0bb40468ea514da19bc47087350e5e13243ac8699008a17fc2b94ea58ef226144a4877b0f0229cc53288b30da619b444786c90542074c1014e978cda1d3474b4ea3946210e422c8a1f0a62237c24c801b03193a863bd8a7314ca19b436984530d413a7e33787590d453a7600d84989d37261c3bd8a7314ca1d8c74cc66d1d2f1b4c34e4e73836a197c63887871ce5390633087831c813a560da8cf09d271cdc748c4390d153a3e0da868a91bf24944c286550cb2138401b88df0bf13a363338a8e9d1719a418c8a8b07ca1e0c3fe4e898f1a1b1a743c5ef0bd62ada742c3491ca70af47294e8385da15663e685590d0d3a060d581b1184539fe2cb859508fe11ec323805f03ed39f62ee854717dd39ee2a48ab29cf317ac72d4e778a9e209a73ac1b50cbe31c45cd8e738d0e2a2c2738ab69ce3)) (q (ReplayFast.packedGroup 6 0x383c24781dd08d93b1e15e8ec68ecf1864729861f0c260af43b389c3134e29041a48e690b3e27d41f18f4e8ecf3ddc30985fd0ba61744088861f0c263e4c4a989b5131a39a42cf89ad0ade15ac68b80a709da0e9c02287f50ece26fa7c9c61f0c260af41a48f931f37004c00a892d12760c7c73489329f270d2458d8e850c3e188c3128613057a3e4c3fe838b071e0eac1408a8b10822adc438818d0cb614c440c8f969f3306d47204f979efa28f450d8e0f19823e560ee8a609f27187c7c7c6131f170f8c40c8f7d9ed23dee4f88e691479234e36b8b7e8287050c7be8f811ef63dd473e8f8b149a17bc2f588d29efb1864729ca4f1c2f206452541438286394c7c08e171efa3dd27c1c7550fe93df62f785eb1ee2234e04d83470ffe0f941f387fb057a3a1458d82ed1c6606d40d58f831086013c5cd87811d02234a70bce171ee93b1e1d58d6e9c2f17bc7b887ff07ca0f9c1a48e85163638cc70b4e538bb60af430986250c46394c4a8890b125e27044d985d302223b1c4c6834b01360bac1d48e871ebe3df2763c92f1216254431186251d8e3df63fe8ed1871e0e2c12882811d0e2a2a763c3e31efa26b2729ce531eea0d1c326809b1d8e01a40774ec78b723b1a729cf750c96187c30985b9057a3b447298069130225644a6896906920f8c18e8e0f016607744ba8ed31f0a16627b9c45f092d394e7b88623057a0d247428b1b1d0e394c1f189331ebd3b46325861f0c26176c7688f7300d225344b480d10b2a16642d18f8588be125c4b04ed1934a3b4451f4f738c3e188c30985db0b720d247428b1b1d0e3dcc7af892d12763b4606885d11be710c42cc414386fa050c7c28dcd1be626b44f289591f1e3b427c2c2bd0c4a188c30f8f8512a2242c49789c1136626b470a83e315323afc7158e0f1afa026c5f78a8b05da065c76f4f859f0a3dd47bb85b91ee20af47c98e539ca6004c00a83231265394e1a48b1b1ca53e4e1f18f9193ea3e2640c89f08287050c7c48f811f1f3dd47c5c7ff07ca0f9c7c58f709f1b06ac1764f8b9eee3ae47c14f899f0a3e027c3c7550d453e167c28f7498070af41d58c029f0b16e47bb8ec79f0a3dc404d83470c46189415e8f83009a3b1c1764f8587ca188c3128f711f07026c1a382bd1d0a2c6c17681ab1dd2004c00880ea8287050c7c0c9c31eff20644df4f7d8c3e26d430980d10b32117c4a983dd0ff20d747bc833516ae26ea0a1c1431ef73dd47198ed11ee13de6068833503e63b547b3c47f16693b463ff83e507ce0d247428f671636385e7688e168287050c7baca31103228b20a1c1431eee3dd20a1c1431eef01bc035865a9eeb16e47b88f7386922c6c7298ed192923b0e40c89449ca70d247618ed08287394c30f8f67134a050c51f4f67869235c20a1c09d0756184c06885950b4600a41ae80d10b3204b40588105030e050c0888cde9ca73d9c72983491ee329dc7b7c81914e13d9e30f8f671edb29047b5c81914793d9e7b3800f001615827b3c7f90c263d9c00b8015125a03442cc847f0d6a25027b3c3e50c4618943098f5f11662adc435818d0cb614c47b38f69934e20644d14f6781a216542d18f65943e3d8e40c8a1a9ec30ebc3f4825307113d7e1f383e515153d765bb8511092d3d6e3a288da9c970b0c7254f5987f23d1a7abc7ff07ca0f9c3f587e70ca63ae41d784e315713d564aa8931121a0f945458ab7075e1fa43a2825904ba274c6fc89cb1ea7166c6d24f518b523c3a653cca713a93d3e18e8f4d816616527a5c3af0fd53d26275853c9e8f255c0324ead8bda2a2c45980571dd22adc44788f9000a1cfc27184e705421e2432d85611cc63ab2732ceb911663c6443584e31cc939fe0688e7f06692e062f68b809c0f381c6474f458cda2dd270ece331d72195445981371c393d0e1ae8e549e8325b449e89191e093cfe25e88cb006e24a40034f3d9de22894781c5e1191d05960b280810235057664783ad057a0bac0468e5314663a5452e8d831312249c2ed85f10ae620fc22c885707162884781807b02ca0574050801b01d93cee2978461092d3ce60b5816101d93cd60b7861d15153c361d68c8f1b061fa42f883ad057a26244a5892719e2394c17581ab10862234786807b00fe0e343e9827f1db93cb670a834b1e5a2632764c2bd19e20e243fe825d1d913c6e4f98f1b13493c566c182bd1e6a004c18e893296fb2df42dc8c8f0bb63c5479889231e6f2c044874b7d8b72323c2ed8f150ffe323c309861f0c9a3cc45be89171cd2242279ac6230c4a323c2f88e53156e2a2c3fe82bd075a0a041c44e399c720282799c965122a16e451783491e630af41d68c8f1b060e2c3ff85f10c4a3c0a72dc5f11cb53c764d6898d1e5a0eb464787e90be23c743fd4f218b3e3c8278ec7371b0626b44c68f2d125e242c4a989510ef220f44de8f1d136a3bec55b824d0e8a26fc4dc866f0e5a1cbc26488e1008a1a740c980a70da61ba44dd80291362329e6538d129e5f1444063c5870b0202140634f2d8c26187c73489b499e724bc485895107ca0f9c15e83ad1e5a323c6c187e919e20bac2f8825d011e33cc4188bfb10861fec434888711da20f408d8747071a06bc11c4f2d925e242c4a883ad191e360c3f48cf10be2097478c4f2b80f215342c14f19956e3c645454f298ef6298a793c08d0add) (ReplayFast.packedGroup 6 0x242c4a885b919e61ffc5b786251b060eb464787e90be23b223b3c1431de21d9c44b8f031e66289244bcf3d1de23bfa3b3c1430ece186442d8f41123225b4798485b8aa63bfc5be47678aa61ffc77f8f031e8119ae369866d0ebe1a72249c5e30925135e535866114b1124e08985c083ff170426d85c682873dc40ff8dcd0286154c26b8949130a24944e1881d13ea124c4d3835d0cd639a45208f070ecd19ae4d38dcd13ea270c3ff83dd0cd6269c6e689f5130e1fec3bc87ff07ba154c2dc8767148203447908f79066217fc2e48a650faa37c43bd8a6c8ecf0d244c289490ffe0f941f387fb1b9a3a1446e88df031a21ac42d8f2f1165124e26b89c3069220744928985129207fc0a18e85180637b43b38a4f112e2c2c2498a40912f1fec3ff801b1cba38723b3c9c30692300c7428dcd13ea1ffc1f283e7057a1d9c52089c3069224944c289490ff6154c6f78a65173639d452d88971d4a06ac7574def93860d24492898512921de42a98ea314da39fc7508a5b1d4a3a6a3b3c9c30692300c2a98e850b72237c492898512921ffc1f283e70ff60af46f783491806261c492898512921de41f382bd1ce229b43c08ea11ebe296c369866d0d8e117c2c380df1f1a1d9a738c67309a217442ff8df09bdb135c4e181ff103a050c6f686410927293c1a48c031d0a24944c289490ffe0f941f3849314ca2e6c73a8f5f14b62adc26a8e5d143e166c22c8db289270d246018e85124a26144a487fb0ef21ffc1f3849314da1e047508f5f14b62adc33688d31cba287a249c34918063a14492898512921fec3bc87ff07ce0af43398f6b14b606d474a83831ce2166c50f801b1eba124a7b5c6730e9a1b4c469869b0d8e287c21c845f1ec7006c24a4ded89ae270c1a48c031d0a07fc6e689f5103a24944c289490ff61ffc1f283e70286154c15e85b91bda18dc3198def130e24944c289490ef23a8c5368ea114b61b4c33686c903e60192751c67309a211fc6e28dbc9bdb16e426b89c30692300c74280dd03fe2074492898512921ffc1f283e70ff6050c2a982bd1bda37be5328b9b0ef639d47af884114da296c55b88710e9a19bc7518ea50d4537b61a48925130a25243bc8ded14da39fc7508a5b0cda37ba750c7811f3139fe04682ed034e06d47508a5a9bdb19cc5eb84d11bda3e4c2eb44d789ae3dfa335c66b0c8138de0be85d68cd7167c73f44d7828607fc33584d70ffe0f746e68f691f1238dc320859f06ba39fa783c3490ffe0f941f388dd1e0e177c32a8eb9194138de3ff8ec306920f941f38dcd163623747198f071c6e2104438818d1c9f196427086549c6f3e243fd85010a222de40c6886b10b6031c7b586371f15135e1a487ff07ca3a1458d8c031c663b0c71b8e171ec63d7c55b85df0ca6135c2df85c30706393c0d58cf09ec719043fd85011736191c0c08e411ec62c5c40c8a609c83006c7ae4e379b9a1ffc7c48e330692300c58d8e8507ca0f9c3fd8e370c6e18cc7c58f5f156e39047b185311d3a13943294e418bfa166c7878e409f171de45cd8781103225fc5348a610ce611fc0328f1183e61b4271bc5fd06921ffc3fd82bd1ed638dc288878116f2161c06f82eb05da0e9c0da881914d23e0c52b4e379ed617f4719834918062c6c74280dd1ebe2adc71b8f630b6a14c42b584391d3938de7af85fd0692300c58d8e8501ba0f941f382bd1c8211642b9808d1f260bac17685d7074e0e040d584b90fea3e0c3b387371032160c53487cd0e3d1d9e05b83188cd70d240ff87ff0286154c15e87671e223e2c70b854b0fa619ac58d85810b0606d471b4f1186921ffc1f287fb1d0a2c6c6018e331c2e3c447b1801b1eba39747ce4f11890a2c2c7b58efb8b3634fa585ce330ffe0f9c3fd82bd0a961f4c2c086a916151d9e2fe85d10ba61d9c06e8ec79f2639ce21685729c83015c47c881914ae06d47398e410f1138767ae8e3e8ecf38cc1a487ff07ca0f9c3fd8f8b1ed23c447428b1b1f1e16a47b188dd1e0e3bec3b3853110d6194c45984e50a22123a46ec7ff07ca0f9c15e83ab1d8e38741754767956e0634298865883ff07fc7b845f9828e15ca140c59b0b2907fe30c81430aa60a040ff8a4e85033dfc3b3861902863a142fc87fd0502385a236c01b08da125a140c34b18062c6c30982bd0bfa3e3c2e98111071e0e2c140806b00d203bc1738ece8503184c2fe85d30c3e3dac140859b1ec63b0c311862515163e6c55b45f99d0a0d2c601861f0c4a18642a983e30bf2385c1a58c031636184c7cf8f8e8bf30d2c035802f00d23ddc07780ed0bf2023c46e885b01953e7e30f8f6b0b36184c2fe85d307ca188c7b1801b1f363e7655b88911ebe0a8400a82069f37037400d8531093210e47cbc5731f27051c0564f8f8bfa15ac7a7c42d0ba11d9e30f86230c4a184c0a182bd0ece25244c289c3134e29041a48e6913ea0f8c54c8d7d1c560c7418d8057010a02040ee88f90fa60e3c38b87888ecf1d9c30c8e170bb6187c30982bd06fa174c2e881111f1e0d247a7894d12d239a42cf89590ad615bc68b84ed011a29f41d382ed0fea06d43b589709f1f184c2e8861f136a26342cf8f7d885a15aa7a7c61f0c260af41a48f9b06923b1c58d8e850c26176c2e981110c96187c3118625057a3e3c3fe838f05022a2c6568ab71612139440c8f7d1f2e)))) (q (q (q (ReplayFast.packedGroup 6 0x101c1ce4fe389b2110a7f0c1c50eb21d5c181830702a60112554c1af15513a263398e889fbf0ecc7eec7450fd13f6e33182bf0fa53f661ac832e9fab005c7ea4fd78b3a16427eacab71f993f4e18e831b016a02e45484fd186d22e9a7e7c17901a93f36287816f15153f2e18e8283063d3f260f8836304513f1e04782c105d52bce7008af29f8b008c2594de98faa37a27e1c4551db93f0623088969f7f18ac5cd4fbd8f1a1b227ddc4390ad53ee622d8ca89e2701bc0348f129f6f0a847284fb58a8e17027d9c1eb1f630a841014faf8332093c11c4fad88d616127d5c19d03753ea604d80ea9f4f0e2438687fc9f4b15144d94fa395163e8677187d29f3f19a44134f9d811a157a7ccc011002a24fc0da820496971da45a54f8f9d9e06d44b84f7b802e004c2c24f6b91663d5641a801e9e9708247a2c20504ee0a82756c03711a1234e33688d2888f111c40d8eac9e7b1194768c6af0f9a1602756c15d13b1329e2f98b5787621faa583cce51cb62fea223cf3d0fc605744ef8955126224344d589db103a111c58386130c4a188c30f89cf16ae272c3fe8ca7138e3854161831d1c1e35f405981d515161654756898f1da2167c4e64ead816a0c62653c61f139e18644e886230c4a184c4aa8931121a329c3bd8787151622cc46a888f1e963ab44c78e69139a17b43f587e7075e0ec47324ead869a006c6fc82070d5a125424b84df0c961fac3f383af0d021d1a653c30d12aa24c44ea8ca71e8a263a653c34d0036329c13d8285040d329e4598cad111e2c7c7a58e5096af276c3fe8955126224344d58ca713aa1e1c77d89cd0bda1fac3f383af076239941a68eac960f1ffc223c9db12aa24c44ab890d13560f9c1f183e5088e184c30c86230c3e1fe44e88f5f116632b44e78879111e2c7c5ab898f004a0d3458389cb00363d2c6fc8e51040e3ccc7aa865f037a0ebc12e87e89eab006c357845f0b32398c05982cb01d601fc3e94f4b854209646fac3af0fd12c1e4d589551262243465389d51e662c1c4e685ed1e963ba2583c59b0b22117c357865f0cca274c4eb86e90e9a2c1a653c9570dba2362223c3e3138e0f941f389db12aa24c44ab890d13563dac242802919ca3d5c3fd8e5b0bb617b43bc89cd088e263c78c835d049a0ebc79087e9139e1cdc3a0874513ae274c337872f11c21a746fa86d3014e064c6534447921a25544988ce51eae17b44e685db1cb61fec1f3801b1c823d547af8f7b1c7e273c6b283af08ca1fa424a8745088d3dae4d587fb13960f941f389db12aa24c44868f6b069a263c6728f570bb617c42f68f19139a0ebc2d487e91e1e1d144e94f7b99ca3d5c2f88f7a9ed7272c1f189c707ca0f9c1ee895512623dac4c7835d1f1e1e144598cad106a223c42f801f1f323e6e103820504aa0a827ccc98f138e074c356833501a2031c4e74f8f93960f8c1f283e712aa24c448689d51f1e22cc6568835111e2c7c00f8e51054200c401a8f7a9f1f1de43c089d71f1719cc7bfc4731bcd3dae4aa8931121a33947ab85f10bda27347b5877b0f0a275c71f83af0fd21cdc3a289d30dd219bc5ba4f6b921a25544988ce51eae17c43bc83e513aa1b747bd8b790f0214447b589d70ce62dfc36489cf03a6161c071820510a309544284f7b87ca0f9c4198e3f11f60ebc3c48f798e821fa27b5c77916f21e0428889d70ce62dfc36489cf03a6161c7acc0e3040d3b46161831d1c56152403c80811da215727a2c0d11e8a12042cc4f4592ae0d747bc83fb1eb12d5e309895707ba0f8c3fc89c706ba03447bc8599066a275422f8b569e83168c7334f3d82ba3cbe79789dc9e67199c0eb86b09e633e5c2e94f2f90322762782c6d71e8905760a18f05138a0574796ca791e1b206c53a415d991e0d2477885e11e1a057278ec839107d3c562a3855a9e0f206453a4f05828629ec40c814314e93bfe04685729dbb166c2b54ec980f2032275ac66d0e053abe13c82069d4b17f42b7408b82d6022a0d1c1a31db93a8e09285d29bdf16b44724b7d9bde1b1a0a1c14316fa33ce40d89be96fb33cc0a18b7d1d2b206c74a4ea192ca3a6e2f68f769d2b323c73ac5ed1459387622c857096fb050c679881b1c3a1864525881b16fa3a5430f8613124225f44d18a3d1cea39a419d8f149d2b187c30983e31ce93a1673489689ceb3dec4d14b7d9036037430f8613147a2df42ed8c8e9c3b050c6798e1d103639c67818a4a9c3b050c6798e1d103625146e68eb51036268c2d587ff07ca0f9c7388e75143539fe3e686869ceb25f449083ad19ca3c9472d8c8f0fd22adc2ed87451b4a295a738c5ab12fa24843ff83e507ce23fc4728a6114ae2e6c4598e37875a323c6c187e90be21d145fd4e1d8286206c4a2814319e6206c2dc87ff068e24844be8f049c0f0ddc47f4def88be37b62a2858091ff16b447f4a978b422a5a583c4590d3612cc32e8b069b6f2c8452d4cf391ba050a5beccfb1f26174a585c81b14e5237640d885b902e29ca3b3ce370ba1050e0a1876711ba1d9c0a1885b1c0d237e3a6869a90b71d9c0a189c110b60cec1a38f1b1b6e1ffa42dc85b11bb3bc4517485b9382216c703489786323d7a3b3c1430ece0d2444b8ef11365225e3b38349028623741a48f2d06960cfc19c87ff07ca0f9c1ee8f1c8ecf050c3b3889711bb3c0c4db4897925e) (ReplayFast.packedGroup 6 0x15344b38cbb12a634de36f897e9977066c5fc861f0ffe32ec2b54cbd869232f265dc96312e624ac033890708721a1c21781b5035a255c7e08ab512bd2c560cd8977162a1b744bf4b15962a187c4b9807700ea01c425a84b708be10e42c087cd0ff61de4341873717e92c560cd897700ee01c436b8b15096a259c22f85451a6d2fc619c810d17e2253a0cdc07700e2187c0cd8ca312c632ec4b385450b02117c64f84b4994724ac03b807500ce241c2328be70b0e3b443e6854d0ef21dec3c287ff0d6625fc4bd816b0e9a398c65187ca833725cc0cd85db161e45444c34cbb9976327e374897e8337187c4b985770fee017402c86490336253c64f865f1f761a1c8a7865f035e06d44a9915508ca258c8a28cbaa2ab24ac03389070b02161c3598ed10a9a0a143c28b69104e29f60b58cac833725cc3fb857700b201743248c9f0ade3eec06e865f1256019c02d8059120e017434186870e6e09740cd896f14fa261c6108ce50e863bcc5b48787006e2adc4688a8b02d6425c68991538a66196253ec03b007a1fd42e98a7d078e3e4a0cdc65f1256019c483854b215242b46a787d30b020a1c05d80b703363fe264fc05b00b201744b385450b02327c21c842d0ab617742e8896ea2a3187c4958067120e33943f38c211de62da43a287430f0e414455c514f92ae4536054856ea2971a1c3e782eca29312d421584b6a28f2e1c2328963228b1bdc4bf4b9380ea01cc5c951438eae11443968525086d45061f8913f028e2a7289fc3530609444636c9110a27b0f54551513b878e352a6d4c7d11b5144e64f08a0d19c62812846c333211a0cc289bc155015d44c6183830302a644c289ac2d1060644ce1e183c5008944c61388044a25f0a1c30f8ee10a8a05ac2c0851117c544b630f87fb0b021444235512b8bc218642e151298dc62cb2809ced10b02161c3c287cd0a9a404a893c3bf02420562892c29b082201843d851238b3a15aa890c4fd02ae011288fc6191a9e156c220843f1f6a1ffc75c865302ce0a1c5534e1b8b8e16fc0b381351c3544767f38686a2371b7c88cc1ef0d9130b63a18c2ca22f0eb41d983ed114e2fea88ace5b0ca6195429781391571444e33982cf05a237a4278842d08621b1c36881f51966444636f8776a21f003c006868aa21b00dc4778746a21719f47f34bb987c62a6418d87791771442615d8e22a20f054c0565105887215cc04680ef1dba12244b1510385761f4a62cc5d718b21762880c103085143fe0ab814b074143f63f38d830be217b46b550fb901e191a87cc0a70b6943de31487faa1eb19843e950f38b5202b281ec265207943c60a48124a1df1de436850ed849609ca875c263048943a60a88194a1cf0cfc15d82e8a1cb0e3c0cf81e8a1c3187c3294aa988822aa2365c6730f1a1b2a86dc65f21ba436c86f90e0a1c716142878582a1b72bdc46d90daa1c3398c545820304b22ada86fc1db1d961ac286ec1b321b706b45554d9b86b60fc46cd50d9835e0afc17650d787fa43561ad8334a1a7026c85950d181a60cc2867c6730f4240ba866c17901ad432e36f8b849e8b2adc41f8891116a110c00d8f451bf1432623290c78a9618542c050c58c6e1652861c5e90fd518b631687fea183034c19b50bf83b62eba85ec7f7088d41d60fb829920e942ee2f2855aa17310a43e4881ca16f20843f550ad8a9642b285ac3fb01ad42ce0da8cbd0f9e2be2858c77b0ff942be29584b0971b02cc5c650ad8c52160a855c835003942a631487fea14f152c30a8582a14b17b46224fc98dc63f22851c5450fa542861d39082a13f15142c2509d8ba2426e293872ca1331e8c31c8808a12f05840b187fea12b1eec404509386ba42460688b5aa11f0cdc1ae80d6a11b0a5c0fb508b8cba1ac2844c2c10fa53e1e3378f86a10f13a43295085858e15243e945058cb6141429950838bda1faa840c3c7061141fe2f287eaa0fb151c2f2855ca0f710241ce507984860e9283bc50f0d5d41d6148872ea0e72c7c0f4507184861cd2837c24707453c2e0d88f0a8c5f18bc2308580a0db042c835c10f02e6036a834c6e30fc1419e30a8c4896db07745b6506583ea1b42831c781116541861f5831d02da1ffa82fc7431d1e417627287e6a0b701ec08c505987d602e418e50578c321ffc2e083dd02220e7a82ac3b91062228a829c50d097541463108ef8a09f03142c1504d9062228c1db504b87820e72824c3d10611411e1dd839c9af30f9c6bc504589be13846225043828204f461d50418b46165281fc1af1dbd40f61c88244a07707bc154829ca0730eb43f45009a012174a81bc1ed07f20cd281ac729074140ce545903187d235f43fe502f84861cba816c5fd0ae540ae81387e6a0531e3477650278fa619ec2ad502585da1a042b050238a66062c32d50218c22174280fc1b50d0940760c1817d0741406e3318ab2a033077410150178f9a157a80ac3770fc1404e35980bb1cc540462208aaaa01f1514624500d830e1952805c79f1bd1402628f85d6a00f06dc61950058eb21d5c022500383ba0c7c800c0c3104d3ffe1b88ffd81520c127fdc041007e1dd27fcc467151d3fde1eb83d900893fd609085d69fe718746874ff1873e09941d2427d84fa067c11b4fef98da0e8c14988469fdb071434e4feb8cba3eec3414fe98d0a3f9e3e782e89fcb)) (q (ReplayFast.packedGroup 6 0x254c605880d0cc6073c40a822312ee074c40f4c0b807615345f38977039e2052406cb1d1306017402d805905fa3d1c53e8349067203842cf896b0c3e16a44b180dd1256241c5598319106a007479d8c0b130e2da4495807500e6019c1ee8f5f101a10a2605c05d00b6016417e8f4700ce241c7ef8b0694fb017402d805905fa3d1c070859f12d629f462d8c811816256a53ec61f1256019c48387d105820afc5b487fb16be160c413828714f9302e02e805b00b20bf47a387f70cf201d40398c8d1906254c0ae81b512be0ba41f88c0a991b00ec0e74c8380ea01c440a822d044625dc0e991469903316c02e805b00b20bf47a38b1d130601d403980710576318c0d381b512a6088c0e9831b063e0f740598429020a0e9c8b74c63857601d4039807121ce0bb41d3808d0852326c0824c5b81c2167c4b5861f163a260c2d489630aa6037402e805b00b20bf47a3892b00ce241c1b9835d12a6256c0da82bb21ce0bb409e8f2b0142214c42a8ab303aa0c6c1f483eb1e49038602e805b00b20bf47a38b1d130601cc03880e112d62fb462f8c5b12b60aec631837312a606d479382ec98c701d40398071021a043c059916f19020c725c9c3af1fb90bf66418c35130e25ec39c86611726259c63185db0d0a1a0c17e8fba9907016402d805d186a261c63185e112de176c60680391906175c55a8124990730d44c3805900b6017463185e12309318e61a8987181a1f9c3f58ced0e6e1d0c3a283a712f625fc75c8c83067210541b3835312a6256c6468c6312bd32366bd892b00ce241c6538a9905862fec6be88b2990730d44c3807500e6016c02c803900ba10a41ee8b690ffe2fb43098619191a3a8c4b74b93986a261c2f6897f007a00e42a98611181a01cc64183bb1726256c6468ba312a61f9c676873712f6318e54e912b0e5a1de43c68c6312ed44ae088805b00b2017425c912b2309323602d805900ba0f743fe87ff0ef2184c30c896f0ba60e6460687e719da1cdc397897a97270d4c5c94c83986a261c2f6807500e6257c646895b06a6461c3bc8c830ff9461e4bf8c0d125601dc03a8067120e1f9c6768ca70e6e25ec7ab87cb230e3712646c95f1af217b43fb807500e6016c02c830d153237342088623231a0ce4646518d87c60b0c2f6892b00ce241c3f38ca71ec235f43a18ab8a317069c34251898cbe1a0a618c679161e30c2645cc8b0ab5461e02d805900ba18648c2c4d112dd460e27484e30cb53c8e3118f22a303072c181517f8cbe1ac28bec2cf1fb145ee39c8661185645e634283a7034e0c0a8bbc5e119d945d61cd87d6a2e7073c116517183f6088a8b7c08d05d602a44ab4daf88a636ba8b6c01b1e7134a62328d28a2d724ac0338baea2d31ffc8b3c16b0b052e4e1f88b92a2cb17dc3f551638bea10ec2ad516183ee0cd28afc35b1a353bd62898ef4a2a31e1c3fe4bbd88722ef278fc4d10ba12a0e36c8a8298271f5c606c97f18263032752c1890ca932ee20987f4982732ec60986a70cda2fe2609c9771d4a32ec5f685db22a2304a65dccbb0ce23c7a8aec857013d456e046907c9e3f19dc78f5159875a0baa8abc7430fcd3e863a185e70fcd3e364838067107e24ac7c681d7104d3e364958067120e20fc5fd8827110e0afc11d81a49e3f25cc32e897b05fa3ab639c8684997732ec752c67112e532ee33b897b0e723fac65bcc1f12cd32962df870b0ff52fc65f8896a992b04dc63dcead0a652fd6467853297e3016c02c805d0c6a17844b74b158bca1f9a2bec08d01dd15b615d82bd18f6256a270c5db0ab9066e15f8f8c81c3066c4bb80e11f8232ec059807300e2016c02c805d12e6187c3ff84e10fa215b418880bd129e0434083836906e6023464a8f468adb32ec270857d0a9a1f443e6819b12ee03844b98bf90c3e2c544b18bf112ce1ffc3fd828702d6016c02c805d12b62fd47a38ca50a0e123c4bf84390dbe15b44a9808d197932964958067120e2a2c656831910be06bc0638687069610e486c808d0ad913860cd897712e6187c58a84e112c632ec3ff87fb050e1de40b5892b00ce016c02c890700ba18bc2c08a8b195a117c652895b17ea1b447a381f11fb6254c4138349036a01e416082ec994b24ac48380c3062a3e825fac61f19761ffc1ee80b316712fc6059807300e2151421f855f196e02344ab8107129e02f44ad8b7d8ffe0f7459c44e1833619d44bb40e1833625dc33a8b1512c6066c4bb8cbb01662fc45be897317f2187c07089670ff61de478f86c681c302cc495807300e2019c4838545087e16042ad855f08be023409f8f2b020e253c05e80e112b6126427086cd03a607c44a990dd04092df60cd897717ea187c3fd87791b4a2df44b34c3d9a8607d25facc3d130e01dc03a85db0fce1cdc30f87fb0ef22fd261ecc3d0ebe25fa61ecb15033625dc65d80b317e2016c02c805d0d361a7421c81a71d4a3d1c65b8967194a02342b48c3d05e132de03980710a8a157c046809b196d3a9634e81a70d3610e40598bf112c601cc0388fed12a6114c4b385450abe10ac0468107129e006c10281d30d9932962b78ea519492fc6039807117e1455606d810ca29f10e45de87e6997732ec0cd89770c3e161c22f87fb0ef236f28a2c7790d9d32ee0cd897719763f06369897e99772c540cd89770c3e161c2c18e8b0f9a) (ReplayFast.packedGroup 6 0xff44c582050ffa1ffc07686ad0c9e125a643c97f130e025c4b986eb190d3236068835d22c1321e16b809712e6303462acc550d45261e04b89730e6e1d7c01c8986990702cc7704039807232da62cc09b067a0baa609c6e712fd301e2298572807300e460348fd8dde23f25fbc6231735257e1ee831c807702a41b683068073304c01d809712e6303403a807100b600e4229895f0aee2fb42b585730b3e02b40e287d718fe0bd48b8495f812e25cc22987d90076303464e856b0ae6257c0e280a90d421bc42da495f812e25cc2298c9d0ae602342b5896b182625dc01d805b00b200e402e8f47015a16a4081896308ca257c375897e92bf304c4bb803b012e25cc606807500e21a8411581a703a61acc3e787e920720bb41d38bf712bd304e5f9803b00b6016402e8c591e8e304c81c895e9827025c4b98c13007631642298c8307260e5c01d807500e600e43f385db085215cc1b980ac9907025c4b9805d00b6016401d8c5908a600e43f385db0bc215ac2b9896f015a174c2cf8c8698b3025c4b98bf188a632ca58ec1c512cf0d9c18148fd8b56019e1bc87e0807b096c12b820280772c744c1803d12ee254c033895b06860774606805b00b201743f387d70bb6178415c896f06360f7401d897b0cca1fb472486b10d66262c6d4877917e2202201dcc0d0fae259c04b8973181a00ec16881c908a623f435186a10ad61d34251870280cf30343eb805b00b2017416982cf12be40e47a3403d812e25cc3f18c0d007600f40338c831826333c167845318b2072472b84d10d461b4c3b94c8380b6016402e8d4512dd2e461698b3280cf019c4c58b910f2625fa5c8c05b181a025c4b981f51f821b224b3ccd301c313442eb4067963a1f8c3fb87e70fd220741d385f30be2260c4a9895b068635ec04b8973181a24ac03389070da62e444bd8c8d0ef21e0c3c089671516253c55b8c8304b6095c4b182031dda03840e9896b1aae2da2646c09712e61b4c61088d712d5259e04b8973125601dc03a8067120e1de43c1883d0f96255c054896706d21a641854c838be617c41a18d7b1256019c483801b19061e0c3c08a8b156e096c12b8df89907176c61087fb12d6192c3268497220a1262640c65f17d5318e2188de8986b0f1c3fa4c31887e069c2b0808d0615259e2ed85ed12ce02a42b94c0586da16a40548d8e9803119c7f94097812e25fa5fcc2cf15892c3e680831e901b0aec18f456d817203b204bc09718090bf633181970d0905761fe8bda81c302cc05e8b1712d5025e02e805b00b20bf47a38b1d1306019c48380e1129e0d2c2b68953036a05743e687d1203e1a1c17482ed18ca097c27380971e89057602e805b00b20bf47a3856d12a624ac033890702ba261c6c18fdf20be3f6c41f880d0582209a406c90700ce2c744c1805d00b6016417e8f4701c2253c1a5815d130e3f7c6c1856d12a6417c41f8fdb036a24ac176808f104d057633c880d17f22c744c1805d00b6016417e8f470fee15b40ae895f12a606d4070894f06960f0458782ed18ca02344b387f51d2615ca587c05d00b6016417e8f470fee15b40ae895f0782254c3e78c31203d203602e805b00b20bf47a387f70ada05744af89530cf231c439b880d130e2c3c53ec3c10fe92036406805d00b6016417e8f470ada254c63881b51642139c32f892b00ce241c6c18fdf1fb61f4c5fd82c11565203602e805b00b20bf47a3856d12a631c40da8b1d13062c8427380e1129e0d2c32f90df0fee05743e882e905da0e9c12f8097011e3e346188739130d15b602e805b00b20bf47a3892b00ce241c2b68d7914fa203461a89871c6e302c459480d963a260c2b68a7d01c2253c02e805b00b20bf47a3834b180635e415e81fd1256019c4bb880d12b60f8c6e68a99063a383c30c8d7d151632b44328b1f02ca4392406c07500e2203253ec07500e2188c5cd8dcd12ee256c406cd3717c115b602e805b00b20bf47a380e1129e303403a807300ce241c4af8c35130e360c7ef856d00a601543118b6f16f23ae45cd87fb07ba17c44bb87790a22210c4bf88ad0dbe0fb465a8d0f0fd225ac1d38b7f08521b244b181d31eba038c600456d963a260c02e805b00b20bf47a380e1129e0d2c61a89871fbe360c0fe892b00ce241c53e8743006e210c55b88d1110a20344ad835b07e20b4c2b68d1b074e25dc8858c0b1516062431286590ffe14cc62dcf39091a122c34386b3035e079a605c7870ffa0a0c8bf480d869624ac033880c94fb360c1a5892b00ce241c3f487e7074e17c42b68ab712b6203615d9059206515b603a807306b60fc421440e180ba016c02c82fd1e8e0384406896b0ada259c06e8b1d130624ac033890714fa256c19f8d7b18160dcc4a981b505da027404a85590fa63b8c42e886d019206347e58b791515302e58e898300ba016c02c82fd1e8e0cfc070880d12d615b403a807300e2318c0d381b512a6088c0e9831b063e0f7405984291ad2041253ec80d12d60bf4039807100720d740688815816204122b6c2b90ada0aec7a1895a901b259c02e805b00b20bf47a3861f0a8a3a2c5b487fb16be203418a816b050e0af48b5480d8a8a187c495806716d21fec3e9865f0cc244ba070c05d00b6016417e8f47163a260c33c807500e200ec070859f0b5225ac4b1861f14fa0ce419f834912b6))) (q (q (ReplayFast.packedGroup 6 0xa6c4c5522587f60fe44c552238cea1b42910c7a10f3e262a90fc7950f2e262a90ec87b107d486e2689196a4330b3c1aa8d1aa42f0b3c1aa91f0a42b07cc75d8598a42719c48dc5211906a0082907c7a31011483616783551d25482e68280af007e072a904c34d003603aa903c34d00360812587c6c903e62c3a902c269056d480e3d387a9131548060e391310d4547fe6f58598a3fb11d42c951fb880e20228fcc28b056d47de1228730a0c71e0c83151f586ba2d6a8f9c0a5060947c60f88332a3df17942e251ed8f921efc13951eb879e0f3402251e98a8e39328f3c1d303ba326c4f551e599f6448c0a984fb0089478e2e985d10242132402251e187922aea8efc6f90b4e0d8c3f051dd83e20ff486b8bdb019a1f5454d8aed1709476e4098a3ca3b30e8c0bd8126a3af0efc1de804487970f2c8eac3c90089474e1f8832ea3a31ff45b78be2a27b0e648c84039807244f2890c039224144c601c9130a26b00e489a4af380722bca7fbc0391fed2d2e01c8b4aa00b00e48024fe180723f8275dc0391d753b5601c8ed49be300e46f84d0b8072342a3b1c0390ec5348e01c8d2295cb00e457248d9807223623b2c0390ec92cc601c8b30958300e45604aed80722bb2571c03915c52bbe01c8aee804b00e401240278072009a573c03915cd011601c8044957b00e455e4aa380722a8a55fc039157d473e12f904ca39b152454851cb89ce20fa8e4c1b715ee097c17451c78dba1e5423b86cea38b00e42ff85fb0089470e2cf8570a38302a40a8856e9d5b198475651bf84da073a032c0390c7218ec03251bd8072342c3b951bb89f613f42b951b9807207147f686a109f644c28dbcc250f9e0c7a899c039226546d6138826f061536ee05283691b7546ce2a2855d0caa3cac09b80df031a027c42a886ca363187c2a285ed1842360c32a8bef1d721ffc84b8287194146be01c86e1096212b42d68024a35b00e4551872ea35716442cc85a301a946a601c8045158213142e84e6380720ccc3668e630d91469e2ec8b270ba246960a59170a34710241ce8295101134b60c18d2c9cc3361c7308658a343118c2978496a33f06d4343519d8faa466e3668dbd053207d28ccc5fb0bad465e399872d052a09128cad1910e61464e42a885ca3230a4c122518f80721164787869b0d4236c427e826f0089463640d89d8a30f13341234b0d8dca2c328c2c7a91011447e2ee8547223d45c60bc8124a2df1b4c364516b887e123a8a3c01d0929450e09e8ab6a25f1984615873919da1e0c3428c2d0282096c55b8625151544ae09083a2a23711d42c851178ef6275a716c6f71c5944161a289c6a1cb07740f181b8a0b717142df816920b53d2628a8f4886470f8c1618322a1bb111c4e4503783da2f6a819c0870231401e0f986c89ff32fec44382369fcb1dec5c44fdd8ffe1fec2df82870a1a2f8a6eac6611ba93f364e482c3138d3f0630a86529f7728040da89ae9f7317642e88f8d829604927a3c03f0c212ab60d78aac9e8b3c9c2ec85d102963d0e27a86109e4f1454275853e9e4b10b42ec85d102963a8e27c86109d2707b41974e8185361eba736c7370e5a3742731c17f15cd38de011822c9c5b008c1154e058532262a6f5c0391c092ee61618bb89baf1f347164d5785ae355a6d7c1fd21792f961a58be482870b5c0a14cb58cee32d26bac7071bad33be19e8cee8f5b1cf480347ab8072051c022460d8f56018c3d646098c1201043064d69876a445a6abc1fd088d34de00690dc955300345544cd3802e3fe2667c00d1d01050e3fb8142996f00547314cb5897e450a650c06b1941328e2178dae993f24747364c878ec23ee262ac5271bd530be3328c2e986f1e5c88d4c13802e3f32606c79d1ae92fce1ad903697db0b4c7f241a384a6068a38ac6710e292f2e148824496f712cc28b84b6961f2f2c4c5c03900c9261e4e081f114c5260e01c8b7a92ff28c453d8ee1148125ce0e486a292c70d946f74953811a025e22c85728073025c4b9803912c6327c4a9497b85860c7a4bbc2cf06a60ff419749538072258c04b8973089a254a4b5c3e31c1d256e046830492af02342b0407791aa2a2a03acca71c7d01c63f5865504be017684b911480b718642f08652807330dc5f9803880b3023c176403992fe262c4b5898b00721cdc038809712e601dc03a87cb0da625dc4ab8bed00b21dec544897a80b3016c02c805d0ff6353c4ad496b80e2016c02c805d0ef230843fd8d4f17da256e3098f4f12dd01c60388953812e25cc606869b130e25fa038c09712e601c4609898292570bec3eb4071812e25cc7e08070920f0b44599407180e225fa47ac2d3080e0cba038c07112d625dc232809712e63034375898712a62c3c4ad834312ae1a8c0d381dd1256241c35986b50f9a1f3c33286671dea3b2c3c5900311e92c3e4c3809712e61bac6068c55181a31fa4abc09712e6187c651494f8c3e161a038c09712e625fc37386eb0da6260c4a9807106720d241a6834312ae253c4ad864f859e01ce068908c80e325fc04b89730da625dc375895300b6321c4ab81f70c9e326c4ad81dd181a01c40598b0e80e3025c4b98c0d130e1a8c03980710fae0bec179810499370b3c06883570665193e04b8973181a261c35181a7129e006c10281dd12b6253c167801b06a60ccc19780b307ba) (ReplayFast.packedGroup 6 0x4bdc22984f90c22055c0aa869726854e3e40392f708a610ac5a193570d1e176c21c86d927164dcc0c18ccd271b4d7c324538b830618cc4c1898b05361b429c4d3770dd64a4a403c80726ad4e1e20b829304e54e16518854514814dfe515937f14654e0e64789d8a7030c241818357015d4df64e3911715314d4e9be80af06ae0c0c6449352a6ff42c4514537d861232245368a65216229ea9bdc15502ae0c229afc06126bd4de61aa932ca6ef111c5028a03216228329bad1eb25014dce223937193f64b5c2ad52db859e4b6a9b7ca7326db27646478a06a6d70d5c9965369900a14a297bcb4325ee4d5c0c185c91c1a4d3c5445327859e4c9a9b3cac7135d4d968f58304a6c710ac90f842f0da14d860f886d0a6bf018c208535d8b2645c42ec535190264d6a985c17b261310b42ec52f7968610b497b93090bb2201c9855309968610b41ee843926a24c249ab535b94e64d6698087e6a6af2d0c2169355a5ee17629a9ca31188a29029a8d2f7100e17629a4c7e714e54bde0a5817b024946568998308968746545a1842d25ee17449a4934d269f149c4c5534d8e620e642eb534b830631544c55195a32a2d0a9a4c29b15114c4615e82eaa32b10b497b8e0d131617442178c549c1b0a6c706919496874c445a1868f262637f265dc68f19952d0e65d8b4295e70b3c1a98af306054ce68588a03057a0eb47d39038a6371c341c44b43a6364c4434b8b430dce1bbc9769339085a0dac2099138a68f29b44fa8a6519c6270a73ace750fd54bee2cc85910b4a3f3a5a1d31b16864c441ee8f4f0c264d1c94986130dd61b4c97d844719fa27229a3d339085a4c4434b8413082a44e618592f30bad2e865019139135d2d0e98d83dd1e9e184c94993110d2e4c6c7a78b430d1e1bac216861307ba1f5c15c85d70222111c5d08a0a96870b3c1a98b42a68b45c42ea5343882a0c2a9a0d1eb06114cfe31c898aa67b1244484533ba5ae27f46248992a67310b497b533793b2050c5035335888e283258dcb1b12214cc63099330a62332ec988533388fe165a998c43925a54cbe3718fe4a65b0b3c183532b9f76272288bd11713a94ca64fb833f13bd4c9e1a98b6aa6234c6c98853258c66262a991c47b13154566503915913b14c862238a051402282c4d789c925331ce494c531f94da4c763bd8a64a637201c7a7531986da0c1298bc1cd04e5467e52e8a6f0cc2467a98ac6e320c94c4e1cb87d6a6230f7421c93091e9d4c3e21787d6a617184c40c930aa61b0b3c5e6530b87ba4a4a984c61325a54c1e87887f4a60b37443f444a7894e13cc22e4ba18ffe28345d089dea6071a2c52b53019ba229ca97fca532162295297ec29b05261cba97dc7ff25f3271453c89df069227145338ac713ed4bde0c1817b0ba94bd60a18a0b135e28049618a04a5e7051c09252f18dce4bbe37792ed888e281a975c44714154ba62238a08903f290c533881f14414b9e254856ea5cb0af45d052e3821604340a680b0a5c3199435852df945a151451e52dd96621fd296dd1eb25b30d4c18152d793fa15144fd52d58bda289a6dcc0411b714b4e3ff92c0a5a333dc96552cf94aa28dc5298a15259b119461752cb8d0e35d44eb81b513794b2696092c78c2630fa962c3691ff94b0e39c901ea583376453d4f299e5229aa95fca550ef6294a95eca7b254628ca8cfd19f13bd4aee95d8a64a5734ae453d519f938a467c52e52bb928228a44ea91b114714ae64e28a5d1bbe407c4ef52b786123f440574fe594ea29845348a57147a4aa47f24c4b94b629944e18c4b13b94ad653d861f14814ace30f8a36a563187c51c52af94ea187c51e52ad947a4aa42c052ab94ea29843f68a68a55329842328a1a99ef33dc52a866514a54a9e53d8a6d0fda2992952ca43214a28ca951c5ed0ab54a8653a929f947a187c949529d8c3e28fa94dca69137e295c4ec92998cc2407a94bc2af04e54a5630992938ffe29d2948c6610d0d4a3e15d8ac69fa70b447c94e8d9fa61f4c1f48e8c91070774441528d95220c6a945c045099237c2895d13322554a260bc80daa50f17fc67d43db8082010c1ed52858dd22dd2941c3df07c22a2a940c1c524ff0d9c185527d831219540b680eca4f7076c3bf86b0a4f3075c7d85277856a1b7c1154aad95f23afc5568560a1030b448404d679ace15ca93acc450ab6151c51a5273889212c42758436a4e301148f591f2a4df1f54183526d8cda1b1c36886d903e949ae339879d16fd2ef65de848ea4d3167c8a652678b3e4984054856f09f2342c7fb926583820c2a931c5910b2a1204067898aa4c302a48e1525f8da21b3c3368704a4bb19b436c86c8822f044c08b525b852e07d292cc42d0961495e0be82d3074a34b41328246a4ab49544018deb03e6495c3ea9230a4af07cc91d5255a4aa20249018ea8a4ab1034207880508fe19d4920832d0da1494e4318118a4a30344927c35d0669446e2cd911aa49b15c4925cdb1015949260688e6906c237ac923c1ed066949162b980f70ad5490e2ed856a95371b942398a9aa483262c23d91fea47f103c91ec0cd0669480e0699202a477430490192398cea48c2860c40f21812a0e3368a82a46f1eec368523581a60fec19b52338cea1f5a918c47f0da148be1ad91f0a45b0fc41cf522b83e20d6c36f92299cc6457a913c1830a4e)) (q (ReplayFast.packedGroup 6 0x1b7436f93b8a8eb1fec789947313d60faca385473a522374c39c906ea8e31e0c48d893f13a620f452d546f94d629544eb89bd13de06d4873546d8a46149c368546b84220a72837d06f138551a6a238a2ca8cf29cc51e90a5145951962328d0ea74b0b441dd92c49bab37549d28a769bab37544e18a41143e27d4a3289a69bab4c2ca338dd5133a28544dc9465146d519e50c8a3b134226f4a32c0bd2411518e184810306054b3653d8a65148229b49668a1ea8c317b4515545f98162ae29d0d3a1144d4ade16883bb256d517639693e30f6519160318644a8b703c42145459a77615baa2bc1f3065d4bfe4f583e325fd51564d58c61138d514e1bb810ca8a310b49dd4c79a7c6427463c544f87c627c2a26c2cf06b22daaa25d445145151269fa8a40a88f17b453954458bda2992a21c5d70ece0492a20c45f185d50fe3f58c2116d2187c3c3943da0a24452a1dc561145950e64098a70a86f03344c55435996e1acaa0bca99282e1feaa19c0bd1c9550c653589c114c6338c4f9542f940a26f4a16d3bd13dd50ae19780f5066d50a63fd94270ef6299451c90a51451509e5368a3b214a28aa5a1cb430ef629948418a2896872d0c5365425a3d6259aa11ca050fda280aa10ca67138a27dc0ee941f94de299c332881ea83b282c2f689faa57b3b6495e541ba59250664f88a99140d504e0c09412a82f187c4f3529da53a29e2a0ac1790b31504e0bc85d49db33b645195411908a32b2a07c14502495036053856ea13b133c84e423f847e502e1528272a77b0b0c1a193bca137133c84d54098c3e27f2a03c2cf06aa0c0aa02c6a90ff5500e0b3811aa80328e4624899ea7ff0e341c5827f04712c6658c890ca7fb085421453fb88ca30929fcca2914462f9c50753f78136157a9fac5ed14454fce90e81b8a7e3157c09f855aa7df0b0c4f953ed89924b729f5c0c319a54fa65218a3313ee403c4d4533ba67627829f3d3dd14e94f961b38306a7c71cb414a8732a7c30cfc1a58990a7bf280454c89eaa7bb27c49edcdcd140d4f665018dcd13d94f5e4f889d927ab0cfc17553d380be1eca9e8c7a903de1b429e7d30108724e8c53992d51ba629a29e6c1c106054f2e51693c994e64f1e2f6935aa78b3d3c6fe93b50add4f0e2ed935aa783111c500932b1642280a9dfc3ad07194ef61f18ac6a77717449da85d6a77310b4380878d18b93f3667e8fcca76f0f8c4f253b582fa4bca98ecd75263a1fea9d9c35326414ec61a189bca6274c4c96053a18abe151451b8a411aea28ea989d3a126261ffa9d7ccf71e261ffc3fd92bf0d0e1a0c006825d263e35d44a18a051476297c7798ce51c7d4eb696093aba5a64c4c9d4ca0b07c627d2989d30b07c64c4a9a7d2c1269e4e9e5058a7713ea29044d382c307c637fc565534fa69e4e9652c8dd514d54d3e6ff8f13269d4e865058a6514da27d49cfc77b15314d3e99e930b269e4c4e9898a00a6174c2c4f5534f85860f8c68b8a991c9641847b08b6f076235f40098ab8a6273754502530b93de37ec6e9529589f21742837c1b513b92d0e8418a2a900f1aec3eb46f3968613e4403906f085a10bc98586f308a61b9c9899295007e205c30852c994c21dec534529587ba011409092948de7201c9a78b430bb61bcc2fe92c926b54e4e1b583048de7201c9a7906f168613e422e86f30bb6205c9ad5313a67e4c4a992d3251fad4da62fe935aa5431a0c52b529385a20732837c807168613e41ee842d08564c2c9508697089a41bc56083c9270e262c949854326d2105c1398399252b4a542ec5369a67e4da2949c81920df4a842298807261610b45a184f920de0f7430881210bb2184c99f9292a0df4a843698b4309f2201c216842b269e4c2c22993930dd61a5c1ee8611007e04840aa81570bb24654309906f0ffe4be2837c40305a641ba9c9c4092726262c28c938b8bb2052c30852a1900e4d3c985842f085610b45a184f907ba4b249d085630896150c37d939f27164a829a7c42f085a1ccc97e8a89073217640c1934ea7432d0c27c845d0952129c964842f085610b440385db08724c2c9d286fd274e18349d493a100314ea61f9898b0c6614a29d3c409131618e49b453a5a7164e8e51693a1988a28f29c5d38b0b214e7e204898b0c721e9c294539b944e311451b533f88124cfa964c42f085a201c5a192c9238a4e649648b430bfa10bc215842d100e0f749cd933126274c4c2ec539d93d60cfc4e9539b8f8e4e4a9ccc2410e654b2640c92c91e494e5e5198c4514854e56294898aa593201c216842b094e4e4c217843903064b2497e8a890f1e262a9c9c4090816262c31c87990a514e4630f8a3aa617060c985538f8d1e1f5a9c6ce15268e1ff43ff8b6f0fce1fac88b83b5251e18949c6528f94be26f494789eea71b42c439f8783193d4be64fb89df05764be29a5cfcf0b254bde31a8590a32b0b448ca480796864bdc347880725fa4d2c9a953898b921cb49bbc5270f654d5e5048c8f13b54d561a18ac6a6a713449aa534386d60c2a403c80725ee114c9ab818316861a5c27c8439271e4d0c9a98ac10c92018c1258b31082e09ca9a9c3dd25420f74375938926a64dda9c4c18327194d4e2ed82cf26f64d4a9a1d2f726ae060c5a186970c66262c149828d26862b043f98272a6874d5c403938f25ee184c1ee93891686) (q (ReplayFast.packedGroup 6 0xcae31a8275074231b41cf8ccb05120ae4214833906f603743098b19065648de9a38a7a86571fac3f3825f1e260cac4a58a2125f21954732c16122290cae3fd832b0e7e1dec3c089ed1af6327a195c94313de35ec7324327968613e4153932f0c26204c21c92bd064e117436e9428864f10e43699478854f4cbc5a185db08a617f49ad9237168617f48e285ff0ac6112c229932f085e10ac30986f308724ebc97b863729620a9c1938c7f27590c9e3098439275a165c06887d7064e0cac0138df726c64f04111826d27654ebe9978b430bfa48dc2ff84f90de6204c2258453085e10ac3098439275e1b7c99091eb275605dc6fb8649258a018c29382cf20c948de5a185fd08a64cbc2ed935b0de62d0c2e591c509f248dca589331847a4c768eb83a0a46f204c3798b430b9647147f882d30bfa112c229932f085e10ac30985db08724cc498e805f287a1b7c91b543da5824b34a1e87eaa46f1c040fa9236a63b2d0c27c864923ae2d0c2fe86f30b9647147f882d10bfe112c229932f09f20e8413094830d4e1b7c98e532f885e2d0c2e486130bb62a2484d93e30ef252c44c5863b265e10e43fd9396a65f2d0c2e4842f27c6426c4c5863b0bfa20745a185c9085e37125a1c42d085e4cbc5a185d0a78b1bfc9768b5126294cbe3fa85d70ece1f5c89cc39321e12d0e5a18811290e51ec309842d085e522c5a186f3265e017c9e29139295e1b84a5054af88ba0104a215139885a1a5c22892ef06d647ac89c532f8c26529c9e294b1295e528c37c932ea94752bca5194b50dc207dc8be92eca96b29cc980845d25da010402182cf03964e04a59c3a70fd152c63198637131552be37786d503ee528c8be92f0a95b0704a1254ab8c6e4c92a53c5270f614f163ed93c4a93f10bc21584530896332ca4f54879686204421685d702421d9ca3d842f29162d0ca4394a729364f2aa54c5ed13c9529e309898b0a4e52962178ccb294710bc2159315294351f453a5487885a175c090876728f6184c217948b168610ac229844b290e332c4c585270c66527e98a8fe4a93b52746e989d6a90f10bc215843908a6112c2278045293e1b8ca43549f847a1bfc3eb8393252609cc147828b0da152766e98e8f1379526e34b84512903475c6ea8044a8f7206c5a1c42d168617429d9c2b506b610a2983ca19137a481c4d04b43885a2d0c9d985d70ece4c1a9d7c4392582184c99893af259a50f43f584e90fd14f3e76c8be6a7672d0c217842d0de6522c9d9947b085a1d9c31c898b0c6a175c6ed803f04920514878948129364f3c2258704a93710e4a4ac45328cd52064019480a8f7204c9d9c81d08721bcc5a1842d0ece10bca4585d721e2376c0a2947b2627184c85c93ab0dba1bdc9e0835326254eae85c94950dbe4b049d993aaa92b1c0415a842906b64eb2a3dd47b103952061548429042e0a72a3dc453085a175c6ed803f049205143b390f108721b4ca3d898b064b1bac36982ad08521eec14e81f9064a4e3a5a1c42d0bae2d0c21794810fe9523e4e681b5136547563fa844f23a951cea4a8a18968710b4217948b0bae04843b3842b168618e431a898b28e6523c9e7844b0df652669e88704a91f204c5a1530fa61e47b2a40c3930fad51ce21c845308a20114a399466a8eb0e9c1395473847a1a5c153827307264e3a5a1cb431039502e899839ca61f4a4c1ce519f877a375611e940a968710b4217948b0ece175c5a1842d0bae0e4c9874b4396861b7c36e86d30f921eec090842f08561bcc8cf82d1073a3754021824725a70a443684dd5885e10e4022845d04c608f44c58ccb232a18cc04680a91ba9467e353842f08724c742278ccb291a09d48cf89db14ee29ac52c92991381467e8cf86131c2a4b4c3eb82b9163251d4a3989d712f2250c5368a19145651bc4f78fdf0bda35ec88a5475a8ea295298ec1cd0c2610e4022824d04e608f44c585010c664cc4960931d13b629dc5358a5913821ce4747531d9e261fec143931d28e6247c5368a1928e31e244788b06a63b1fec143891b1372295452d8a15146e274ca3883491cb63394583816102d6343455b887f0cb2161c448848b1f6d2d0e090931d291e0eec21c948123ae11242278b430e0152460f6829ca91f11448eb531d8de610e4a47949125820b441ce948f08725264224844f0e02184c00c8ba3030e525c98e8a6d0bda1952a4cc2d10c2610e4022823d04c6262c3199499089650a2a4cd4250e015246a4787c90f761bcc21c94910dee520c4c5946b008a113c5a192c0a92f4afc3fd54959456297c6298a3a9687184c00c8b4319ee1fec95f91170d0e1a0c173931f29271f942b0546b847a51ac139548399ee184c21c863325824cc4966943d29064b3c3fd8687035e445aa48d48f19ee184c21c8701039a4ae4224844b008a47b411e898b0c6650a2a47c4390d2e114c228947b008a262c11e91eca91b262c0fa946ca9171d9c84e93e31315522651e8a2d13e2403c4d15487a8fa5202a42c39b0e6545d68ba8732a87b33dc78992cf0ff61a0c3438d75050e1d143f2800d128628eca1e8a18a907520496687e91e264b3c39c87451286297c48f8a3b1432344c5f38b07010a2acaa40ca5d14de35d453d547f8a8a3922a3ed2c90ff551ee309863328f350a495e4b4396861feaa3bc5d10ba613b40908044a773) (ReplayFast.packedGroup 6 0x11203bd3470cf2176c3f587e71d72097c03b83dd0ffa4dfc3ff90b10f0e18944bc8943143226f44f78a8b0686077418d88d50fa2458c3a340779baa0eec1688679153a0e7409085cd0ce2184426a824704ea10dc22f8c2f12f2250c4f787471af601da84ac1ab1fcb0afc760c1d703492b8637486eb020e3b042e885d308620c941cb8ae10b2216642db80fb01fa42e27a3c4cb13153b0633889731bab010c7a34b4387d2327a379cc6d07460a4c12346b996be327a192c6710fad099613683a0820f041c40884a7020e2d0c27c92d30bfe10b419285d90d7245c4092817100be0184217842b238a1bcc6ea8ab104ca09849d64dd58db61b8c37086d50f624f1235cc4a7020e2d0c27c92d30daa10bc21683250bb217f436d85db087245d498087e714da374c52d4107820e203c37984a7064a041c34f8809085a1ae435f87a70d7a42548c28b4309f2375462591a71316092c2ec811f02f20114760844b0fae1c1415790d705aa07048f582729d8310e4a334dd58de6129c1928107101210b43d386bd212a461421c8c4b234e5252625c98b02461762083c4a71686041c2fe84f91d82117436e8dd50856180c192842d0bb245c40928b3518953b065a181070bfa129c6ea842b0c060c9421685d922e2049459a817100be01842178ac109f2176c37984390da61b649b98ccd1fee49b43d88ab104c210a419c8fe5272d37565a181070bfa129c19284f90bb610e46ea842b08ba12a436e8591274537565a18107158209342fe8603094e0c9427c85db08721a3c34b86d30dae1b646658543085a1764215949b256e048c4c585010a521de49c782b9274616640598a7114ea3c4c70a8b190ff61ff40b78e15128a26fc51689d913e220347e581d51d81041e253832516861bcc8f68dd5020e4ee440e410789f210ac21685d9029645c40928b3502e204442ed84392612158c2b4844b25824d6c36f80292642041c8f590b927560d4c959934f22ae4e9a984c43908ba1b749d14dd5885a4e2c5a191ed238a176c6ea842f27324d6a6ead38b064a176409184a7168613e48f6842b0de647142b491950dbe07348eb8dd513161e54a2651ed88a64e2a7f2d3711772279c62289e4894f51ec40b947b101e3f94984842d168613e4192947b0c061174254842b0bb610e4253935d27463f94984842d168613e4192947b0bb2180c253812500be10ac22e84a926ba2b0421785db1b8a117437b843919ee092c9b98ff723da069c343939a894f3f94984842d16860c94a3d85d91582129c217842b0de60f249cc8123261e1bf4306852913160a8ca35530f9fca4c242168b4309f20c94a3d85d902462b041e4845d094e10ac37986f70f764d8c9875309a8f6205ca419309168651ec301842d064a1764092805f00c22b0422686970d1e13e4a4f53819fee4e02a4fc81916621c0ca2e82af21d94c269849483901e51ea984d4830d2e1a3c1928b4309f24c245608603290211342168543273210ac30685d90a52521e091898aa6130c945a184f9290e01140909308a90f3f945a184f91e8d520e34b8325168613e4216842b0bb2052c091804528f60f243e387bb26c647b2a3dcfe527172d0c27c842d064a4e2aa05c9b303ba27929a1d2e10d6a119450c4fe5a68620449a183251686114c2158fd7281617fca3d842d085e112c2ec812500c251747f2547b9686114ca0585fd0bb64d6c8e2947984822ac2a05c81b268546568ca82d104c6502a9e0c65f17494d0e2299343278151363e38528a87b32241ce53438de64d0c1929094a85319943595343a686114c9e0c44b0df54d0e5a18563064a4d0c9d7c42b0b214d8e11e9394a6872d0c2fe84530bb610e4216842f0896371496092cd0fce4b3c39c8a3b0c3e50f45b453158482073415991d704e54c0e30f8d58a5a71b54370845c865709943994325854e2d0c2e48613064a0cac31a863325a61b84217945d29414bbe4de81dd13dd4b4e969832b0c6e18cc31a82a7064a2d0c27c86f308ba1a5c4c5881725dd4bde4df8a6113e2077495552ef8c2205540ab92f726864bba97bc15702a243fc14493aca5a72d0c2fe91c5054e0cac31a83250b96172427c86f30872114c215842f29561f5c9f192d325a24c7415292d10c264b0498191eb25ee0b52981d30104e6069c981509b8c2651f2195c32b10220a9a195c32b102e0a9a195c325054e2d0c30984f90de60cac322909b085e117430886f90dc200fc6e39389048e43fca51509b8c8a2d0c195842b064a0a9c2b4842f26c61b8c84d94a7262a527ca2692eca1372d0c8e282a7085e1bcc558909b04ca09843248177275b1f74214536396860cac19285db1b8e2a249ad532f94d24c4e6768a5686570c941538b430b92184c379868f0daa1bbc6e386450e5a114ca5294a2864b206c153d32f054e18d43798b430b960c9456094b115be0cac217842b25a6184c53a93dd25ef1fec3bc8f10a5a7184ca5052d1852a4b4a95ec0ff08510a9e1958b43054e312e2ed843927452b7e1e48ade865720641924327859e4e02192c2a708720c94a33863510390c965a184f9054e18440ab8151265e172c30986f308720c9c31a832508ba4b0436e86f7262631b462587fb25a24afa192c327265e52c45a184f9054e18440ab8151007e04b421785cb0bb61bcc21c844d0dd61b4c19582490649)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ce69d586eb0dd24cd497592e921ba5134223891112ba27e450189af140a508c3bd9339185e1fec5d5845f0a1e184c0b789fd196e0b042cc8e490166034403f9209132551365d0944d13ae27544e38ce313555136a268d5713755136a17877b1532355c4d6543f937627546ab8a02a83f475c9165411a5921ff29e7c3bd278b099c1ce53b989fa17429d5c81d0f7e01c2916c2d324594e9e3f39346a74747142e9539b943e4e5e2f68a0ea717132c54f5373943e1194520502f872e132c2ec4071820e01c4817866f0d464dcc9b8866f0dd61eec470872ea05f19c403881070d4640bc0e19396a05f01c4083938b205e1c0a9cbcac114f940be35193730c1a2a54817938f87ea4e361f9898aa7172064038537f8ffe4ac48589390a6e730d40e38ac0a05f0724136826911c20e7413282d3024640ba9b8c4d1086e1cb49b1c52528b94d768e28572a69f11c421b50d78ba6174409090d680e301c440e53218bb612e42e852f9845e0e72927d1c521e715cc879856aa05f07e414e898a84cb238413281c8891b0da4938407180e2241c2464cab8a8a32aa246c0710dd6041c33786a311c22ac2243c791205d01de267878f0e5901c603886e914421bac4e28a6f14ce249c4c480770c26041c243848d2842290ca0f84651a26074c0598ed117ce1df42a68cb7017626a4428c3f1249d12362a98a670cca29ec4e28a79124e262430985b90aee18cc31b898b04ea339472d91ed13ee0d0c0ee8c2525c2144424692611352006c9038851040d39962ed91c50fd619541268e64890f299c3098487279e290a243ca67138a1994519927b14f6252c49389890c260df431986371316339472d85ed0fd61f9c32a83a70e82061c88a81610312473c4d483f305ae42e41ae92f880e301dc37486eb020e121c9a7861300e24c844ba8941123a299450b805d261101c616b861300e14d3e24380770dd21bac0838613269e4b3499089751282247450b8a5f13aa1fec3ff828707ba20f402e815b0ad615cc32485b50206146428f810109fe475c85c53218ff61ffc5cd877b12f2247c50c8a3b137a1194990534fa69e1fec3ff947314ca285c51489d514720a1c3c085451d16458c0b5935d0bee327c7bcc3b31ef14d7661d87eb013a0ecc64f534f8ff61deca39448780ee184c37486eb020e18cc31b84871cc30b44192407186fa1fec71980710ef624745328a1714523394a228c1f1cf22f468e787ea890f121c53189c114d61fb40ee91ed13e5121e2438bd112ea250448e8a651376285c52f89d5131609d43fd883d0ffe01740b5856b0ae6167c0469209133d2f4624386790aa61fec3ff8b9b1c660a1c88b877b1286247c5368a19137a339472d805d0ad615cc2cf808d1342482400d8bd102d639845458651156e3be61d987ea80bb1ffc3fd82870bb647143f58655049a01725a1ca631ab229aa243c7fb0ffe38cc143911700e21dec4a0891d14ca28a441e94451df101c63ff87fb050e38cc4a1891f14da286451585ed00e2307a03bc6e90dd6041c03b8487168647b4a1052bb87e20cd25a1ca67138a29bc3328a7924f628842a985b90aee47b44fb81dd184a118c2469261168626a2246ca67138a27dc0ee8a790686252c4c489df25f20aec4068e4902d60214a08448780ee1ba43758107090e123495d93098ad615cc05485b4891b12345318a6b260628fa246d2cd091a25d44a0891d1376297c4ea92b114720d243ff87fb07ba1e0c41e816b20a2160c2ed87d10ad615cc6b385b502060e9c08090b8891b4c242e884b9091a25e448f8a19147626f45b4861f08ca3bcc990cd1317ce05ac3e6854d28691236332877b0e321d0424653098bb647143f3824d091a25e44a1891f143250fc51d448d8ef630bc3f690b10e7e30843fd828312d2245c4e78d831fa9121e03b8107091a4aec2e985d1090e15ca95dd1c5038e4c1a5a1d309240d12368f686eb28621ba403b91ed0dd6041c70a848d13aa27b415d8b430ba64c8495d4b4393da35ec9a389d51b06297c2ed91c50fce3ae4126873f16864e32990d1c3011a4c3e1769309834e4c1e33886a2a5774d1c083837b1f2634e42b985db238a1fac12683a7271a0f7485c448d891a47b63388cca891b12348f6528f9fe247128f6ce15137a27bc4eb928f057607746bd83e9063e02cc8f6859f0b2947b64de8a19128625e44d09307003606c48d08207151b22cc44782a0891b30bc858845f07ba19c435188e1151a1234570c59f0b212a362e983a104da4712246cfcf0b31121e33886a3038e13143d540778dd21bac0838487091a2a3403b9420951b0eec16883f106a645041ce8ba7060a42e40e380af01e2091c1488334891b4b342468a6714665084a0f8a211486277c76c85ed07e2074c232858517de02cc92789a8891b4aec2468a3b0c3e51ca246c77b185e1fb461087fb0a1e51244b48917136a288c4e786251d7e32da243c6e90dd60df40838ae105ae123403b89f71312249c5338a3314de27145108a7b03ba17b433287eb0fce1acc39f91cf027a04e42b084870cb501de03b9430891b0d4c63f8691174d01de16b837d268e01dc4ba8941123a26ec50b8a5f145227b4a228c1f068635ec3f58eb90e7e473c09e81390aba158432d8549091a03bc4cf8fd1034e08140ea8a8c80ef01dc2e885d302424adc0e390d7898a) (ReplayFast.packedGroup 6 0x23445458533212e1962634c43918d2129a77dc26303952f6674590a30a8a05ac0418581062a015c66988ad05920fb25e8cc1f0bda33947ab8bd086ff0b3452f807114aa2f6467b8701103229b44de837f0c26187c77d8a3a86ff302c7ad8613123e250c4bc8a2b1fc60dfc19c8343069a27bc4d082cf1f622dbc9d08f4114753ec648f894312f20f743fc8e550d5e28ec28793a086ff28ac6058f5b123e250c4bc837f16de18940498057035a075c44a8fb0a74318c454592cb156d024e312809286ff3d6c1bf52cb8bee410c3f552c383ae11a43594fe388821d0c341437f9456247c4a189790ff252d2166cbd900e20b344dd8a5306fe3f8c48e894112ea0b5c7568d7519da30ac0d984e50282440e41888a30ff61ffc3c08e3f076d0dfe52985b906fe3f8e40c8a6486ff24744a089751d5a35d46768c2b04b613940a0803717f6232c1bf8ae90c4a418a1bfc50b09750b365ec80710e021dec166837f0ff620644a8890b138632de7568d7519da30ac6178c0b2162096c27281411fa90dfe67b8485103242c46178b290ef645fc0ee87fb196e05bc28781dd03b6005402b8cad115a2c241f6857906fe1f4a2bcc50f0af211a265bc959130a0b3c1a9917a86ff0b2c65b42cd903201c44dc877b17b233dc38082cd0ff64b0c95942cd85ae12145138a5b127e25c448d877b19ee1fec617927b19c63ccc858850f182605bc6b28edf195a1f4c5848fe3059a0dfc8414fe3944e296c03e84690aee30ec9d085f5088935c61a488b311ce1d2401891c90582436a5ecc81917b135ae617850f0fda1eb460d90b102de0a0c7ea8057151635c404e88ad21b20fb476f91029aaf09f43904bd980e22f644a4898514ca296c53689c3263e27743fd917f03b607746ab8c2e97b301c467b8701090a2f642a98fe312f2247c52a89d7137a407c3a287432596360c6b554af9172110aa51c8d122a54b0e3fd94b70d5d3f8e67b92c3295e0c342a98cf7090a16e43bd94a325963ab45948ced18562ba4272825b02823f8c45888b9118a00dc02584baa96f117c30994a4a9471dec4b8893f1372274c3fd8c2f24f6355e858850f02de355c5d74bd999ee528c4bc8943123e295452f89d7137a28ac1a4901f036a1d143a18bd91fcb437c2f68d831d7e210c41f888d104e08ec7f254b58ff61abc79987fd0a1e05bc04954a399ee528c961c9bb13aa4b0c52954a3a95e33dc3bd830d088e528c7568c2b0e724cac1d3871b25f30b4c1f892f8a9471dec48d89b925aa1fec312927b294642c2a57d4af1376275494c8a52a95f33dc3bd87fb0c264c84a55c9b918c227aaa52c59b0b214c86676932115d1528e3f387eb19da1cfc4b88d6913a5525605980eca7db48941985201808648028d4ca030ef628120d4c3dd282101c60388f0703512ff68d494a280e351340d48bfd0eaa19bc3518071292a070c8cb8ac127d95256a2681a917fa1d5433786a3292a01c499b83d12947071c5608f82a35309b43aa866f1fee13248cb4bfd97fa06a48d482cf06a60f441818695293f071c56087f4a35352540d4949f259251f430991a90e6e1fc42e884b914d21c643328a60a3535134a5187f507aa0f4c8d454a39582070c983549fa92a01c499b549b867250c46ff4bfda92a506c038c1a900e22d2c3018121292a1d545fe947ca92b20640d454838cde13449b88f1f28f717640a59004a8e716a45404fe1838a19bc7f086a2a86302941855421937e4d5453053ab93e20d0c4df4d298b32128c2ca4caf88ca32bc69441a9835220729cfd3a3238a3e5a9aec9cb067e278a56ac9cd067e27920d4d3ab289a06a4337874d15aa4d7453d86eb14f21d34a2689c513be28341d682bd0cde1a8c1a481a705d12b560d4874d0cde4eaca268ad526bb1a8c0e3921aa68f19bc63f4da381564d7256ad3ab0dd64ba49d581a90e9a1ba4375944d15a9058e0b6816295ab2b542238da2a17f0eb415e83889b4719bc49a895d13f2280c4d789fd268e0c346d18ef308ca34a43fe87fb0d6a05b485f53479de611944e4834912ba24d44888fcd13c22b1c8308c2507d2400e6568c8d8cce400a56ad43f15aa111c646533986920d344c74c8d8cde368c4e489af13f2257449a830d0ff61ff430983dd2672264c068859908624f8c64653398c4605bc1a4801b175e3abe0ed8eae95ab4ce456a8a02a67319bc6d18a99135a355c4e34ad59f9a385458c866f126a25744d789c913c20774563831f07d22b546d1c7791b452b563fd8f330d6a304c18c807915aa0bb205dc34d003602ec2c3816382c603b20d4d33927561ba43759347141a508c5338a6f0cca28844e28a791296249c4c4942113ee15dc161834303ba2b1c1f083df1c924b8418f877d010a4a0c02b8cad0632225442f8235034a06a406482a11d614d1e99c86eb273e508c9a3539fa6724eac37486eb289a508c9cf542f875e0ec41c08ea71c7d508e3388c7ea73f4e7ca1853a7935e0d0c4f0539f97424e7ca178a5f13da0b0c1f193a71f4e1fa29d3ca5f13da2a644a0897505864e7c1a1906120c60f8c7b0891d0762508c5fd85f1274d50bea178ce30ef630bc3f690b1121e25644f18bab08c60f9c4f38cb7059639242a4807f010a502c90492611321513634984a6a73f26ec4de939f1359508e4ba8941123a297c4f6873f0586418454c906317f5)) (q (ReplayFast.packedGroup 6 0xdfe40c87bf06fd3ba609080e09d4347146d180ab25cd0dfe75080710e020b34018931706fe3ba42238cdb14053ba6532891d128225d4083947319ca1ffc1ee8ecb14064f647ab82cf06a647ac2ed90b91c0237dc78f437f80e21c041668031262e3a84083837f13863ba422389af19b71fec3ff877907ba336a774c951125e242c2428ce520ba302c5cd8fb1049a368c022437f80e21c041668031262e3a841bf84851dd21fec3ff877907ba336c97581db0cbe450c59494b699b74c5c8eb8e9b0faa336a568cad10ae50dfe24291eb0cbe1c1c594914303b62e6c3ff83dd1d9652f44c28a0b27523d7c167835315e6235485c8e01034e061c0228af71c9e0dfaa5ece33296f3d6c82e8b9b19ca3ec2a52c5db238a1fac12083a717393a860388701059a00c498b86131d424ac42cd94a50ea647149d187ab0add52960388701059a00c498b8ea113764ac42cd86250c46299448e894112ea041ca528a03088e329ca398db10ad6267c02285db069a09343f38743193e38fc13c87fd034e0a145798e0f13d95296a5293178ea2132429d84550bf613fa750c7bf020e01c438082cd00623a844e1861f136a166c312862312a224bc485905d18162a2c02b8cad115a2c2498b89af194e2adc6d8824d00894c5e32f848506fa4c5c3bc917f0ffa1abc1f685798af20c4e18987d2a94b1eec98b4ea18cbe01c438082cd0062184c594914303b63a843fc86af18c2117ca5e8f5b20ba52dc30f94a512d152de287816f00ae22b403a83ec9d43076c32f91431652184c78f85db238a0934a5b8f771d4152de95a847129793a865b7848520ba1fac3128a8b11663a8455b5317a3ae184ca5b94bf23c60acc1209316a97f4c548e254bd8c26529495a54b78c2644cc1688b2128f2478a590d1c5048252dc398403180e21c040188b2114a620645328a29123a25044ba8485288a339460f87fb0ffe3ae43a18745050e3ec2590c819164152e61e5874f0fe932562ed855b0ca6137ca5c8c94a977111c50054b98f0a140c3574c958bb62b042ae86550ca6093464a54b78b9a0e8a961c6550ca6425c45988cd0a6611042718682a51714ec27f51e79fee1fd2590c03100e21c042428b21123625c449f8a2714b64b546728c1f0fd61fec5cd865304be1e1c2718fb0964300c40388701090a2c84485892f12a226cc4e18ce520ba307c6058b9b0e8a3ec2590c0311c6600c40388701090a2c8449c8a31122a41746728f5b03b62e6c7d850db973638fc3ff508991663d0632c8d71919a14ca5ecd05d17a12c8632f803100e20b3438084850ff61de43c28787165231a48a187ff17b22c846b884d50ea2132429d84ff0bb619543299097154d35c63ff83dd0cbe31a42428f41148218cc31b898b1ae227749758c7123ae090c39b8b9c9ae30f7476593a906a60b3c2388e55167200942c587c7095d2c8601887fb0ef20b3459080410086348633b928a964301c438084850062197c59491430ff61e1c3c287ff17b20b343838f41148242244ee92eb20de31c4590873709ce4c546b891e302c23482844c3dd23d63b2c9d48353059e42e472a8b3902e634e487485d29e83197c8a18b291e81408e71f8b578bee2d5a7a0d05d21122f42765d13305a23a6e1cf839d0242479a018c81900610dfe126874880630dfc30980710e0212140188975128224744dd8a2914ca51149588c1f0c4618943f587430e8a3a6c811827906860d344f68f41133d09e676587fd04f20a0c1015023835a1a042b0855b027a308a74dc94112ea22cc7508c9e80630dfc0388701090a00c4485892f12a226cc4e186230c4a17b482e8c1f18161d1454588b321b62adc466902280630dfc3098071059a1c040188343069a52dc74d92b513ea3d044d34e9b83b63d6c74d92c2a96f184c4f289970c3e3d0451152c3a0ba197c8a18b29090a436e31186250bda22cc78c87eb1d43233409c80938a66196a018c1db0cbe450c5948707090a3a844c292b5146215dc311862501262a2c4598cad006200d446d81b304b220d4584820904064b0c00f81d303ba3b7c6b890db13ea277404882cf06a61574199864d016603a2750cea11eb641740ed865f22862ca424286230c4a2a2c4598ab7119a17cc29987eb274304e432d48f78cee23da049c1db0cbe450c594861f0c46189404993a11959076e0ed878722fd52d62748682a3cf0904022505d8e8641748c45143802e005435950898cbe3f8c7ad8b2922ca2adc5fd883f117a4b0c73d9089104d3ba64aa83491f1d0dfe03882cd0e02294c4dc881914b60dfc513893f12e2246c774865d0f9a479c96a86230c4a307c3f5855b0aba2a2c12f84e72285479e13a87870ffa0f741f283e9140227ac16883bb153a45040918ae51dd701dc4c54ee9944e24fc4b8891b0e0e121496a92b30c3e188c3128c1f0fd6097c774878700ae32b454588ed16121d1c96184e71dd53ba649f897112363ccc35881db23ce3ba44ce51cb89ce1f9a1bfca5b144e24fc4b8891b13a60dfc3e6866722ca4b5460f8ebf0fd6156c41383b3239545961da916486ff289c49f89711236121496a861f0c46189475f837f0f0e32b454793a196124b0a1bfcf330d62076c54742cd80e21c041668a55137a0dfc40c8a6d14be1fec3c38b9b123e250c4bc84851eb633947d891578be2455a7d8c037156e) (ReplayFast.packedGroup 6 0x244e8e28753294923b6037806912d2119424b44a7894e10b47fa8ae480eb32dc01886f7143e23b437b89f9142e258449b891317262e6c3ff8ca700ea17c47ab48ed80621bdc50f8a17196e23b44e5905d1fbe360c4898961126e2e6c3fd87871f613b2e16983f123ae3a6a476c2d1197d23563838cb700e200c437b81fd11aa44bc4768ecb14b653645004ecb8e0e44bc32f8ecb124a252450f8a312986282c4ee8af904ba535a765c70721b62e6c765893912ca24544fd89cd057a0eb482e8c8f17261ffc7af8e3f111204fc09a82ef035e4ffa765c65f173610fc57c800d20ba2fac78991430ffe1d1476590231391436e489893712c227e450789cb20ba2e4c8b290daa25f25d448e8a1714a628a453289d51fbe45943fd87ff050e2d0c5fd88f10f122f46288850722d52d0e61687cd22c523b637b88ed142a296c51387fb0ef2314c51b867709a2238c3968735048652c48f148ed8e0e1bdc0fe865f17a224944a48985143e28c4a6189dd087e2be40db81af168613a43a488e711da39eca694bd18cbe1bdc5948c0b22862e6c719912f0032417432f843f15f22fac12e8ecb17a144be8978a0e9d9745940d78bfb17b339ec3e98b2185c2157a46ac707196e01c401886f716422f644a4898514ca296c50f8a312986282c32f8b9b15f209743ff8f5f11aa39e43a44bd9964232dc03880310dee3b2c5ec89751282247450b8a2914062e4c3fd87ff050e0f9ca2291150fd53b2e16b86f7123625c449f8a15144e39e45e84bd996420b5c65b865f1736417459491430ffe38cc5ec89fb1a432e4c03a4b2180622c8465b87fb0ffe1de41ee8ecb00823482897d39b25853bae3a9934c955b10fc5564c238ac2156c04e8c2296431d4c5904cb780e200c40fe85b9298a33dc65b8971127e294c95f8a5514b61fb461790b10506143c609816f195a22244638b1f1812067c0f383e304fa1d0412887e8996f53140388cf7006207f42dc8cb7129226145328a6d263e1fb461790b10506143c609816f195a22244638b1f1812067c0f383e304fa1cf41278684996f32dca6280310dee4fc437b912f140a2e4c77547c78f8e13fa775c9791286247c52f8a0520ba302c31186251dd54fc630993f1238a435a9f8d12f1aae4fc2897c6130e724c84887877b0f0225d44a0912f142d4fc612689791286247c52f94c113ad355e02181c105a2509265bd4c500e233dc2dc8cb7123625c449f8a53257e295452d8a270fda30bc85882830a1e304c44488c70bda307c3f587410e7e50bc25d8d56996f01c4a628cf700621bdca498cb7124a25244c28a6514da287c5188a0b29861fb461790b115f210fc60d873d27e132de67b8cb7299e33dc65b8fe305ae53443118625194e30a460f8b4912f2250c52f874528bd524ea62807119ee00c437b9493124a25244c28a6514da287c51894c30fda30bc8588af9087e306c39e94dca92732dca4994cf8bda536aa49ccb71fc60df416b8c290bda307c5a4897914321fac21f94cf29254fc614181970a1e3f549f88f5e996f28a45158965122a32daa6ec283032e3f5460993f19dbe4fc2a6dcced0fd6286451589d715f210fc1738560a9b3274c96a8c8ea9af0af40d78b430fa639ec27488e70e9153567ef8bfaa9a74fc442154d193f227eca0e8a03190253443f5521b8cee486aa68c74313f227ec488895d087e1584a67c13d239d53362ed8f1ea997197c621c67709a210dc6218df0a96f24444e4893512ba52dc50154c98ba617448b88df2968724944a48a65143e28c44ee865f087e2be42ad81af0a92209c73d8c8b11d620d42b0874901362d0aa63c67709a2238aa62c67709a237128f1c7370fce176c8f154c394ca287c6408a30a983188ca5fc62520ba52de6c1945ea69b19dc2688077090e312a98bc1210bb144ae168912b00892d0e00e84e309312c861e182b104820dfe0e0827280631efc40c803106fe2c845a14cdb8bb633b2590c07114b229dc3098a6314d61d3e3bd932086ff00c43a792e900e21c040188b2106fe336a85cc1231fe24e8a590c0310e9e276c53b807114b2298c32f89c11302251c4918701090a28bc1bf85ed1fc63d6c6c18b9b0ff600dc55b878711a22a2c29990970cad0dfe083837e8e9f00c403881070e021d3c98b9473164228241bf90b8987300dc55b88d118714c563c284670d5d30e65458533187142e68f587ff1b9a0f744f982cf06a6380485c819502e6017c8b04b21a62e0b448998ecb271e133c3c78b2126991d3e0188a7700e2041c52c8a6313821c04517874f14124c545cd94b6a977074ca5cc2cf06a60cbaa5bcf5b0cbe3f8c4c08947124601d43ff53158062298c0388a59138229dc51787010cbe3d6c083874f14123f8c4c089471246188c31281db1dd72a2c6538ab68e9f0b441dd837f187e2a741ce8123048619dc775437fa5ce4a72166c3f5131500c60388701059a00c41bf93150e6e1d3c3a98ae514b6471475089d320723ba4500531586fe01c438082cd00624c5c98a85fd23ce52e4a5d531580e20dfc01882cd0e0252dc2238a0119b601c41bf94b7059a00c42238a010e024c5c3099315297b47148f154b786fe01c4166803114b6041c529893f12e2246c3809317296e33945cd87ff07ba3b2c5008f571b9a17c44f5807515e609340e554b7a5664b9e33b84d1269d))) (q (q (ReplayFast.packedGroup 6 0x29bc7ef8685160e06bc44388c51eb934b632f836705a245ec7008ff4988717b421f8af90fd615840d383a7011a0b9c93f89de955b01fc0504701988615ca190c03114f601c452e8a670cbe1c044e28485064228342238aad0aa6408c6348f5b0ae635b4621c0ab18852ab65068a330bda3f943f5432180e200c44e28a7b18622974533865f06422ab44ef92b9203e1cdc0839070955b0df43098a5d14ce197c493898905ae31a47ad90711bbe33943f487e70be24132190c37d1862184c038803114ba299c32f8a79146617b46348ced0caa29bc19089df06922ab2190c3210242310a190c2d1077634b416b8613245a31b44fb83dd07e60d0c0ee898b064218cc0af91b3148530c640c8071006229ec7418a0d1862277c81c8c8f299a377a618c07100622974533865f210e1bdc6348c311d0629ec7fc8573261202aca644ff98cbe176c2ff8ff8a10f00c461885531d06283453d807114ba299c38089c5090a408c7ad8f1f1adb29ec65389271312377c9608d6d0fcd40fe2d4914ca04701c40188a7b14ba299c32f85db0bfe31a47fccced1feb310c5374c3180623a0c5068a7b00e22974533865f146617b464787eb13be0e9c7f286f706ce30c27f2ca33194e2974533865f1fc6249c4c483af17f622ec4a58701138a121460c81d705923ccc5c3902b0a2215142344c199cf630645594eeb88be2e1a741c03100e22974533865f1fea277c7418f1f25721bdc2e884b91442297453d8a6f0f5a377c1be865f124e2624960843d0d0a06bc9908d830e3e1dfc7fc4e83806229ec03885db1fca28cc8e28eeb1d053f962ed803114f632242ed80311fea0df453d807114ba299c32f8a7918d233b45378aad265248b40a58c42955b2974676865f1fc6277c4a5892713123f7c5568a210dee27140da8fe49feb0df40188a7b00e22974533865f124e262416b8ff520463c7c6ef8a6f0fd21a1412d92c119da13942f9904ca047299c32f85db18d233b48388a6e9feb0b5c1be803114f601c452e8a670cbe249c4c48a331fea3c7c6ef8a6f1fc61a146768c2b04b617dc8264ff5806228cc7fa8a7a986328846188af89feb00c42ed807114ba33b45378a670cbe3f8c16b90230dee288464087451fea420a811c0710062299c52e89c51eb6176c6768a6f0cbe3f8c16b87eb1feb0df44938989209a04b4572934c9ebb08dc38d871f0efa12ea741cddf0fcd3996149839e99bb08f41ce4cb78a8a279262dd1710b312b3674187d292270d9c0e0822291ab2224463827d181101d63e9903f0d0d00c640c803080bb1a1c27387488063017465b8071292e32dc02e807500e200c437b8cb700ba244c46a8cf7159a25d44a0891d142e297c5018739185a21fc61590390762440a566c07100621bdc65b805d1226235467b8b9b20ba2ca48a187fb0ffe1dec8d489791a41244e96692cf19ee244c4ba8941123a285c52f8a390e721a14616887f19da30ac0a0910317f606bc16e8ab3124715343e9491392262e6c49184651a2602cc59488ed185e2e1c3ff8adb03a60f7486a89ee9247356451d49139ab2286246ac05d196e00c437b8071292e01c403a837d19ee16e446a89751282247450b8a5f0e721a146728c2d10fe30ac3fd9103160e1e0c3c081af110e231411b84bb0e3d2356038807519ee1fec3ff8b9b0ef21dec3c383dd12f2250c48f8a1910fe2c1c459815b07d6425c4f7865905a614ac5ed81d303da2e1c4c58f4729622b3243fc7450d0a1f1e12d87e880eb4c7c3fd405d996e01c401886f700ba298c52c8a1d14ee01d4504865f173626044a3892301cd129e32f8b9b01cf1ffc6168d2080eb235465b87fb0ef233743a98ae509a247147fa405d91aa32dc03880310dee16e403a891b12e224fc5298a1514b633943ff8b9b1cb601741ee80e7140237347af8e3f13d621941d787e90e6e09741298107094e28dc9848be71a26274c3e88165277d129e5008f2123c626744e9834b15f9039e038807514b632dc01886f7142a23543ff83dd0ff61de449f89711236017425390230f8d01d6489807511aa32dc01886f70ff61ffc14380e71c66316c43f8941123a29945018a391af2329c5c98e5b193e3c642888f3b16f2038c2c3487f9c661ffc1ee865f18d24c2443f8b9b0cbe450c59487ff20ba34844e489fd1fbe344c0b594b698b738cc3fd87ff050e39943fd87ff050e0f7432f8b292286436c43fd3a9148211946898b870166074c86a40e7922632dc3fd87ff050e0f7403a88d5006238cc15a912f10fe250448e8a6514064f646bc8ca717260d6c72d8c9f1e32141c2888b791eba123c0c380e701ca10e421491e3074e4c444ea487f9c661ffc1ee865f1652450c5cd8c6923c621fc4ee8a0b27520af479089a70696300c8e48e3f087a14c4843868290ff2e6c32f9143165238cc3fd87ff050e07f482e8d2113923f7c58394b710fe0fac84b89e10cb23c844c9834b18b5478e934857301564eec2648f1f23d637dc5d1512f9c661fec3ff8287238a1d4c083912f1ccb250448e8e6514c944be2ff94caa1b738cc732491391aa244c532865f18d241c62688c43024217fc2eb491391aa32dc01887fb0ffe1de41ee8913094e41c43e3c6f7056a1f1c2b585b506e6475c21481010ae541c63fd87790ffe0f7448990238cee134478f907129611f1e3a884c90f8d) (ReplayFast.packedGroup 6 0x9147c692c0a59b0abc21452c19e3e20243d2898b0bb6471415784d10fd60e9c2ec8171085249fe1b3936c9e9f3d3c6344f8d87fe368e200898a9a530ffc6d1898a848b49fc8958245006234a49608061101214842ec8f8d153d4b0667b930107fa4ae495dd4690fcd4ae65058a31148227d42a28c109a5344ac12293010df600c46948475234e164429085a310120ff47e785d3251f176c9a4527fa25609143b6810700c24f0c6344245a25600c4267927f048a4ee49478776848b49fc26780310f46018c3988245251f3754550527f899e00c40308aa10bb2478e2ff8124a1f336c487c8572a367071c8e29308a31719946d5512f8ba615cc0bd92f298d331a42e94c43899e310a895c8130061440e2a68621152101de57280769b570d0c0ee82c31b55436e16187d30a9a2b6c54886211a25421e2e784fe91db25d44768960a0a733b46ba8c2b0e723ab400784e5074e050412d839d17f608bc462871b20a61c7a838c5cb251d3d7654886b2862f1acc18b87d29d4351845364da38c6a05fc0bd8df30bb135ae55b877d0efe2a2a64ac9c921ce2782634d2f30ae52a9e33b84d12915225e01f8da290533a84022444186da042c10f830a806300c40388a7481834eec2b9407180e200c452b8031018229c21d5c65f15ee2aa434140c18062298403880310dfa1bec24288291eba030455390710756276432f8d6b192a37f42548f930add0eae01880710df61bf44148f5d01822a9c39b8aa313b2197c242907112fa24844a28685035e31a48c483ab0ae63b747c98153147a174c80485d7262a1924394901d140e38bc94f854d112d0eae39b89a30d0a06dc1a58945124225f4551812d0fc628b41d5844115520df44218fc7114a0ee2838c1fd0bfa2b043ae8cf7210e41c44ea50879ad62762553c0c11eba01c401886fb020e2a9c67b908714c2276464ad2c91ad63b7464a4d6ba59235ac516508780622a9c0388cf701823d7441486fd0bfa29841d592c913b200646b5c97d124225144d18a69069635ac3fd4aa780622a9c5305071933e0d2c48e894112ea176c2fe8ac11452093404d8bef21b2158476f8e7b088220dc5fd8021031603ba553c829154e41c402084c914fa510a838c829154e4b721d5c97d124225144ec89a3145a281c1a5809b057a1f4c56682eb0a9206bc0db83ab104e2aa441f85eb0ac12a9e4148ac10c0217f42ed865f01823d7403880310dfa2cc415789d9145a3afc5534fb193920d2c4c94aa792fa25144ec89a3145a0d2c04d8bef0fa22b342b081a7155209cc6018241140d030601880c114e112ae14881fa818300c4530807100621bf437d88291eba030425585a3255e51f2255c03100e21bf437d88291eba030453489d90cbe12ac51685fd18d215aa255c945124225f432f8d590c264abc6b58e67067e27c2060c37301820f0459880390c02132408384ff09564eec2108d8e8183030455385a3192b4abc3fd4aa78182197c1b98023154e1d6c5518193021e04340538147016628b463486af1dc2117c51e84af169e14fa553c1070fea197c3008ac1055e45fc35781d308be088c2578d9f1e4e14fc28d8730818327644a2892112fa197c24287850f0e2a9c2d485a3145a4abc51e92df192a389c77087f50e6e2a8c3429189025a06dc5548ab701822a2a553c7870f0a27644a2892112fa197c1b98023090a2a9c3fa8737154604b40c9810f011a029c5168685036e3b148c4862508823ec2553c94512fa12142ed85fd158228b43ae8107154e02cc77092e714792a9e085810d011a061c2b086550cb611043128aa6a04716a42b54ff995461fd27fac5210f653d76414807100621bec37e83d106ce3d7467b92c91ff2303c3fa87371a2a408c7fa8ba7280e510c25c871927224f72811c36720462e9c1859443015e10b476e50238e6e33dc8c54ff999ee0f441b380231ff21fd468a8ff51fa2501c18594431e4e10b427884310ee212bc1578913020207ec14b84289ff30f443008ac103820abc48992db03f60a443f882729ebb20a41e8807100621bf41b386fb1eba303c3fa87371ff2069c6c44ff995ee29826c4c3d11b120c2a7fac737231536261e887f50eb62a8c3ae8d891fcb13449dd4d89824236248954c0f86ce0f442fe8ac10c0607046074f5d86ce0f440118f5d0fea3a0c55182cf014a064c0ac810f1aaa168c9444f5d87a2180456087f103820abc489823f25b607ea741c7f5263202945514d6d87ba44ea696c2cf1cce326c72a86330c6e260a621c8e3297930c68da91c4905300c440e481f88964982380d1c50ad50c8619f8828829f05340a7830480632064618861300e200c452e8a670cbe29e44a58927131216e453d83210dee28846348c43146634b45068ce50e02277c1d682bd191e3f7c61587d30bb62c1c43188871ada290c40f8d130a9a0594559819f277d35b64ef85b90c6618dc4c582751ada4ca41a58f21135135b615e83ad15fa0bac0d78faf00fe4ffca0190be8e030ad452e865f06ce3fe498492610ae618cc31b8027015637dc3808ddf0d0a1fa40d383a70446260c5d14d2d94ba299c32f8a7b1442310c51986131296249c4c48d2d13be35b4521881f17ce344c2a681d301663f7c5838ab303c627dc1ad92ba9adb0df45108a5d14f6197c6168613124e26242dc86330c6e262c13a90711bbe)) (q (ReplayFast.packedGroup 6 0x4a7a347c2cf27011a36347868ca4cf5324a6152578306495a6ddc3cf1b7547be1b69266a3cb151c8f75141a24247921e2c3c522814a3618e80c501864a327abce331ead30e67198c38a22b38cc88a4d5d8ce235726ebc0171bad347e8878d1eaa570d4ca954a8d80da2a32379c2d10de5495e02f9256a36f07748db4dbb807e36ea7f7c2d11fdd36be16b8daea937526c70a519580864652a28c56928a149ee332927a9f8317747e051a78c6a469a76ac1f31da934b61ab8d2c92270abc48950958cce42529a9d3531e3d4cfe0c1933ea3cb09c48f251bd89fa46f20cdc3490335450616791409d7707cc75d530d86a64c328c3c063230d54e626c84baaa6f15a489b4c878cda321aa07c171281d448613891209c6f0dcc71b4edb8eaa3b6aa9ac7fb0d52428aa99c77f03ca4b82a98c07b27fd53de40b94f6aa2b545434e552f8cde1d545fe869ca15f117c857552da5be28f44d192af1c8d5006a0089ecaa5313c43b84aa5954a288aa84c81b25d9357634d8d5d086d53dea8494b729ed542640894f72a12508ca94552b838a501c20f822caa53206ca7d5527838a54961168229055207eaa84c81b2a1229caa91cc8929b954860e29406aa3f1534559551d90223c32a8dc4f90d35546653a92c91841545e0d3830aaa2b10b4a89d3e321d61ccaa88c6710d35543e0a88184aa1b0de46f750d3868e434aa7bc811103653dca85c36b06ea4bb2a7bd4f72a0f206c53054f7903629cc40d94f72a0d542640d9507945a54162f6936ca9ef53dc40d82450fc21684a7a8f1f1036540e6ea9501a9fe486aa7bc81b140e53ae53a8a3d0c3e53aca3e54ed828e02baa71c9c51c9626b2a6ec2b90fa22b64182474f815e46d2253ca2b1dc228ea122c245102e129ca6e8a60894f09144088245094e1d3c97844a7848a53b4a71824529ba1d3c25386f910224bb2253d4f729ba29cca6e8a5729ba281c53a8921128a25f450d92af094d53b6a7b94eca9fb174c2e8843125f553d698094f514ad53b6a7694fca9f30a5c0fd53d380c24f4aa76c2450df25374a7c94eca9ff13f43bb54fd8e9e537497653dfa7be2972a41cd3908511a36348868d260d3f66167805f07f607dc7ec4af38bf647140e08af28e9f53dca4194dd0e9e53eea0d8a748e9f508c3a754838e9e5134a6e9482a9d353a4503474f8e9e0914a7cc7db29b553de4088244a9eb28b46408a1aa9e710fc510474fa9ba1d3c53954f1947a3074516474fa9ba1d3c12294ef902229d23a7d4dd140e53ac3a754ed947a28b450d92af18a51d3e52b874f14d153aea6f94e98fee539e9578ddca9cb02a41b885ab20d9538e2ce94da9f4b3e944da54e1976a26d2a6dd4db0b29537e1678cbea9bb206c12253b7a76e27eaa6dc59108624692a6cca430ef628eaa6bd11713bd534e95f8a5ca9a328ac3bd8a32a99f0cec4ed51a58ba246942ec54cd838609caa65c3ff10110916122912b14e1532656087f1298b071c3514d2994c24b7c5348d2913b1530e2b9889716962d665ac87f4a6f307149bc54b58ce232e2a52cd150fe9525e2068808a92705240224245848a203c018547589ca52d2a10c9d30cbe27529f8c35701ad4efe2928521086d49fe030805f0f5d34a63328e2e848b5294122912b24fe4fc46948a730ce251a49b68c7f2842281a694d3f1225634a4a5294750f5e017c93f8703048a51343388a7328d24efc3f3873708e21a8c8d58c7f03914fc6694912b294a51d43d7805f048a5134634867127e229caa3acd290a424e6e0308fb8a4ff0914a26912b273629cca3487eb29260e9c93f9496a73734a489594a527361ebc147829500be0914a268c690bb6471453981c329261fac3469474a7370914a26912b273629cca34867129254e6e0318061048a1bc4a26912b18d24e6c53954c19baa174aa5bcf1f1baa519aa52c245289a519c3ac8e9f2917098c558547b890623daa33c4d11e3e51ec90d50ed83863a7a7c6c6670632334c79a85809a5334a48958a729a5300c489593b9048a52943788f8d140e43b46949421a9162982876c03122564ee42808245294a1bc47c68a0721da52dc73a8ca7075e51a4a3387e72842139c4f883e107be522c64f5421940e27c41619420a96f018423a91aa9f1b00c412293b921da3e3433784cf0e6a1cb41178737296e0f7440454b78fce176ca0e94a90baa0b0c088838ea94b43b4895870300620914a3487eb074e5134a499497082a2022a4bc7d50d2251a4181936ca9271f9c39b86a3038a4db2960c5db26d93f861b38fe09a5334a401850eda1da4b02a45ca3d14d251164f8918b137d4fc62ed93bf23894e6ea26912b0bb64e6c8e24d299a5234f2876c031048a51340308c69238a176c031912b27724e6c378806321da20229dfc7e70e6e1a8c0e3936ca6cf133c47150ed87ba105c20987e70e6e4eac4f890ed038e4e0c7e6936714054ee61fe8808a7371c0c0e182af0fd61f9c1d3873721db3a7c8765391899e369a0bac17502fe0432122d12b14e644ac9c8824525774c0495d5391a25629cc1228f1f1baa176c3f3873724354d960628320a6230d9c9b252e786ce0c12608d2df182227c2960cf8d006109168958a7322564b0412293110f5e017c973531180624c449a6c40110114c4689592c125cf4c0464e8f4e9f1b3e3440452c1a25629cc018912b0dfa) (ReplayFast.packedGroup 6 0x29caaddc6d50d3656c621595aea7d74a4c2c488172b764facad855bbab62401409090ff0e521762949d5ab2b6a4a4aadccc21147556de53983a72b0556b6ad68a2aa52716242e885d302463c7c949898aab5b307c5365293aafa205c86b8431077a56bcad6839d0daa4a4c3b6919eab6b018c0308f470ba156ce4e982bb13d556c69c690cf131556be36686c705321ec2ad6c6e303de1b32ad5c6750b1156a6239919cab4f289c51b8a5d256637b2ad2c6cd1c0a1b1aad1c473089a23daad0c5210a3a1b1aacfc6c90a4a1b329e2c2d122664f143b9559d94c229a4acdc6650e35566626284feab2f113454a5595946e285452989eb27f626e2ac9c26f039d55f611e90d6aa1719bc12090050e6553f6013822ca9ef534434d84f1008932de65b89e698b30aec62c54d18d4209bc34d538d80be0184aa34db986f2208a2c4c81100e114a6a768308894b0184569954924fd01c6038852929ee18dc319858929a2168440d938d102e1db4a858d190fc2041c97b84a5004a11c42578f270a7e13d46dc54f5836a2b329c6c07129a2206c294938ca9a3206c2c494d1102e53d2a68c52929ee184c53a93dd00e214a4a7b86370c665344a1192eca9a30d7c411858b17e6262a9c6d50b1b41162640d85890a5253dc30993e6a7131cdc9a3ca730fd2281c1d689d88b13205c2948589103619dc268938927d6510c953c041007e1dda2c4c35f00e214a4a7b86370c6619bc2c4944d13160fe426888f70b1e4a9a2c4c58900e219bc9a3835f0a5253dc3f08e570b1610b4a5883f9254f0cd4148860d85321cd22c4c07106be14a4a7b88230b162fcca5845298c1a1624294881b25ed45d6a688a289be716942c84def923e250c4bc8ab88eaf246c49f897115711bd627e87728c1b206c40b8071145a183431986370de918363068817254d18360388529102e45d43ab860d0c6e18cc9c680710a52205c8ba87570c1a18dc31991d71316090c1d084d10b9637ba306c0712afa53f22c4c07106ea205c2c48d431a32206ca7a8df3254d1626038881706ea14a468c860d103637cca7a88230dde16942c480272a4a070cac9557f93ba27d415d957eab2752c41f994b11aba0aa4228822b23ae01141488121074155fe4ee89f5134e4c5e19e8c649be701c440d86370c66205c00c86f59316090c5588737262d183603883751a32205c29486f50c1a01c41ba8d1929fa205c41186ef0b4a009c6f983f3082e4bee0fd822a9be701c46ea937101aa37cc2cc85d902424bec215861109fa1a6a9b8c06100be048c625824709de4c7237ac071102e14a41ba8d1929fa37549b89593004e4a9c37a957ea54f01c47928529254d564e03888170a52206ca7e87572afb184409084d10bb14dc6038881706ea14a42d2958b10463c94953d4fd25f64fac9b8460d903653d2294c3f10a52205c169835f2aa6074c0fb8cbf05220e741d3881b1cea4a9a294c07106be2d6c069957d1d26262c265847b0bb2174409088170c2213d427c852911ee206c30655918556563e0f6822aab1b299452d865f15f1562e37a92e2ab131f5419b4e659cca0e8a97dc43508664beaac3c73913ad5616069898aab071fac3f48ea10e724b5297dd2fb0bb15606155822aaaff073ca92557d86c63a4ca58554f806e22e422251758cde553c3a6842d090e45d4a5885d8aaf71d8c34d5579896a12cc279853e966f0dc459b55778df24b8e1bc8b369a5b1bbc1b79526894b16840688365166e129469680d106ca4b8aa7ad4f514c155d621784b29d270b4c2018e92aae71fd427f83caaae314742ec556f898a0f2aab6c5910b2a10c47e785d8aad7164421885d0aad313ec22e4def8cde31e46f785d680e301c464cc81b147901c640d8c99145a0dac3ec807105a20eec182808d183a216a9e5c81727954c5e60f8a729933204464c8a2d0fb201c4ab48a6113e2295c98b89d8aad30d7c5ad80b31dc229d2ab3c4cf0bad326640d88112a3220445168a750cde216c9c083dd0fb201c43ab91d71d36307c39b8c989bdf04848024dc786ee37ba64cc4d11932371c39654f1a9e229caab2c2c7104d4e262688c7926e24f8c9c48f24aac71d84692556185220892aafc041007e1dcaaaec03f038e2bbaaadd133008a048437947578cde1d5c2648cb528b955661689133226a0c140e380a50089555e35181070d3955567f88246aaa70b4c1975551906a2fec00f81b10411553e37388deaa9b17bcaa5c18b0ca9552602f863b2a8d019e2d686f900cd551e2688c4aaa8b1e94121952f8cee53ae2688734953f18e484c84cf0f462a7c2ec8dd529fe0e6439853eb9baa53fa98bc54522113dc6267931700ed3dbe5198a7b1bbe307a5fec0c527d501c67b894eb145e28fc53189db2a5e29e40388f6f0cba197c3328a5914d62ff48a78a769edf53aca978a79147e28247b889db253a3dbc517854514ee37342f689f32a870d4ca91552fa9d650e28a7c5ed229e42925fec75517fa54bca2686a291bf19bc46f54eb9ee2463440d8a071022206ca755523aa461f4aa9ec1c51a093dc6a9e8f70a48f0d8492355418cbe295aa9fc81b140d54f640d8a071a3a206c40b8ef114e50eae75f83aaaa7713dc29f54c9855e070c71b4f71945e3dc450454c3813a17bc2ae4f719de23dc287ec00d21f93e363e68f8c907b1e0c41e53818fee)))) (q (q (q (ReplayFast.packedGroup 6 0x40be6e7866d15da18d481790b90bfe419436c847f0d8d42e669e86350ba657e40bd938b1315373e4098dce9ecf296c4ee901f1385373e9b48dcf15da18d4792c5d10ba610b463481791ecd373e5768dcf0c6a4c4c85c8f25205e1e9c33a93eb238a17ec7f5840b02463fc48eb931d057211fc13085990d9a02cc0b981d308520ce418f89f0a05f18d46744dcfa6d22bb431a85d10ba610b46e7902f0d7a50547a7502f8c6a57d26e7c635233931060918f4695db40bc5768c41247e2bb43ce8c411b9d40be5768c41205e48fe9a9869ea2731e7434f8673238a4d9c8c28da2a05f204c31c863b15da19cc3ce8bd700ca3104408923f2272134481785d70082376a91fd4992b492bb6409880f2bee19b491f8aed2ae217448e2845329a155c6336842d0d36557ca7b528f855e10a41068272a47f310440895f70cda1b4c3eb8693247e176c2fe928f059e4dba947d25f0e6e1a8c8d994b4a4bf17f494750659022461440483fd20ca07d44c581252ae2497a91fd5f70d2619b43eb8aed188220448978c690ae615ac40486bf0b6a51ac081923e8d271a4c08355f98ba2017c2168c68abef204cafb506582f6103c2ec867508624192afbd3692bed46161ff9184abef2bb42e8842d0972310440795f10ef257d68978808abe34c045348719290f198452b4aed9026521c57695f126d3176c9b44aed88a62bb2af8c675290e18ec31c8c412b4a4a4c21580c0a90f204462094870bb617f49ad866d26b6114c9ad8a730fce4db439b91b30d45521ea438064aae713c43fa54878cea1ea46208811290e1f5c229946b0ae63c4421893baa90f3104a4388110e0a1db49e8810708620302a43c7a9188220443eb913927a23c44382946b88a64c2416a5139885610c49dd902c9883551c6204feb8cea2a4c4c54c41902644e47f59313188219b436c919d238a17ec67487a726631f5c16884531316102c0918265263a099c351519da626174c9c5948698833fac89c919d020e10b4620876ca33b44e440887051fd64c4c40886751526312c4c584c50816048caaa93a305a2475c15795f09fd70194998866d0fae0b444088ccb22721b646f187a90812467422985730ad602342da8103014e0404a35956f03921a8c7f58a70aadf0ef415284289fd7184c7f585cf098a2b8c98e4feb85a238cc70a82b9163210dc2eb845f0d820e6c14e82a5008a13547f58945147a29cc4ec93d7137e160417681ab0766547c5834feb9632287c49b8a11139626c42c082ed035606c46728feaa8d72d2c3fa956f2ae54cc689c88110e0a4cc4215842f27a20192998c065102210248ce91390e0a1ea46f1867527a210c42eb8121101e1db427f91d7055251ac022519da38a17ec2e59330a27344e48ce8f25a62610b4792519da27218e431d842b0cea569289cd139233a42e698991fb080e0b4c3d390b9131557ce336869b29a246f486b519da2724c4c67487a707ee4674a438a9ca33b44e467487a726264674a4385d2a33b0fdc89c881119d21e9c98991c50bf60ef44c58123263a17647f8826108624674af8ccc50b6a4932662c191198957be5358a590e7229daaf6d06f05d92bb631d8639102219b4a6886a12b4a46cc0e4806515da56fe0f7925ca27357b41fb88110c7615cc2b585b502060404032867525261f5cadf85d7227210a2af6c3f7238a17ec2e5931d047a0192aa3d5452bc20194aa34f258cea3c9462555eb83de1b3aaf4c80902f61764af3c4311b7957961699070abc7158c78f4febaa3e2fea66dccdb1fd5578631c87a30cee310aaefc66f231d577616a8cbe986316ac8a680a906e230c42d583711502041c3f055db8cee2f5aaecc42d085e1cd2aebc573086a4eeaaead1070741574e3b68106a2331e8488c53918f3e4e42ae8c1f106c648a2949d5a125254b4e2c492d3020d37ce23f8df3184d482e9058b6aab9f1cdc34d9300ab971e8439a55c9940e383c4f855c39022212247fc37111fd56de3d484731b794c4e20491849e4b1e9c23e86c69093162433a881b2b864c4c2c4881710921b5437084d12b921d9c35e8dd529fe1cb2424cf252b86332c0c1812326262a740bb81810c6e1624adb8b3309a21d9cad195cb08561a8434d8e57200a44841ba90ff08521c9c42455cb902e1b348ce843706ea114441191d70c2216c4214815504260412adbcf252b864c4c40b86132b9610c43b38dd529fe56dc39655cb9e4a162430986c72b6f1de4adb55c989a210dc22e8766ab6f1fec53a445d89f21172989c5891e4a570c0c1881702ee017c98986d52b6e40749d68261048d4c4eae18589102e0184ad7843126261d9aae1c5891e4a572cae495c31316570c371946d199607d2ae5c8170b12572c36a876d020e3c94549898b2b9e11fc32455cf87e64b4421b95cd8b9e131498e55cb8b123c94ae4d5c52b81571e4f38cb70b01571629185270d8d4b4e27d92d2ab871e8412194eaab83192423f95a4aaab55541d255bf851e0a2c36455bd85220a543644cef9486277c4fb8cef135156b612087530e5d40be2688da69e4b162433a8f25205e56b2addc47d086d40be81787d6ab5b4e3c79255abab4a260c57386c89e4b206c79253eb8ba2174c091929388625692792c8172b564a4cad585891e4a2a4e23e8a92a5274fac2c4881725264c4e6ea86f52b76176c98095ad2626) (ReplayFast.packedGroup 6 0x174c09085d1020610b487942a3902229c408182a308b218d417c85db238a17f441488830ce2071c63f94d10d461bc436b87370fce2a8453648838b96471416883c31bc520a641482f90bfa35aa414c2f90b9617ec8e28103054611641fb931d20e2098c13387d50d450be608182a308b218d478785730b520be444b8dc3101e20a49dd863b1716220c33894f691071bc46ff8aed1476281452f89a113de26f4161888295db298451e9445140d2a865208a6513ea270c8c58a0a90530a8c73082f98546040c40782f908b243ccaeb803f2abe2dd435186f103910be6151810308b215cc78785a91f26175c032880f08622044204845905f20a2411e85731e1e16a47c990f315da441c0a6941f08523574378837a8c771b5cab842a390060a8a17cc56b0ae616a417acf932ba90a8e9b482a285ab19d431c42a380ca040c225880f0eda204408182d5207e2a8431d856b0ae6225c9dd81951e4e20a42188cb9086a13143eb804505f20bec17a82a3270e10a2414c10310223a7c33a87d71b5a0be417d828b052256dc13984c510513a7e37295b6977b29b43308a5a89bf139426f86528c7311cc21b42d58206112c31c810315da14fc5508635102215ac2b985a92776575c6e18431177a32e43eb8bf305a932e637e802509612ef67888cb895db010422a90f29543019455082d1101e102430985b9246633dc7198a6914e6414c52b4aa195422bb408191d7089633dc40793010812184c242857321e602340a681211e4a175c98e82b9097208bc14484291c660ce438f8a5f14aa29b48c489d71ace0bb412d90fc95db040c22a80430082493a550c4090206112c23986750da210dc14895cc8b9f05ec40441039026040a252c1c71d3d040e7ae810315da480c5de923f048a1294a6d859f0b9e2a8478f90db238a158c0fd91b30ef24b040138a5713e2197c48991e398c226fa8d9c4011a792a86081898b1542478c5a744a5977a20440818f5d247e2bb412292a121b6173c2528a1aa157176c98444a58e0e42ac33784a5087246cc35044a58cf223b44f88a3d1242281c95484a5194e123c32585310fd61f9c1d7910ca1b7537c08150ab91da28f44a28921140e4aa452b89f1170e197c16190db03ba078c3e991a11fe6547c85552c18cde5342950c1031eba29cc2fe8f1ea47f2ef47ae8103297a0b4402183c307ee3a6a5ded23f101e2ef453981031eba536c2cf95e325823cc2922c4331e7b10ac34d4bbda47e203c5768f5d248a173c5398a1b0ef209145038a3d13b24db49548ba527823cf481c865d14ae192c5de5245a47e49147ae9203269a262a922cf5d0206133c9cd523fa4063d74081938d2bc2262a901cf5d0206468e3d294ca9ebb204c7ae8064a33b500c1c64f5d8206203c3d28ca302062bb431a863928f53106aa280648b9f2bb453044a588ca344c5f3848f1da2021406287cd0a0e3d72081c8112872173c57681030bb647142fe8c41094a536c122856326a243e633894d0a10f204c53944a59022040c2fe8c410bf647142ff85db15da0fdc4098d3d094a29cc9ac867108a64efca68898b0e06070c64b94809883421c08185fd18822bb42e78245238a176c4098a730fce1cdc98081c721e319c434e50b9856207041164c478a56311a843c813020617f46208d6b8bb64dba620c811020617f42fd91c515da16e41fb83bd102631049e282d1274a2a748ca839d219a15a41318b8b284a1c0c3528cf72b2a29cc4f888ed20a6310a620caed0b9e040c8e285fb102617f41de85db14e631049dc82d3283e468c3d785cd0a4a1c549ac4c4193e229cc4ec833f16020aec1268c4106420c6c53480130fd6298450d8a3d1c920794062857b222931064768b0114d21fac3f383b514c2251450d8a3d0e7e2eac8288d6a8207204c2e785d1085a2bb42e785d10ba6040c6208c6998d249fcafa41038b9e174421885d300c6017c21683ff020655ac2cc859f1a7a3f3c702829518d241961698d0717d9040e2e785d1085a017c63485cf0ba210b440893090ba60ffc2b9856b1f26040c080956f21ad173e40985cea05f02a41854f258242054c6f1ce6500c9373e158822d04de1f2a621ca5f147628649fd89bc8b9f18d457686390906310c2e785c90e29173e6218453188615cc31a88110ad616d405392450b9e4eec57680650ce21f5ca7b946b0e06103492345cf9886114c62180650c6a204457686390906102433885ce98874da4621863b15da373c21c8dfd1bc633dc7924de3a1e252946ed4dcf9886204431a9309101e4c049a34c43a6d2310c2178c4300ca1f54408933f1bc618d498485730ad602342da92450206029c198880f0eda29c44f889d905760cfc1768d67034e0e9ca409087073d310e99f8aed19ee310c21c8dcf1e4b4c049504dcf988637f4090843915da475439b8cf72541310e03288110c6a2bb431c84830b9f10dc2e784c5263a08f487c804495db373c57686350d3e4d4c3ce86730c6a4c4c6218ad31315373e57686351b9e19b479287930da634f45df95e92b553c966e7866d15da18d481787a70f52419479291c50bfa42e4ab894d1234a158c2ca50b995da373c81787a70f52419431a8f250bfa47142ed866d0d261af42cc9203296a071c35187372691419633687d70c6a0b4423f859908a6312c262898b019e57cc9cf86d92661)) (q (ReplayFast.packedGroup 6 0x1ebe0bf817b19be2c9a205c80f08151e9e40987ae88170194204840b0206262c09185d31baa4dc2205c40b131507863d381e121320ff46084ce9899e19cc57593671b8a2f2c3644c11902628f43d38ce903c21e8c84c84cf182219bc6d14c1182061e9c674880f03c239d43d19099082a204c53984cf14c2378c2a28a070bda1f9c6088c8f1cda274c32e95229ceb01943d38ce903c2133c3d1869f0ce6368e9b391910e6932ae1ae80cd032204248b08d550b5d07868ed81030f4e33a440781e1210e01942048d2f0cde368c122914e83c3203c67487a7020610240328f0f1cea0ff440988090ef228f45308a2d1aba2d54503846714e617b48528ca71eee323c3f587e7075e262c2738ab7006e2fec0ad8a8b117207844e98445167202cc65541e18cbe45fc0f08c189e1f3c3c0818ce910262984503908f94ae304632f8c10a0430b0c7114f0f8f4e10240328da39b461a7a73ac69f1a53103c4c54ce987ee01943d3938d081242644c547a7a872203c3d38ce9102628f47878a610206204c5038a2d0a8a421c6948ea11cea4db461d83a71f3f0d4c167895a9a531994a2395431a513c3e67487a700ca204c1fe880924fe3c3c0e987791f3e2984032840910121ebc33881d30ef2565c9a14f9f99ee1ac45304f0f85a60ff484788f499d3476c3d3806519d209144078103102628b450385451e1e27c474f944712fa29a44a289211f3e44e43f3855b0e6e43cc9d54f0fa1ae2992674d1db0206203c6978409210e204c2f683f702063e7c1dd82d1153a0e740909359256e071c12347a7901e102403288131b863c3c67493b90f4e40845038ef113b233349e45021a20a262a674cf0f1b8601944098103101e33a489789f1147a511c96f897d14d2281c4a28921278e19b489c8343204226fa89cc2c3214619a43f587e7194e3f141d7873f21f9408636c8cb31fda55c4aaf84fb204144be4099504a0cb279c19f89ce99d33c3c6e18065081233a43d3912f07760b44832898aa25f204c51e88131f3f3e7c534512b93e20cfc4ec4f9f8bda15142ae800b13b21f9c6ae8f7713e20aec75f809d0e7e1d048518f9f107d441e4078a72a20b0ff416981232aa943f641f8bfb104e3a040618fcaa1f3046c1c650f38872071435250db8a561f2a832c12308160e7a74fccf71d3d413e13182468c3b07141b6830288cf119c30e4f8f82422d2a7aec1f124b93a064598ab30186438a30ec61d1bd9357600b8013213e24ea595c2370e3d2a5621f855e8f37287421f8a588813040c2048f8f0b11102603291a31026102231ac66d22dd1026032806308123d7440791db00be4614a6582450ef23a04702828f0f3649447dc84b9085a57c40818f450c6a16442db84b1004a0d6c44b8d5c8f37040c204880f00ca461450394cb051e018c02f8e050ef209145168a7314d229844f88a950cca3bc44ec8b2b23c5102640984091eba017c0318a3d1a7a381414a90650812040c7ae9545101e1e6c51e8d3d0ef20194516897d128a2484539944714d227c43328a950ce22ad44ec82bb0fa61fac3f3916507661cfc5fd8d5f1cf51e6e204806526263d7451c8d3d0f362982811c47123553d76409810300ca203c7c790231a5e413c1228f5d0cde453c5394f5d80ca3e3c81185771eba281a86bca6d0cca4ae2827c813209d41ee161902aa09f370c7c780652046040c4078a6127921e94a4b8a570aee197c74f502380ca1024811879b1011408e4078f8f2a8a370c5348a6116aa15141be897d14e6511c72487eb18761f9c82182df0e7e473a7f2caef038601127e2c621209d3e3e03291849ebb29a4530866500be018c0818c111a52525c2068e051e8f0b3c19793f1066d3c9e79392588c6b10c47dc40658c6a0192792c6730dc6446231ac635102628f46e182750c2636b4787c80f210d36b62f6854519ca30ec6f68e8b1ef6194c32a85031b592ff62a287d30cce37b45fe8e8a9d3f30445034de3820628b26e1c1031a5d36b60af80df1941366637295ea95bf2b042e58ade8207204c0814d6b81da253266ec5a91f8932e636e912a98d30a441ce4aa186c2008cac842ab92aa3e3c4a842a385565242081c10305462a846349139238a337412292c11ad61de447b845f197135aea6391c499bb551c1514cb994c255043574c6995423c7c1514aa195420a8c03287a52bb531060f6815c95430a8c5508fe50ae52bb69f09105131d2a8662082a382060a8a31dc2cf2465040e225810285f3083c0fa42a385f20a8c4078aa1020618ec1228c6921f2471231dc63b0cda18e2550c80f2786203c17c82a3225e20243bc8a7314d22a569908a56912f070c11245cfa4fe173a414c3731b310f0e8118f3085f30be454a889705a247141e1882915422bb44c54a958206112c17c82d1112e47141e18aa1105217ec40882a31106040ca39898b152a10cc674851b295a32e2550c40919b9225e15182f905a217442e9812321ae0f0c7a3957d20f5220e168923285f3204417c91ed14e2040c17c8459112e15c404688830e6e27c44ec833f05764c3a441c2a305f2040c22c925f1105225e15182f9112e040c22c8883238a17fc40885a915422bb608184590ce22a52550cce924fe1ebc7408671032a5344378837b2add225e08184590dae57ca441c5d3024243ca414c40b02463fc217cd3690546) (ReplayFast.packedGroup 6 0x8c1b980fb021602a48c283d10b26301402281c112263f4415792db1c6e1b940fd8291048a1bdc139802303f6018ca9d8c6f011a28b484c855e980b112425984af0dee14d4a9d84f50fe903ee86b80d1019e11c48d580fb22de301437c803121ae46146998471101e033c06880230c8e419e031851903f612bc4898449008934ce83391b321ae033c8b78c050df200c407d9185024e034401191a31a660a5c48980450892131c2389105086d34ce4c5841108ea0eec16883a3048201142248d32a3470ffc4c58475234546ce60286f922de435c378881f00621bdc8d3d35b170229ca8d1c63d0b2146161b980a51b1f064c6c75105a1ae11c406780d122de301437c803101f6008c2179023095e14644c583ff0c8d419e60286f922de435c378881f019e00c437b80fb06e6008c8828471095e461429a84eb131610dc15486772602468c21483a720cd468e3ea865d01e249bc18281a7074e1a1489c8a5aa30b03ec1b9912f1b1e064c84f512f86e602940788be8a20b0dcc88280f10326112484f510581f60dcc6c780a508922fa286bd16f180a1be401886f701663d1a018c065006142be84c912f0ab942662a385451469301607d8373213206446c780a5180a033c8b780cd0046549c8a4817902fe4414a9284b305f607041808433086201145d184f509ee504c1cf95130fea3d145c09358a13303ec8c290d7215e03ec86b916f06e6008c154822b03da11c484c5185a2de03ec1b98023014a03c488284b308de11c44c580db0552563a882c44923d601141579104a2df03ec1b980230dca462c8b7898b08ee12d428d9575170a2dfc06d516f8dca0dcc01180fb02fe06446c78473014a12d425984f317d347ac966804481f7008c5f486e522de018407d918523d545be011837317d21b948c580f70b46262c23b916f23d6468c185820b0d9a1f5498851a38dca2f8406d516f97d21b94011844922dd462e0f782a90455461633a847324e503ee07b8be90dca0dcc01180fb061643cc4c5817f0cea10a4239820b0d9945be23b908f8a6a12c2833d13914e53d1e5258caba14e28f25f4c0fb0b4603dc1b9906722de0c2c5f483f718da10a4944817904163d1a5f4d06706e616b407b85a90b4603ec011913522de203c409830b00ca4614214821d05523d145c08a0717d2262c655908f14c12fa60328a2d26b2483c28c852317d249d27a2ca311482293c2ee86151e89461620083fd01b545be83380650b4616a405983a707a244e452090a7149d44e65c087eaa26b4de43789526a0cf02cc2d485a3226a03ec1b98023056a1bdc88291eb0b4616a407b80b3089244d401186f70a76419c2585135947a28b42a292af0b0544be5c085dd149d4416879822b08520cb40fd50f380c6017c154822b130610a286bc3730046363c25a84b3032613cc84fd1eb24ca0112833c47106e6008c833822b213e426468181ed215f11bc4c5509f859e42660fd805f01b5419e22f80b3056a0aa420f84272502301483382cf05a210c423787b31bd23a7a833c2b5147a427c51692c5083a3012820c17f082140b668d81f11cc501661a582c100b1400633686d70d353d1662290c70ca610e48574f0f834e544c32e8686955701f409e8aaa9d0f02ac1b885ab2382043a73ac5d10ece57026f1c54714a1370e1688305226a02ac13780449b471f549b04d3d93c240e44e34d2f8a96419a402c803100a0612595c66f200a1a8c0e3919709de011256fd48b243501d603a8a70849f074c367407580ea29cc127806514ea29a44f8894512fa184c9ee947d0ff61ffc6bd83c10f021e0c1ee8cad165619b431b863313162b7c53e847f25a23e3c1d04b2b9242251496f8a3d1656160c3349000849f01d4539806514ea29a44f8894512fa184c12789d905760cfc2fe87fb27ba37746bd8a7d20c62d2c450812d024237f48168d67011a0ee412d82ec98233b647e28a4282c305840af831c849f19c4229926680eb29cc30980652942093c52b8a2d14d2019453a89f1124225144be861327ba01d444189d880eb1fec3c08d7b0f062a2c33087ad057601d4743843f25852cae96f8a3d0b060c543e9424f94ae27c44a2897d14d2019453a85fd0c26093c51e86370c66262c13a8a690cc2019453a89f1128a25f42fe85b927ba37743fd8d7b14fa1e0439b888315161a146e989d91112231c3d681af164f54e4595424f8cc216e49ee8ddd0ff6343453e87810f061cdc54586851ba6222446395390e3e06641278236953f0fac9b2479ba7ba29ba28eca3329e629721ccc79b145d0be63d2949683c31b647f641038e7e1d0441f40659022078417c810300ca132c8d340658206019417c80610a3a3ee2081c3990206203c17c81e100ca0fdc69e85210ce217442ec81210c2213e49df47998cda1b4c3634399901e0be40f081030f322d3c84c8a9f02420e645728ab08f33203c17c81e102060fdc69e8d2f0f324f223d7c2d106091e9e38286c6881310e42b042f980ca10244c582f9101e1e9caa48103296d1e9e17c880f00ca10244c588132a92040c37ad5031e3d102e067904085f30784032840913161ebc69e87a703c249540f08065020610244c5880f10263d142058b270cda30448d38b350b2210b406781790b6e174c36b8dd50dea1b3425882f90d49304623f81e0964f203c6e188132791))) (q (q (ReplayFast.packedGroup 6 0x3b640328d2b9a56426451152039bf627d26efcddf14f547f65228a4f0e7229228f1cdb51469476e83e855f2383287c21f8a5a9a57426469551b38c3227a28d5c1810b21468e2cb8591230b060406a516fa20a03528a4c5db224544d69e680449c1316747045105830210ac7eb50fb83a62032847c9f714ce0774406502d838e01127a1c1f116193c9e2318a8e9d3f178caa54e839702293c2ee8a309a4b3f6c15f87471a0f19a43e94b858c2a29846298067143500ee1b28615059e2e145348d2500ce286c01d8a2d18a6298433986e3205900ee16783651ffe16ac01d87e10422341a692c679102e29cc2f082cf06ca2dac04680a9187628b2637c6730dc657425c2c2cf06ca45ec42d460d97961832573c8331186151423585808de71ffc52e8ed921ea29ba347c22b04520abc0e744bf8cda2e1454183fb15cd1276239844d096110760228b4b1a490c9e0118373231603ec15a92771c6e262c0c88327007e09bc131826d251e05d40bf85a910290c9e01180fb056a38dc0e78473089a12c43e0900081f7461407d86e5064e11cc3474327a30a0c9c02280fb089211cc01180fb0dca3c9c16a432781f61b9488240fba30a13042d185a90b5a03ec1b98023083a0f4440c849d0de212a42518327213e011408081c112262fa4a0394f8864f0f441b98327179a31442779572864f0f441b98101064e0aa45f9842905360a4c1f98e9f0cee46b2193c10100620f441b9832703f612fc40786410de62e9c1118129082e0612379c80f00c21ecc021821d08520fd474f8aa3098e47da25fc10100860f441b9898b024e12fc6289463043a1bcc2144c518faa10da379c08d07a20bec407841100321bcc84c84e11d050c9e1938211165d127620e918506e6008c63782af055201147a1849d18a21f5c16782fb2a493d0e07d8373004635540c88e1e98df107440c918501f60dcc011822b03a63d0c9868bcd1aaa419c3ea819118de0a6414891ad25553d0e8c28e37038201141b98023045610741e884c1020243cc8a48e1e893b0f4427a84f70fe9107607d8373093a02346aa8187098216a42d685a3083a1bdc0188f431e8b28c45208a4f0bba2eda7a1cb810caa292c30a8a3c883b03ec1b9849d011a35540c89185213e008c20e822b0552387e2248e1f1315107607d8373093a02346aa8191230a427c0118449083a260c70fc46f211d107626085ad01f60dcc24e808d1aaa064420e820b18de461484f80230b52168c59c9067103a0a64322868f0a761f2c218873709fa17447a28b810fcd31be26085a301f62e2c833806305320a5c3218808883b03ec1b98d550616107471b449d86e6008c24e86f12a4e30161679212893b13042d485a3093a117ca7891850dee1a3a24ec49d098216a42d18c0500ca42bc51190c7144930162d185a906e6387c0e98c05056a38b2602ca2d147a15142ae864d1bd9127626085a30b520dcc0118c0508be127489a8c6f056a38b40e988131c3f387c51c8b87146d387e70f8a27170e28a270fc5450aba569c5c3944a98df31bc0328a2d147a15142ae8ded0bda4ad224ec4c1180a127c24e84a308be168c2d485ad06e6008c0808f431c3e43ec180846f1316452411582b518de019440e5149841645240fd50fb8b4616a41b98023045238dc0e982b518de01945308b872b4d387e0e28c510d413016260918522de301403185a30b5216b407d8e1f21f6419c5c5868f1039461607d8373014a064c6aa516f81f6008c1b98191020a017c26085a30b5216b470f90fb1c6e419c180914987f6331287dc2b529e1419e1b9802325f5387e0188c6e980b13042d68c051c3e00c44c58f4381f6008c1b98105055243cc1808e369c3f13042d185a918dd1a3e1b9802321721a3c0224c0586e613042d185a90202427c6028c6fa0ce42bc70f4c058b46190c2d6802300621a3c79384490ba213d4258468f804614ec2bfc4490961130607d83730046042c8c28829011a02a40c3868f180a130429a857f21f631bc032807100623d0a87dc4c101f620a40c8802306e61b948c5898a98df31bc7a1d149096655e427990b9008915fe07d802306e6042c60288290a6a1a3c0c380a9011a461423984311e8631bc07d882900460dcc085918501521a3c60284c1032214d423984311e86262c5f98187011a4524a9281c1008a14ec2bf4f4380ca01c401885d11e86452229ac4710b25130660280fb23fa45bc602802306e603ec08580a9230a43ec03280710062468c15780450a6a130494a84b6a34745bc07d802306e6042c054806500e200c48c28e37038211bcaba9273008945be8c280230dca11dc25a8535008a44160e082af1c6d43ee34780fb1052061c0118373021602a40468c6f0afe008c29c846f096931be37b857f9e8e419c8578a23144a15fc8634c0581f6008c1b9810b015202346028e030a46146437b86e50df200c4257843918dd419e8578655170228c2637ca2d0abe151c5254c0581f620a40c8864308e203ec41481910b2e190a347c0fb105206440118373021602a48c283d118de34cc602804503820abc71b868f0dca1be4833803121f534ce238846f0c87190c032864898df31bc40c8d32a1af0704a924d3381f6008c1b9810b086624ac011837301f620a40c8846f13160aa44078473086610c411181d305320a4439a92aa98df) (ReplayFast.packedGroup 6 0x165423c85b69f7319cc3eb86731032203c16882cf08fe1b1c3bc8cf9a83229d23cdc18319f11d3e3f8880f07a205141b3874f0ce62a8c88c879b06160c1498682d119d2063c0ac817b023e10a4708820b27d231ac364479b828a1d3c33991191546203c3f88367028e05343cd82d1059e0bec06c8d890c8238449f48ce9187e0612674c67313164a4c805479b958a1d3e3cd8819101e05141b3874f19d219b48dc4ce999661f5416882cf2b621f5403095a12b8a3ee470893dd27d11d3e68a874f0ee11e6e27d84f10f3633a43ea95ba99d31da440c83670e6e33a23cdc145102e1da43ad84f709e213ec2d9880f0fe2206439b879b08e612b23cdcbc106ce009c8c5898b19d20ae416887671c2234ac3e994870f3533a61e88303034e1f5c62dc65d181f1a1452b4bc38dbe0ad41124bc1a44a48620a2c1452465244e1b38e0123d644d20a2c367028a33a44898bc108a613ec7fd909f01520bec5e14bc19226051467487d506ce32cc3b682b5178213c427e86390ae602a417d94fc9783244c0a28ce919661db47fd87d506ce427c02280a92172009c2398bc09227051467487d506ce206440b89131966345462d8771213e09bc0548c0e98b71f5427884fd0c72316a607c771055e08b4112802703de11cc31c86c72b421ec403284d292270d9c22984fb1a2a1dc484f826f01522f0a0a2c2cf05a20d9c36f86d9181e13ec2158913028a345484f94510152159c40791a31bef38449f34145a6e20512489c6e50db213ec36f876d2222328c0a286bf0152009c4894c0f8dc61b9460784f109fa316a360c6d90dbe1db41b386c10d7a088c154911298b71f5421b847f2611303e36c86e30dca1b7c16782d106ce47ac6fb876d1a2a1dc43f1909f055e02a401389130d82314440791bb09a601d4607930918b6174a8ddc06126be06542144df7a3d61b8c37286df06ce051405580a91546011401382af122607bc3608c51099a262c40e84010d3e37dc2144f718c523732674c14505f602ac55180a90ce60d9c5e18ce9008a0abc116802708e618e4702c7250d8d2f0e27d844b008a009c5e14ce98ce6446402184f1222610dc31c86c5004e08a20a2c673028a446467491bb1aa30d9c8da937526221ddc3c6911299d305141b391b50ce62a8c01c875b1a160c2c6e190eb0ae610acaec86cd0f3e082c702818f02b205ec214414586ce46d467481451ee2203c55180390eb6342c986830b02b2370c10e842902f61042674c6d90dbe0d9c8da87a103de33a48da86731a161b442158572828b1b7c36c8d5106ce262c3cf8f71154600e420c8bcd028a31b42668de89ee31b6436f8367236a33a6a7f8ce90eed35461b391b5031e2a8c84f94ff19d313ec2b946cb903229ec365874d0ea62b9439b86df1b2a1e343398c370d8e35446a28a51282a500c7b88ce8a82b3514528898b08fe10c4a0a91c5287314749524d518dbe1e3433986c708be3ef40e98d9513ee29e46f38d508d971b7c15a94251b2a27dc3c6867314f21f2c36581d30d8e117c28b853d1aa30c9c77689a914860d1405e8d510b091b2e15a878d0dbe1f2ca1286730d96145c29e872f0942126c93b822711be0d9c6cf54258f1a19cc3a887cb09d61cb2a0ac11f0bad36560f886df1f792d3e51985e514a101de5a784cf0c6617440a5879f0ce636544718077154653fa6f3c4771bcd4bd697a93349f7b19cc7de540380c651b4ae286df03e94fee3fd8a78a7e336644c5539184c20ada84ec42d0ba21d9c321909d09f64e427e9d3bb1fa6175a9f5c9fd0586279a9f0c3571ca94f360558044a7931de454c53c7a73644522bdcdcd0af6392a9e2c2c52ac92cee59d8e4aa787471481f4e39835e001486c82e9027a38e29e0cbcb0e694eae2f087cd0fce1c3e38785be81834714060539f802600544068932a7371fec14387fea71b1bc45ba538b89f615aa9c3c35906094dc60558aa2a6df15ac2b784fb0f55476616883c723b244ea9b4ce032af11a565a5869528614d962fa93618e7e1f9a82ac2ed05d204f412f9054a6b7137c2ad450f97361e1428786b4a6b31f443e68c610ff24d52801cb39088d3d5602181c88c4f0d0c0ee8e0f07be0f841618627200636aa657c1dd06861ac43e7831f063605ac35a8f33195e02f40618cd315663d547574ebd9d7a1f4a9a9c6d90cda1b329a8ceb91942195277cc5e11df11b2e36f86caa69b1cdc8c453498dae1b3a9a3c03f048246b29a1ce5b19ca2c1c78c8e4111654cfe2b585c9086d4cc691094eaa64315c427c8cfaa61f28cc2f68a7aa5f70b3c8dc52c38b1e0604ad252c1ab8a56940c08596a57302642ae52b7859e0dac90551ab859e035423f91aaa47f205c91f52a18dc60b3c33a95d0a52b206c525528f8fa20d2c175527f88fe2a0a93ac08d01521574519432ba242055c33b84f9085a0cac022526f88a615cc89086a2a4cf1464ada525f80ca49764098a4aa3cb25b403289889a4b151c83f87e70ab6097c09e84e717f620c401b8859117223bc8f2925d1a4a027a92ec07d205611128f2c5470ab6139c21f87471a4a027c03e807b0fa61c3c8f24d258ab6139c75f8d251565496603d91e51f6a142c25e524f8c3e18544fb806513d12cae55a84531656369291fc5ab1d0e30c4930914d09f2183a909c03f0c1d483ea5489f497ab19d42158bd49db3)) (q (ReplayFast.packedGroup 6 0x51c8ec4ed5859e326c0688d031da9499e3749562a0a726fc82989af1026111a829ce1507e20ce44d5834b131a0b4c72a89b520a626dc8fa80b3214d414e03289c51c2a26ac22389af07e20ce41a5898d05a639544da861f0b7226fca409491245a0e74090812320a62a9c4de93cf28ae5264159898b243e3fac08392670f954f3e03289c51ab226ea829c3f105a625443b293cf15ca1d8c4e189bd137219848299499a8ae091aa48d48100ca38544d58447135e0fc419c834b131a0b4c72a83a723ae0f044e1948729221fa2a4bc41f0f955246262873700ca17442eb87670c921464293839509fe1cc422d948b937a1ce44dc5487a10626caa40c9bf0bb620644e18c891356019422389af1c2a0b4c1f889bf1032270c19c834b131a39544da89c5125e52042fd91b11365520670a89ab00ca111c4d783f105a648b409089bf0bb6271419c834b131a39544da861f008a0acc8068428a8f7114c351537b8b462a1215bc2d308520adc130839c856f0b4c15b828907390f661ec803f0eaa3e0c7c3941526f550c61b694308227044c1c55473881212c2710c9cf1c42187c03289dea8d74da42c84ca98cda32a2a31c0a506ae0c12552caa50b09512ea768304a88b149c321543ba05a0c0aa0ac2d1282710b48cb54038dc64b8a9f3c1f10dbe19d49f38355059e398c90c53e78dbe07c433a86cd08e61b249f3921ea47b0d8491e53e783e21b7c15a835b0d1e0fec5e18027237e33129dfc4531cad4dc607680ef00f2028a98bc6cd0856395a988c78f0f22262a95ec65f0cc607a2919c2d1074546ee39785210e652abe3cf8aae9b6b16042c286151b6946ae1ad8b5aa32313e42b85079880641e28b1c0a702ae15ba085c5ab06e202a4085513d8b56405289bc139194144c62ee8a50a25f0dd468c912f1a862762897d5c3224b444452551138c32292a888ca1b19fe295a702c2bb262d37de3368bd30d3a13ec898414f829e065260bc54720fa458c60b4d518f0e0f943fe49678b2e4b0c2c8492b8d3a1a6c0e3845b00891c9633686d705511b1613781ca85535714ad242158dc6085433984311c09085610a83670dc61f843398145055213ec21b863908fe16c2360c6191b990aa610a82a91e4a08640a28d51011a3a0c057803f0eee32cc21c943a88831f9c53d42a98dc6204479286730432051442487d719d213443b384fd226e354210ac21504321cdc15442cda21e246a154c3a70fd229ca10eca73149641f45164215843a24ac10a847d086211fc10c8441200a03ec0a2836705521de43ce87a10d7a1b144c58225055e53fc3b38e111a561d3c3fd8df685530d9c10a821d0ce61c943648303086211f4339821906ce0b4439a88e31bd20b3436082a925791c9610a843103de259c1688de8842b051407d821908824014ab4867306ce085488884cd2169085610c86730e4a1b1c36886e303de08544c5840110394446137877709e210da392c21d028a03ec10c8441200a55a43928367125642d66288302925719cc495506b87ea0e7210ec67306ce0c2c10e819120d64884108506b843a06441b382190882427c27891b508fa262c85a8f25103a1a7c23f8642843b0d9c10c8441213e13c41859005236a53fc0a280fb2ad219cc83582a9043a082c10d86c90d9a567c082810f0ef21e744c594130b1a1bca108c6c704221b4285ac673059a572c4c5506b86ce10a48358304859b464414982cca0d719cc168944318a2464423f87350ef21e743794df794a228cc28e90ba8e9f1fec53d46f394ea191670887fa8883010401f83cf014a4a043bb421986ce0f443a78675103208643ad8aa30eba064c052848d06164c34168880f0fe205642208429227a05ec208812b09a2572a220c2a9043a086c6748179020908661b3874f0cea03ec40b83d1028a203c3f88219236a0c2c9408305261a54a468a956918a2191423f821f0b5e41ac22042198fe2203c3a7867501f605140528c7f04322d2cab486458de61f5c16886450862510c6fb46f388fe191636393bf2b5d08660a2874f01f602945a595690fe2203c1b38675102e0f4410c864508fe10dc2788be9225e04042cb46458cea1f5c3a780fb028a02945a59569101e19d463f82d10c8a01840318feb1bed191617d814507a2205c3a783670cea203c3f880a51696086410a864513160aa421480ff044519161e8874f028a205c1b38675101e1fc40528b4b043208541688c7f03224b343228df6842b07bc10a8cc51315086663f80a501f60d9c1ee892b174e0c0c892935f216a16bc37986d1043205d44c146f3857210c4a218e110de542d623f86d10f36260a7dcc6c92b3e1ec26c4c9a9068a27da3a7c817028a1d3c37285b71b1218ec99983d106ce03540bf8173085208748d583029b13362490b90b52431362640781450e9e0f441b38d891f723844185830504221f5416893e90ff61ffc99d877907c61b4422f95c69f730234a768fb89b131d3c3f88819101e205c1e887e3028a0d9c888830b29da174c6c48074a2231b6413782110c8b1fc43f186450ba21344a9446458c8a01d4339946d131613443b34fb99a5638449f487ff07ba2d7499d93b707c615742ee89e898b727c41a289a28e9f2064407874f1f72316c3ea82cf08fe56bc03095c5184d316e1e8836710321cdc18187d7189e069c62d500b8b32) (q (ReplayFast.packedGroup 6 0x486478189d88fbb178430a854b19ca1fac7e28e5d0caa0ebc714437194364aa4530857701ba25f44a28921043f4324525806514ea4abc2bb8be70b0e1f342a68b9b0d664e049cd8adb02d633d201dc817007501de8648a3c8077212401d8589149628b453985e50a8e03744be8945124234942ae403b8076114c03b4157814e17fc2b7403b86e201dc10f803b005221240ab85ab227a1f744088a81011a029c4f889bf13b24bdc33b90050d46069c57d4a81a38641b21b8c8fd00ed0cae0328a4a843f16ac05485710076055c08580a906e216ac4248439229a2cb427c821f06161fcc1958a7314d235d44118a56843f070410f8e870089042e1b885ab005231f40858173247e036a0abc5ab02ae2e1454089d8970b0b5c2d583650fc221244088a7500ee1bbc5c2933682af20442d583650fc201dc424803b02ae28f4a268a4b0a9629d431492ac844302a49b5415781a2382203bc5ab007621241bb881114ea205c89e86ff00ee029c0c9856f021e17fc0ab822114964eb44b1c619187d23962d587e080ef00ec42486ff06ee16ac03b80a9213e46448a64077807621244728077197d239653994f70e034c04260cd45149501de424803b0b5620444ec80770e021f5426088e50ad6328c6e493ae91cb183c27784fd0e5a4d8ca5e44c1909200ec2d5881113b201dc3808a7314ea239450393c9098123963ea83770b561344472956b0ade15ac2eb94b11c12113c3d5839701e255ba472c4d10bb6471464b93988e03298452b865f143628f4a8c8ba522121de42a5870089831f5412284d117ae510a03bca73007621244088a6114ae197c50d85ab13e201dc1698a07098228f4a8c8ba51e061de4380ca4b1946531c38044c18faa1bfc40885ab01a2399c5428e0917e652c46e48431224639b464e40778fae29cc52b85ab0cee29a49808cda807721241bb803b149601942c48c3100ee27c48ef912480ef00ec52588490b120ddc4748a571862276453085ad00ee0aec32f833b1cd501de03389be807700ec6e38a568077205c539807701ba2124530803b13e20aec4be89451242197c03389bf067606d417483b3076a1f4c566905f1c72520203bc3770b5a204453a89d9098200ec4f888e50c32373450382d11b7616e403b8efb077648cc835812680ef3f449ed403b86ee21244b18a57102201dc4ec8067059e00ec0398a3c80ef212403b82d706ee44969768b8587e20b4c19781d3197e4aaa03bc84923be20445168077170942761698cbe9093427489289d906e223fc4248a3d0b560de46188b410052292c52b803b29c942761bb8817224a19d42d58b4106f2240401489bf0fc22124921909d109220449578655030e4cfa84eca730bb61784525856b213a574a99fcb4114ae06d44248811255e28f408680b31cfe160a921ca73102221249578849102229d41bc85ab1682240452b8a1b087a00a416b933712fa24847ef8d83156e21b492180dd030e0634086815b1996036a921c43924861952998c05100a61e22892c81714e6212451e8a2d214a449452b843f1c0e286a892c817145a21245398a3d0daa19b48a74fc9945a292c53985e112fa25144908d25215d212659b881110912cde3708675152d21262d28849225200a491f8817143628b442494470b4a44a459b86d514ae10fc01483710ab615843e6808d021e108418581a715f121264ec9403137e16941bb8b410052205c53a9337109244946f9c5a506ee1f8433a8b41102e54147e4847f1be64c9499f92d1020e4cc43b651258b4a2d0452b81b52a0a27c419d82bb05da023467d91c3021e13e40a8860e909328b44249124aa0b169423f8a84aa0711fc1fd86cd05520cb490a54fd879e10a26dcc1832b5501dea7e9577145a01dc52585dd0b4a36e488840778b4a36e42c48fc916e601dc792898aa9fb0b5c51689a3102e29cca348e7d149621249b64b85970a28f2978ce7d145920963f0806510462094a7e91ed25e153f6373806525ed20962c487e10d2615ac8e280650dce0f340e38825174e53eaa7bcb730dfd529e8e2856b0ade37f422a87aaa317206c5b9c20b2796205c3b68b73020e019440b930110b6546451e8c9d22452dce9e5820b00ca1ec4549d51914791ec62ce8b728a83019453a420ba796205c371837920d2169c01394f710360dbc3b6918b041608b433a81c1238a01943d885410ae610ac2e894a7042115068e280ab0ace011454985412b31082e03282af083e471433a8fb904160c0c18587b11fa553de9e5837920d2169c01386e306ea1a3c0f893cb20d21b8c2d38379004e0dd434781d310362764a7b89f1067a268aa7bc59d13e2268c40680bd1479493e92789e6a0d30dd483450c58bb210b492643798b560de48344fc98b4a033c8624a97952e2dfa1b1c6e306c634640138fc917be09a40e747b180ca1ec2a79c81b13e14f2e40d93caa9e31f54a5b54eb8586281a3d8c7b12bcd536e23f8dbc8f6314843d8805f252544967419124a9971e8c3d2898aa26344c451954bd8b22165c0c08dc90c8e147c39654b7859e52d623f919aa957534ca5554ad931603341fd9160a94b186451254a1936e151c4d95491a30a165a9dbd3b71465520673b883e8f6b018402f87b4a52719d494953cf848e43fa6f1cde314652a5e2d086e108f22a5c2938966878f0b441e390810746) (ReplayFast.packedGroup 6 0x1164a9d853f1eaa1a92892d5132aad1aae3e786ab063d442e0d78ecb1fb5441ea3a8e24a1df131c8cb4b718b422dc401286e108f251aa857c5f52396311284dd05d28bd422604a855ea0f3184c2c790ef0ff541b684b818c9f93189484b86549ed7204c5064ea58c4a3a927a3c6d9097e457a692cd2520f939be1a48e8f0d0e4a44737825f22153bf65058819140d2d4e21f8b529dc30b0404a82ec9d971f343e88acc9d673b8c34281af06313a1e2cd918e9d0313ec3b94e75aa6a37b2736c553215d32363e78c8c9557002c5554c7980ca31e22e7c17d0b9d39aea7b8030842b206c10a4dc9859e518a6dfc2d320f136b616793e09aeb1e7462e4363a54249fc1b14d55934e270c9048a1e881f0b3c9f080d1081e10349204d0988ea168c2c94cf586ce53f2607c7551d650be6031805f0c860be2543c023150d2f5e01d89a289831d3403887550e6e13045394afb9bd616423acc7cd18c11926121829c80e31d6403280e115f6192406080708c932bec5eb80e100ca1d64802874d0cde33d436a80c1181e08541b58b41199a1344ad194671cea16c40148dbf0c9205dc0aa810499eb19bc268946708fe52c4652d2d12b9530ce2f68bee981f133c3cf93c12b3d2f5e3aa874d01c24e225becb551229030626884530181038657d80e12b852bee03287550e9a2072070d00502421d648e280e0953f15145af48c986d255623d3c7a713b223244078a7505720f4418181a7179a02343e78a9f145a33542ee8a4b0fea1cdc137868514ae3e0c5a587692ab6051c50382c313e2174c666909a953f1e9c4ec83d105722f3405588c90606069c3e787f50e6e2d2c60748c985721e9c4ec83d10606069c5e687e30fa21f3c4a289210bb6232450382cb05922a7c68585fd049a071c5258a57101e209c53a86850d0e23ac30c84e7194a1d2254fca2d05721e9c4ec8bcd0bb6023466a48c98bb6023443a8cd5145921d60aa8d0b0bfa098c8ec47a785720af415d8a0713e20f041f888af209604444078a750f4e176c43a82610852061c69c8e55255e195243ac5db1582342c5258a2d0c323ed23d3c2b9057a281c15d89f1101e29d4457811107e2412c1e082c1057e1f444a289210fea1e9c383875b15463b2c121811d1496262c30c8501104e23240ffc5c703fe12f23d3c2670e6e08bc15d89f105725264964959c8a071f343f385550d050cae2bb861506564aba233c5770f4e16a496f8a2d090a03745be89f11f8a119c0328a4b0c2a17747e090c71876195482285030a6604dc0c6887511a1119e3d385a9145a33d45be89f1018615dc96f8fc5153e02cc57d848501ba25f44a2892114ea4abc6e68a0708ce30cc4ec82bb298630d42ee85eb14962f5c1b98023100235346848187031a0414435886d011a3a046b2855f21b211126a6c97d128a3284844480187d235f44004bd78bb6276450383c112fa251449089bf1a9a02345eb87f50e6e3fe45a5929a9a9b3c2c1764c359bda1954329818d0a0621ac45d846a98670f041b482d11fa22f340d3808d014a15742ed8ff9186a29a439b8b4b1866295a233c577255e2df44f88a751b9a281c3d385a9145a00ec5388cf501864b7c7e28a9f090a03744be89451242119c5488d4d13b203ec7e889bf034e32bc10287871ed535362bb92af14ea25f44a289210576530c94683e9116632844668e4f22a52df63d385a9145a33d40598afb0aee4b7c1ae8b7d01f627644078a75255e2eb46f690d503e229846ac8a691a9a281c1e088af1ac235540c381930caa176c7fc4d4da80a38ba5bec35d0f4e16a45168cf501662bec2bb8b5b16fa0b3c40792ec99eb15dc77085411e8d2df619883fd14ea4abc5be4cdb8faa423257dc7a70b5215dc06e8afb18af01947e44afb8076207254fc03b14e20d0c19f89bf01f62762437d39b1b591e9e01d8a710aee03744be89451242286c2d7855315f626fc10f83430f4e29cc54f806514ea4abc6e68c211a1a4e6c503934310de4e944ec82bb03620bb254fc57701ba25f44908a4b1e8e185472e85e11a8a031467287eb0caa097c71447a7937e00ec5388343061a154c2bb87e3101e29d49578dcd140e4e9454f89d88d270d0c65791b7184a03143e687cf191a3bd46be8cac843f286c2bb80dd12fa2514490869314c24aa410f469393e20d742bb869314ea01945258f4701662d6c5c58a0713b23c0c88346938c3e0d7401d8b7d01661fec2c386930cea1de422f87a696fb2d6c5be93368d2719b430f835d0aee1fec2c38f470ef2117c3638f110ffe1a4c1ee8c3116b62ce499b4c31819a3faa57dc03b0aee16bc1b8812f14ea4abc57d89f103e22eb48af90d5170b02cc3fd87791ac6368a57dc12f14ea2ed457d830d0aee04bc9578a750aa600ec5388a07274a276419f8a9f85762a7c5c24bd78326449a5c2c03b14e2276406e897d128a4e6c43793d705da096c59683b91142229445988731df92cb609c81410ca921be9cd8f2b10de04fc62b486f8142214c42b88b310de3bf257dc577025e4abc53a8a1b007629c406e897d128a24846728d0d2736373472d8f19140e4e944ec8849867e0aec3eec3b31a9a1fa2097c371143615dc06e897d12420194525854b0c2a203c53985e110921f746a287eb0b823d1c32a825f025e218c5834a81828a0782424c065149627c46cd83fd140e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fac0c484e90c9a48be9cd86ba81bf1f8c2cc80df07ba48941fe86331bbe2cf48fe40df966a166430987e3167243d4a1794b123fa037c4c5863f1bbe48bc6d182d302864bd49d58a04a45f056c59c90f5051a1f8c9178d03246a0cc4a458fb303a60d7caf792070ff606d46728e4114aa4e6ca2340df966a16643f1942f296247f42f08b3921ea184c14685010c7a377c06f922f06620cdca45807306be0d740e995ef1f66006c90381b519ca29549cd927d288f397420940df8faa368c1698de50872050c06f8a00a85f07ccac48f10966b1f8c6e887931bbe487ca1793d50ef2034c23f8b351a9e47f2a17c7e3285e3742146d3af0fc6374423986dd1b7a1e4c6ef8779051a30849ea542f8ef21e4c6108dde9a37487c6de428d9ba21b7414680d321b50a3639b8dd11a360a3436e84791dae00947d98b170b324f0430985ed1672194c87a852b013651ca68dc6dd08f21e6c90f86cf1306128629c84170f950a3639b8dd106b607c48e38a9b0dba346c8f8817f1316487c14695911b3212843e55405804e49daa01c7390e86250c4bc891f1a4228129c4c5e10c3233949cd8655212e1aea9b5ca530e72297a88ec5e51a49436e90f94da9a0f0b1468350518b2e164406786750551410e4098dde9f6f487c3e54233846630226a0c61f0ffe4e6c75c8e5b20a2339435d4c31856a1f2a5bec61f1c66339472d8c311d722df2618c61f09d238cc3fd85f316fa1e045bc8461123e29542c3874510623cec43880e320d92df63fd939b0ffe1f8c35d8d79212e0fac0b586592406161c689848b16fa295448d8a5314021d040818ab71b362c7c4488fb729152df639c8745123e51c235dc41314aa1d146f744138e821ce43ab4073a6021cdc19c90db26d6522c9c4911d2bde0d0c90182cf00e6340c90f84131b5a2ce4a2b93d50166262c23e8dbd1026377c85691fd020e30c2209d36b29164474af7834324060ff46ef83dd08262da49ea4413a6d6436c9c4833929164474af7834324060b3c2098ffd2782105c20c8073244a4c04681921f0e6e326c0688ed523fa151c76992150052146408287cb011a157c35d84391bc901ce9c4936b29164474af7834324060b3c86d833900e64c04409936b27aa33dc9c482d71bbe35049e08b7d1aba151454f91692b061f948218c4527c2139c52a897114a6534c8e7942f216135069b5911d2bde377c19c90db2712522c1a19203059e08847fe81a7074e35029f6c4550ae135060548cf70fd6176c81f85731a824b3a9f0c7390e8a25e484d8a5ea2d318c48b453d594761ce451b5389a6d6522c980938921e94f065158739144d4ebe50c873914294dae98089c326d627749c4c34921114dae4e1930126d6480c1a19088a6d7436c19c93011026377c9b583dd16d22cf43fe8a41149e3b5498f536b859e36b419880b312fe02a45b55363859e4fb299fd2251b59436e86d8fb329160d34968d5ef223b206c98050f5ab0e274a86dd3011386269c1a69089903657ba7d9c9a10e7226727b5c2c321e939be1f1893297b305e409340df81be281a045c7ff273622cc0b3808a81bf037c5028dd30e72422206fcf6b1032282ca9f8a091fbe39bc5ec89fb0cf20b5c488895d126a037c1da883f17f62c7c5848fb31406197c605868720ee069c99581b5035e0b7484d82b50fa6477ca8f8e7713c2079c4fe89ff06b62e1c018845f045a31d42348485004d3ece4888819141654fc5048fdf1cde257406f83b51086225441f8b1f17f619e416b89350d4e436c4d7932b06921a1c8a587cf0cc6406c047911d04f23eca88ed53f141224444ae893523be40c478c50db9032282ca9f8a091fbe39bc488895d01be0ed441f8b1f156e2fec16b893503fa36544f08fcd067e477c8188a8b21b606bc88e8683257b1f9475c511d8d4e24444ae883f163e07a418f8bfb126a406c05a8f18a1b70cfc343914b20364af403c831e81bf20645058e6f2a7e282486d911d1b2a037c8e589e0a23b19e416b953f141226bc99583492239037ea9f8a091fbe24444ae883f163e2adc35382d7126a07f46ca89e11f9a490c19f90e723be40c40d78a8b03d23c645bc80df063d436e40c8a0b1fbe39bc33c82d71222257449a8a030cbe1a1c99581af20ee436ca5f87fea1b754fc5048a030cbe41dc15a87e90e6e3f7c383891112ba24d4968815b212e05bc0b393111b0620fc5fd88c521b639dc25e85c6a1b754fc4ff803121b61962968c65f20ee302c7ef8baf2396426a83bcb9b0f0a41da844c819141539be7378a071032212c5054e6f8e863bf25ecce6f17b2389c3e68fe31df939be04e85ef0ac12f66a9f8a09122225745ec81b70f5a1a1c3458a050cba197c3a28e6e97b324444ae893517f62f643e6908920352f664ae891117f624d434381af17b139be12f8a03140e39bc873878d135e432c4f052ad887e1f343438beb036a06dc0d78e7b106a2fec27484e30ac2126404d801ca5531b640185243939254fc50489e11f9a4f5291fc1af0d0d477e19f82bb20c147663c28b22a3970aec19f8d6f876a35bc3f551b78dbe0ad4834cf490f953ffe186953f14120cfc1a293a7139203ec4c94c7d80e22b7c34e48ff8b4211e4a35906900490de639b8d4482170de447f810a88430d6448082cf06f216ac7ff8029084231f28c8c5ab01592a5e3708a96a2a7) (ReplayFast.packedGroup 6 0x525c3e5839d05660ab4123457981be057c3f193af094206246ef8c0b0e7214bc4bc804f19ee450c3ec8bb31ba21cdc30c862523fa4f8401885f30316329c3f5865b027a14ac2bc87790f960ad4a458073179d15e68a186af0ffa122c5d7834501dd14be06f804f19ee1f8c8ec84630a5e377c35780650a26378432944a18fc6057c9d784010312377a200ca550e8225c406f804f19ee2ecc19491d9257e1fb46178d592162353c1418fd51826329c46a432d88e2112c66e431d8b46008c5508c5f0322399c701898a82bf06243f18ddf090a037c0278cf717660ca48a18bf702be29544b887411ab21fb48588c2f0c4a0a0c7ea8833194e230c2bc8bae82bf1f8c0c48ddf01be2fdc2428bb306521ce43a289790126425c84d85f302721faa049cc0b17ee057c312909b116617cc466809282bf339463d8658810718542f087eb04be152c2c18b2d0caa3ddc3e985c102be020c5fd838524a507663a08d5921623f5461741138bd2360206fc04f26d501f69d787e3009e33dc5d991fd20fe17942a3907d0fa6156c09e807d05be10fc04f8a5512e2215c08140bf8a961f4a027c7e31ba242243f18dd1009e1e4c6ef8779017e037c901815b06521f8c08991fd15321fec3fe8b350c460f741f4828d0d76360c87a404f9ba21f8c82187e3065a47f43fb80bf009e037c200831d07ea0a340ec4401817e018402787e301be480c6e8873700e60d1415a8fb30f960c9c7a4853d09ea1d9a196c7e301be480c089c6190bc2339475c816c817f044c4c585011ba21f8c4098ddf017e47f419493888227374490f8737009e1f8c4098ddf017e47f415687cb0a56016a05fc04f01be019405f8b3502264f543f180651bbe0cb46e8921f1b7a12044c58675186d0c763f180df24062cd416183e30d4e0c72196c7e301be480c59a82c307c61a9c039831da0622bfa13dc7cb0a72262a089c7e31bbe2ed490140bf80ca1cdc6e8804f243e1f8c06f9203017e0fcc4c5850121b64f5408984a1275d02fe0328dd1009e487c06f80bf03b343d40ec94db27a907663f19203067e377c194861f18422c046868ce527364e7c71986bb107a144452a8d0f0e8a3c6205fc0650e6e3744027921f0fc6037c90182d107762a741ce812121b64f5405f80630a02044c9d791c70a7230c40fa41138fc6377c30f8d410be605b205fc98b0c860ab411e957d0f9613d4022404f8e6e49f402781071fd609ec4bc81d90fc6037c9018dd10dba1b7ca458073009e01946ef8113017e1f64353832902b60cb41f18b35051a43d4a3783b5080109ee0ec87e301be480c6e886dd0dbe522c039804f00ca377c08980bf065209ec0ad831d0803188c35d431d8fc601946ef91cb21ea0a3459a83e305860ec47d3428d82462a7213dd27d009e1cdc0838fea83b31f8c06f92031ba21b7436f948b00e6013c0328ddf02260ca43fd87ff07d607643a087390f0233943ab41d98fc6037c901804f00ca377c6e886df291601cc36e927d0ffe0fac3fd81130d4e250c4bc81d9131614045f141d9809e1f8c0328ddf01be480c6e886df291601cc36e93af1b9a2cd43ff83eb022602fc3ec832902462a7487a946f076a0a3435d404f9ba21f8c821827b24fa07644c5815b0fc647f46e886df291601cc36e93af0fb2037c90186a706524e6c3fd8dcd166a0c7435d804b009e2ddc2888e410f023ecc48f8a550e8a45ac41f93c1274a43d4a3782bb1c721f9473b8fdc863b00ac2f487eb0266170c286870b097a250c773427b8fc64bd48fe4113a0620fa416187fd166a1e0c08941d98fc647f46e881d90c32410a0ecc7e31ba2140406f920319ca410c0b6c3291af648ba08ac43f217502fe6e886df0fc601cc93e80bf1026037c9018ddf07ea262c280816d07ba1ffc08a83290ffa1e0c20991cb21ea1ce430992b30be612043f58599027204f405980e9063a3ecc66a93a5278105b66e886df29161f8c03986dd017e204c6ef83dd022a1ff406f92030d4e25e4089832c822b1f8c06f8d7b2405044e52a93af2062076413c827b0fa20aec10381a70d0243d400d83bb1f660da49d2830b1f3a4f0205fc3dd1ba21b7ca4587e300e649f406f92030d4e2cd41618713128625e405f8e0f03b2044c8e88dde822729543a283dd06521f8c032840123fa262c2808def0762044a05fca550e8a247c59a83dd0fc6480c194815b082201948fe811500a60b0c1c5838f1c1e0c743f283b1033e02fc0b68f3f0b851c4e3f19203166a0b0c1ee83292686377c032840123fa262c28093ab022a0c741c5838f02da1f9438985c2a7571ce44b8891b127e1d041618e0f03b20754209811707620e2a9a1c2c307ba1fdc208815b1f4e2dbc81883b108252bfe5b787ff0652189435d802b194e2bfc196527d8fc6062493e8ddea5eb062430c8ddea4fb1f8c06f92031af61f8c6e886df04ea1b749d7948b01be480c194828d0d76472c65390f511062cd65028aff8e722802196c94323a10a36025804f0c462bfc3fd93430f021d1452a40df8fc637441468b3501be2df40398189065a377a5bec67521950cb65be93d486531d0c39f8a548313204c6e840df88fe037a09bc32d2445037e59a828d1ba21f8c06f80b301a603447d9867521961b44788948b00e6074c194832d1316006c280820701d603b414f8187026e10a440983a71bbe)) (q (ReplayFast.packedGroup 6 0x176c64b4fb38872255a7d3d3291e593e763ea83249e7f27dc1a189c49dcf1b4c0184e6785be3352567c123159d391e36f80309c8b1b940f88a9b2451390e0ea831e9c1f0b3c96c4c7d8b36498476e8db1004a01142388c7c9bc31d9c32185d09ba31b5c0184dc78cc6360616487d29a9307c41124ad78faa0ae456b48e5a8ae50dc1984793827204f407746ed8bfa1fd20ecc73f03b1039e0738a5719da56e22d6c36b09ee16b43708589102e28b47418a7314ae292c53085470cbe548a2d6c4f706d6319c3f085ad0dda16244d18d2b0f260b3c90547939c22391c51e46ed86d6319c3768cdd15891bb627b88170dda337447287932569239678680e70ee51e4e980836b14ae1f9c8bd8ea08ee71fec78646ed8b12469a27bc79306d6368427b8d491e1a039c32244f78f26205c6a485890dda33741b58df7038e113480088e509ee1dca3c9c7931a923c3407391130ff5352633786ed098235226a0c457096d341676d87552a2610b434d4cdd859e56a263ec4f5095d31ee2b7856b014e2a8c8ea4c5f954e4e648e24c3181522e92612c59d29223f5a5f1c39d080a100c4c54b599b8e23a41b58375004a2d625b8c56b020e4052596c55b08721f6a472c473235d216e031805f0c864c4a1b2c36511c91c063368fec8a83039ca77421d8a8e3922073c85b0a8228b45eb80e713b2026c10e89f10e022f5c19e82bb0136456210ec541145a2f5c07389d901361f8c9648779165a4cdc7ae918b04392cb62a08a2d17ae039c4ec809b0e03570c83e8a4a81cf039c596854106d61c043f04b2d97ae2cb44f88b71147a02f42a08be32b8642b45254be38fee539ca9f4b7194ae1504516803b25922dc450d843f14d219843f193010d052cb62a08b2d0fc64aea596c0e7172a1504380d2c90ef2391401d8b2d08e616c22a0d2c90e021fdc2a092af17c6220c9ee4be38fee4b242a092af0ffe0f74380836b1202286c72d803b14d21e043c1897d124225141868b3917c6295c69080d702b62eba5f1cccd25911c065eb8a6912fa24844a289d9080227c441e8ea51af217845038be3149515060738a6912fa24844a28b4506be0dac4f8840113b10ca62ee911081cf205c3808541184a1b5452b8a6914e619849808c311436039c51e8dd3087e0ca451640e794d2309437189bf14e61b5452b80e7140e4a6475689d9034e3672073ca691862286c2bb8c250e0201944be8921128a1e0436a8a5714e6198495780e68e0329cc61286d50e0130c63708c25a59253ba5f1cb851996019453a83f106be554c33a81d314c24b248454b85a13a2e148e2806514ea1344a6387790ff6184c95791a515e12e1601d8cbf0cee3c7c268944318aa1d9c7e992870c852cb63bc92c908fe39122d2c0650b1249fc5c285a518251f6e36a8e428b4b1674ae1953f0b121f8c2d287eb0fce0e9c39b8be327064c046128b2d0fb619b4a9b869a97c71674ae185890ce62f8a609ca4b0b4a268c2d08b85143629d43f587e704be3a9430c894512424f1a5f1c59d18262f8c6ea8c7d2a0130961af8c2500c2034c9b14c25859e0d7c2c4814f184a4894a2b898a984b0b3c1af95c300c618cc24085991a0a481461281370a421754a769171079e2cb2612c35f2b864adca7e86d52ae24d12609c59d0b122f8ca6d87a129623c7a5f1c59d0b124b4c23f88f6976719cc3eb94b709a211fc9698c50970b17b42ce8d1c843f1e34397412f80760d740978a3d18ea0344734845f0a4648949b192511c7a11fc0e98a61085610c410f87031cae2e1c52b421f98ea39a4291922524a2074c1ae8e5508fe03448fa8bf324921ecc6f492aa825f0d740978a4b00ca29d410f837103e22eb419a8b8517b5087e186821e825f0c3410f8a1b0a962f9c530835d03e22ecc0978a75175a2e1419a4bb39436152c5f38a6103e2457c0ae83dd215229d25d2c4530ae12bfe1838aff06152e3605080052a612d6622c86ed0b4e12dc259851722a52cb6167938695ff1f54937497395fe0f5e68583d712e52bfe57f8b4b0156301a57fcb2d15fe19c45ac4b35a4122e349034b2d8ae62bfe22d91e692e7181c6858b4b038e25cc1848ae18faa51ea4b9cd0b038e181c5a58569260d14b630b85df0a5a194a46ac0430ed225ca392ced30b46033c39285908f27111cae1953e8e2719c435046bb94962f5c73e89d88bd3099c1d0457988ca20bc612898c8a5f266c04d8a24894342f4a9f44638ce6332a200cd7b10790ca634187e708724522142c5f30fd5062635982850d5d05b61ab8ffc82bf37443f1908900fb3744409818900fa144c0b68fb301be057c3f193af009e0ca46ef94d31816189435d85f31b06329c3f590f5166a04f49d28cc7278101f60c4861302da3ecc0278cf701be057c3f193af22860ca45d286b10d5e4f5422f846300fa377c2008c0b0c4a1ff439c87450d76500c4bc8d83194e304c5d790f510f243949d28af9278101f67d9806500fa2b849e041898312037c0af87e3275e013c67b8ddf23b2037c0af87e3275e33946ef8401009e33dc8a18bb327c205b47d980df02be1f8c9d784010ffe35ec1ee940302d6480c1698d1306ba39549ea416d809e33dc06f815f0fc64ebc8a187d91766374439b84a10e7214bc0c48ddf0af21fec67287ff0ef24f840b683dd2806425c752920305a619646f0852b0062) (ReplayFast.packedGroup 6 0x20bc0d381d11d5a37ba10fc97d043e20bc33681a71a923b3a417c02d009600bc024802b008e07446f7882f12aa2e3c4c2929912e225f433686d315de3a645e984390e6e20bc4aa8b8f130a37dc4b0845912ca19f44ae87e70bb617944b681211bf937de034806f09312e3e4178955202a26044be866b869200b4025802f009200ac023866b0eae06d47674afd80d201ac1a680ee905f00b401780470092012c015882f0eae07445c789851ce237bc61583a70606023457e482f9ce20234034806b0cda20bc6fb833912fa2bbc07780a512992bf6034806b06722bf25c7cb8f1ce20234034806b01de25341e8836906052e3e19c8b8e9ce339c482489849ce3074418483a70fd21cdc0af8e9912f907ce0af87e683a307f40f981d10ce601a40378e7108be125c4b08cdd0fad39c6744897c840302f407641d192fa07441008e9712e108064aa81f31f7a074c0da806d00d208041a4821f903626020e8c67303fa238473881d104de087c4be4e958e9a422a738c1fd11c207cc73888df12f939c634c8673085a1cca6a4c3430692256463f895499e320644be4c5f887e3c4a0f9c1f31a9226020f9ccf118be0ce4417867303fa0d341a18349129a25644aa83d11b760b3c1818aa31a063bec0f986bf0d7a46b26a4c81719e3317c678834d06860d244a6895912aa0b3c68189851c663ddc30985db0bc217b44b68965274a3d3a678c9810db625f262fc06d00d2081c0e9897d0ce601a4037878d0dba3e143684b8d889615c257ec0ef06d22532429c0a912c91afe33992210da107ce33986bf03e6262c266872c905f1b4c4be482d8ae610e4787418f831e0562388c2cf227d16f66ea921a8a0b3ccc0eb8b870a2211a2243c67320510e36282865485df133c33b8487131509761b38ba684a719dc2688c5e834719bc0388dd116e904fe3328a6e8237119405e833d101a20bca328c012205023e16b8e71088e329c0fe808f001a19f41d682bd164a40e43f5825d09d220c474a88690fa604fc08d80050332467209fc3ad0fd6023c85f92e5033216f408dc08f207209741d687eb09d219f40068843111a20fc43d883110d20af40dd8c2b27fe022408d805102ce3eba060c35b1a91023e15e83ad05de002c678867d20721fac274813f011e19e406081a310624434434885904a60d2c3e9871107120e340b3807b2176046a129c67d075a1fac81c84e9057a0bbc005808f0cf204fc0d1910d018239c457e8a79105a27cc3e983e304a520b615e8afd018219f41d687eb207213a4177800b011e19e409f81a3221a3eac3538737217a33c419c882d134a026c1a38a2f1382261c7829404905b03741868e7115fa29e41d687eb207213a415e82ef001604fc33e81a3156e226c4168cf084a71c4485f41a3875a1fac2f682bd075a0bbc81c8253071a01ec7b081670fd604fc67881a3069602844298863164a046a0d1c2bd075a0bbc81c8253071a01ec7b087eb027e33c47388afd14f228bc1f181a30142215444d882d9b5e0d420d1d0bd20721cdc0478afd0e8229ac33783ad19e20d1c4e086eb19c1030604782bd075a0bbc3f5813f207233c457e867d06fa155c03f81a3049a1d041298f61071a059c2de811b10ce215c050834b14d628bc0608a4c834701fc2ab813f0bb613a4046800b10622164050834b180e28ba047c2bd075a0bbc3f5813f207213a439b90bd001633c47388afd0cfa057c047855700fe068c050834b067a0d1c4a38a7914b227cc4e08fdf1b2a298c416838b17ee38fa416c5db0b7a2a9c52641a3875a1fac81c84e91ce219f415e885310b2218c4188fdf04a63d8452e838d07ce16f408d408f857a0eb417787eb027e40e4274800b19e22bf433e87d303460d2c047894714b2406ca6a41a3857a1f4c81c815f0e0e0eb417787eb027e13a485e800b19e239c457e867d05ae2e3452c893f14ba44341a4939d04a63d848298d95071a294c03d8667105620b44348859111a068c85dd07f01412e361d687eb027e40e4274800b0cfa0af47ef8fdb1062210c4348859111a2e349ff85e5217542f61d68cf115fa29c41a589a3067e27c415e82ef1ce21f8c3f585db011a51a42b785a90b3e4abc09750bba2ca0eb43f59039057a155c04a87d30236059c85d41a387ca0f9c0d190f8a17742fc97290bb03453ebe7d790bea087292c83f8a2c9f5739245314e7180ca204c7384e9584ba48747d54db9ab8a36e257ecafd2a39208e1ba882295fb206c74a867d075a40e43f584e9208619e47ef8c2b260a2f5c4908b250be6292c4218831170a223443489f11a2e0f8c19e90bf15fa3f1c7d790bb80a2046a821c3ad0fd6176c81c87371d2a0af41be8b2514ae050c3778a4b2086301a845c673043d19f633e90899302405640d897c8cfb0eb415e9089011a00bc0158049009600b402390150eae0bbc0d78929120a40e43f58c2b0e6e057c33e85db0fa62a9c4b685bd1cee222c9ff5089875a4224592896ca1133bc44b283ad0b7247943f585db0ade15cc21c8f131c66166c30f8968a02b1f647788965075a0af41be8f0312da479481c87eb0e6e176c0a192a9208615cc21c9014a0e3187c32c5043811a0bbc0d394510d49405622c8f129f5719f47d54d25946629ec2f28989124e252c6924d3b8b4e34ea800d1c520e23fc47e78af09fd7112c05685709fab))) (q (q (ReplayFast.packedGroup 6 0x327c8bf8779019607ec02f84ab12fa256414083a723ae0eec3f5875112aa176c39882ef057610b44b68d6720fe2592140c02d005e011c024804b005601ac3ab806903a6068c64f917f0ef2032c32f84ab12fa0e841ce8b9d0faa0ae439b875115ca1d4c39a87d3085a1eac87f85030ae625920d1c1a312f9087e4ae896b102626220d1c06d12a21b7c3c680a38146536c4b4406b80d625f2037c4790e4901ae4098989014625a403689510dd601a40e980cb12b215540258049008e00bc035802b00de00b471986130c3225b432d85db12d625746a185d30346255409185d10ec60aec86d82ef0636327c6f787f925c1068e09085d280d3028c0d1896100d201bc7b981a31c66184c10f897100de01ac32d85db0fb201b44a893531e2610e414089650bba17b44b68985006225f43af9510850325a42aa806900d616442cf85730afa253210fc969034625842aa806900d601bc4c0849712ca117c2c8859f043e16620d1c97d105e01b44a886ad129a1554034806b292a01b44a886ad129a01ac03786590cb6068c30985ed12d20a044b246ad856a1ab245bc6f1038a0c0c3ea8bc68d5b0dcc716467d87764b9a100c5e51889068e06589590aaa01a403582008197068c036895106b6032c4aa855500d201ac67889850cfa25745ad9091043d032e036895100d2012c0248047005e00ac037802d06aa0b3c06580fb12c2126421c86ad0eae26044b28ffd015215cc1d383d10bb61fac4c246ad80da254406581c5280e088420983a712ca420c4c240cb80da25442aa806900d625344bc894d05ae0c342aa8069008e01ac01586ad12c223b44c0857701de03b49b880792326032a356c94d059e01b44a8835500960124023802f005600b424288c10d5a22dc64f46ad80da25440f89219242e05fc35691c712f922de16b855500d200bc035802b0cbe03bc9b8808d10b20c1c45b81a715fb110c34348c1929a1554034806b01de03b404881a3008e0124016804b005600bc03689510166485c64f830d0aee032c597886103a623042348b86930301a4037843f093125e64b8857d26f124a61aa86f1180923b64a6855500da2544034806b11da525490b46ad80da25444c59225241915564be882f0aaa255419f89590696253419c8813131238cc30f86ad12d2259484885ed191e2572356c6130c3e3a122aac81300da254419c8555129a0d144ac8819130a0b3c3ec804b0092011c017806b005601bc0168f770bb617844b68e47180a1d5c8bd89790cb219ae3098f1e8aab26242aa8959105e01b44a880fb0cd60f746d6921911d915564c4855512ba0f8c036895101f620bc335c06b00de3c4c5b4865b087225a42f6926112c91556036895101f625840258049008e00bc015802d1a864e943ab8c5f12c90aae54d8f4680db01b40d1c96901470744035806f20e101b680a898100da0d344a6834312b20d244aa8339014607f4327406d8cd625340238049005a012c015802f0146327c0368069202a260410381dd12b23b3c0d3892915fa02340d183532659068e0e88047009200b4025802b005e028c64f9015130225a40368069040e1554356866b129a33644b68afd11da1dec4bc81fd12aa0aac04d81a312c924a60e88047009200b4025802b005e028c64f85550ef625e43bc806d00d225f440c8985040e07744ac81d303fa24a41a989550556023c3a6866f12ba0b4c1f88d230e5a48d412184cd131524a6335894d008e0124016804b005600bc0518c9f00da01a44be8819130a081c0ee895903a601ac429895d011e255416794950665214e16991d28cd7011c024802d009600ac01780a3193e01b4034897d1032261410381dd12b2074c1ae866b12d2326c8488955011e2572335c1d116d2011c024802d009600ac01780a3193e01b403481d1040e155435681dd12b2074c1ee87f924a225a41ae8c93066915560e88c2103a2011c024802d009600ac01780a3193e1ff41ee806d00d2081c0ee895903a625a42aa896524a225340238049005a012c015802f0146327c0368069202a260410381dd12b2074c0358afd01da026c0598955059e0cda2aac047009200b4025802b005e028c64f806d00d2074410381dd12b225a43fd86130ffa0f740e987f703fa01ac734894d01da02cc19b82d3059e111c4ae4413859e0f4496c421f816635aa0e8c555130a47942f08f76839b1864a3e40a381462554016804b005e0124015804703a237bc0fe9015130225f410f8757253226140e6866a843f25f436980a312aa2e3c10f87d503fa104c3af8985011e3b3c4ae81a719962f545e9441392fa2e3c74c81a71d9d028e0518369082624a22aac80f1311104e05181d1043e2e3c15c802d009600bc024802b008e37bc767897d034e352474c8757082607cc330868318561f4c1d3855510a60c2a6a4c04b0092011c017802b005a1cdc3f483a7061602a405289650ec61d5c33085030fa5028e051892999e22612051d015129a028c4be4905889615aa051c981043e074416b8b8f057200b4025802f009200ac0238def03fa24a40368069120a3b3c10381971a921b4c36e875712c219843e98afd00fe104c5f58e3b0145352616789590faa01a403594b7040225a25c7c21f21120d241a18955059e256210fc97d043e20be40c8984843f00b401780470092012c015821f0eae) (ReplayFast.packedGroup 6 0x3ec16893a70572243c2428017295201342a38cb713d2168c69f8ca700fb01943098f5713ed005e00883430026005c4f240138b52004a00bc011068627d407d82d1274e203c4fb801719ba1b744f840178056000c6bc82d10572243c24287d913da35445fb8833118601f432f801713d61ba401891b327b901f601587d30a8a15242349434802f0b443ea865f0cca27ac68289ee802303ec4d6801105a226bc00b85a90b4626cc4da8fa500fa270c4078bb5138901f616889af0572242c242804d805617b42ad902b194e1f9c3f584e704be553a00bc003005603ec00889ad1216037400989b3002e271403289b7101e44744e1401781f60b444d78bb51b9a26d43098d3e802702a45c6401180260da4182808d01f6005c009801113660da41818efb0d8a013455889bf1032270c0398c1e809b26cc4db94a11c99005e07d801306d20c0c0e3848d002b19c493389be8027004407d83d113860e9ca4340118b5202a496293ed23d5000e06589470006004400a801312660d0c1a2892f01f624b2009c0150022000c06589470b762504009892d069a24bc372806a8027005416782810006004c00b881f044205b449d826d278624f42a58584802b004419c80030196251c2dd894112620d2419f834b125e24cc49686e500460aac0f8868e8023068c0088003105e24ec76189490196251c2dd894100fa121c4a2401180560a042dd89410006068c49d8cc10c2620bc23c8ec31292005400889031a8a24f403294b112961f9c3f487fb0ffe33942f883a70ef236644978f99040a00f449881a7209a383c73740038196251c2dd894105de0a040608931028a24bc4a28ec31292000c19c834d068624b449982cf044238040d3876315ca24fc7568942800700ac49b85bb12820bbc14080c11262051449787371d86252402680150022000c0098903040a081c0d382550542224443c81bd092a24cc18f87cf185a305455b449585020304498801100260d4c110851b2659030676189490b762504281892f092a2514281892f056a16ec4a086df05ae0bbc0658947067e0d2c499892d097e564c06045038a0624b40658947069225141778ec312920a042dd8941002a00440478935040e3e649cf829f190e1d8c1f8835d23ae064c21445038196251c49b89450b76250400a8017240e069c0da893f1ec619b433e4495811e24d46cd939e85df25144768937127e0bbc409894a85df032c4a382811d8625240d1893b0022005c24b852b092a10e400a88ff05de1eac49789390bb61f9c34092070a0624b4930893092730a040658947002615ac2b9859f011a482449648ff9d8625242dd89410ef21e343fd89430c9633b2177c0cb128e005400887cb053e105c15a892f040e0d24177893091db0a042dd8ce71281140e06589470692140a417c281127616ec4a0866d0dae3a1a33ec4390da61a82281c01500220812140c503050224fa281c9390196251c47f892d105e24bc281894b0b76250400a8011002635744768937129a24cc1a28323273e0c7c075893512620ae4046867c929b19d47a14281905e24bc49c85bb12820a0493f8d5c91ff24e42dd8941105e24bc6ae8725126e23b449f927f050123b600880171ddd0a060098503129600544998323126a20bc49788ed1a860a0225fc66d0dbe07c486584bf247a487a476c82f125e140c4a580cb128e00540098323067e24d46a189309183340c90f8b0e905f24e46ae85031296032c4a385bb128220bc1a1834d069224cc49689311daa36b44b1893c905f07f449c882f1266230449888ed125a424c49a85030286252a476c01100263ea2460c82f1266004400a8205034e24e42dd894100260d4c2098949118224f476a892d01d60234850830a918324e42a385e520fe0e9c56c830a905f004400a82050a06252c0098323101a0c7c49882b9034e24d41dd801100260c247e8851a8f5716ec4a086df12891c9637284790b46414235bc6e11c0e23fa177c34d06860bba2ddc015002e16ec5c3893e8b77251435b85bb126e1134409894b002e237c61789428d6f00ac33c80cb128a20644a488131296005448186e91dce24dc49e86190bc21fb467287e70fd6397412f910c8b77204c4a580150022005c24a86b70872237c4a1457d838a0d9c15a86eb045a08942aa9281280e22dca7c802701fe2e8a2aac6eb038a0f3c3388aee8a370234075892c8a07204c4a242ef925a36b44994281a73e24c210fcf170386342a0e8c02b0bc235143f585bf0b82097c26e81332219068e0d1893d0a963dea0d1c013002e01944a7894a8197206c4a240a38dae19b423c8b7f095a146c4b3406d80563a2c0618a9f0ffe4e6c18a8fa280d70b3c0f8921906aa19d4731406993f6282c83f89fe8097090408e84c7008901266cf95930e5d011e6f59262805f17d471240218056002478e8020805b00ac0048011157100ae844897d105e01a4036895103a600b401780470092012c015806b0eae068c6f781d10fda25d40f7897d019633b405187790f2a1fec5748613097216ec625896c814701b44a886df0145032e016802f008e0124025802b00d61d5c6f7806903a6032c4ac855512ba25ac8f2881922ee26120d1c97d0aaa01a40e980cb12b2087c03481a3019653e44be8819130a00b401780470092012c015806b0eae155403481d30346)) (q (ReplayFast.packedGroup 6 0x349452841a38f9210a2026c0930b460e2c27691eb0a12146c00b801106d214d44c5804d0572165c0d180b3055a257c214404d86d20e2c27691eb0126168c03a85090a3614d44c5804d103e123430981a3055a10a41ee829b086a47cc022443580ca00fc6ea94c7024a175c216843524021ffc7b7448d8a3647ac1b48305091a4bcca6045358b4618cc69f451b819e18dc2c9450988e2024a276c38b00ea1f64032881d0086024c2d183690fb232e429d84ed0776013423894b1095a13e4a3b44ed81f6024c3ec8cb911ae14ec3ec8cb90126168c00b801101f60da4284810909da11c425644ed808245c427684f90bad142629d87d9197201942d1857701ba1424281845f095a13b427c93ba8a13010c020876324ce115c1c486a48a0700ac0018dcb0a060b0c54c8dcd07c6129c8308513000a38aa281ca03140232144d744a78056000c1618a991b9a0f8c725903120c2144c7158057010a020444687d31a2e0e3c1288ef6871701d43ec8093034611c465c838b0b46129c29d84b5097f03e42cb44a78326168c40f86110b2e03e48b88dfd096512560788596871711c41c594b105dd0e2e16883bb06d20fcc6a5823d0486556c182853b01fe15fa177c5a30b21068e0328cd700eb024c2d180fb06d21f6417788190716064c03a80ff01e23b4c0188d3f0b4611c49b4407590320f443f1830b034634fc77d86c5156201d21c5c8190fc6024c2d180fb0fb234fc03a838b0c0604ca249c5a31a7d0e2e40c83d10fc60da403a94b102662a8c0268ac10b920a94706842885df2064049880f002e004414082ef07a2024c2d180fb06d21f645e6830301fe03c41c5806308ea34240fa8e030a32149c257869724461bf21c5c2ef06d22f3407881910126203c2d186470a690bbe177836901f6024c40783d10b461fc4099838b0faa0b4469f84710b2e033c3238de526be13ec226842904d61dc21c5c0fb06d20f445e68303014a09bc5a581ca85df03ec049881f101e0f4400b801106d21fd41408bcd06060294305804309f213bc17783898ce2072a177d34f01250a062d187d505720b4469f84710b2e02cc067831f0c8e074c62a946d29f5024e049880f0126004c06e881318ad076e144939081970eec3d740c58fa61fac5de4093802600ac0018093002e004407d836901ba121406580c50502076ca248ea11a1a0e2481882ef1462187c61085f30be21e048318ca11e810bbe0158003206234348518a9f0a8a2d543348665106632b446182ef104d0e26a24826d8fa2187c5b483150b0508860158003058e0b143e78caf0a121c820edc1db04420b0c13683a707761fac5054281890a0a041d391eb077613241c481db0fd608841618a0a8713176ca0e82c307c637341c5861302221752140c48505020e2451181db0c3e2ed43ff941d07ba0b445678e9b1e3e34cc22488f687131214140826d07120234182830b05a22b7c03886c48713512454f8d0d16aa1514242855f09ca0e24249866b2735124e0158003278a32b21c4c02b00062a7c6868b550a8a40c485188b310662a2c45888c3088a3b8c32f82ef81863eb2140c5db03b609b6a6e82218056000c81890611d7222cc6568a8b1162217c1108917136a290460f826d0a923b7c0648e4284db156c81584e70889088601580032062418475c88b3116243842a28b55188a187c822806d0889076e5118a311a1a187c06040c58022005c04980cb01f6121406281330bb61fc4560947903b6288c5da89fa83b720641e8836929ba418481881db07c64e020edc02b00064b5c4fe8b5f0c3e20cc2c08e75118611aa099c3d11ff23e0c6dd40c58006024c1e8801701960da40998a3b1456247c2538bb50a8a031430f8a0505a23f445e680a5034601b452a41339032005c06580dd090a4b7c099929f07d20fac51e92af145a2a7c2f585ef1a9904ce00b8093019603ec40c83690fb204cc0468bcd05720b443e993dd0cc2199495992b11ba23372099c55d1459032e06e84851e0e00ac5218a33124e4c3c53d8c450fd611049658c1104be139c55b8e29119e0e32049c01701ba024c00980cb14a2206469240cb81ba20640018d2b1c223a0c3ff939b07d603045278a4114623ed45af91e91e8a04c465040c180064e6c67293508127005c07d8485002638441b480dd1a56335c1e8809305a23f445e6808d014a030409985db019504ce3fa8b4b0ffe3bec6b640cb8aba415c51240c1a26249d2049c02b000634ac70893db124e271452891311466290c50684931f8a189c61a407d87120e3c0998164809b0fcc6a582890851005e7c480170bb640fc907401780063e244fa890f090a1fac1d3801705720b4400989e113ca0ec40268547196e27a42d1807d1a7d005e1b48f8913ea03ec4d692c5241e27c4001802b13ca243c06e911d13d201944fb8eb90fd6307c39b87d91972024a008c0110686005c1b480c1258a032c4f489f110321f641a1806513ee32e44f280dd13ea483c60f87eb1d721cdc049c305011a15742b08cb70872139ca88802b0006097c487848513d637ec24389ed03b6024c84b9136819700441a18017258a27941b485dd0a8e157406589f5011a2f320d1cb4b293d032e4ad907c818300441a183a707a20f344fa80c127862c944f440c180220d0c1e889f5074e483c3f54017800600441a1801313ca) (ReplayFast.packedGroup 6 0x4ad432a426187ea0a34070812304ce174c2fd931d1b3e4e8c130897100ca17f42ec842d077a176c02f955505a60ae40c2842901660ce407e90c501b2166c3ef8027103a0dec723822703a607cc18f89f481fb03f407a857084cf25c41fa828d024605dc13387671bfa13142b9856b12da475c98e803f04c24404056426780ca18dc4b8925702ee184c1fa812300be555415c87d5051a0384030837d0bb617f48e285ff0bf617241de931d04ce0984214849f054e07d410b8375198a20747f5853d0f961de40f9874e893f176c2b187df086e20744ba86390946127c3da87ca92eb0ce42da837303e62c6453689dd177a296c7b3906f0bd31cec49942a782ee10a419c8065030218dc309805f12ea25e440e85e9054e391c2b8808d03e62774af68a5a8bd31b34364842b0ef215c405683730ff617a24bcd3ad10363ee24bac06100ca1ed44ba881b152525d6032881d00621f2c29e8feb105207cc91b497187ea048c268876723324714120931c92d329748bf8a668bd329bc52e89df138a4a6453d40e18bd2038412945e988a619c44b483f50246017caaa82d10bd225b49d145e9a9a24aa42f4496d80be47141238767203a13148eb49698246017c4b491c527461d9c2298573098a1344022824702a640724b4c45302460fd47f887d505a2534437785e984ca1a8c13885e892cb1f9c65389638e821cfc14e45e3947e4a7430a80651499171e2e385c30d2e178c15949619c2a2704a6789f28c4f1f3c1a1893b0c4e35f421a4317862e16124afcb5909ed257677d872e895b12b4434495b840a081c12a88b08237124c14e406d88320a72001c00300d900ae015811a92b300ac8864955805638a24a8c00300564ab24a5c00300564472045c02b0006022a0ecc02b03b11006001802b080125260018eb2928f000c0158bae928b00ac001909a8d27000c01586928757000c01583aa928700ac71c49418056000c785493f800600ac793493d800600ac60b493b800600ac6574939800600ac5554937800600ac5734935800600ac808493380564152498c02b17f924be01593f2925b000c01590fc820700ac081490380564a3247fc0032a3d23de015955091db000c60c48d78056000c69048c980564132459c02b00063e32458c0031519210e0018c38908300ac0018c22907f00ac00191d0907b00ac0019282822f000c01581169067000c80d4831800600ac831482f800600ac746482b8056473a413c02b23991f26001802b1fb91ebe00191b08f5700ac001911e8dfb000c0158e1a8d2f000c73b468f805635a2340c02b0006404a33ec003222919ae001802b1a6d18fe001802b1551189e0018c8c8c1300ac58345bb8056334a2c7c0031dbd160e0018e7a8aff00ac0018ec48a7f000c0158f5e8a6b000c0158cce8a3700ac0018e3e8a13000c0158f188a07000c65044ed800600ac54744eb80063d5a25fc003005638aa257c00300563cd2003c003000d12b6001882a8633000c18c44958006209a249c00315651236001802b151510d6001802b1959106601580031165102e001802b10650f36001802b1081015e001802b00ad0e2e015883085df00ac4214037805600da159c02b107d0a960158ab6853b00ac5fd42818056000c41e41f980562b6a07cc02b152103161dd906a809f013c3f340a39d5a296c5188bbd23821a1a049c54b0c52312203ad3ef141101a69ec8a66809b1bdc2564017a7ba299c8c48a5c802b1fec6a791b3153227fa008c0930b46207c00b801101f6121403a804d002a0e9c8f583bb079e0f3426a80690cf2115c05180031d061fac52789251462282c53291e90a8e0b0c3e9855b0502199c03c8e3080d30e9c2bb80dd01f201a416181f908f20b0c1d38e830fd6293c5188a5b0a8e1f4c0628dc7204e19742538441181a1e745e58abc81f303e436e88d681f33a0c3f58069149e28c45328a5b058603e2140c7eb063e270c0ee8a6483f33a0c53087eb149e28c452d80f98a8e388a00ac09308e20da400a830b01f2024c2d1859701e6112425784eb2169005607c80430126168c00b801101f60da40e5806f08ae11c4338843724ce13ac25781f9060a165c15c80b3063e29840ee801483f303cc2cb41a38322033c08440f9809a024c2d181a301f214240fc82810322191c25f8e028503142404985a30b2e07e42848093009a068c07c85a301f60da406786471c06146429380f3095a0c2c14e8369061601340498017002200fc13491b504c62f6421487cb05020e8c9af41f98a120bbc04940f983f20a9440984710b46165c07c9368854b37ac1ff863d0b4603ec1b4842910260a9429f8045014a0424185858f095a0a7622681ca83f3102c81141a3809a024c00b80110346064c02281f90926064c0228deb07fe204c4018471054a0da40c985a30716165c13180b317b20a7454e81d329d60c7a0fcc0750fb2207415986e90dba0044049881f009a06442d1801701f60da406e87bf08321eec0fc84930c26191c28f838b04c61cc467b84351a962e8221ac2c31b9a378c3e9438b892a0c2a14dcbd90b2d07e63dd86e90dba15dc22f84750a06262c11e81f90539068e0498471009a01d4049881f0b4603ec2c8860906d203743ec8613053637ac31f83ff0852068c40182a523f20114052815924461bf4464812a8537335c0d183dd0ffe)))) (q (q (q (ReplayFast.packedGroup 6 0x39e290929501ce206c19445219e1a1f8c2a995c30a42206c41185bd0a8250622dec5890b7a2eca411c5531036570ca9f8f0d051e37722dec5892b8608542de8aa68a43154cae1953f1de24632105c8650919039e10580e71036154c2c492950b5a276401d85470bda2fbc4d140e7966e14843708f0d051e206c0738473100f19cc2d0cc6b0d8d14861058553103613da073c5ed01cd082e29085531e1a16842c495c3041619cca9f8a97051e1be640d8ddc8b43019c37c8f0d0aa64a5430c881b06ea319ca4445219036543429085a1051e154ca4447b1916e32cc22b91ea80e3570c0388ab3085a1f6a2d2c35f10222d042d28c128ebb0ec428d46f3ab861bcc5d7475b9e5620ca37aca311d0633fa379d5c30b124f2c0f886e31b2a31bc3398f250dea33a40c08db921a91bb6418829c8d232ddc20c8d708c0f11fc8d1449f90a60fc41de8c6903ed06563d88607020e2b3c2159141254e065424f93248c0f16748918af3249915a6169880710a5148640d882312bd109e339879d08e61b1a212c29103e9106e3b0951a86e31b541228d9d0d222ad217fc66d0daa4efa147c81b0655098e0a48bd883f7025404e811a826710644b1412b8c3e18547868065252900c6a9985ba802f206440b880f00620f4404582630fe21d54551875b0eba02ac9868017026650c41b491ef03261d3c9448573020a10b410d8cf526be05ec547812a802f02ac37d8737004e005c2b9842f085610b4362856f06ce244c2da828f084e08ac30681fa851f05648798fcf1bd24ddc2cc401781560c2c2b9856f084a10e421585b502b2005c7e78b9884c700c404583d1101e206437687f51a160a3c1318413083629d2179c369205d0a3e01883d10fea342c376880f10320bfc3ea872f0e661de49e9842d0a42262c97e823f051e0bec1798571085243a42cf86f285ff00c41e887f50c0a342c303880f01161bb440b8819258a244c1b882ff26824c340d383c70837444c9ee43c794f2288453389a9138a27dc0ee920685ff19dc397873327a614840ca898b047e0a3c17f842886e3203c40c86770e5e1ccc97e8ff481170f44168841b011629f4685824123c20f1c20a88751799022e168875515461d6c70080ab122610548408efb227500c640c880f06e22af401883c10836022c2ed8d0b049a248450d89a314c2444c52585691cba3a947df8e9f0f0e01b2045c819157a00c41e089d9083629f47fc8f830e6e04b452582cd143629848898a571cba2e6c8c48af7087206bc0db8573053a0acc04684930d2e0b04045441b8bfa3ba47fc40319032276440c881706e22af40188a711242286c4d18a612226281c5258b3d17ee0d2c74f8e5d057a146c12691c91a162a1452b4031957a0dc40138817103217f40188f831ff21fd4096873714e2281c4ec82cd057a286c4d18a6114ae35e45fb834b1aa246248e48419087a0a72018c7f300722cc420d83d5074e203c40b8819006213248cc8c3918be31e48b8844725d24cac66d8c9498bf0f4c20f841b22e52af64078f0686e32064078837114792a4e0b58946950b19bc3aa8f831662116c7c384c72a2515a65258d4f14e903c6407859f152619dc2b48d0b0bfa1fcc54280f125d92a1612093990862133455e85908ad32a4c40787f50ade29f41d3808d01e23c84223924281e303c43fa856b089e2cc2078c3730cee317c4078d0b0fe60abc5428569190a32344c5864725fa4f8c966843101e2164a646ccc507f65772642c47b1a612a168e1842b150a577260cc0a71831317e2fe815728b23fe42648b3098af330423c86370551312e1e882190fe930e6337875519c130d63e782bf05821a1c00394ae8ecb181c3b24c238ce24a1260cc3731b1d305e0fd84ab0f221cba25ac85f086911de23b8539096905e60b88179021930160118361182a262c0f68c05008a115425b84f50ad52a1e0668a86982b008c2258b7a980b08a4134822a97fb40243214bfb8c32184c7098a25133639a44f44bd5836a0aec19d82e8978f3c3440d8b5b175f16b42504ae795ce448a5d4c8ff05392e3e2188b8e8e030dac6d0881b102e1bbc0e292e3004e54ac1169527055e32cc38082151d012e3e23d945c971b0b448234b5980c6017c3214b2f886a2c7c0f34b179fc2116c4894b0f86822b1a583cb31252d2bbe7768cc1162e1b743ca92c295cf45bc7044adf961210d256dc03711712b667ec80d6896711642598433231d2b3e8828e0895872b3c3388ac2959f16ac6184a8d951a12f2560c8c505392af680e8646843f1bc410f4ab98c7a446a55bc04324252ace038912495570b3c0b64aa986da4992549c7f1281a2a8a195c32b14792a4603181f52b3d2a3e2fe8de0843f1fc410f4a8d918e123247ec47f0e2923a6054836d038a2bfa1b7c8fd06ea23a4013836f2a5634b2545c66f0e590dbe0e2912906de32cc2b38afe931302a42cf8ba4930b1bac1aa8c04930340b496d497d881a34a24bcc6a31d6a1a924bac0ab0ce253140224971838a1bc478b496d8cde544c35147b5977e487c803898a8e9f029c0ac45c985a20b3c9d444a38ef23d74964449f80c60d6c9128ba8836306c41d990e6851b249c48e877b123d099ea558a5284c31f547bf40e181c2048c032897104ce174c66f85db0bfa09840c381730b320a32153ca6b13ae0cfc4f7428d83e6) (ReplayFast.packedGroup 6 0x4a047d986a2955322743f18e830fce292c3a18745252a22745128a4d185229243f18e830b120ce448c87eb074e2a4c33d843f142603ec4cd834513d236544098a4714a2302c83b8fc90d224e844a24a938ab6158404695170ab1227694a8589149a22744f48345133623a49d280a9148a27fc5258a930e6e057c5a087eb074e4c6455487d5282a498459b4b41a74a27fc2ed9269166f28d45da8abc952702a43f387e90bb60e9c17981a71d2215ca44eca4b152616244c28a45166e284c19c82cf22f629246ca8a470cbe30b418681fd05ae246406e93a51ffa0d3c4ff83a7113a329c3f4874507152a4e19c8589130a2914167881314a22a4c4ff83bb07e24ecc54e8171029d2cde2c49295149a03ec4cd834513d20b3c4948a451496204c5288a9313fe0eec1f8839f156734e49d94a938b120b3c19c891922f6329c5c98a491af236545238a878cbe41dc4a2458986724a5452689d106920cfc1a589b713362acc4f489d1152616a4543858914952bce2d48c19150e30122c4c5a90dee1622543c191150d2a4e4f48af3142627a404789ff212228d4525881314a238445b48bf71a264e6c5494b2d8d0a0b8c3f44ab3a52a29341a5899b067e27a419c8ab321222b5a579ca471b362b5e04789fe956728943f18e8315652b3e5258abd90262942559ca350fd60b9461d4aa7a0e610d217ec2fd058a0c6a54bc13d11912a3e37895de950b098c1ce4a7989c60a92222cfdf12320ba43f587e9057e13a408d42098aa60b741738b81011e27fc8b2855312321f9c75f8a8f0aba158481284e721260acc4cd88b504121112297c9e914f2023c4ff85531dc22a143f28a8f212614bc66a82ec951f459448c8a35213242bc61d82b305be199e3e9866709292a162a9913894f3154c1d9913889f7291c15d87dd252a293452882bb2062477c8b28553123229e40f18a85091a13ec75f84ec950b2fdc5284a7992324a545268a51057640c48ef9165101a143c2a98419091a0f3414e84fb10c242bc3f38ebf09ce334406448ab948a019452e47b987de0f34455451595361f5a24ec6d708b214543dc8bd308e6127410793528f7311cc28a86d708b22f4c3368b750f324d4c3dc8d928787184c70891c50785145653c86d70cda2dd428a874d0ec61d7c8c785a91d0e1cdc22c8e5719ba02ac2b985db2242052c182833910263fbc3f389f51482269c05e89f514f6392c5054a798dae19b422c8c4f059e395a31cd21f0c69145636b866d231e16a4012849d88b21b5c3368b75093a18e428a953a842b0d9c10a4a2f8f1a1f2a4afcfc91d72251a4a0c243131522de1f68947115a3c8c439906c90eb3f2406048238e6e1d8c3f38d451a7a029c0c985db224e27a23e1c2b50f1a50941308912817f198405f470f8bc2351438780828f4b114c56b46f38cbe2e1c0c48b2e8d77204c4f845c19fa617022f3c3751a7513ae67286530fce1fac27584e31055170626886731e3e15cc62a842b194a262a2dec9b700ca27122d8c4e712b113ee27d85e70bca245415244fb923228942fa82a4841324645129295149a026c1048a4506961f343e88549251e35cc17683b3149613ec21d85b112821bac4db45b1834e246421c843b0d4a0acc01b87370e9a12544658a4903321c6c38f850d2a7113ee512809b0fc63a0c2b04209887e157c66385f712a10026004800d041108a61a68eb0842b350c0e28fed25f646e4350873709f60ae49ba844d08a602bc216842b29da009ca9b9527045208b42eb8c4b1b7a074c15a955f0f3a08542de85c1276e28bc4f285b1132d16f64fa89a714ee282c2de8a7a8b8317045a787e68b832c544f48a4d133627fc2dec3e30b630d1418d45ad8f4a37aa2d2c2bb1f95162660a8aa1131515a63e1842886b3251c0d881dd06b114862f8936089ef3f7c14e44a193ae026c4d04363836a38121acc8b1040d0ca66f68b551bae3f02033c8111036019a065c6190ffe4e6c5fb85c102ce251a038c5030ca9019e03880cb051e0d641b184a100ce3c34a3e89d91de22e44a9f40679e1a17b44ec8a3d065207cc3fd87790bda1f9c3f58ef10e6e0e9ca9f8b9d05a60d7c5ad885304860e7c0fb80672199128678680cb07ba4e021b1c4f70bda3c34038835906c60fc425044f789ee01c42f68f0d06b20d8c250835f0ad113de2f684f70ce619b40f944f780e21f8c2a98f0d01960d642f6836306be148427b86f3178e4a5405990ad1479148603885531e1a032c1ac85ed051e0d8c1af87e10b62111ca9f82d311ca11f42d043639b364db203bca1b00ee29821acc0cb147a01c4786938107ba320c5a843299436314c53040cb80e23c342a985ed01960b5c1ac83290b124a5430c8363225e3464a9f8701143629845fb87ff07ca0f9c32a8e79083224845eb8a5703160a743a28c8086c7162416785ad18262e5437f868d0fad0ca603895050aa6032c95085a500e2154c95b40cb819601c41b18329212654221b1c0710aa617b42d281f30ce6332c9b643298aa6162494a80e793b239f44d140cb80e200ec1b185530b121aea038c81b0aa6039c065929500e21504ae18cf880e31624336807081973c3430c854701ce17b4194907d0ab6023421c881b1e1a1fec3bc947d27ba19bc260869b0d461cbc37788e106d6032a194c0e70a8e17b46a28737165904c603d81310231)) (q (ReplayFast.packedGroup 6 0x1e6525807924ba294470b8a4f002a292416b92951b2a03bc102829f0c26384424385b7172901e61678353061a385c52782d71232291c03c8a3524be29447088be31de60a7c275939b07ba03bc52585f10afa291446b89ff128e0eec60a815b029e2e8a03ccacf14960c3409b8a471c2e293c03c83dd07e20fe44ff8bd3148a15f40fb40799c2e293c5238bf7061a04dc48c8dad04ee27fc6538d79178e29142be80ef03ee2894031828b214219ea018c0790631005600a8a350e0e0b5c48c8031148a385c527816d03e630ac75687b10a423a0c2f983a7034e0bcc4648e0f23c627a4161831f032e0672018cacf006227a400a82d71c26385c527829f1496261407740319ca619e400a8a3505ae24640b68521006207f46a189ff0586329c35f82ef10fa06fc0ce86691a0e08d469581a503c619c45408a46833b329c35f829d058623fc55e4031a52a29340b68521061a005451a8919136e0674509801123c60884683803113fe0b0c55e42218fa234ac18f849d03ba291a018c015061a4a54526819d142600448f1899b136e05b451a8fc51b6a31248718e1107ee2e341178425006239247e58adf08d500c622f8a13252a293448c82c704421de49a48031148d06764db870702da005451a819d058a1f1c23087cf04da0b0c1848a5113fe071c1fb8b8d182a091c2bc885b148d118600a8a351f8a05b4290830d12322af44ff8c15133636d48f18c49159611847e58e130f7130561dd82d10fc60da49d28305144a3a0c0468c3a957b3f1465386bf12591f1e2908015146a24643e88d2b0a9a23fc18c87c7274a27fc65386bf05391f1e0b6830d146a266c8f18acb00363f2c79d8f3909190b161868015058a075433481a5063e1f4c11a8c14833b26dc0b6830d002a28d416b81a706121f1c0ea819d063e1f4c55e8c15a3c634ac9d289fe8f8f1ec433c8919182a06f447f88768f631d043e34309861a4a5452682b9058627fc1dd8fd10612266c8f187b0982b069c0b68521123239245238c130e6e3a645254c139f8a1f9c3f485f304b624b255ec015146a2ed456746bf8e8237d200ace17149e292c55e86bf061a0b5c4098a511826305433686d30f321de43cb86cd187a005260ac2d70d7e385c5278c131496291c2be8ce3136d304e6bd85210e0e246452281f318563ab42f9825b053a23244188a98980b176c2b58e82957b292c23f8a4708be30bc55e4b818bb607ca35fc1370e0e27a435f81f11c2e293c0778b81199a07ca35fca47026e074c52587ed157916262c48a44826f27a41a9897714a252e491283dd059e0ccc3fe87790d7e29248588a47090204da35fc9e912ee2944a5c83dd06a6214c64d87ff0c2627fc5259225059e48d435f8a4708f620645278bd3148a1624337929503fa03bc2c885b7089a321235fc4810d7d2fb65f691fb048637aa26dc28709b52f8e5b48a3497a724643ff86250c46329c5e3cb9312892ece29393d30c8d2ebe16183e302da37343128b99a06220fa5cac47f0b212dde0e990c084c70b4c5f1826307492d9e45683ee969f0d7416988e49683392c82c80b501f12cde15d9030958349ec332907719c642c46ac816f128d1c763fe84db84fe136a025c2430482012c38e4a93848609040ad871da30e262a285c19b0b05136e38e84db0a162b0425d489d8e860a923d8c08d24111e4e1f882768c9b0d9c3d845898afa26da14fc7e312323a0c275427796720f145ec8a9c840b03bc16782050f9a34ac64d80d11b5a074c6818b8b07ba29443ff86130b32485422f86b3148d08160778a25040a03bc8508a24840b08147cf855c840b2e04077c353059e4a5470080ef13362cdc9628c31131226041d385a908b642ac3f540ef86a60b3c70089b7113a284c07781a7040a47ac4c080450e22291477d826f011a1622102d295149a05b44db889d1426006c07781a7040a074c4bb828514a237e413b80dd06a6246426a864d053e1fac2ed845b059e15cc0468b34853f0a7c16b83a704ae19ec46482a50a0235e4246464d8086072a142c793050903be00d9295149a05b41a982cf12320c0c5d3932d25b60e9c4ff808d09aa1fa43f5920901de1cdc05986510c9a2e2c74e8a5108721ffc3fd83dd1c8238f446b86a3148922761a982cf113a0c0c96d83a708aa1fa43f587370bb64c1c39b815f098e4a2c525489d913a1c441d391eb0fd61154410489d860203741a982cf1c02112c44e86711302071c9338c7d1526489433d920523f2017c06b8334952711bc5b3489d8896069c06e8a4503963ab41348a490cee19ec2378d308cf70d4c16792250852053c0b993628b134a54526835302da006c9038ead03a6292433b80eb01660cd48dd922482db162419c9295149a22744db834d0686266c4f4816d166e2894525867b102642445288e1110de28d233dc16d148a162444e9295149a26dc1a6834313d22cdc51283390fc63a0c8508a93087e284c3f3867b0e86057c3a28a4b133624644ff8ca7053a23b46e38d2b090e193a59bc99b155302a4993416da52a293444e89b7069a266c2c4816d074e47ac8418a250152116c85b416d8b124a54526889d136e0d0c4f482cf069a266c19c87e3060a37240b6808d0ce2260451284511cda193c068933f08fe37942cc489d8b121f8c44e8a251d062aa452281c50ce21fac3f383a70e6e) (ReplayFast.packedGroup 6 0x2132235c4df088511863fa83a71acd0b16338947a82fb1fc40be41bf8fea05f65ce82411a1505b61608494802b2b3c70b8a4f058a292400a89d102da06fc523817d011e27fc3fb8a4b08c24e6c59b8e1113d2366c4db9299148a1b4c46c44619c2e293c0b681bf148e00544e882c51b06246452485211ef200dc46882ef112a0acc58f8a4b054a023c4ff82a1088a056c02986251af6425c3ff89e90cb205ac6cd8533136e4a647288a45091619b436985870f6a28d2222c2650c461232162c01513a2385c5279295037e291c0be808f13fe24643838673061229446c18a4b0f1a118416287e9074e0ecc17782a511f2111457285790a5e2bac121846b091a142441f868f0a022de406e83dd061a262c0c3811d030a15a406c821706f511ae0df8a4702fa00544e88e17149e05b404789ff0612292c48c84611b06294416287e907660acc584846b0bda01549cd8e110c3e192c2438a13166e27a45fd8d9b08d914be0df8e17149e291c0be8707002a274404789ff0612294423089191b060b143f483b305de23e42bc8a4b05662c242358e830f1a19cc218852f00aa4e6c708861f0c96121c2c886c71426167c36f899b08db11b44db45798c4a4cc43fd452f888a1ca40df8a4702fa00544e88e17149e023c4ff830914961d4448c84611b06294416287e9076611ac74185db0e0e142441f80dd07ba10b47cb931c888b24642308e17149e05b40df8a4702fa00544e8808f13fe0c246c18a51058a1fa41d982a5074e292c3c686730e0e433c396872f00962a4c91689e9057640c4246883f0a022de41ee896f030e061421880b321f61b42162ce1708d63a0c00a89d1149e06fc523808f13fe292c3c686732b5a1cdc39684451fbe2914369849d1e920b12222c01513a2385c527816d037e291c0be808f13fe0c24528867314961e3439b872d08d61cbc549804b219e1f942308d830e0e246415982ef054a256458f88ad0a5e1234284883f0a022de47e383dd07da25bc0c38445030a06d40d780b303d22032297c01513a2385c527816d037e291c0be808f13fe19cc1848a4b0f1a1cb4528939b1c22121c8db89b709f706d413c446b88c206fc523817d002a274470b8a4f02da023c4ff830914961e346c18a510ce624647e487e70fd63ae439b825f074e1cb439782a5091a012c9168b3713d111860df8a471c2e293c525878d0ce617c48ab87e7148a1cdc369872d076f10c4363430987ee1a7a0becacf1c2e293c00a89d115ae292c3fb86411c2e0c240ad8613149e00544e8891902fa2924132c2810ff505f61db81bf148e1b4c3368309030605f400a874d0f1a121c396842d236e099435243b78c26385c527816d037e291c00a89d1123229141db9299036a2924339925d14a219048ab82791fbe360c3fd82ef0ef22254150820303a648c21dbc9b7159e184c0df8a470fee19043fd877914960e3636f94da8613184c92e8a510c8e14041848a45037e291c70b8a4f002a274448c87ff0ff60a1c0478fdf22ae360c4ff82ef054a23e42468d7b13d2366c4db92990f110c2692e86470a4e0e340df8a4709020c221c6d25d0c810c263cc8a4a842f11fc36894db042e4ff214fc67303e22abc91290d501a6488491842778ce60f749c78d97155d09b623486b4803b197c57c81b5087e09b400e834b27ee300c4a8426d8cbe2be40d781b717d610fc24c84e3108207ec2f789510abd06fe729801513a22b5c0b6801513a2246492e8a511b062fdc0df8a4522ae3f7c4a282a50c4a35ec84b88cf0ffe27a41ee816b05a619642998d13146a424c4cd80ed0916006c5c38cc9136d06fe92e8a5117ee0df413b8625037e27a41698b33149242c43f682098506251a0dfd25d14a209dc3129295149606fc512820904da284c5fb801513a2360c1be816d149a2464077848d053e1ff418489b70dd60d6452485211ef20a921acc45311bd0c2624681dd03620d6435a82a50916006c2f882c78a06196a162c69d0f960ad40e4429f802a274415d9295149a1de43fc877b26aa29244db866f0e9a0ad4375828ba0d21cb213bc1bf144a292c92e820904da284c5288bf7002a27446c1816d123235643fd939b1cb629243bc866f0e9a332c397872d13d22a4c15d848d0fba0a92136ca510dd2116446f8edd149238446ac4209a4ba29442ed82090c4618940df8a25149605b400a89d11232360c3f387eb0e6e0ecc4a28a4504da27a415d80ef091a0f3420c8879054a21c44b184e309ce29243379285142612648c1906d1d3a039407182ed101a065c0dd426d837e289492e8a510bb60824312801513a2360c31189190fd60ecc4a28a45074e38443098a4b06fa0fc41698e691666292456089b7276646ac0b990e884134974528837d002a274410487ff04434e6c4af420994a235ec48c8ce50fce1fac5fb939b0ca60ecc53c848c840b03e447f92111e7106fe00a89d102da17b452586a70fce1fac1d9881309f606fc10489e8837f05b4353801513a213ec2974137816a20ba077c3e922a101e612f88a1119a239c1db8033027a04e40ce8746802b292c4098a5100f227a46bd8137148e2fdc0df8015149219dc07741bf826e291c70b8a4f252a293403c89e91232329c9de8bc70b1106762b0843f071904de5258813002a292433986a71c2e293c03c89e914a22ebc077cab513fd))) (q (q (ReplayFast.packedGroup 6 0x2c2c0338a2d01b6031400a803b01c2041c1b28ae72ada4004319938e820f0d9416880d50b2e10ac92640c5818a055a06dc81b01b628b42ce84531b4a36c40c781f5102e041a0fac04312fa2b0a083c107018a183c1bb8824831f167422985711b6219c455a80ac823b114c3ed4107820e233c441811d05fd041e40d8817020d05c601f8fea820f05c458580c50eda07cc2ed810711a20052083c883023a233c1b280e1031e041c2b98f311f262ff2083c42d020e19d45488de0831f16ac5b8417182e2005446780e10b3a0d946f980d5266505c6062881702af2344585415190223cb208ec8cf0dc60dd45a2811190223c34062828f103603f62a087fa81b7019c46e40c581b6570c00a870706ca53cc1be88171616019c48a8019136603f4a058111144e031432f89cd291e0aec51688131e1a52945ea83b507661f4c8ab854f053a221c24981a5273608ea088c8171616019c06d81110dce28b2088c8171616019c06d8019098219bc34d869d120e2ccc14d81c881fb205c585806701b6570c00a8a2910223c34a5280fd0daa201c6a2873708561f6a07ec81101b6205c58580671452289c1b280190222017c0fa811d14460a3cae189b329e603144e6833b0576523c33980151d063c3417483b301fa1b84364877921ed047633980db102e2c2c03392310f1a28b2088c8171616019c06d80192b8600541b2811106f2433a088c67300ce262c0fa959f0db628b207ec915141e1ffc1f483eb0cf9031640b8b0b00ce036c00c95c305a20eec6ce93931df648cc0628147024d03d6212925b0741036e06d8397197e19dc1cd80fd0e6610b407a90ff0bf103d606d8cbf073619dc07e8733085a131c25c825305a20444438801501ea176c307880b1c22170a07ec39701b632fc1cd80fd21fe2a8c39b8c9d161503f665f82d101b603f42b9856b028e464207ec0db197e0e4c16880f505ea0e5c227845301fa0114135811d0ade02b489e93ad02e20544093411d997e036c1c983970b5634e408e4151a88a3c7a08ec7df085103f617a80db007e047498888170eed036e17a8397197e0b4406d8727074209c48908abf01fa113c22987b70eed03f62b9856b02a6464206dc397197e036c0ab818f0ae215cc07e8150831f113c14d804482a3169c12980f5197e0bd42b1860f098e314429284830f3a05420abc39705ea094c06d8cbf05a202b42d58157031e0904121872b008a113c62888110a4a44f43dd86bd0f65063e33b83a10e662bd47be415798f603f63f98d531a15036e17a80f506ca036c053814d01b203f40a8c28f0ef21dca06dc39705ea036c216872b21fe15ca06dc2f5197e19dc07a87330722036c2d381511aea532c3d1848318a2158c0c7415181ea0bd433b873307461de43228f0c81b70bd407a87791b6215bc2258151051e036c3b980fd900a532a06dc67701ea0bd41b280db01b2018440883770fc2043c3dd80290dc6517207ac2f506ca03d407e859d1b6219dc216842b184a4f8c2cb859102ae2bec06785270c8d03f607a80fd008a10cc24f859d05ea32fc33b844f098e0b446288c8527c64664056847108fe262c0678af10b5a05dc5d9958b0052514a24fccbf0cee131ca4240fd81ea167407e856b197e0a6e3ea842d273103f61cb859d01ea03f41e4824100862ac430740fd84820e741d087d527322ac4218829a81eb167417a83970e4625f43939141156a0e8424f8045154609ac07a896f0ae23e4c55b85cb15e203f4a2d496f8b3a10ac2c885cb156d03d62ce856b19f610ac7c9859701ea516a24fc03f21fe4dba17ac2f5074632fc3ea896f0b3a127a4bec4fd271525be17a8cbf07360b443ea83970746090c1b288171022190424f85ab01b225bc0568041029a06144c584cd0e5a130440d8da692df0d9465f87d5072e0bd412083a3093e16ac06c88110c820e6c121896f0ae625f439684c7099a0114a87898a92fb25bc2b982f50482205c260881b29fd127e40b849f0ad636cc27e84ef0e5925be40b849f9036328a1d1c243048203848e2898b20120e6c65f42f5aa5e32fc24f83a3072e1f541688735085a15ac2d582f4893f0e5c87f8923093e2a8c307449fa3ae2e721d1c3a3093e248e27e84ef0e61127e1cb83a321fe011424f91ad2b5a328c3078572893f0e5c02287d523c2183c1d1d5d90ae50e5e1d18397197d0e8e1fb8f0d07460f7440d91130ffd10ce2ce932087474e3cab384cf0bf647142ec91d70482489c1d187d526cd0d9684e835f12de248c16988cf06ca169c480849f294d0d9616988cf0fae0d9421791230866233c49180e1264a3f5c20195e486cb0b4c3eb867105a61f5c33a896f12460b4c46787d701c2336c06b8365103639aa4b7c92305a61f5c338918a924723748f6881b002a178484e932e923344cc6e148d18bc207ca467c817161621f60338d1c90e315ac8c8857290b7005430983c10fea3e3c2e9484daa7e2822158cd0b120909ce158827290970a945fa47dda2ba0aca3e3c5bb0582248a3dcc1e7033e30223d8c67519951b1e6728e4f05391a7e8c1884a8d130b3c7fb8dc92269192e1ab82cf1fee3724a1d44bf96de0b0c2538005097d18f62cd8e1c8b1336b44be80d10c7a3422299c7cd0cfe157a297c23900f9140623a898a88db156c2b087cd0a92027c42c838b04b6097c3444007800e) (ReplayFast.packedGroup 6 0x175c00a45d38ba60052265c4cb002917ee2fd80148bff17fc00a46038c0600522e6c5cd0029047e08f80148243048400a4123824600522fec5fd0029131626280148c03180400a46378c6e0052267c4cf002918ce319801489a3134400a44c9899200523d1d25f06dd1e4e33a94b482931f3c0a443298bba0ca2004c00911ed028e33c80a2800300044a147778cda4c5a3b9c33f166d085e33a82168edb19dc5c74767a21e252215bc35d056d1d762f292588e571f8cac14723a2ae235a382c32b29111c0e9eb815083eb004c0fa47018dee1f0a37ac5b90de91bfe1d7875c8df7315c72c46f98dba2302377c35d29591b9e6aa836a8dc71bac7f246e1869a2f3a327c043160d07ee00581fa86af0d5c327431d8dee0c7236dcf5d24d90c9e37283268dab0d9c5f446cb801e24d2364c66d16d51af6006892e87f30fe481b468986ae1a2235bd225169d191633b8c848c0f16a460c44778dba11da2fcc35326c5179e3ea94148bc71e546f345df8de253222ecc367213d17562ee8cfe8ba31bdc55045978ce644621b0c3610b2d172e79b8b128b8f18147e144079026101a0f0c66d03c11706832833a8b6f3ec442645b5a6ba0d922d9d39d052516be56a8d268b5b4e9c42645ab96022c4a2d3d0530721167690f8b7c8b2f03442a0458b8ba200522c0c5d5002915060f891f1066a1f5423f9231244e166225ac5d90029031e2328ed1018e1e143c384b48a4b308c22c85a91b621d8a26bc0d1248d130615687ca896727d4a5487e6865f0cbc1a9835b088d00ee01d8f28854f00ec153449f80762582241c03b0bc511d601d8978878f00ec1e34075807601d2219c03b2015108601d84d6880f00ec365440380764fea1ccc03b0731100601d9308874b00ec9ab43a38076261a1cbc03b1e350e4e01d85ae872300ec4e0437b807616ca1bbc03b14d50dd601d837a86e300ec4f9436f807620721b5c03b14ed0d9601d8a1c86bf00ec2da433b807628fa19bc03b0b6d0c5e01d89da860300ec4d242ff80761c0a17ac03b14c50a6e01d86fa852700ec52c429180761c12113c22706e6009a147cbf307f2400a135c00f122a311448b41698b7e17140b4903284c717844ee425381063512122c1e31abe2e1c288878a83b7167c0538e0a82bb04642e1414f96b247da0a4c663125904ae232831680cb101c16980650256017c0a7833705220e741d28149024d053e095806323da101c169806504c60a4414a91fb029e48ec665858b085e33dc602879303e647b4169881302ba4c047b3414f82560194031840704c60a540a7412b85a6019420381db2aaa04ac54241dba3560b4c20383370fae19d40fb419580ca410a0a8c03b14e1053e5ac91fa82575554123803f17b10476397804b0e59042e3c58107881623ea080d0a7148103f652092b50b01037e12184030545019e2d484b280771f640a8803b29e60654135403b848a00ec00a88171616037c6a2403b9036053c467806500761214786806703b6041c013810106d654fc5eb8a3d01fa091408594f3238a02f47258341137e1b8c5e240fd90360194786819501f9037e0ed812b119e1cdc08e80de8217233c0a7806703b6041c339810b0fad09160a78bf903b704aca8341018256206c530814f0202233a0cac8cf029e0dac0338613051e2d147eb88111e1a186400a847f048904ae40d814f00761214353819503fa0bd437f951d0256206c01d8485032a07f435382f50dfe233c19d8541098254743c287870ef2205c585814f05fe094c00a85e11242019c2ce8ba5015619c414d8e5b1d3e1954752818708320a74126804508b6448c35189230602076c875829327590cee3fd951c85ff206c51e87d902a215dc40d803b032a0a3c232829b12421a0217ac14f119e0dac5a2828f10221a9c786881b00ce51f4a6f93dc832b065414dc81b17ad065667982f501ba1a9c4088f0d05fe0a6c40b8c991616065440d814f002a178416b8364832b053c467881b1e1a0cec033819527b90a6e0a788cf06762044786881b0076152c232801516e62e1414d94f285eb204440d89bf029e233c35382f501ba3c3440b8c9910362c2c17f82d70e020d7c0ca80150bc20d9649084ea86bf019c37c953e86771bbc1b742ff8c263c3440d814f119e0dac033828f168a091488942f5829e0dac01d80672a7e11944088f0d16d20f741f194f3059e0cc40598584853702f44a7426b80ce3734a9f414f902e2c2c40d80672a7e023c4ec403b902e2c2c43e803b029e206c4088c990d6e179c135829b05fe45f45a881d301a611c47eb92ab170a0bd217fc5e7103e00942d39225223611d428c8dc085eb191c03181f68537206c35b8a611e1a019ca9f94f307c60b0c40d826b103e268c2f38b0f137d09ae2f380672a11094e2ce836b174a02ac3388b2b104904ae309861906e20052080c36b168a167437182530c76181a01dc12b029e206c01d857706be019ca9f8d3b12022044080844684a7019ca9f8811020e111a0a7c81b143504ae09580672a7e53cc4088dcd1e19045e08b814e83eb34fc23891851605063e17d8cbe82af19b4a5b8c4e829f171c2ef85c2822319cca5b8ac4821713443b385c0820f10840854101859e2b6484640e18cee465a06dc4011841019e0338110818b04040a74067903603142ce88171616019c51640c5902e)) (q (ReplayFast.packedGroup 6 0x20644fa886d0322064c171931109b607ca436c6190bc221d2171c5b306e214e42da849f138e291440c89f505c60d2c6c19157121e3f7c152886d20da3c8c5268a47187d0b8e4e3873715ca1fa415382e31d59136e40c89f50bc216cc8ab890f138e3f7c6c1829d114e023c3bc93110ffa1fec153920302de136c1f64a4d8b660dc429c85b5072a127c15a89c7148a20644fa808f13c20d2c6c19157121e3f7c152886d20da3c8c14e88a7148e19643ff939b0a560fb43e5816b0dbe27b46ac8d13054e17045ce824104860114525c871149313242c54a47921e184c312858b128a46dc4f64a458b660dc429c85b515da127c15a89c7121e176c20e818703223c8c32a865b0c4a14ac40c89f51fbe1f9c6c181f30e6e25149888bbb13d910762d98339072a127c15a89c7121e10a41ee881913ea2da45b78fc90ffa3f7c6c181f30b821de44a289ed08fe1b7c5d843958b6627c47c489f5074e271c61582a7011e1fac3f489e10bb6178439b91d709920054091839526221cc20bcc3d5083905d6067819102ea05e431b81848a730dc429c912a947f133c396453986e22bb424f8a3f0a4a271c19c85390ebe1cdc25945398a4a177c14c86f70d5a0ad43e588190a7214ec4fa920f064e0114a7c819308520efc64789e0947f127c1b88aed05320ce437b8023056a08b44e385b322e646fc6cf9593147d0a6635686f7056a0a648338795064d28fe7c486ad00460ad437b822d034e373c29c832713da53e44fa8af702be2e7404789e0946b1bdc15a80630a723edc8334a1d82420052355c54b21ee4e6c8b4912d1dea2b7a1a4c5a91861087e16b83490b4d025e51a86ab043e025c33884590de21a840d38a7f011a12745098a1d1a020bb251ac0670de211643388a7f02a228944ec4a1d8fb627544eb89df2606273a355ca1d0d560dba50ec6f108b219c453f46aba4be284c50e86ab0a9628f250ec49d14c11aae51a8a130fb6019c35589f100ca29a450e8e488d570aec7248a3b134202f43e986ab0b0928d603381510fb628961a589a280cf1bc40118066943b0af45034a138de228263388e8693ff19b454186d91e7927cea2b9585066127a64c5921f1e2127066c088ec934b19d423f8436930b07c486a496780360d04103493587d21062480c33d060119a633481fa841b08340a84825a4ce55749384815846a3b02106c20d10263cb2384d19b2b4a0e6e06985f8841b05441cd882505261b4c33683771202261410688151a4e1c242a387b491b3184c31b88710ca6487c29584c08f6b1e4c46c86370f691c2614986d3102a1c2430988d8902b349c19d84830a8a1c263e987090ff508360a8882505260e6c39b89851a4e24d4106833b0a8a0a4c39b86d90cda1a6c21c881925460daa106c3dd0db219b493f837107c621344d2869b0d3a113436c864f0cda2efc4c582b503c20834107847f12ce0cdc6628191019e0efc40a49a58db219b423f86cc844f0ad41138bc2926b24d44cdc4830ffd24d615a82930e6e1b643368bbf0ffa1de43e588d317b9193e36c866d0f2e07bc79e86ce87371cdc4128293120226144cd89a5126a0ddc17a8d27138227a41e087f50c06180402281c3233e193c4388f9d0fae1a8c1cd842d096927a64128293120226144cd89a506ee349c17a89c1126a350c18b836b13d20dc416983f106b60cc4749867101a621c4aaa898b0996048423d858b1d4610da4f4c73f0e822c4c8b282a521622fdc6bd83e9091924d64128293130a266c693893506d605442f6857d074926961bb82f5043a349a4cdc99b109a20944d282d3064a0a4a4edc81906d527463388d84938351fc19d49a587220ddc4d282f4936f42c41bb499b87220ddc17a89a5104a0a4c3fb9423088d2616412829306ee1cdc49a8151130a213467382f506d6266c3fb8391088e508c4d2cce306e1266e2be808f062d26160a8882505261cdc6738151104a0a4c1bb803b05ea266c4c2839093371cdc3758978930f1fec858861307ba174c1cf85fb23ad26163328c6112dd25e63388ce092df47b41b849618cda1b646bf48f78c0623da4a7d4ed11b90f5e2cd84591dba36c41eb8c7d008616e24a4c61909d5250e1b5893590320542497c53b1a81248e01d87fa920f3e4c6034901904a0a4c15c832491ef180402248dda466399482748d796de1232467c05f209e41aa460c48d118e1984604487d90621ff2438c6370c66262a437c5ef2571209633c881d82a22064968481b8b164ed400a481786ee4c0c17a4811aaaa2d642e9440d9016204c3ed840d1021024604886ca881b203c206920d0e6e4c044bb867720e9204640987db101e4c046f593b91716034ca65480b901e202c408866d10264c02408cc7f0fb5202e5fc87da900f19943be8b22852b0a541254805951219123f9c54b17cd1f8633b84368fbf030c18c47db902627623ecc81913b91c3e2a5870f0e7e35123e1c2d7069616dc04789a68c73260c31c429799360a5c6d641498f9a0522194c6150651028e38380a280030afc00041698fa205a23b6c47f0ed91eee30f886e8d27119434942b787e20ada3d9c54723b507d62cd81f48db700fc9e746c9ab7e1b6a1ecc66f07b1191e3ea86c88c1f00fca8545b98b72183a320c5b90c8d182e2dc860a825316e409441278b72049a269c5b909a5175e2dc8640802b) (q (ReplayFast.packedGroup 6 0x11dc4ee830f08420e9c079853901ba0ce42da8429198a0dbc0c3921f0dbe1f2c8db852b10da196c32c85db0c26162a2dac2e3067e127c3ed8477056a0dba2d7c539093e0c3c0798327225511b6895875f0b5e1084171833f08ee27741d8849f061e2434079853901ba17b419385b50ec216cc21f8ac90f9a3f8c2364761861e0b8c29c833f093e1f6c4ef847713ba1d7c2d78421074e0ce415a80f3064e1b7c2f687610cda2f749e487ca8f831eec4e7476186fa1e549af87cb085214ac6c64327864e018451a475f85c60cfc3ed89df07c644ac29c849f061e1b7c171833f0fb6277c3ff8e210e9f167c3b04477903244aa187d12b05c60cfc3ed89df13aa11dc15394d7061e4b8223bc49f05c60cfc3ed89df084214e407980dd0e0e11dc2d986eb103227745fb8d7b01de1d1c4bc85ae8e8f102c47784190bda307c12f80790e8e329c28191828b530ec403c447785c60cfc3ed89df084214e448680f301ba20644ee886d20ba302c5fb8d7b083216a423b877922fe0c3e18787fc8b531f9c57b85f304b6142223bc90d0e8a0a7409683b1139219dc39695ad09920112210c2e3067e24343ed89df0e9e1d7c2d9842113aa1f044ec4421a2561d7c2d982e3067e127c29c80f308421d3c23b8779103246dc4ee8c2b18ba0a9a23bc0230b5211dc4ec47c18f0a20644ee87658fd21fac6bd87450be625123afc49f05c60cfc3af86eb13b11d7e21080f312f111de23b83268e9f1084171833f0fb6277c0798a9913921d3c4ee83c10fea353c2fe474f85c60cfc3ed89df1532272448680f30a7203743f187e90fd61ff43fd8d7b09d2176c13185f307d2184c31184190a12258c3a285d313b20a9c2d98123262219bc08e4421884244aa34cc60114f915d654f8d0d09191086171833f0fb2420c2d7433d8ff6311c32940f381e6127c171833f0fb6277c29c851710322774486833d0b661cdc06e81fd10da1f9c3f49157183e176c2f985af084210e42ba8ae5054e3ab412d86bd11920acc0028d07176a21122bac0a70ae51086341868b0cc6096c35e40f38a2e204c28b881906d61cdc0798395983e16ba079c49f0a72145c7d3842106720ad417180f30ea22b940c980a7072a1ffc30986190bfe162c216857481e703cc19e85b30e6e374c153463987d20fac2844421893e14e428b881906d60ad4171831716261cdc4098fa7183e349c2cf833b0e9e0ce43a88ae503260e544cd40f38a2e204c19c849f0a720cf428b82e3062e0ad42d9881906d61cdc7d380f30c722b942108b2c8c7301040c983950ffd03ce19e8339093e14e428b82b504de0e6434c87bf0f821edc7d384390c26186407984310c722b942ff858a81e7167c2c98db112fa470c02280f31b9d1a6619d8fa70a72145c171831710320dac589869903262b943a7c0db054d1a6628b83391f4e120c34c8c3f0ad11a6628b881906d61cdca59426f80461bdc8b9826f045918e629c85170c720dac19e8421062e16cc39b8b2c8c731d9472f453985c62bb448083168a2f44ac0a8441d8242134400a433d867a1d3c29c849f05c60cf419f87db13be2bb420e87370672276488b86eb0ebe1d8c4ee85170b5e1a6431c85c113920f8c3ff8e210ec311fc8284639832618e40bf817b030604240aa8b150ba51a6619c849f05c6107419e8aed067e1f6c29c89d913be445c28b83270dd61de4a6d83928a2f1d8c0c98761056a1f6c4ef86990b3e145a34cc763014e064c08491631b6215a434c817f13062f0a3a7c74d225514e629c833d05c60cfc3ed89df06722bb41ee83e3139244ac2e0c76303260efc2b4453985c60cf419f85388163168c0118519021e262c058815321e514e63ed87fd13bd0cf620e82e3093e0ce418b833d02a21d7c3b1836b060214e49c78563811e213229cc193056a1cdca5984288a6f047c2e94519819e168c41442718322331406782712926061220ec41d02a2107489544b3899e162a20ec7370ebe1d8c3b0874d10263e9c153812d093e1bac15a82e3083a2bb419f834513ba146426d84b28a33064c7d382e30672145e4e78b69176a0f744e491d7085112ce48689d5222e14843f4959b2a6635ec1288508883b0ce418b833d0602064c1ca899b09b642c417a439587ba0f8c21491d710990b8e4f88395093e0b8c4f886eb056a14e420e84b30ef21f2c28c89ed0cda145c5ee45198a72107424f82e313e21bac15a84b30ef21f2c7a4877b15160a9a28bc41d093e0b8c4f886eb056a12cc3bc87cb0a2e146429b80610a723d2429583711f1227d457683390cda136c36785c119523a643718439041e064c852915513ca158c02d858a89670dc47c4849f05c627c457683390e9e330c259474f8ffa0dc457681910a7216d47c489f5138e0d2c3a7898b04ea023c6c188b70c4a1fea411c64f13151d3e24f82e313e21bac3a789ed09b630842e0474f883a14e42da83711f1227d44f889c70696353c0478d830ff605bc45b82830fda1ac4153865d0f1e28fa259c2b5085212cc3fd44db8cda2efa259c3a713ea271c927808f0fd627842ed94a923ae116c72f441d93e20b8c1b88f8915da1cdc4fa882309650b8e1b8912b05c60e5640989f685c70dc45768339072a127c15a89c70696291440c89f5011e27844368a47085210741fa94a909b60b8c090874e948f0dc44e3834b15da) (ReplayFast.packedGroup 6 0x12b22d2c3190b49058630d81610ca9169642e848d01921692299c1fb0a660bb21eac61707a92afe337879d1aea078455ec72f084a10c46064ab7940e40845304a9190de0242546c5dd0c6b18642a38fc90f922a442df939b1f7e2a32289c78d0c69042e289810a9563197c83b8aaf02da10d2557c65f17ee442c3e98aa18b1e1232270c6130c4a174c76484e08a0b14140d68af8952317ac9ad41318a8e04c20abc6d302ad2a0e30087f485c32a0c3d6866122160b8214bca91052e21c2170c5830fa60b04365855f05c24a4245dc549053a19ac45d858315f214120d9c6610e7a06ca098c55d02623ed2549d39b0a8a45a43e9848d128e0b2c1648318836706cc3424313904e0c4a548cc9b01a2074c77585989507306c5414a8f816610ca545ce4b097e02cc06e8432801b1804524400b801e002c006914b12192a162e5890c922f2d5448b4a838f5a0a72540ca2b0cc2289a53fca2d13b22f944d1420982de082253cca07124227c4ae482c320c2209c3e941ff8ce63912043c5bb091a021c46381fe834306840f34a7794d24b7c4ec8a070cc238ba538c7d316422be2018c5451d162a546e38030800715140014107820e1e22535ca2d14d2295c33087d314362be41708a948903114c24043cb8cde1e7439789190db2238416242f18cde4d1c685866f0eaa1fd41d383cb08b615cc04682f0916f4324521416d857e05b2401ca6b1b451f1e4018d3e851b0a1c2a58cd9116e2d7c21a8b09225a1a9c35492bf051a3f6c3e34a6b98c61f5a531d52914f90f261e485d30b16167c7634a599a9e2cf43bc83dd02f9294633b84c70e59293e2648015149b1f840919310948f04844cd85730ad6029c1af4a4582422d2a393c72704864e521e4cf7d0b150ac652283c9056129167fc8a3f807e0ac251aca5d13ee28345218a6f058602fa4edc6050a3f147c2b7499b885a005228fcf7d1035134e4d2847f09a6147c2c84983934a134c030851f184d24fe30a8619148524666ba879d076d159e264801486630b3c198920d01a6262c5a685670b1a2d92480c35f0add0e8e0e987ed074522de0b791668ee312044b0845b1a164b72178c6a3034e0bc21eac61b0919054e3b880451a1615bc0a987f4828f2cf42fe814716620f041ea87ff0ffa184c2c585d3099245c49648ea90655051e0a387fe914717f4422c41d1ff1051e59e85fd0fea184c2c585d3114622dc1958845028e2d2a422c5fd0ba6162c68a842d15c615ac2b9859f108a3e4c89d91711d52504245bc5fd1ff2051e0a38e72914717f42c584d12822330419548458bfa0f7442287ff0c26162c2e9817b25e639ca422c5fd14fa4e3c1f98415108a0d7c2b7897d12323e4c2e9851f002921162fe88710996162a414c063196a091a411c66d0dae11e48cd45b3a582164229cc15f183d145e337918089571c7c38d87810975100e11182250dee009a193c4c90e650c3e0e28ae1162d0a9e18187d50d46073e216881a81e700546ed858a81830eec2d790cf271e262c0918c6c81630c3c05884830182497c7d3849f0a2e0ad4079853906720a9c19386f705321ab471b87cb29f214ac3fd803b182e19bc0e791bf1a6a4b32153c0c124be3e9c18782a70ef202c4171c4830ff50a9e18780b10182497c7d3851705c6100c153831710320dac19d8b1301b5100e28b830f01e6127c20182f5236e3172201c0c124be0c3c28b881906d602c42418fa706760c5c58980f30a720374171849f06721a9c25586eb0b66455c6728fdf0c722da2196d1b70e59030628b830f13b60c3c29c82e30a2e02c44098fa701ba0cec31485e11af60302058c517102602c2191c0f9086a0c8c42f80c881630c3c19c849f0a7203cc28b80b1065a108417a881906d63e9c18b8b1305c6100c25586eb0b662fdc8ab8d8301de35ec2468fdf05491f862688d768f2f2e2422f84d115121f82398c36b1626044c30c915717ee3be46bd939b00d912ae15a84ab0f95100e40c836b0ef24c443c7808f0322033c426938f0e620614091861908051cc6309840289570ad47a487bd0e6212ac1128a8b1b3d108615a86df07eb3a24a128e35145d0cb628b830f0a72127c106832d104620641b58829108a487c3cb8d45019e0fd44388420908b127c28b838d065920a636f819121b5208e28b830f109a0c5c40c8395811e0daa196c30f0a2e276c18782f50a2e0834153831701e6127c19682930dd60cb414987e70bda25e4693432d8cca2cb2058c49f0a2e0ad4187831701e614e419c83270dee0a6435685191c6e1f2c25594f9103228d429d836b016246fc411820d065a0e52411cb9d0ac502c637b85df0a4a01140c980b08a33064428c4097951e025a3ecc67723761d7a3b0c4c9232d1d7e1209399271e173498e465b899e4e3a2dac5ef0bd60ee41c588a2890319b465844779abe1ac435781e5127d11b66af893f0d690abe15783bd04825332210c12303090cfe33984d10e590c3e89582e3067e11b44e4830f08420e9c24f80f30a720ce415a8477271e331490f898b104607bc81d8d9f178511de24f830f0dbe0ad4171833f08ee388421083a701e60ce43ca87cb0a56120469a842889030b8c19f84771c421f6c61f89de88ef0b8c19f846d13920c3c24f847707ea4e3c240912b0dbe346a2d7c6730f3e28fa23bc5af05c60cfc24f87db13be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x412a28ccd4f10e251042cc450181a24dec28c8bf30a01012e4ed8b311ff100361f888af05a64784825824300960032254c34b13410036091812113162a8c02286770e5a149c0064375932e0d2c4e6428987820b4c14483750031035e045835b1b36035a1e4c08b03e20d6c2a0814707ba457c3ea907924721de46a783c881af022c14f81ff06be2b140a383dd130a035c02f84a90ef2353c2a1456b8b3628fc7f544a98ce6200a056c2d307e2478468584630ae6112c00b408b815a0374045892114ae27c450383e30952004450d87ff0c32187c3128623042e506451684bf087e0d0c4df832314c2312c2ed86030c02158404685d88647197c6a89085064512a64f8808b140e0b0c05680b125da2764a7484a914d215ac51683631b9a1c9431288a28ad7022c10b44a9811602c4a7489f1140e0b0c05680f1145a373431284df1145105e9598dcc81cf12fc54c40d981b217f42cf851e811702b452b808b14d2198407380111fa24e9450d81a715f228b2073ca57011629a433089f1078202b405889d90576039c51690a3147a35ec45183630e4a53d44df436394ae248450d82e122161eb460d843f0bde2102073c9d914d2295c07385fd0fea1cdc1b184391ba50d8e2fe8e5f0ad608662338a3c81cf295c30c82bb0cc2248406e87fb0f021f4c2a5854f1af628f42d2859f035e31ca045ca57015a039c008836901160b447e88a1b145a2f340d3843f011a405c57c40e794ae02b4144870701ce03c410c40e793b227c451e8d4f0a962b546868b5f0d4e1dcc08340c190e2039a056c0ad1bfe03041b189f11346281c56b82c307c653a482c814709bd0d8e06080ad13e226fc50382c307c6111c6e694e926aa186453086730fae53c4268847f0522269425491a282230a4408840c1815a03041b189f114d226fc671888314c10dd62a385dd20ad0d8e060837d015a37fc3f183751242295c53489bf13b24a6c3d381b50bd1030605680c1082e117452b89f1137e28b44ec8363134511761e082d1037e180c30080450482478491984152895105e06082778e0e08665468a2c81832b7c4f889a31a5e28f4056827705221e4c00b40ad815a117439380c127ba1864a0c92c9082e312a060c72708ba0304056880114ae27c451689a30656281c1f183450c32188c10c8a610cbe29e2400c72727b9086610c88450f4221c2393c45d06ce02b416882b1179a53b454e83dd167a0a2222ec0ad150a117439393dd0c4a188c4008a2c8e4f11740568a8500321c9c3128623100302c452b89f114d227644d186610576026c3e9877321b22a82393ca850162295c4f88a6913b2268c15d880101362f9482c8c652a9a1fec12d87810afd1176056952d015a11747e680c102fa1c9c3098625145a2114451c0b1150a295c4f889d914c21dcc55748459dca3f3c3ecc4d109691c9e22e93dc8b8f096c2da445d8e0e02b400c8a8d0511039e25985d30246262a060c0ad066e0304073836705624f7430986190c3e28f414684178c06180405785d885630f441688ba7129e2f32073c0ad018202c407393dd0c4a187c4f88a3d0537506c26f8a0681cf02b407380c113b22a1419b80192a5a171c50d8a57134629acaa68950818302b4060952c843308643f040c1882e03043938367015a0cdc013845d05360ac4301860121ae01122ebca0113f62fac4fc445d8ce60864625845d0bad105e0be80c18e4e0d9c056802705a22f34a768a9d07ba105c3ec8219167a03023ecc29b29f208aa393c0ad0e4e54b23b6d40926751c9e05680e705120cdc9ee85c78c26171a2ebc4d10eda10da2e3c5910b2a10c47e784b489bf15dc6e68a9907c6184c54542b1851a184c9ee428d8b16174c218934a851306fc30186011546011412087d8837f0f0442240e781ce00640a9d3b7167902b60568153037e17f428f859b01b34f7492780d9281106fe0a9817d8c324f720a9c3c102a60d9c0458d5704ba0b446858a6311ba233c7008c4b024e4b240b8cb470b15054e05680b102fa054c2fe81bf13b227c451e89a3065602f44068d0f28fa1fec0e9845f0dca45120a9c48502a6353c59e89d9051a28f20a9c59b0b8e05c40a941bf8b3624120bec3c1114602c454283c1015a121413b8d4f167a1de414383dd0ff205f40df8ff90e6e04b433b828913b21f5c15882b914ae197c8c490772392268c26f8842856328e42a59400851319dc2398bfe84ef0f042cd8a59056102b6056821793e2281c06cc3e3028d02b605680170ce60a2406c83c10fae0ae456f80b10d4e1c1c4f889d91346416413b87731a9e041c3bc8b79030e085a06cc0d929d1150e2fe851e839f073c2b740d986be005c33983c115be353c59e85d70ef20f749a3817d037e4dbc2b5856f1ff225f41d0842d029a150c21580d9030a1c9a56fc3c111450a26056801707a20d9c62585db0bfa342c6a78b3d07ba1fe480692cc815b0a2405643c98bfa0f22056ca8514ae27c453489d91346286c8ef87ad0ee6051c1f18a07015a176c2fe8eb90c32123474f8e5d054902b653e87371a2a374c21c80ad0ae50a261b383d113e2051c1ee83e3140e09745c68b5d209e0a24a414ad9a672169a56bc9f114d2298467189be95ab27c44ec910914c12b3e72580b5094d2b0e2a38d1090bb030c856461b9b9a2ee430984ad8862162a098c1311d7e) (ReplayFast.packedGroup 6 0x556446e88cf0082049a056c00d002e0f4401c8b1d038a4a0447487d5286202345a58a2d0fea07fc351408b802e0f4401c87070eaa3e0c4b985db0116035c47b84a515121de4a0c408b8c6a28b200bc00d0072005c05680c9011629a425187fd0ff60f7419584d701a20d8428c8a608193035c99b87550cde035c4ff812502f102b60568017001a037401c80b101e2276451689f1057635ec3b980d90262176c47b87f11d7e3ae421a885f02de26fc0cc8485033e0cac30f80c900de3e54406419f9d72194c32a86910066140a0ccc039001a02b40788a2d13e2276415d80b11af6005c3b980dd01b204c42ed88f70fe23ae40b789bf086a217c20c824d1d7e248450d81990c3e032440681d50b4906664ec89f10576248473c8655053a027409c870282df24840e189611d7a298441392aa826327c46bd80dd14fa04c45a58eb9025a140c42d8654826327644f882bb124202c43f1837d078229f45a581930242056404687030b8e0bb2078c0b1002e003406e803901ae036650394e913e20f8c2bb8dcd0c4a12fca0c40d78eaa06fc47b8601028d02b600b800d007217f47a880ad1e420cac09740ad802e00e400680d90bfa29f46d28b4b0b3e291a00bc039002e28b430c85470bba02b453480d701e24cdc1e082d320ad03c625187fa81af17742a3861913b224844f88dcd1f92341c09840ad84ee005e006803913b2186400b821f033e02b406b812e815b087c4f88039033e29a4006804b0c32248497b87fb0ffe1e0c3c083eb086a02b451e885d0a96341c24a40ad9b4a114c30284d2802f00340258039002e02b40e6404b8b3e0862006c0390096508c0258039042e0034045d3370332022a006c0f1145a085c4d189d906962484025803906b600343d38a69094629fc63287fd0ff6096c195862324fe29848f68665140e300c1c08ea70a3503c610b89a313b20d2c0258039033e03c4976816f09462d1a10bc9a313b20d2c025830d0072186473e8b3d0ff64e6c516819f14d207342518781093a26fc2238a1b22da251a0ccc8af05a615040908123169629f447b85cd047a262c23789d0811722bc1698541024223845a590f1197611d2006c00d0cde1d541ad89ff03321bc476d81c311ee022a0ccc7550cde009c0cc8f83024b23dc30190ed085a1cb4a2e93d30a4e049425a419996620f4c20f832709922f2ca89822282f319bc66587551f062cc41e990ee82df17f448385d281e317f448388ae81af12740e6404b807227c44d18345009628b4a9680d71af603c44ec816f02f20a6a0b7c3d102fa151c2ee82d120ad03c61a28a691af628b449080390cf23164702877301e22a6426f92c881e3096c04d8e7d0fc616d45f78ebf1d7215843e68419086a102c45088e7092a232c1dc81992a7200cc3a5871e81af012c4f889a32a5a28b401c870701e227641e880d71f0626fc2ed863508ba05bc50393bd14c103c604d8c591c0a0e9c07841ff8bb61022025c03912e600e44f889a3068a067c10b83c103fe17f43fa804b1696184c0908a1d28fa1fec218866d0ef21b2407a86d083ff268c4f88345033e34bc0e68619147a19b43fd877929b6114c36c88d51305067e00b897313b24cdc56f86c505e105e61e882b105a210541cf94ed024246545a588f714f905be23f8823066e468a0a3c66f0ebe133c30740f19f06069c2ed84091f0d035e1e89281038a005c1ec80ae815b00e43b8876b237a3692045c1791f05005e3378755271a1dc400b404b8782174c52287f48073022c52b803906ba1e9c02583d10826182c55581a714d228b43308af9143603ec34492df0fa5012e045803906ba1e9c52b8921061a1f8c4ec804b137e4cdc223821f036a0f0484982b7065628f40c3939b0ffe393c5bc8947126645a43e686848097022c01c8a57061a07f402580ad028e0cac6cd8a77025e1b9457940ad83fa0c341b081468097022c01c835d0f4e295c056832b147a119c06b8a610cbe1f4c96f854b002e181c2fe800d0095035e1ae8a571242366c0ff8a07143604bc51680318ffe2a7c018853e815b07f44ec8a57061a03c414f909301a228b45308a0717e61eac32f88710b2a16642d1845f1af22fdc50d86f3035e2be201cc08b007202b431d92ab035252ea056c08b0a8600e64d18a571242022c3f189d9069600e44df9337088e06d44578f93015a29a494d92910e7610e449987d101ae28b42b987b1039a17f206bc34b10de0b82056c00d015a4bc201cca5701160c340fe835b0f4e00e453486610fa6051c6cd80d7065628f496f87ff0a9617f41ee851f22be2a6c1af414794d2295c9648a6125560734a08947d17ee0a0c0b788c1033e2cba06bc03914d2268c4ec834b011625341b183c9145900e6045835b0f4e268c4ec8a57051228f406b8a610cbe1f4c96f854b14c2295c32f93150696022c00b81470ad617f4598803908aa11822b5c54d0a9600342fe8a070fea14fc39b876681af022c1ad89a314ae07fc06b8a1b16a628b2144c9a313b20d2c52b892101160a7c530856b145a0a245038d511af22ac22b5c29f0ad6005a344ced706ad182e045841307a237245558aa31ff21a2477d81cb0cee010c399860b09a117a62f48727a44a2392344c3d1011637247fc8aa30d12180452886c58ef2353a2f4c6731df61b148dd4543a61a063c209454187e2)) (q (ReplayFast.packedGroup 6 0xf2400e89cd144e002450782190e0e204c519800d146227347ef8d83122a455c15288f311220acc04789fb003226cca478f4b04f2006c284816d0af23f2417487e518e10076006802f0162007448d8a5b13a60d2c4ce894b1156023c13590931401007601780b10012046c10f801d03420d2c04a9165011e2c442f6829b205625444fc9093132906860ff81a1004d0076006802f001202c408d834b043e269c0d0800d14ca197c50f834b134e249404a958d212606bc16c8a0b003a1f4a0d0c1f10b3a0fec91e411b801a1f6c4ee890d13be272c2f6843f159230a47e487cd13ae322c7f185610fd61d1475c813d119225142238d9513a900be0068009005e246c52d92d513a628547788a0122ca07cc3f587e70e0e204c1d383b30e6e256452e843b23063f2475c86350ac2293404d922d0a061dcc4f5402f9026003400481a104ee046c21f800b005e29ec532865f181629c43e88951155e17bc7e4427780120684017800d001206844928a7b143e47042ea827722161b7c14189f51af6000c2bb84df14160b6c06e82e11d7e3ae42d242e1801a24942ed85ef05c229b42cb80c085b700344fa82bb124a269cabf809b17ca06dc2da85608007003453d8d7b124a4ad40018a408507003415a86df01b236546cd93850505068600687db13ba24344ef89cb0bda307c21f8ac91f92057c3a287430fd61f343e8854915f2158475c813d128a0a9433589d5091a26ac8188d95138d0026006800903422734518821f00320aa604789fa8343002405881a113a6087c1a5899d063a09ac4098a5c84d7003451b87af14b50686409800901620f6410f8199069606841358a6713520a6c32f831d1db21f4a135c00901620f6410f8199069617b414d826b0a02267c484865f1f92459415487d3035e15647ef8c0b17ee15fa135c00907b202c410f8199053617b413582db22ca3f241d58745150d0b6e2f68a3905631514815429b8bda0b6c66a41a1801a0c3453d8a65134e197c18e92b5270a290454f87ff1c5e302c0cfd169128d066633a8514801300245138485001a28c44e68d8322ae24547ef82a511220acc41c829d011e27ec00c89b3291e3d2c00f805910660d82004c00d07b2002448d8a5b25aa3bc450091650fd607cc3f383a707661c1c409873712b2138c52e90af09ce460c02d8fc91d7228dc2b08a4d090e026c9168a530a0603bc4f5400987b21214004811b9026046c017cfdf03322c6401782b083331f3c3e8829a823700344928a7b14ca197c8858c0b02362abc3e991c90c4a425c7e485831c9e17bc14e411b801a29ec5fb87d1057a0aec0cf8413141627d43838577212606844d34009902600341ec8415163200240cc91651fbe00bc3e9841f090e25340f994a91d42155c08d402f8f9a198c017441f801a428c3e994490a8e1f9c0f9873704af1e3419f4199801a10540048b190d4e0f642428a7b0332121c392894d177a269c4fa957f0fa62f943b99059035e06dc2c784df091a16d475c4199801a29ec95a938514824e6c54f9169126d002658c83d9090a00240cc81fb890e14e20cccfdf22160aa40cc802f805e14ca004c00d1632270c837910b197a0ba45668c651d963b8404e8e271066002412b81fa882f00345058d9b13e910561ec8413090e067e00687d10f9e002c14d819f14d9104e006891705761f443e7829b14f64ad452084098ffe2a7c54943d9801a277460f800d13ba17b43ed89df1d721fac4e987450e72057c7e4890d0f76273c24389d51816251420c85a887a71d143a1910b03f509be15a837304dd0f462a486cb0ac10a6e88587d31fbe459414d43c98032087a1e0c6310ffe05ac68943638a9a0d8601b829d1172124c221923e864f1794135894a85e3048415bcae51499025615b80950cbe459458882a91fb615144a88a10812b28e448e8a170a8a10fc8b28ac9152a17d404a8a71106613da15bc00d270a287c8e08a650cbe29c2158d10b05510686006834b2216197c04d89250fa6441c160816d063223ac44088bd08d22e1c0c481a1203e313412f874885533f7c8b28fe3053a160c3e9829b85821b2c590868685130a240da90b315f2198c01781fa85131d147474283801a2ef47178a0a84ef003452d8a1f2382442c00689c320de42cc7478af91d9a3f9c274825f03f5099e3b984fb135908f63c68f8a84472a144a5411ba10a4d9486c811a84330034518815f144e2a0480f89b3207200644fd4217867e55a426889a483ff0ad436f8be0839b003453d8a5d138a4a6453741bf946627946718a2881e303c452e419fa9860b820cccfa5036a3b2a0bec6230f021fea0bcccf704cd05be30c87fb0f024e6c59e85dd0a8e47a44af8fb51f92341c03d84ec826327bc6e68a04824b187c6f6845f0b41043e20b89ea803b00742c78836801b206400640f78952275a075c09b17de17ac2f7855f1c0a06dc31f8021016a03aa078c9eb0d82280206cc35b06c2009c5ef40d782424c72006c151101e003453a40c986d2064c052810e811709a48dd867a807302cc7e540178c6e0aa2006c039001a005c1e8897301164c34325808d0ed22a0c056d1e91459022e01c800d002e022c05680c901ae4f74309832b15ae0da41e88c4f08fe2e54a7885990d2a03dc3fa830b038e23da06bc3692ab21da434c40c986d20f440be82d11fa2) (ReplayFast.packedGroup 6 0x22d42bc8f4b0832188c3fd8779067e1cdc1d68d1e833f111c00f8139033e0e54004831d0fce176c3f483b50766002c8ab82ef006e223446583b90d161a1421c87cf15a10ee60da81af1f760ee406bc25701821d4457283f30486035a1dcd49d137a19fc0be84ab097608dc3c18ae8872b00342238009003e04e44e1906f072a3d9c74787cf177a10e465e8257011a2b942ff8572872b003450589250e6e095c536873b12660d8450f8259801a249415d816d13ea224c84989a7003637e412c8f4a86c31b741b0419f803e04e435380090aa6067c7ef831d0fce1fa40a083950016455c14e82ef075223c444a89b5036a4a647a582790af20eb600d850887531fa43f381411fbe0a74159861f02da0ea4342875b05d90ea66108b69050e06bc47f8c1322d21a3a16ec2dd11fe1f4a1cac7e90fce05047ef800b072a26d40da905f15b6347a1cac7e90fce05047ef83950d161a0c0d782dd0f9a455c5b48c2122d224b4143868e872b050427282b30c3e22d4235419f801a111c00f81390d4e41bc52092b50ff64e6c3ff80bf1ece1f34330916916be041a05fc00d0ef2249439b833f14da1cec3c089330fa20aec0cf401f801a007c05f8a570dbe297452d82b504cd02fe006801f017e29ec53a840702be00346a28a7a86c319d437d40bf817e04e47ef8113011e007c1b08921140e366c2f0861922ae27c49cd82a523be3ae42464361856a1b7c13342db8e6e0fd40af42679a9e2cf43fc8d450bc21cdc19e425b8a9618a487b8b5f22d24e6c08340bf801a29cc00f819913ea04e415d86df0d4e353c3bc80bf29b6290205fc6190d5602fc144407b8cea2bba00fc139003e297403d813d801a351452d407b801a296c0af86730e6e295c3c6872d0972044c383891b0d4e178430c8d4f1df22cf42e1939b12b2059c2968106803f003409c800900f629ec6a2800d14f6271494c8a6f0ce629d43c687370e5a12e482f8fdf124e044c152883705de225414e81b50aa63d2c09e8a21003e121c02c8a431066020a09ed05f1fbe044c1c588690566023c0da801b02da000465e82e90d2e1f9482d407b84b63514006825b027229cc4e1906f1ece1a2c3e687cf177a198421c8cbd1fd2099c006808d138604f403d4267801a139426c843d0b7e287c3148487148104f600686a700120ea4505861908c627d48ef88210f9101ee006813d124a0bbc4528daf077100ce01984e709d21374343914b0f9a198c82d85c510ce01ec24a425b82721a9c004855304b6002c16d87450e86044c13382a506c226b48ef848d0bc23ae21b0c74502261d0c177889505420acc45a8885054a1ce40da82990406439c8ef81d50fca123434b862b0f910b6e006800b0d4e41bc4fa82bb23be111c49986190e76139c2748e7f0f91096e18681390d4e002c12d81130e721d143a1808f05de22b447c8619167a15e45b14299836a09e4150820303d600043318df915f9096e186825b088e1864110c2211679096e006906f00161cdc2748447141624cc30c8d4f167a1f44160939b0ef2096c5368673023a1cb4263941e84b718640be870b0df904e616d829913be04e44ec86df03fa0ad400689d9138e274c48689dd0d4e0d843f387e90bb605042f88d7b072a093412d8b931d5a1a144e489d70f9e1e34a129031067e011441f8121143a0f741d5c729263904e64ec800d13ba04e415b87e6872b0a94464888105860f8c4b5903105fa07a209cc00d05b60ad436f8299138e277c4e9890d13ba1cdc0af8743145e14ac13186190fd6373432b813910550b6e00682db13b2274c4d58299138e277c48689dd0d4e0d843f387e90bb60e9c0a08447139217c46bd88c904b606cc13c89d7107e1e341ee833f15ca048481a8a1c86c300344ec89dd063b1cdc12b815e85c30f8c8308b9885b700344ee82db04c61f9a16dc00d13a6277c48689dd0e860adc3f5844710560b6630c8ce4856f003413142b18486030214cc9d9053206660cc81a0853300344ec89d3121a27744d5844721ba455c16983f105321f9c3f48d450be60e9c464839f0366048415b89d6853300344ee873702be19cc3c6833f023a098c644922c8513152c85490f722d218bc143810685071b948ee4277a12626720f8c5470ccd00260f88009145909be0478a0683e300340f8800913b21e8c4908219a3d2026c4a541f1801a002453940eb801a0dba00ec00d14e50026004801d1a4e0864058402f801a0e5200ec813001a0024693801d06ca0dac2f68317052600bc17a8c8115920f4c13b402f801a0024693801d07320dac2f68317052603ac1b8802f03e2085e64b842083e300340f9836a812b429419d402f801a349c1b5836507320a4c1c88289012a00bc2a3878d042d03ae006836506d60c5c852833b03423cb41c8814321a621348498300803b0024693800d003a0bd4242836b0bda0c5c14981f107221bdc15a821906e203ac180829904de008c35683731c6e1f2c8b994f9237e14ac6c692cc81d70a4c04d80eb04ef00341b585ed0fd60ecc8b2829321b20f4210cc219062d09ae559922c843300341b585ed0fd602541d6909d109907c632f85ed1eb606d456687d1057e0b048b286cb0ab5046e241900f06750256006853906d500be00682bb06d617b4158833a803b00341b585ed047a07ca004c00d003a2734518808f13f6))) (q (q (ReplayFast.packedGroup 6 0x4ac451c8ce522ae3f7c9cd80210fa233947ef9157053a23fc0d782e90f9a0bbc47c939b06c60ea475685790fca19f2010d1690d71007e006800b0012154c4ee8a6514f6197c83b8c0b003e00cc2bb819f0fa247240e6837d004201744fa9061079a102c02b8f011196223411b80ed05e2154403f808505d60c841d383dd0742090c2688871096903b60068a7b14da4c7c604405d801a03e45324021801a1f448e481fd1816197c83b8d5b0c322cf402e90971af605ac4fa835b2126214c4d381d301da3a7c7278659170e122c01041cd801a29940cf87d12392302c32f9077141635e41e6805710d222340e689f5275225ac72590b1167a080e0f1852e839b0034532865f20ee302c6bc8057111a0f340cf87d1239215dc0fe8553061a06dc383805d1e021bcc11c845f18ea15444d3807f011202147e380e9071e0e9c0c383dd276506de0068a6520ee10d458f840b119629b498f8d5b0f721fb20cfc00d14ca197c71787d314160aec4fa80f986b63a4c4298b5b03a6034c8bf898b0ef24c7c06dc64508724d345444033801a29ec605865f20ee2494520930316d229b4019854b0a9a036c50582f101fa27d468680f902d336a45c340fd861a257c2ed8567283d036e0068c0b0cbe41dc4928d790a7e0c640d78af70d0e139c06d40338cbe1f4c7ed82c101f9007e0068a7b00162994605865f13ba24940048553138641bc7b3844725d636dc39b84e712661f4415d82bf058227d407e8033003e0bc4a0f85fb149d007e006892509ce24cc00f8c3481fb003453d8925148203f48b485ba8233046409cc3b1218504665c9865f20ee41744a2851b0c590176006865f124a102c21a88ef02da1f4c8e48697035e017457b40db801a2494205843511de05b48e4874881af1f44165916909d900f653390df13ee423c15d81dd158e31840b582e9040600f43be88b0806700345368a6518e21cec49282591869007e0068a0b124a096401989328017002c00f881314ad02fe3398c0d27a2074c6f584228017036c05f801f0fb6497c0478fdf0226204c0058a070bc235140f987370e86433c6ba829d0612366c25c88630c2637ac4f885c302d228f40b080d681b702fc00f87db24be023c7ef81130016204c4df8a072532417c2f08d4514d20a743f587370ce61e7443183a71aea433c08e830909722e0c3098deb291a170c51e815b01af3c2408c40bf801a421c00f40a193fa366c4f3405187c62cec3ff401f801a04e4004801f00a229ec53a8a5d124e02840478fdf1b06283405f86df080e4f9c53789f70cc2148475682bb0fa60a740d381af044e124c0e98085101902fe53a819b039902860068051124e297453a8a7b027200242a984850142101c9f3807b02be29bc4fb8a430fd2198415d83b3076a1f4c67685f106c502860068051124e297453a8a7b003e04e40048553138a06d47ef8d8320be0acc45a831d1a3d0146006801f0272002402880a11236296c52b86df056a06644f580bf00f60b6c3f4903907660ed450087e71af61dcc2ed85f101ae0a942228a54817f003452b819913d6296c48d86a7146e4acc610831d0fd2343406d8ce507661f9c5b48773020e17c431c85111fe50286028801f0272028405f819f036e2484353808f1fbe455c6c187e7140e0a942ed8d9b13e235ec3b98445107e29a41ee80c10f42090c81d41b7833e248439b815f0e8a1d0c14f89f1057635bc14e8d7b0ee60cfc20c87790c461fea0cfc921065628f4610808f19ca3f7c8ab8a070ffe4e6c14e8d9b13e2343431c84190a22343a05fc0090dbe0ad405f807b05b6066436f8fdf22ae360c0cf82bb1af61dcc58c829d0832188c3fd877929b5067e3f385db1b06455c7ef808f121e34f414e80d7110e23144f7930b0cc23ab40be95390e3206bc2558783046d02fe0cc8a85011e3f7c18e87e70fd2176c1da9157053a0a9405f8d7b0ee6142420c84450c462dbc3fd83dd0a223fcc4fe8a3b04ae1d445728a1d02420eaa05fc3a913cd02860068139003e01440fe800914e606644fa80a1017e01ec50f800d0ee635ec353819f141606dc12b80d70bfe2b920dbc00d177a29b434286830f5a05f40d7843d091a222446382370955067e1f1896b16de0bf455340bf801a007c028813914e602840cc89f5017e00343b98d7b0e6e15dc15d8a730dbe24940fe86a7033e095c536873b02fa24cc02b81a7035e221411381e903de20344388eaa833f1dcc54c83e316de20fc25f84190f5a1cec601829c817f0d8400440a1801a04e40cc89f505760ad436f800914824ad46e68a0b1a1a1dcc05080bf0337095c09dcae50bfe107205fc00d124a2ef453686850fa605f40d7854d09d9028600687fb0ef22da44928737017e095c3e5833d036e29b429584e91062196409d829c80a3002400f8139033e26e42238a01001a296c52b831d1236154c3f385db0be217cc3f483b305de2254050807b142a035c52a839500a2477c0cd82a113d60b9c6fc8276872b003452d87e907661f9c2f985f1123605f413282810e3a1d5a0cdd09723be1b8413b89ea8143246c1c5885905de225414e8a3725664e6c150839511fe15340d5819b01423d2c0728b791bf2210a1cad16916be1d5a0cfc00d003e04e435380090aa6067c5398921137e06d494c8fdf22ae360c13c8a69053a0bbc15988f1112a) (ReplayFast.packedGroup 6 0x1cdc106831d0ce61e342f0854b07731cb425c85be80bb3cb46e6844703320dc2029c31712860bd4029805d075a0ed69818376875b1f9c6a285db006501764a187430e8a08345898d83053a01741b880ef17ee343420c405d9b060fc4016c73900ba00b202dc05b01d50ea64188d91083104766bd82810ff61ff4311893481eb0b4c8d583f92b09017630c8bf72736017202dc0010526002402d82f501ea08341bb811d00020a4c18b8943001233b46a285db1d5a069c0da83910dbe01ec11381ef10e2174c2c58123252504760008317128640e442640f580020024149805b05ea250c1d680591a8a250c2f0878d090e19cc39b83a9023a322491680f524710eb600080528757158c4a143a9856a1b7c16d400d801a1eca1cfc00d0b710e5600687c280cb00340324101801a04021b7c00d0de90dae00685c886c700349b940a3801a028a039c00d00e50d8600686e6864300342204309801a470217ec00d27090ba6006930e85bb003490742c1801a377a15fc00d17790a66006958c850f0034ae74277801a3a82131c00d1ba9096600692b484830034a34423b801a4baa11bc00d263d07a6006944883cf0034a0e41e5801a4ea20e8c00d284d06ee00683da835f00344bf419f801a3fea0b6c00d1945059e0068a6c82b7003453240f9801a29ea06fc00d0c21036e00687748107003452d405b801a3cb41b586a700b608341bb803b1a8a197c67685db1ab2184c2c584b90e31016e006831706d6014c02c805b1a89017630c87ff0e861d1401b801f119612340b3826280b700341b587370bc23cb435387eb074e1cc41b883f105a6424c916839d1a72090c9d981f7246a4c44402898a80b300b4178938f0c660172029c00d062e158c1b5401f8e8a2272000c001003e295a024c59b15721f1c56989411739007e409801e80670bc4016865b0029007e006800114b629740058a5313a6246c004801f256628dc61092bf0ef6023c50087ff07ba00b42a581d0805b0734178931d0482011426885ff0029007e006800114b629740058a5313a6246c6c1801f1a8a3be46ad895909c6016a00fc00d0002297452d800b13a6023c50080090aee00b4178802b003e19740cf80f8805b003452d8a5d29a629540af87fb0c4a0e52015c1cd05e2507a00fc00d0002296c0058a5313a600242a989eb2b6621240068a5b0fa62fdc0779061079a3c0424688791b061d5c2f887e709c6007c0dd8b9700fe154200fd3590ca500060058001003e204c530401f801a007c539800b003e2c44000925f11a21c1c3ed925f0226197c43f808f0bc2455c6a2936d0fd60acc1778083074e223451e802b15aa27c43e88697035e078c6af831b034a0a1c11d402b85a62fb43bc94cb16ee45fa00fc813000300341b7800d0016002400f802d0cbe2c4443f8033011e01245068d8322ae0a740298a430002377c34287e9035e0b72000c29d0566197c2a981e90a960d8c47f82f1039a0004a0f802b13ed014e8ab8d83011e283432f887f1622037c0298059138a04ec4fb83f105a6036c5ed8a6f03a61dfc8bf413b9afa07944b440598cbe06d486f4053801a197c43f8d8322ae00dc46582ef11f222b444682b3116a0a74047855300a6377c5378dd90d0a351422181af100e2c9a029c65f0fa6215c50685530e0e08ec02c89c501b627dc02983ef06360c840f180850929014e383815b00a64c443c58d5f0d2e04ec3cb40dba356034c98880da81bf2c440b682b28093023c32f887f00162c44004855320ba41dc6058d83150e0acc177803707160a7431290971af6215c58f8b09111a232c3fd87ff1ab208ec3bc816b02ce037c2bb823700b201241318f0104b2079c0af8b8723123adc23442638bc212f42e142598ffe0f7417881cd23ae0e7c3ea80f8809328144f08049135d01663e88cbd00b22ab2024c35b097a01242f085c2809319dc15a84d1197e012439a8de91b8a558211bc00b1622197c43f905d1b060acc0f4c16d0fa507362fd8751149d03f62f080ca81bf35643ff895f0cb217844258d131476279c4fe82f101f9036e06f80db131501660da909500b2124a019c01f005a002c58889df02ba00cc65385f3139207cc16c82f109d6067e26881878c2612d20aec65f20ee417443f8e21139e339454380ed806e425c1e094a281d30bc41cf8e65271e21c402ec4cf096900ce4ef865f10fe2a1c3128d790ff62724a6b800d20ba2a1c4648d7b0fd6271c2ed826301820bc46df402d803e002c53380090aa6002c4ea803300ba24748ab8fdf1b060acc45a829d10c60a94479889111020e2c0478a030aee00b44dd80ed02ba1dcc4f683f12126267c8d580b30aa201fc7e380e9074e061c9d9415d9fbe24748ab8d830716023c15288f3053a218c0768f01118a221c3e6823702ba15e439c84aa82bb3f7c48e91571b060e2c04782a511e60a7443180ed1e02220444882b3116a00b40f488a90fa2111441f83ed063e02142a840ed8c32353c8bb854f0bc24e6c3c4850d26620572016c7cd036a4a6414c8f4b203e439c13c8579257a00b202ec0090aa6002c4ea8033123a023c8ab8d831fbe280c15282b311e6017407687d30cba33dc33082f10af203e43098623096a327c2648773283e27b207cc7fb0ef2134439a84b5048621c2076c91d02d9017630c91770bc215e43e44033923a)) (q (ReplayFast.packedGroup 6 0x2d2439b8fc90fd63ae419e83a70c2606ac0e1827d13ae271c4ea8665216209fe18987ec84fb307c2f687eb04be3ae47e48b4922ca104c13586650ef642c40108033128e231413f8c0884d72d242f6895913de139c8c180ef0ac2026c28141c387e2424c13541ab85e21f62095c9cd0f823cba05dc9fb1dfa1eec4fe407f800e01fc05d890d139a3cbc4ea89c913ae17b460f84eb0d7e1cfc3118ca7023b146c85840bb83fa02ec047815b02ce08dc3328d791aa22a640db40bb83ce3bf44888a03140a3f2401082650c46082203fc0530e9a19bc37588df0d3a070ca094007800e014c18b80bb088e213417a8f2d00fe0cec24181c9076901fe42682f507860ddc4268943062e2c4c029807f12dd02ee17a8f2d01760cec1fa83b481770eac17a8b1312860e841b883f506ee01fe5fb8d7b075200ce6c1852107b500866c1811c800f01fc02980070042299c07c892713be290c4e293351b0600cc537852124f609f4510812b08ca201ca1481d3017610641ed40bb88ca188405d8d13135202cc4284033924e19bc3a6928514424324349802b13ed0086003807f088e014c01e80210066080a010c07f088e001c1638053007a00cc9bf8021139e445c610402180422fdc0a38363158216ac6bd8c430c4e28ea010cd83123a4ac450b8a3914be26ec9cd8e5b1ef2099414e82a50042425c0b588ff112219642c381ab09163d2a1b1c1471582247c50c8a3b08ca0f0430f8681018d051e4de9303136900ce3a68363006607340a385ff00890b1e029807f04fb1ba422c86711cad00f6a048911140627f44d787fb0ffe4e6c5cd91a90cde1d3494289f907821a4c4a3400780fe111c00389df13aa27241e189d7222e0fac3329454800f15dc03f855300a609f453380f9124e271499a82c71442360c20a8a6f0cca201c93d83eb211e27dc01e82bb035604cc7248085000d105607c8d83124e19e4383866f00b2351477c8ccb12b2423c27184e71cb602cc74e848f0c2626a422f859f0b2509f603f844704fa08ec0ad8f8117ee0f0c192c16719c6082213ec05304fa0f0c1f583250b961cdc6c184130fd21f9c5fb8415076617c46bd80ef00d90c96029827d07d60f0c6c185cb08262fdc20a8d7b01de0c9420c87a5058a0ecc0d388b1053a148480c89bc864b0c94029441593de2b044d644139b06297c4f6811d9ef2148408e829c87d747b402942218c32178411043c380b2014c1b1c61903931d3433787fb0ef256b40e482c4858f1164374859b0c7a1074925427d9222280c4d78d8315822fdc502866f0e9a4a144fc827913c207746bd80ef0362123415288b10a6217c44b382c684f3280c5608a050e9a19bc162830d034e09e413e835989a2544a13ec5e112be2cf2101c15b04b235640b3407f80a61bac15a807f13be080c4e78c210ef2445c337874d250a0a2a101c07f13aa3cbc4ef82b500a61bac1ac89c704ce2fdc0778d7b00ae102c1e6888d119621a4101837d00b2275c88b86650fda148425d8c090e321d0413e4203938e275479789c91f9a4df41f1896b1c961c1c7b082028473078c11c43599e5e243402986eb074227246538bf71af23544246820505d70d644eb42058d7e148415241f98dd61164579859b249901fe15a80530dd607e407c815b00fe09646ac87fb02ce1de4337874d11be1f2c94284390a563d941b1848e80ff07e40ad80f916c20ad402986eb040a3e4415d83c307c60fac1f484151eca0fd40b382370cca05f46a786b10fa611dc02b840b00fe22344658c0905d6094413e43c38786116485887fd02ce1de433783ed8e9a0a2a1e1c8df2162059a102c3a11dfa114c186815b0dd607f446f81670cca35e46a881b683f3014c229843f0786081402983ed056a1bac46f812b0826107a095c5cb14ce29bc5108a4313ee1994232812b057654cc40386b30a9a078c48181f9063212bc689441386e61bac46f83ed26fe0f74209443f80a6114c21f41339a8a17840b08132888704842ff899a887f014c1e186eb087e27dc33884418d361a8439b8763034e35142ff8eff172d10fe02986eb083a0f0c1f683f5056a107e338841e884717fc2fd8044883f014c34d86a10e6e069c3f385db0ae602347c98b9705da27b44f782b904ce1dec4c3441d8b3e19c46d8957a840b014c1e186eb03fa121422c852511be10542e5841d14ce26a45378a4313ee33bc33280bd18020aec18f87d303c61534102441d80a61bac15a82670ce211643758b750d421f5c3b181a7057217fc4a982ec882b1bac50443ed811e0fd467e8911140628344f08a0523521fec5fb8d6f0a4218941d483db9ef20a721e1c2b500a61bac04783db07e20e841fa835b082a116438981c307864cf41f68a6f14861c3c3388b7524ce1d8c090941e882b0d6c1d0835f08a649321adc3f106b61bac209c5c112f10fd6375835887430b4c1f8835b0dd6424c7498b3312f2211c3b183bf276634e41d043ed85a60c343ff939b12be099c2ed890710210f6e18686eb011e280c5068bf704120d645024209a162356410487ec87b30fc463b405380020544409805287a73f7c8ab8d8305490f4654d915e80a7014c075405b82da3792029c00100b60cec2418f2d05260024029805d109a250c1499157062e002419d83c9075a0ddc3d68b131b060a7408e837103324a641c843c99286) (ReplayFast.packedGroup 6 0x286434989bc83d319942f085211df22a140898253054a279c4da88a9057654cc0b083ef158d07662388d84835f185438741a185522732092c40521a1048683e894281971f9c3f583b11aa20762050c6d3095a1b3a02ac1ef2b01014e5608a0480431d34337951511bd005e0478a0313f227f48d48bab1409001e0108017000e014c02a80a10195015600b80551a4e0084796894300a6001c36982b501961d3415740cb8196250a081c9430bc20e9202ac0170042014c003894300aa02840654055893a250c15a8055019708346a24021802e008400389431a4e014c09083c2802f005c07c80cb0c32014c00386d30cda1fec3bc81031eda351c86341038da6536a065c0171e5e03e45b08053000e1b4c33680211eea032c22380a10f6a059c7b6825905fa06bc54f8b69273645a421a89471a0e030c24a40cb9eea03e45b086d30cda0ad409081670196105c77e877301b23db417e81af0aea341c3ef40d9986e21c410e40cb9eea19b46bc80cb024a3db2065c4df01b23e42010c01701f2001c0298021088e040c77e402180a6127464386d30cda1b8c0d085ff1f2200847b68bb5148e3bf2010cbbf186e21c429b898a802f001c35380cb002e08ec51989270432277a00bc053000e005c13580a101961b4c33687b5004228cc17489df14de3b642ae87eb0fce1cfc16f825f0cd21f4a010c0210f822732010c26500a607a4542827d1f920082132ca2b0f7628ea010c021249e099213ed4a9004251820f4c6d30cda0b4c1f881e90fd60e9c916839d024656f490f898b04db11f43cc41e98bda51840f489151842187c5b4877905021e640b58d6284d7032c00b844700a6001c369866d0d4e4cd405d823b0f69032e00b8053000e032c0818d450e6e339a11dc5e10c3221b43fd939b1f923ae4248810704ca13aa081c49d0206339c3b185ff148d032e0298007002e0284223849d0da64cd44d790dd122227e46c180cb140a0c342908f7904420a944488103281227f43bb82650ffe4e6c0e9909702d63e6c41d865882071b4c33687b481433a544708e96802f014c00386d30cda005c0508a3305d2277c2038c8f0fd61f9c8b283b31cce29bc50687370e7e366c32789f70476040c73e82228477249c76c8a431822341c496410391b20872050c053056a1b4c33682670242040c1be8d9b00322a142f68c1f0f761cdc327833d0c26087451d80a10042273a10ecbbf271e262c09184b50ba61b6c27780de820708744e689c90f76329c4e780d90205087658d808f019602ec06cc2ab01b104863c6874d067d005e15a8053000e1b4c3368c87093a1b8c0d0801713be27dc0478a0d0242081e6a2873712f10486369866d0886110200bc12d00a61274369866d04ce17fc02a81030242287452385d30862005a081ca85019627244e389d71af22a6435f85210dd9032e04789e10042281202ac6d30cda1e341f6400780a6001c02a8447040e3cb46938943078621343a6866f128617b417a80cb043a040c190421d8a8e18643fd87790771040e10e810281970c3413f8547019508760d582ad10e1081e02a800700a619e41038a67146603e449382e913be271499a91650fce1fac12f8e67056229bc2908e4924f6258c15285830a6a224493c4207800e0154223820700a6087411d8f2f02b63e045fb832517ee2d84383874d058e2a347c882f1057607748ef9031101a1064246840b079a1f8444788c310c21de47cd893b1e661fec35a826d0b1e12249fb84e0843b001c02a8447040e014c33c85ed183e2d24173821d13aa26ac2758ac10c2618640d589d6843b17b43f5825f0f762d2433c8d830562087451c8a5f1376104c8498963133e026c2858c32843b17b43f58e671b06097c75c8fc90cf20f6c13e821d04d50f6e6c185ed0fd6097c75c87bb16920c341f5855b0ac20f6c8498fa5158228ea1f5c67909ce08244ac43db81361284560898c85cf17b43f58c1f04be3ae47e48b49088e26bca1f89c91582360c4ac84e72306156c2b087cd01360b9c86f8502840f014c4e68f75122a28a44fd89b31b062b045fb8a2b07b62794a0580ef23be06c44068419053a22c443585f1040e1f9c8c180e303190f6e186822104fd0f0e1068c1e8643120c3fd83158ef21f82157c619046717b419e4103835618cc4388c17271e1e44324407f8e9a0ad44a185ed0dd60abc241833c80ab001c029867900fe299c51980f9124e0ba44ef8ef11d7e28348b283210fd6097c1d38e67056229bc33289630206392445388c50b0607c476c81c313ee078c18d880d02d60fbc02a877f04650ac6383895909c6139c329855b0c26151c0d542a985523dd213fc74d056101fe003827f00fe00641be82b500a61bac33c83c3062a080c3dd826704fa273a18ac9170e0e1d3454683db02b63db412c81af1f222da49cd831512610f6e2f6836306790f0e003807f003209fc1be8053061a0b1c10185ed0f763ae451c820914750b1e383874d151a0ac63f082f10ef2507c3fd84c9030d09fe03f800704fe0062157c74d055e19bc07a81c3237620a48eb427f856a014c3758679058e2d840ad8bf70562059c3328d591ab642c431283ab04fe3e421d5c0f5038619c48eb84cb08f6114421b42b18e0e19bc3a68a8d05620d8e30981aa85631fec19e87790bb60ac439742c786fa0ad41338c1f0bda)))) (q (q (q (ReplayFast.packedGroup 6 0x3db415e86150a961f4c3f9865f1eca020c19480671ee900ae003826e80470ff492f8373000e0344849925109ae49046f5924923fe10ac0c881850b9e00242188d61025225b40828041042609c200bc0eb000f204c0118007002e02c40cc85a7062e0d1c180802b005e213435b879504d900be0118007002e02c40cc831702863cb2015c0231e5a001c00b80b10332169c18b83470602250c186800905260e5c0da805d109a424c19d83c9075a3ab41bb4023802e001c0588199043e1f6c00380170162066410f8f2f0b4e0d3456c84471392277c35b87950cea11f43cc800913a621b40cd84cb063a2b74a4e4017902600bc00380b1002e250c18b8f2d067600ac18083470722008c0198d2701363072019c2f51e5a250c047884d07ea0ddc106803b0fd2566c1d392f880470c5c00382f5016200244a1808f109a008c1da402b805600bc00b848306760bd47968317000e02c4019836500b2111c40b884d0392314c693405985ea205c06e894307ea349c2f68c3b00fe2da4779809d109a0f9c1f28070806700ac017801709063cb4491802d8dd222fa015c0dd005e005c19d82f51e5a0c5c589894300120a4c0168365102e00cc00380b1061a0d440fe8447109a4324015403387a6226a016c33b0526197c0048f2d062e250c00380b100b2111c426802300e62cb2011c30d0056152c07e4017805e001c19c8017121a277c4ea8e21139e008c4e9802d15b2263c15a86eb0066009c4e5822b08ca0f0468981d30ffe02dc359939b116500ce003802f002e275401689df0046274c56c86eb139e029c22c88df0065029e4e78f2f0f760dd2016c9cf1c42277c00380b1061a037401680a7139500b64ef802313a6149409540239e5e24340ae4017805e001c058830d069600b400b89991352267c30f8023014e2652011c007004600ce98180f68047187c003834b1ed2087c37582b50cde1d34942823306e9005e0168007043e0d2c01780b10242008c0668123043e0d2c186801705a60fc400c803304b23db40ad8f6505fa2f9a019c0330f5e28e2019c5ed037650f448b87eb045e0b9461d855d0ac228ec50894d90f9a10ec019872117ee362a066c02f000e02c41a5821f005a048401183930672033407a8007067202c410f802d004600bc1a58121072603341868125020503363a6866f0dd60ad41f8828b262203340c8923d021a083c34e4125805a001c058802f0696087c09081248047001c058802f0696087c01681210386008c091c0f914ce28cc76c81d914dd008e003802f005a070c1018007043e02c42e8802d0bbe00bc0e1824700460d2c09086eb03420b4c1f8801903760e74aaa91d70246387a0d0c02f0342023c50141a1800e06840478a0525ae076614d8e488387087c37588be8377245c10c4125811e02ea090c30d06b614941fa801701eb03e40478a0c802f005c081402d800e087c1a5802f0162002407a8059133226a47b4899f1212267430f865f0ffe2cb41ee839519ca00b40af40f581ea297407c8a671442290c32f808f21922cb4506802b058103d61a5830d020603d4967815f19ee2cb2081c2591eda056c0538f6481eb1c1c04780f5140628e450b8289005503d618680c7044200aa063c9fd281227e4053c3c1018d016637b8af2805f001c0588059062e029c07a8301068e0e4401781030742006404d81208207016405380f5020600be00380b1062e0c041a38391075600bc2db40f5814e016418b8007016203d44a190931e06213207ac3391e5a424c0dd884d0502050a053c0591e5a0c5c00380b1067200240538301068e0e440e1810305a603d442981250746076c1bb41c3862e001c18083470722250c058808f109a03d40e186330996475c2fd858a814f3cb419c80d11cd2167c63a852303b2190402f8177030604247908e55066a38f48b080a705a607f4218839f0746010c4be919706ed0766734887103770344849828f10990166003805903762b6437582b503b207b44ef82671e5d07b600381bb04fd07660038339016201640dd8ad90dd60aac4ef89d503f2076401383372b2221c42c8859501a64c8a0ecc00701622b641d58339056a1bac238826b0ce2034c156844d03b2132c912898b03da225c34d82490f6e0a8a156c0d30e9a4c443f0426b84d621c42cc41f9800e2b6415a86eb01620ce40fc80270456074c3f682ea8557001c058805903762b641d58395000d06ee02c800701620ce4068909304d606ec4ef8f2f21ba1bac15a8267050106ee00380b12126034413581bb00b20ce410f8281055603e40ad8f751a9e1dec54642ab800e02c4186808f05530884506428181a221c42cc828108f64892140c0d110e2166421882b50dd638f423d858b1316491420d827080b30164140890d13be3cbc15b89488503001c00481bb04ff2b640588339069626a44cf839505a6049407a885303a61fb44d081db8cee4c442668df1077e070a02cc009000e02c418681db121a277c4e98f2f2842275443f8bf704fa2724104805913ad09f66538d79150d076e00481bb000e0d2c4ce8f69133e197c596839500b2057a0ddc0070162034473490931e4231d4291922503b609ac43886ef13160e7c15a81bb198909ae0588bf3051e087c4e441558dd2166c31e84591ea6055425b853b073d001e4098006843b297c48f8a3b13de) (ReplayFast.packedGroup 6 0x4b5460f84eb03e61cdc30c8a570fc24c443c7839a803f00ac00f8b11007615dc04e8a67146628344e282e91eb6197c7f18ca7071622ec42c8dc70fa615742ad82cb1522027a00fc001059e0fe401d8b110162299c51980eb141a297417482b5194e30a432f87e703e621fc39b801f11e60334072854723d2252c6e38a910ab50396000829710e216442cc833701a61bdc988827a819b197c22f84710d5e06245108bd10f1502c6000803b008e2c4404e8a53144e4b546a88c1f194e35e45fb87eb091a0e9c1d782a509ce3e7c2b0409d8076011c5888b93005e28a460f85ed22ae329c614873702be2a3475c851b062a1ff2023c02b140627ec0f38a011816307c5fb87eb19da01e47e48418807715dc01d80a7008e2c44036809d1406278450689af14023efc7ad8d7b05b22512036cb11016201b453389f7115627146e5865f0586455c6538f5b18c22b1c15280b78a2220f2036cb1100da294c4dc93bd13d501b65c9802f13da01a48ab8ca71af20b0c818862300d902c65888a071406278450689af14022e840ee8f5b1af62fdc8bf89450ef204b457287e0814f2d840ad8efd01f23e440f282c30ffa2dbc6bc896b168212fa023c03b012e011c04ec09d14ba1b044f5409d96222c941d783b1013a299c4fb865f0586455c8bb813b0fa60acc177869711f2091204ec1190c3201a2044c5fb1f85011e000836703fa00ec2bb8089000b2c440af8cf703e6001497f8a5c800b00ac3f483af0762154c023868528ea0ae435e829d0fa60014427408980562c440fe85530e0e027453389f701d622ac32f82c322ae329c43f87d307160acc177829d1e0221ec44681b915ee1cdc047884f074e02249ff409d8e0e2c4404e8a5313d635445fb8d79058625ac72583e3091a078c7b08865111214ba04ec707172602741d886770fae0ae4017806913da455c6bc86232062327a04ecb930fd61fa42748ca704fa0bbc03489ed11f2188c16190310f122a6204dc001015249a42ff85fb0bb1025e5038a03122227845068a010cbe21fc83b8d7b128a04b42f987eb03e60e9c57282d9011f00041b38677056a305c268951305e6100a01dc03b1dfa03e40ad808300fe017411b407f80020b3c8bf87fd00e7074c1ee832e80e317ec525403b8076016a037c5e11291016e032805a80cf0d5c000406580022c44167835300ba057c67b81f3008e1fa45298a5d14aa0ec41d790770be2047202ed4df0001016e00082cf140628344d78ac1197e281201dc00116220d54167830d00760aa459283a7280e0c1402d815f19ee011c09e405b831e000201dc03b00022c441aa82cf12260fe426a85fb10e229240af8cf7008e1fa45298a5d14aa0ec41d790770239011e000917b14be29bc43f827c807700041aa82cf1402244c1fc917b0bf621c45248a04805f2e4c13e402b85ae000200bc3fd22bd001e1de8aba8003000400381508017425c2b64001800e0074000801724be1f6c017802b0162002c33c805b150a011c003802b016200bc00080170fb62a14005925f0076497c6a2873724be0f2c2408453058a3d544c1405b8162002c003849d0e0a1b5c24e866d11a611e43d486cd1bd6074c4f88a8f101900ae01780170fb6000402d802b00ba087c6cd839480bb497c0058679267a011a015c01707fa1f6c000802b07a2087a015c05b002e1f6c92f80070002002c24e802a80b7005c92a8000805f005c3ed925f0002016c02e80b1001619e40178a85008f001c0898a1b065628f477c8d451cba06bc4ac402f8002017402d80170fb6001c92f80b102262a1406e89f11436088c2f08ef91a8a0aec51687eb02c2167c0178275008d0176000801724aa016c3ed925f000e0cac097802a80b7005c3ed925f000e000402d80b100161274037802a80b7005c3ed925f000e0004141821f0016127476b802a80932d2448a402b837628b2011c9e70f762792004c63107ce1ffa000c007003a001c4ec8023001200ac57680010cf2001c530892113e226fc13789a3057607749aa808f036235bc1ee8b6d063e28f405c805b01d6497c2f082191a8a1fac5168737074e017429084e709c629a474e8049143501764ac82ef2a662d9a02dc1dd063e02d405c93550a1e0fa4417841911624d647ac86c68047005c92f87db001200ac57680010cf2001c530892113e2268c15d82191b063be46a28a2d1a5e1cdc51e802300b225648c184e309ce0b1424c81a701ca0bb202cd533100e04ca01dc219145900ae00b87db0012001c5128001002e497c00385e126da2e440324009800e0074004802b002e1f6c00b925f0bc21fdc24f80010cf2001c530892113e226fc13782bb036207749aa837d0fce35bc18f80b302d600ec19581e90ca6138c4ac403b9242497c2f080dd129628b42cf8bc90b2a117c3098deb0d6a195432982750a0e140a015c009002e00ac1ae8065212623d4019c2f903ed0026003801d002e497c2f0802b0fb60024058800101ba001c530892113e20aec11180190096044c6a28ef90fd6058404b8a1b219228f401782751f9637ac7a6402f8bc219f430b83d50a06460c152402b802e497c00385e126d9008e50d8a13145900261b98007002e497c3ed83fd004600ac03282d31d26340ca65898b0cee2024266872d0e6e00bc0048019162a303a017c67700b500ae015815b1dfa)) (q (ReplayFast.packedGroup 6 0x146c35f89ee804300040168021003e15f400594170ef203b43bd803f043a025e3a687e0807f0004016802101da007c2be800b0dd2004499e88bf012d00d626284fe8043007c016800b01ce008434680cb0e9a00fc01a40f78002032401a40cb81ee245c0654035800200d44c04021800200b400f80e70afa01fc1c98029001603f499e802101ee032e3dd85ed04ca032c51c40fd800219c406487631302114434d407f8dd203d41bd8025125e000407a80250dd247ac338844d096e2dec03f869a81ef288c8ba8c2081eb00041a986e9059e19c441240e780020d4c1678e010ec6260422d85fb18461002072c3af053a2564034c6ff10f900b6016886d092201ba016c02d01d500d6021866f200a1d82016c0350016007c01e802d123a28a403489ed194e35e460f862305862a64818841912c6041a016c001005a00d400f800b007a15f4072933d012e19bc073874d007d039e00083370ec6035c8f5804501be071c07340979aa2329c04b40e7847e21c414640e5800200d400f800b007a15dc06e836901ca19bc3a680d7019a00fe01f84d1232d03966a88ca71af22fdc24680e5121e08144f740e587c6039a06bc0430cde1d82066c00123d6011406f81c700020a9c185402d8002007c005803d00224cf4016806913da329c6bc862305862a64818848d040a041a016c001006a007c005803d00224cf42be80250dd2354406b80cd025a00b404bcd7917ee12344328889040a50b404b40d78dd2115c933853b11be1974258845f185e4bbc35940cd80021d8c8f5804501be071caae86a50faa14a44cd407f8f8a19ea01ac07f0069023e1eb800080ff007c036933d00df00ac03740358016007c01a8d79194e00f403489ed0c460b0c1f18a9920623d840838521193d00d600f803700da154c2bb800b0cf24cf403f808f006a000416783531c02260484685fb1b4a13142c68714811f023c053944f2821029e0008367038a2bfc0559005061d023e0008367038a2bfc33882cf25b62c5c2fd81a9066101fe000806d006e4cf42a985770cf215f401e803580fe023c0158d51194e35e45fb848d0832219442a887911123594102888f012e006c7cd937103ae029c01a83af1b0e19443f540a7805606f47a54097a9c626b40b282c307c625ac1c78f610471023e4d893bd13c500f6a1180008017007c00580bb0002281c2be803c810f456c388400b803e002c043408998fe0002043c9fb03ce307c3f58fc9140e00ac0008a0317ee15f44d78ac1140a01e4337841901de31fc4f0400b803e00ac488806f0002280c5fb806d132600dc4fc800b21621ff43ff8a07140a1e1c312857d0cde10644d78c7f111e006c4f081dd1f35002e03689930016281a036c9890001002e0008a0317ee15f44d78279003627840058eaf03ba256a01bc00108b23d4c31e80891faa25d200fc01f006e056c77e80f901063db432f806d1f220b0c2bd87d280db00dc041815b0cbe007c7b680f91dfa2d8403682fd0fa6371c32f93151aa2035a036c01f006e020c0ad80f90cbe41dc004c0011eda3bf407c800902b6354416783531c02020c32f8b6104b2080c981801d0ff62b943bc806d0a9633643e98dc7010d01b60008353059e02c448992db0cee2572023c3af0fdd00de00f8037008e29740878a00808f00ac01b801f008e299c4938a43141a27dc32f82c3214636ac51987d3138a21fc2a6854b02d2078c47f849510ee222c8728af71d5a1cdc0af874314ea023c14e83a70fd604d49ff404780da007c02380e51471011e023806d806e01b40158d4f167a1fe49ec8b29019901b601b801f00da025c05380eda56201a2053cb93165209f201bc01f006e297451b80a70f76289a053c01f006e029c52e802b146e18a448d80cd8bc213aa053c00106a60b3c70080370056246c00f8a371402297452992b318421de43c28787257e295c5728ce509d600242ed85f10eae093402284c9029e162a01bc01f006e029c5338a39019a03963dd8a28819b03340008a3906a60b3c8bd825a819b0004167835322f6297c51c8009172638049588c21194e455c5b4939b193e0f742888a610b0e2b9405980b1066a38f44899074814f00dc00f865f162221fc05380cd1db228cc7f18b5713820a72066c01f014e290c588865f01170004167835322f629bc70080eb15ca455c12980b123d6244c96d8045155619dc77d808a816300042fd84c9103620b418340a7962200bc01b409d87ba48943ff8613096500de186801f140627f4506865f20ba21fc605931513fa2444a048b6919ca03b44a3401f806e007c2bb80a680ff264425381e312d500ee015907f152e41f201bc02b003e00ec01b8a5314ba280448d89eb27be289c96a8d511af62fdc161896b1c961dec3f58747104e04da01bc01f007602745338a33124e28344fb865f1852329c8ab82c310fe00dc14e813b0fa623ec1228582808f197c594887f04fa011a00fc03b003e3bf40ad80f901063dd46a88bf71af210d4584848d0f56197c5b0857700fe1de411b801d013e3e043f085050e6e2b942c788db025a389c152409f80020d4c0ad8083052e197c7ba82cf0aee0fe415a8871013e03942c88737066e1a145f586f7034e11a46758224813f07f4041815b0cbe0c3422f84710d661bcc7b281970531007e0158001162200ec00f8a5d144e) (ReplayFast.packedGroup 6 0x1e3408987e115ca02ac2ff8dbb1201044e000878d0ce60514196410f80b2002a071cdbb0001030e16182e0817b00041a982cf011e16bc393407f8f1a0e3202cc78d00b248e4a6d84d10dbe1094575405997f2000201bc001017a002c01b807f093a1b5c32680590022109c92f80c301c61f9c2f28a2c81c7497c561866d050e28f44f88439032a466c3f2845f0ab62a92061c0010c9a208a05ec001001600dc03f80590022497c085925f08f202f4468925f0ce61e746068d45084a1dba05ed25f0dca49ac46840598056016205ccccd0001029e31d8000811f00041a982cf0b5e48942fc945713e643344c581810fb101fe01b80ea80d70004336955c806f204c01b4059a4be202c6a240378002002c36e803700d6004499e807f00b2023c053866d0c9a02f401180c30172453c51940c38586290c9fa8a3b282e416441889648047008c4fb40bd8dba1e3474a8e970e9a237c21290eb2692126c26040a7814e02e452e89f714660ba476c907a817350cc011407f800200dc005806b00221b7423c848700fe19b4326919a80ff002c0f9815f05d2079ca548e4b018602e426f406b80020b3c05e806b1e8e01fa035c00100661b741678353241601ac00040bd80021b741678353006611e44a680bd2415030e60f8996817b000433684db0e1100de000800b0dba127401b801100f64cf402c808f014e030c05e82c328662b2c7e58a5d07c2329c07181f302be29bc2f887e90cc21afc1c082a50e361c7c286848c81c7329c4bd81d30f1a101c36794e322ae117c0ea858511fe1f3443f829c81870004005849d006e01ec008933d0dba0164053808f090a1a9c4fb89eb249e2e4ca0b9157194e4e6c42182a50f022de42888881112204c42c382a10e02038c72889ac814f290c51b89e727d62e4c6bc9157194e0f8c81882a511ad023e4d48991176a266202cca0d132650244f089fd0ff63124687877908be093c6d440378002127436e8037074e47ac3f4853b0e6e057c3c69496806f000401986dd093a01ac33a8e0f0bc6072c134867a8067000416786750df1002e01b801d006e002c92f80591a8a00cc99e80c30cf2043a02cc0370186023c005925f1a8a1cdc59283a70226097c019933d0cf229845038a1b13e2268c65382c300b229a44ac80a709c6139c74e89be82270004a9082ff12f1023e0618033006e002c92f808f1a8a4cf433c925f021f1784592825f140e329c01e8a61145a27c42a3855b058639242d8408f806e030c005808f0002002c92f8033006e351439b897107ae042e1958a3d13e232444d1408f8002497c5c589290166023c65540c3806e002c92f8a07021e02b40618a1b006e002c92f85e103e61c1c6a28b2504be2c443fb8a5714c227c432f8ab70586153c0b084771afa042c33e410f940e2c445308d4502be1c1c2f08ca7164a28b412f854720fa156c273829d056623143ae81f1059224e2061c00b006e00cc056925f140e2c442f08ca71a8a2c9412f80b5147a152c8538615173e0204a008653070a138c33382b2816b07d400040ad80022e2c059802b24be3514853840d147900ce0198037003900ce06e80370016497c01980879242043a019c037010e02b417f80330016081c92f4087800200cc005925f00222e2c05a80b30186000459290a7074e021c51140c386920002019c0dd022600040058037015a497c0198369020e01da019c00124be00444bb80c31a8a00cc0af410595520002056c001020a23a4000800b24be00dc59283a7250202340564105800200dc082836d01ba002c92f8077020e044e58880370016497c087c94b1459041e00080a90b3e49a493081a30bb607cca65816c820b03ec00040c38b12000205bc10500fd02d62078000808f17942a38d07127a1d04023408980564cf4502899313f226bc2908b251a8a006c142882a80e72c144a540379026002a016c02b1402007e43f88c8801703ac00f800b1dfa00040ad857d1f0203e49de8f9100020b3c07c815b004a08dc0b387fd00e61fb2012c66f0111002e075800100162834533801f0cf215f44e28025005a02dc4fb402d8002002c0128a67003e15f44e28a0d0cf200b2012c0010016007c2be89c5006e2834533810713ee0b0c0128a430a96249c49d87d30d52431a012c00114ce15f44e289f703ba0b0c036802502aa4d541ef83e1016a25ea01bc0eb0002002c5068a67003e19e42be89c5020e27dc01b80b6816b288453389c513ee077449389a9078e08a405a801b04aa22c423685110a0e125a05bca3303ba0b0c49382e926aa1fac3f383df07c20ec41d780b712b2138c27386530ab6042c3ac40b7840a50a405b92e0806f00042be8a67138a27dc0ee82c3124e4d541ef83e112f600dc52180c3116636aa01bca67138a27dc0ee806d006e26a451083c70452006c12a91a11161041e01e801e805b00045198353059e249c17487eb0fce0e9c1d883af0e220c0ca6e808d034e15842ae84e70f9a0a744ac881511d90086000892b0d46071417f400b81d6007c005802d020e0082086c9171229041e59e8d4f07c61fe40868107000215f403f8ac327f22d24037410d921e01ba083c0011a9e2cf43fc82cf06a638044c084d508b6041420085db0fd60e9c1c18aab0b864cf428686fe820b000416783531c021d8c61140cb8ec625e201fc7fd1532))) (q (q (ReplayFast.packedGroup 6 0x175c383841900f1006e0008a03003615f44d7802500a5006e00082cf197e00b2005c00b00360072005c8130036007400d80f9006e00e400581e51679002e0008ccd001500e600d800b006e013c0b380f91dfa00e47c881e505862d8404280691f023dd45b78a99206241844b58e4b079a12340ea88690b1e01f438b87d28073002c05c80378036020c77e800b006e011c7b2836f1eea3d9418480f91af200c401c84df1f2100c604180f916c23db412c8030807300041a98f65007202cc06880d31ed2009c19b81ff1f020d847b1808d08be191c4f486330b21011e00d80371dfa002c7ba808301f235e40238f9109be000a023c0f916c20c3411e82bf008e3db412c8408808f1b7433a810e806f006c07c8efd001600dc7b2804b167a011c000802b01f2020c5b787fd0ffe2d8435382591af22da402c8167057e374c41887830d0a10e421e887700ae102c2469261110a232c7b484ab046208d445881b9063208a456781ea809700041ee81e506d6457c1a98b39016604145b5808d06c1011e00d80f91dfa002c3538d79008e3e440f282c31532030c7258b6f20621c34105807c808f029c005403f853a146c43e4039851e21c401f403780363bf400580f9014e3e446e686131982096200dc02b007201ac005801b006e038c92f8d450e6e202c503804b13e2021c2488a1b14d2011c516404b957e000201cc08b06f2022c6a2802b000201ac0058037003619b45f880e310160454085808b164a097c4f884530d46069c050857100964cf4044803906bd042e39f8a68814300ac000800b003619b422986a3034e00dc0358bf10116038c4058115164a097c4f880a912ea4cf404484d5021600e62f082c302c20ec415288fd08fe12e4050861307aa00e42cc40a1858617842e180a10b7e045c1c387cd03be069208acd750f3a2af2071c06b01d5028633e8a1a8117038c035c81301163514005801b01161b4c035866d0d4e1cdc34d84390bc23c5408e408b80d6022c05087e681fb0f743ff93e88143176c00d800b05d2079c05c82dd12d62a646e681d30ef2184c050408b80d6002c01b801b009e1b4c33687370d3610e404580fd0fd60ec405c8111021a074401192a5282e258c1f18e4b05861c34431807c82230004369866d010a2efc23f870881fb1cdc2ed82e928c21f9407e82dd07c62a64161931a81fb0004369866d0d3610b407e810f02221c44a7685812b8a190c0c085f882230004369866d0d3611448f5410f80020d4c1678bbf2a0627ca07ec00106a60b3c04280290da619b407e8727177e0e4a045c91113f628140f393650e8200ac3f58a970ac1021600086d30cda078410a81c50aaa50c43b1406b8002002c00d8c870da601ac02280ab19ce1cdc3f385db180d01a60008c870da601ac02280ab0bfe301a027c6d300d63a545e585128037006c042925e807f00041a982cf06662ce42cc83fb1d75006e075801b005a002c01f804f02be1fa41d783b1059a0ba496a82770cc251d40be8d7900d20a7201fc03f010b006c46840818dbe1d3a01fc085010200dc00d815f059a1fa43f3802d074e05041d7808b007e29745378a4313ee16f46ec8ead1ed613940d68ba8807f006c0af803f0fcd02fe00080a91b7615cc21680f281170004555808a81030004042801b02be002c0f987e90bb60e9c040867501520bcc2b9842d133610ac079858b0422047ca2240858002006c0af803703e61fa42ed83a7028249a4040802d011600fc52e8a210b7a29bc4d489f71bb23ab433082c3087213943e985730cd602340429208807f0ebc00d815f059a050400586a7017e00fc4f593df1af61e043c185f10ead00fe1d781410cc251d46bc817d053a20c401f40bf818627ba045c001059e0d4c7078711034e02340458ead142a26e459a899c811700041678a1913422cd44de402d82be0b340f987e902822814500866128ea00b2040c001006e009c00d800b06ce1b7c15a81ff24ee08b40e981a7010229747568a6e8103006c040896b13de3ab44f54081940a3ab4500401b8036002c3398037010202fc148808b06f2246205fc0bf006e020400d810f1586286c2f08a2d1592295a087c001017e002c040801b0ce60514087808b0f3a35d4397810b08624f441088ac5207a0bca087c001028a0b3c5e083f912261e7c02180f1898647da05fc001001602fc0408037022102fe005829f0ce6022c3eb82b908fe02fc35d408b81d60206087800b1026006c38380370d4e020456180f104b6022c5088115146d03c6519851d0402290a045ca0f14660a2451140818102043c409801b00161a9c078823b1a8a178449f8ce522ae249c5068a4313ee1d146488655058605844aa4081821e00dc005881300361a9c11d8d450bc224fc4938a5d1442290c3a28e190c12022c5cf80811065047611d8a32821f006c1bc800b006e10843c680010ce62fe439784252471006e92f801b01d5038e92f80ea8037497c38380370016043c08c811d02421cdc572812301c604b401b810d0fd204945068a5d146628844e289a9148627dc1d78b4317d6006c80781630291049600586a70046030c3b6412380021d448f58ae50e6e497c167835328721f9c2ed8305013a05342b4412184ae002a08ec10f006e002c08c86731b2a101c21087370fce176c92f800b0046186c0f341198002) (ReplayFast.packedGroup 6 0x68c2ed842d243e37c40f940319f020d0c7c8401380160024009800506720ad436f8031004e49dc02a822d006f0004024803705ee03540bf81731745012600086df006e1f5417b8bbf08fe262c2cc879b02ee2e8a01bc6df29b61b0c3eb40318002002c0048013007200140428d89056a1b7c23c848700f6057c01887d516fe2efcad287790f362d1c219817319ea1b5422482d51a8a1312018c0010016005423c8039010a0ad436f8031009200dc0bf81730cea33d458686d5015e49cc10793e48093018406a4031806210ca01ccf91068a3da2018c48708f2057c0188037162a18da01bd21f27e100c6243815f162a18ca009c001000a021400480fb0102004c2038a5d0582006e537851d1ba5004e36f8013019e436a009c00101f6037404281fd00263bf47c881e51eea3d9418487ff00fe184c31281670b322a64418845f106a451a009c001010a0ad407d86df05b6436c23f85991a8a18da004c0a7000b0004002801b1eca056c00580131ed20d347c0857d0106197c1a28f9101f23bf45fb8c0b1af2102c0db88c300123dd41b7809f0061002600080050016004c7b483451f220d347c0815b0afa020c32f80f918163bf46bc81b717ee0b3c19c89130012010c3a880b107f2353c01c877901e1006e000800502b6002c0098f69069a3e042be80830cbe0d147c880f91dfa2d846058bf71af2102c0db88c3006e3dd43d5809f003500de000800502b603e400580131ed20d147c8834d1f0215f45fb82cf001211c401b40138002001407c8efd02b6002c0098f9103ca0d0c7c0857d0106037407c8b6117ee2cf43ff82590c3e189404d83231ee9004e002801300520c3406e80f900ce040a014c001061a056c06e80f90afa040c0418dad07ba2cf414b40138002004407a800102b6020c32f8011061a03e45b080131eea1eac14b8bf700373db412c8a9316d1004e0098000802b27941a28996800b002c00a80291e7e012c00280150052006c33c800b1bfe3cfc06e85ad1af2329c0768d5117ee140c34f94170ef20ce40178097009100be00080a915fe071c2118c068037002c79f8dff01da16b400d8b11068600bc4f540298002005400281fd0afa00a4008801b14422c445338a0d13ee290c52e8465194e0b0c32f86b30fa621fc61681e3175100a6005806b13260d144f0401b800200ac0768bf7001603740088b110036329c6a88d790832140c44c869f069e142416183e31ec1006e005940913fa031c4fc87ff0622344a00ac0050016005400d8029016e012c51088b714cd012e436806f069a242a014cb11127e17846a2806f0ca6299c5218a5d09c6197c129401b80020054002857d0036299c4938a4314ba197c7d082528037000400a857d162201ba00ac001000a002c19c80150036299c4e2834d1352016c07380f51db20ba45198029072603dc09f952280370054002800b003619e407380bb004a09942908049069a051c4dd4049821a329c6bc80490c3e188c9fa8088809321d43fd85ed22e9006e02d8015800215f41868005001600545338a5d141a290c32f8ca710fe006c02489a91db20ba451992a51b8e024461d401b800200ac49381fd01ba03ec1a78a21113630b41524015800215f4002801b009202ec025801500861d4426480e0802b134400a404b82be00b460f8bf71451005608680150056176c06f814b030e13aa00ac001013a00548668b388093000416789130bf601241af81cf0801012600082cf122617ec22a8573098a206a00dc02b03fa0c3400580dd069e226444d889f10e62c4400d80bb1af2329c0c68b790d3e10641528d511726294a00dc00101f60b3c48985fb089e1002002c00b009600146ff80dd1e7e21b400080050096002c6ff80110672011c024801b194e015c33c80dd1af2013c311807d01161f9c044873f276227ba045d4610bda06fc4d940898fce03943f5407d8002002c19c874d0cde035c06691eb06b2526a02bc001000a012c0058dff00222c4419c804701ba006c653807d009e184c311802d00ae1de4044405780ae4f7a044c4d10cee0192023c001005201b42cf914d24c236ec0ba85db0bf610b4217804503e64c4447140058002012c00d800b0afa01ac06e8011000a2c4409c894b008e054c03e40478002002c19c80470b3e453405492610faa176c0d1842d03e61f9c98888e30e6e179a035cd89194e35e4044834513da243c03589ea811335e4653899f12122674035cbf7178d0016000857d0096004406e80050036329c03e804f0c4600b4000801b0096001406e857d0022329c035807d80562c445338a5d05d227dc28e8a330cbe21fc84285611fc61f72035c04b01ba001400d804f0c26134425a858b04c6052c57280e080cb12d42c5814b1be1013e43a8dcd05b90016000857d03fa012c00d857700160ce404d8d89016a009c0028b11009e014c3bc93df0ff6015e3fe86230e45014e26887d5056a37a439688e30c1a1efc115404f800238044898ae50bf6292405886131b9a27aa026c06f1465012e00d803d00c9011e000859f1226453427c926080730004ac285f8806f00042cd89130a761154026402d82be329c0f987e905d217b4a3085f1075e35e448a803e80370004015800b14062444506801b0b5a27842be83451ffe28044c9865f17ee03bc4368765013600b46bd89fb03ce)) (q (ReplayFast.packedGroup 6 0x26002801300120064007804d01d5003e2f2800f0fcd01360028007003e0bc40d5922d0066184c07e40098012057c00987e7000a17b400c403b80c621fc1288a5314ba295495f959a80130014009801900122c54002803b193a030201dc3f304860202004c00500260064004800f8a8e1794002837d0fd6156c12f800f09ce00ea004c005213a1c1c0098019000e002c53a89a313e2090475280090fd5004e0028021002a01ec026808d0026497c03b83f7024e020402f904e802702340028015004201cc0488d4519ee001401085fb098a162c309801314a629746ac8a548123057c046c0890009022e69c804a8113008465f4001818a0002043c701000100ae01584ea810b39840004081971a000203fc711000101f62be800080f7097400040799c1e000203bcb3f000101ce489800080d72ad40004067a1720002032c81f0001018e01588c880c345ec000405ba74a000202bd3270001013e8f58000809b3804000404b97460002024c353000101161e78000808702ac00040418152000201ac0a5000100ce54e800080630b3c000402986160002011c305000100861688000803f0eec000401586ce0002006c3690001001e0008007000a0eec168861d06d25564021830307121f5a003c00d000e0072006c001000a4e9400380dd006a001c0754009805617b475c800506fa298403c80ef0831001e0008005274a0da40048813000e3e040418f75001a0c240008f651eea00141dd836f0022059c0518c1b034e0c2c0468a950ac215242f7866a8023000400283bb00160bc4001922d1f2100360008005274a3dd440980f906fa0044186909300663db412c815b1de63a2c3fd87ff02d61e1c4a340078002001440993a501ba001c002837d002a003400f8b051229007e4a5804c802b00ac0af81f30e560b3496a939702825184330887f185a2322003c001000a00241b493a507760b4400883f1078a00cc00a800715ca145c1829075285500560158b11000a0df40af81f319ee1fa496a94750282007a004c001000a4e941b483bb01ba03ec00c8009102600545b080f901063e447b2830900060dbc6bd800b02ce05f46e98c1b01461cf41d481a7053a0c2c2f78956802b001400c853900e60036000800505e2002c54e943907ba0d8c3ff400b80020eec16880e88013000400293a501f60eec00c80dd2126366c4098029064e48b41788538800b002c0048015000a204c0064015802a0024002800b007a1aec1a18813137d00560008009000a497c005801500622e2c05980d10201005601080dd002a0102010c0010012001408280110016497c19c85e11a8a07cc39b88130522041c33b891900ed002600580210012008a010c015003a005406e80210083001401ac08724bd008600580090042008e002881318b5008600080051026002406e80fb004200745038a1b000a497c49089f1147a0cac2f08ca71a8a2c942a58bb71f8a396c12f895480430004054800500160ce42cf926924c213e48f585d908560bcc0c980c915f6086c1ff8428802b204c0024013800245e43f440098002002c19c82cf00260024a9e8014802f204c92f85e1265d002600080050026204c005833907fa0b3c00b8e01122600549bc8929001219c42b2833106bd00560008005171602cc92f80150202001440980ac802b000400282cf002e204c4bb81d31882537c6f58cf727721de405686b102b5004e0008005171602cc92f80dd01a2204c00980870201004e0008b8b01a202cc92f88e9015a0402006c9a3069a26fa002c00501d50026338845b12fa0082002c001001a00240058dff00223cfc01880050b5a004c00a8f3f0062008c1a194e0802b0054369820700d10056005804b023207cc2ed80be801b0004002808500160ce415a86df0026002401a804f001a009c1af90b9045a006c00a80398bda085c0f9401b810a044c0af8d45003617ec5a6401b8002244c02282fb0bfe15ba006c009002600140428035009e0ad4005833900720e4c024815f003600343bc921f0ffa0f7466283a70e5500360068005010a00d401c800b0672002400983930092016c27e84f10082015a00dc01b14b9016e00682b5000a1b7c3e584f5006a46dc00583390012004c01c8393009201040428057809e057c6a280f2801b000400280850012004c01a800b067200e41c980490dbe47ac02b819f01b6176406f81c12172023411380ff0cea07bc2b48411076e0f740c1817b0b02003451190a91469015e00091eb056a1f2c29e806326be092c5d1819306fe0112024c001056a1b7c2108ae5014a064c67a81090b2e410201cc0010012004c0028085006a013c15a86df028a044c01c87cb0ef2012490f404f81f2079412c87fe80930124000844f17021002024c001032202a48f585d9198a0f740bd81590bfe1ff451a4039800202a401c85d90a7a064c9af8cf48073000427a84f3080100d60008005010a00240058339002200e401680350016002401c8539002900d636f84731d1100b600080850dbe0514380815f005a47ac489867508e6098422587bd0d9a12c414a820f04e64f34185402d8a7611546a285fb0069004e0008013000a055c0058009002600c46ff80050cea037479f85ad0092013c02586130c4600b43c684d100c90126000800b00620ce46ff86750152167c93492611b76) (q (ReplayFast.packedGroup 5 0x2400086df002a0ad40cc802d004e015493b8067045a00dc1af801a800b204c001800506e2016c4268f2d0d82000c007800506e2016c42680471e59003e001800900020014009820d1a8a000c796805b06e2213404d803a800b0104000819900ad000640980110012000c796806f00020214001800f000a0062007c0031e5a000403e8391109a0bd401e837100ea0f8c0ee831b00060ce41a0802f06010016001800f0ef20014796800305c5003e04b8000800b000c002800f00160062007c003000a003c00cc20d0006002460f8d26801f000c42680011e5a00941b88a9900021de404b4005800600040368301000200f40428003000201f41c8837106820bd40ee8f2d12d62132000c00100060024008806f1e59000600180091e5a00640008d270bda000c00282f1001600cc5d6833a800b07cc00440018006006479682f5001e0dc400083910112338c1bb40018006006400f80211e5a005403d8073004617ec0e68b4d119e000400292c70095003e02d801f07e248b4045800e8033000c17a8f2d109a00641b8802b1a4e002400182930cbe3f8c0778d7917ee1064001800900220a4c5ab8b93053900ae001801900ea0dc44268f2d05ea00ac1c880430602011e01d8009001a0194023404387c62c3a015c00300320dc44268f2d005600ee5da833a8057000c796884d06e20f8c17a89b7016a026c01380150056134402993110f2218dc03884b5009e503c0bd804a8057000c00a829300e61d44058401d890600aa00cc00300120a4c024803100ba01841bb401180062c4a004c0031285001e02180ca800b17ec262858a800700140428009003a204c004801d001200440b380f900323dd45b0800506fa05bc004808300323dd400881671836013407c80071ed22d84002803b1f22000c6bd817d0752233402f8f8103660a742f7818b0132067202fc6df0cea036201dc005003e366c01d4011802203aa026c00901f2056c026801102ce08dc00480830cbe03e400c8f7516c200141be907722fe356485882090c4a0c4a026c00900390046383800901f200647ba8083151a004200cc009003a0064409804d0012023407c82371a9d0136004808d24be03e411b800502b6020c0268f81001e45fc0ee8f90809b0014004808d24be03e411b802100e617ec26281708077001c002922d07b20124a768efb005100260048019800a005e33a806a8027021c0894009811a005c002808d0012003c0bc8b1119ee057c002837d0fce1fa443f94750282018a007c01f07b23bec03c4009802600240028019001e497a004c013000a00640048cf702be00141be87e9162207cc2fb85f50075) (ReplayFast.packedGroup 4 0x400181508003000c00480051a4e000400386d30cda002c8a7833a8017000408880078012000c00580051a4e2c54003400b80060014000881d047a0d941498d270baa001e0018009000a349c2f6800f0732001c622833a800f000c004800f000a003419b83011a4e497c00383711e5a0a4c0088391068230a41bb800b00a22132006c00300120014693800f073202540048003000a0a4c6938001002219d461483770f1a48c4000878d001a19d400384250e6a1cbc2648ae50ea6013c01a81cb005100460048003000a349c00780390001003e00180051a4e001c1b8800f0602046c0048003000200140fd8d26801f000c008800900021b740028d270bda497c7968675003a168c23c85b2800f000c0048293000a349c000800718520ddc0478737183d001e0048003000a012401882931a4e000433a922b18520ddc05e8ae50bd200d40228028800b000c00080050da6001c643804f10263cb403f837100d2003c180801301260cea009c00102220012007c00306e2016c036884d1ee20cea002c813000a005c00040058006003c1c8884d1e5a0014180801306e20d04360801528660cea00ac00300120dc44268293000201641bb915700122e4c653801107c62dbc6bd803e8027029c000400f800a))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h48 h52 h56 h58 h59 h61 h96 h97 h105 h112 h122 h123 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u81 := (R u97 (R u65 Z33 65) 97)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u33 := (R u97 Z1640 97)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z972 u148 148),Z4083,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u96 Z1570 96),Z2363⟩,⟨⟨(R u1 Z379 1),Z3500,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1126 7),Z1789,Z2560⟩,⟨⟨Z566,Z3868,Z566,Z566⟩,Z1312,Z1958,Z2697⟩,⟨⟨(R u71 Z730 71),Z4009,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1430,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2820⟩⟩,⟨⟨⟨Z164,Z3318,Z164,Z164⟩,⟨Z996,Z4112,Z996,Z996⟩,(R u128 (R u96 Z1629 96) 128),(R u48 Z2389 48)⟩,⟨⟨Z443,Z3598,Z443,Z443⟩,(R (R Z1187 u32 32) u56 56),Z1832,(R Z2591 u122 122)⟩,⟨⟨Z616,(R Z3931 u56 56),Z616,Z616⟩,(R (R Z1347 u59 59) u155 155),(R u71 Z2000 71),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u1 Z806 1),Z4027,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1478 u125 125),Z2257,Z2845⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3376,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1039,Z4130,Z1039,Z1039⟩,Z1710,(R Z2429 u112 112)⟩,⟨⟨Z487,Z3647,Z487,Z487⟩,(R u57 Z1226 57),Z1880,Z2630⟩,⟨⟨(R u6 Z653 6),Z3967,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1383,(R Z2062 u112 112),Z2762⟩,⟨⟨Z882,Z4045,Z882,Z882⟩,(R u96 Z1511 96),(R (R Z2299 u61 61) u173 173),(R u128 Z2899 128)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3427,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1086 70),(R Z4154 u56 56),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1751,(R u57 Z2493 57)⟩,⟨⟨Z529,Z3756,Z529,Z529⟩,Z1277,(R u6 Z1920 6),Z2681⟩,⟨⟨(R u7 Z694 7),Z3991,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1409,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2791⟩,⟨⟨Z911,Z4063,Z911,Z911⟩,Z1546,(R u48 Z2332 48),(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3263 u123 123) u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R (R Z977 u52 52) u148 148),Z4087,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,Z1575,(R Z2376 u112 112)⟩,⟨⟨(R u1 Z386 1),Z3519,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1139 71),Z1803,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z576,Z3903,Z576,Z576⟩,(R Z1320 u122 122),(R u7 Z1971 7),Z2701⟩,⟨⟨(R u48 Z746 48),Z4013,(R u48 Z746 48),(R u48 Z746 48)⟩,(R (R Z1450 u61 61) u157 157),Z2201,(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3322,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1001,Z4117,Z1001,Z1001⟩,(R u96 Z1634 96),Z2394⟩,⟨⟨Z463,Z3608,Z463,Z463⟩,(R u96 Z1194 96),Z1839,Z2606⟩,⟨⟨(R (R Z631 u69 69) u73 73),Z3939,(R (R Z631 u69 69) u73 73),(R (R Z631 u69 69) u73 73)⟩,Z1356,Z2005,Z2736⟩,⟨⟨Z846,Z4031,Z846,Z846⟩,Z1486,Z2264,Z2850⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3384,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R (R Z1055 u69 69) u81 81),Z4135,(R (R Z1055 u69 69) u81 81),(R (R Z1055 u69 69) u81 81)⟩,(R u97 Z1720 97),(R Z2433 u112 112)⟩,⟨⟨Z496,Z3665,Z496,Z496⟩,(R u57 Z1234 57),Z1886,(R Z2642 u123 123)⟩,⟨⟨(R u70 Z667 70),Z3975,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1390,(R u57 Z2074 57),(R Z2777 u56 56)⟩,⟨⟨(R (R Z892 u66 66) u81 81),Z4049,(R (R Z892 u66 66) u81 81),(R (R Z892 u66 66) u81 81)⟩,Z1516,Z2304,(R u128 Z2903 128)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3446,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1095 70),(R Z4158 u56 56),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1768 u33 33),(R u57 Z2506 57)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3811,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R (R Z1291 u58 58) u154 154),(R u6 Z1925 6),Z2685⟩,⟨⟨(R u7 Z701 7),Z3995,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1413 96),Z2161,Z2796⟩,⟨⟨Z921,Z4068,Z921,Z921⟩,Z1552,Z2339,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u128 (R u96 Z3297 96) 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z981,Z4103,Z981,Z981⟩,Z1586,(R Z2381 u112 112)⟩,⟨⟨Z425,Z3546,Z425,Z425⟩,(R u71 Z1148 71),(R (R Z1821 u44 44) u164 164),Z2571⟩,⟨⟨Z580,Z3911,Z580,Z580⟩,Z1328,(R u7 Z1977 7),Z2707⟩,⟨⟨(R u96 Z771 96),Z4017,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1459,(R (R Z2217 u105 105) u123 123),Z2836⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3327,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1013,Z4121,Z1013,Z1013⟩,(R u97 (R u65 Z1679 65) 97),Z2401⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z3632,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,Z1202,Z1848,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u6 Z638 6),Z3947,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1371 u123 123),(R u48 Z2022 48),(R Z2750 u125 125)⟩,⟨⟨Z856,Z4036,Z856,Z856⟩,Z1491,(R Z2271 u112 112),Z2856⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3390,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1065 6),Z4139,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u97 Z1725 97),(R u48 Z2450 48)⟩,⟨⟨Z510,Z3696,Z510,Z510⟩,(R u121 Z1249 121),(R u97 Z1895 97),(R Z2646 u123 123)⟩,⟨⟨(R u70 Z674 70),Z3981,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1400 u32 32),(R Z2086 u33 33),Z2782⟩,⟨⟨(R Z897 u66 66),Z4054,(R Z897 u66 66),(R Z897 u66 66)⟩,(R u96 Z1520 96),(R (R Z2323 u105 105) u125 125),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3472,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1103 70),(R Z4162 u56 56),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u97 Z1774 97),(R u121 (R u97 Z2522 97) 121)⟩,⟨⟨Z554,Z3818,Z554,Z554⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1941 70),Z2689⟩,⟨⟨(R u71 Z714 71),Z4001,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1417,(R (R Z2167 u105 105) u122 122),Z2802⟩,⟨⟨Z933,(R Z4073 u56 56),Z933,Z933⟩,(R u96 Z1561 96),(R u48 Z2343 48),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨⟨Z141,(R u128 (R u96 Z3305 96) 128),Z141,Z141⟩,⟨Z987,Z4108,Z987,Z987⟩,(R u128 (R u96 Z1623 96) 128),(R u48 Z2385 48)⟩,⟨⟨Z434,Z3581,Z434,Z434⟩,(R u71 Z1155 71),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2586⟩,⟨⟨(R Z601 u5 5),Z3921,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1339,(R u71 Z1993 71),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u1 Z798 1),Z4022,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1468,(R (R Z2222 u105 105) u123 123),Z2840⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3353,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1027 u5 5),Z4126,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1693,Z2422⟩,⟨⟨Z480,Z3641,Z480,Z480⟩,Z1216,Z1852,Z2621⟩,⟨⟨(R u6 Z647 6),Z3957,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1375,Z2043,Z2758⟩,⟨⟨Z866,Z4041,Z866,Z866⟩,(R Z1505 u32 32),Z2276,Z2888⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3417,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1073 6),Z4150,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1733,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R (R Z524 u67 67) u73 73),Z3703,(R (R Z524 u67 67) u73 73),(R (R Z524 u67 67) u73 73)⟩,Z1271,(R u6 Z1912 6),Z2677⟩,⟨⟨Z682,Z3985,Z682,Z682⟩,Z1405,Z2126,Z2786⟩,⟨⟨Z903,(R Z4059 u56 56),Z903,Z903⟩,Z1526,(R (R Z2328 u105 105) u125 125),Z3052⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3489,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1118 7),Z4166,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1780,Z2541⟩,⟨⟨Z558,Z3824,Z558,Z558⟩,Z1301,(R u70 Z1949 70),Z2693⟩,⟨⟨(R u71 Z723 71),Z4005,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1421,Z2181,Z2806⟩,⟨⟨(R (R Z948 u67 67) u81 81),Z4078,(R (R Z948 u67 67) u81 81),(R (R Z948 u67 67) u81 81)⟩,(R u96 Z1565 96),Z2354,Z3231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u128 Z3245 128),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z973 u52 52) u148 148),Z4084,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1571,Z2365⟩,⟨⟨(R u1 Z382 1),Z3501,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1127 7),(R Z1797 u67 67),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z569,Z3895,Z569,Z569⟩,(R Z1317 u122 122),(R u7 Z1965 7),Z2698⟩,⟨⟨(R u71 Z732 71),Z4010,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1431,(R (R (R Z2193 u44 44) u59 59) u171 171),Z2821⟩⟩,⟨⟨⟨Z187,Z3319,Z187,Z187⟩,⟨Z998,Z4113,Z998,Z998⟩,(R u128 (R u96 Z1631 96) 128),(R u48 Z2390 48)⟩,⟨⟨Z446,Z3602,Z446,Z446⟩,Z1190,Z1833,(R Z2592 u122 122)⟩,⟨⟨Z622,Z3933,Z622,Z622⟩,(R (R Z1348 u59 59) u155 155),(R u71 Z2002 71),Z2727⟩,⟨⟨(R u1 Z811 1),(R Z4028 u56 56),(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1479 u125 125),Z2258,Z2846⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3378,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1045,Z4131,Z1045,Z1045⟩,(R Z1715 u33 33),(R Z2430 u112 112)⟩,⟨⟨Z490,Z3651,Z490,Z490⟩,(R u57 Z1229 57),Z1881,Z2633⟩,⟨⟨(R Z656 u142 142),Z3969,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1384,(R Z2063 u112 112),Z2770⟩,⟨⟨Z884,Z4046,Z884,Z884⟩,Z1512,(R (R Z2300 u61 61) u173 173),(R u128 Z2900 128)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3441,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1089 70),Z4155,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1752,(R u57 Z2497 57)⟩,⟨⟨Z532,Z3769,Z532,Z532⟩,Z1280,(R u6 Z1921 6),Z2682⟩,⟨⟨(R u7 Z695 7),Z3992,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1410,Z2154,Z2792⟩,⟨⟨Z913,Z4065,Z913,Z913⟩,Z1547,(R u48 Z2333 48),Z3158⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u128 Z3291 128),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z978,Z4088,Z978,Z978⟩,Z1576,(R Z2377 u112 112)⟩,⟨⟨(R Z391 u137 137),Z3521,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u71 Z1142 71),Z1806,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z577,Z3905,Z577,Z577⟩,(R Z1321 u122 122),(R u7 Z1973 7),Z2703⟩,⟨⟨(R u48 Z752 48),Z4014,(R u48 Z752 48),(R u48 Z752 48)⟩,(R (R Z1451 u61 61) u157 157),Z2203,(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3323,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1002,Z4118,Z1002,Z1002⟩,(R u97 (R u65 Z1670 65) 97),Z2396⟩,⟨⟨Z466,Z3610,Z466,Z466⟩,Z1196,Z1842,Z2610⟩,⟨⟨(R (R Z632 u69 69) u73 73),Z3940,(R (R Z632 u69 69) u73 73),(R (R Z632 u69 69) u73 73)⟩,Z1362,Z2011,Z2742⟩,⟨⟨Z847,Z4032,Z847,Z847⟩,Z1487,Z2265,Z2853⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3385,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R (R Z1056 u69 69) u81 81),(R Z4136 u56 56),(R (R Z1056 u69 69) u81 81),(R (R Z1056 u69 69) u81 81)⟩,(R u97 Z1721 97),(R u48 Z2437 48)⟩,⟨⟨Z500,Z3670,Z500,Z500⟩,(R u57 Z1235 57),(R u97 Z1889 97),Z2643⟩,⟨⟨(R u70 Z668 70),Z3977,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1391,(R u57 Z2076 57),(R Z2779 u56 56)⟩,⟨⟨(R (R Z894 u66 66) u81 81),Z4051,(R (R Z894 u66 66) u81 81),(R (R Z894 u66 66) u81 81)⟩,Z1517,Z2306,Z2908⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3469,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1099 70),Z4159,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1769 u33 33),(R Z2511 u33 33)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3813,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R (R Z1292 u58 58) u154 154),(R u70 Z1935 70),Z2686⟩,⟨⟨(R u7 Z703 7),Z3996,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 Z1414 96),(R (R Z2164 u105 105) u122 122),Z2797⟩,⟨⟨Z924,Z4070,Z924,Z924⟩,Z1553,(R u48 Z2340 48),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u128 (R u96 Z3299 96) 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z983,Z4104,Z983,Z983⟩,(R u128 (R u96 Z1617 96) 128),Z2382⟩,⟨⟨Z428,Z3547,Z428,Z428⟩,(R u71 Z1150 71),(R (R Z1822 u52 52) u164 164),Z2579⟩,⟨⟨Z590,Z3915,Z590,Z590⟩,Z1333,(R u7 Z1978 7),Z2710⟩,⟨⟨(R u96 Z777 96),Z4018,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1460,(R Z2218 u105 105),Z2837⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3328,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1017,Z4122,Z1017,Z1017⟩,(R u97 (R u65 Z1682 65) 97),Z2419⟩,⟨⟨Z474,Z3633,Z474,Z474⟩,(R u96 Z1204 96),Z1849,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u6 Z641 6),Z3949,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1372 u123 123),(R Z2034 u56 56),(R Z2751 u125 125)⟩,⟨⟨Z858,Z4037,Z858,Z858⟩,Z1499,(R Z2272 u112 112),Z2857⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3412,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1067 6),Z4147,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u97 Z1727 97),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z519,Z3697,Z519,Z519⟩,(R u121 Z1255 121),(R Z1902 u69 69),Z2674⟩,⟨⟨(R u70 Z676 70),Z3982,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 Z1402 96),Z2117,Z2783⟩,⟨⟨Z898,Z4056,Z898,Z898⟩,(R u96 Z1522 96),(R (R Z2325 u105 105) u125 125),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3473,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1105,(R Z4163 u56 56),Z1105,Z1105⟩,(R u97 Z1775 97),(R u121 Z2525 121)⟩,⟨⟨Z555,Z3820,Z555,Z555⟩,Z1297,(R u70 Z1944 70),Z2690⟩,⟨⟨(R u71 Z717 71),Z4002,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1418 96),(R (R Z2168 u105 105) u122 122),Z2803⟩,⟨⟨Z942,Z4074,Z942,Z942⟩,(R u96 Z1562 96),(R u48 Z2345 48),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨⟨Z161,(R u128 (R u96 Z3308 96) 128),Z161,Z161⟩,⟨Z989,(R Z4109 u56 56),Z989,Z989⟩,(R u128 (R u96 Z1626 96) 128),(R u48 Z2386 48)⟩,⟨⟨Z437,Z3582,Z437,Z437⟩,(R u71 Z1156 71),Z1826,(R Z2588 u122 122)⟩,⟨⟨(R Z602 u5 5),Z3925,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1344 u59 59) u155 155),(R u71 Z1994 71),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u1 Z800 1),Z4023,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1471,Z2251,Z2841⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3372,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1028 u5 5),Z4127,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1704,Z2424⟩,⟨⟨Z481,Z3642,Z481,Z481⟩,(R u57 Z1220 57),(R (R Z1874 u5 5) u33 33),Z2624⟩,⟨⟨(R u6 Z648 6),Z3959,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1377,Z2049,Z2759⟩,⟨⟨Z868,Z4042,Z868,Z868⟩,(R u96 Z1508 96),Z2278,(R u128 Z2890 128)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3422,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1074 6),Z4151,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1736,(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z3706,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,Z1272,(R u6 Z1914 6),Z2678⟩,⟨⟨Z686,Z3986,Z686,Z686⟩,(R u96 Z1406 96),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2787⟩,⟨⟨Z905,Z4060,Z905,Z905⟩,Z1532,Z2329,(R u128 Z3095 128)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3491,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1120 7),Z4167,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u97 Z1783 97),Z2547⟩,⟨⟨Z560,Z3825,Z560,Z560⟩,Z1303,(R u70 Z1950 70),Z2694⟩,⟨⟨(R u71 Z726 71),Z4006,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1425,Z2183,Z2817⟩,⟨⟨(R (R Z950 u67 67) u81 81),Z4079,(R (R Z950 u67 67) u81 81),(R (R Z950 u67 67) u81 81)⟩,(R u96 Z1566 96),Z2360,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z3246 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z975 u52 52) u148 148),Z4085,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1572,Z2372⟩,⟨⟨(R u1 Z383 1),Z3505,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1129 7),Z1799,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z574,Z3899,Z574,Z574⟩,(R Z1318 u122 122),(R u7 Z1967 7),Z2699⟩,⟨⟨Z735,Z4011,Z735,Z735⟩,Z1434,(R (R (R Z2194 u44 44) u59 59) u171 171),Z2823⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3320,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z999,Z4114,Z999,Z999⟩,(R u128 (R u96 Z1632 96) 128),(R u48 Z2392 48)⟩,⟨⟨Z459,Z3603,Z459,Z459⟩,(R u96 Z1191 96),Z1835,(R Z2593 u122 122)⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3935,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,Z1350,(R u71 Z2003 71),Z2729⟩,⟨⟨(R Z814 u145 145),Z4029,(R Z814 u145 145),(R Z814 u145 145)⟩,(R Z1480 u125 125),Z2259,Z2847⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z3380,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,⟨(R (R Z1051 u69 69) u81 81),Z4133,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,(R Z1716 u33 33),(R Z2431 u112 112)⟩,⟨⟨Z493,Z3661,Z493,Z493⟩,(R u57 Z1231 57),(R u97 Z1883 97),Z2639⟩,⟨⟨(R u70 Z661 70),(R Z3971 u56 56),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1385,(R u57 Z2067 57),Z2771⟩,⟨⟨Z886,Z4047,Z886,Z886⟩,Z1513,(R (R Z2301 u61 61) u173 173),Z2901⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3443,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,⟨(R u70 Z1091 70),Z4156,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1754,(R u57 Z2499 57)⟩,⟨⟨Z538,Z3773,Z538,Z538⟩,Z1281,(R u6 Z1923 6),Z2683⟩,⟨⟨(R u7 Z697 7),Z3993,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1411,Z2156,Z2793⟩,⟨⟨Z916,Z4066,Z916,Z916⟩,Z1549,Z2335,Z3178⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u128 Z3292 128),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z979,Z4089,Z979,Z979⟩,Z1578,(R Z2378 u112 112)⟩,⟨⟨Z421,Z3524,Z421,Z421⟩,(R u71 Z1144 71),Z1812,Z2568⟩,⟨⟨Z578,Z3907,Z578,Z578⟩,Z1322,(R u7 Z1974 7),Z2704⟩,⟨⟨(R Z760 u32 32),Z4015,(R Z760 u32 32),(R Z760 u32 32)⟩,(R (R Z1453 u61 61) u157 157),Z2205,Z2833⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3325,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1003,(R Z4119 u56 56),Z1003,Z1003⟩,(R u97 (R u65 Z1673 65) 97),Z2398⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z3611,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,(R u96 Z1198 96),Z1846,Z2613⟩,⟨⟨Z633,Z3943,Z633,Z633⟩,Z1365,(R u48 Z2013 48),(R Z2747 u125 125)⟩,⟨⟨Z849,Z4033,Z849,Z849⟩,Z1488,Z2269,Z2854⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3386,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1057,Z4137,Z1057,Z1057⟩,(R u97 Z1722 97),(R u48 Z2439 48)⟩,⟨⟨Z506,Z3689,Z506,Z506⟩,Z1237,(R u97 Z1890 97),(R Z2644 u123 123)⟩,⟨⟨(R u70 Z670 70),Z3979,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1395,(R u57 Z2080 57),Z2780⟩,⟨⟨(R (R Z895 u66 66) u81 81),Z4052,(R (R Z895 u66 66) u81 81),(R (R Z895 u66 66) u81 81)⟩,(R u96 Z1518 96),Z2311,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3470,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1100 70),Z4160,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1772 u33 33),(R u121 Z2516 121)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3816,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R (R Z1293 u58 58) u154 154),(R u70 Z1938 70),Z2687⟩,⟨⟨(R u7 Z704 7),Z3997,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1415,(R Z2165 u105 105),Z2800⟩,⟨⟨Z929,Z4071,Z929,Z929⟩,(R Z1555 u32 32),(R u48 Z2341 48),(R (R (R Z3182 u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u128 Z3301 128),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z984,Z4106,Z984,Z984⟩,(R u128 (R u96 Z1620 96) 128),(R u48 Z2383 48)⟩,⟨⟨Z431,Z3550,Z431,Z431⟩,(R u71 Z1152 71),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2580⟩,⟨⟨Z596,Z3917,Z596,Z596⟩,Z1334,(R u71 Z1988 71),Z2712⟩,⟨⟨(R Z787 u112 112),Z4020,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1462,(R (R Z2219 u105 105) u123 123),Z2838⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3351,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1022,Z4123,Z1022,Z1022⟩,(R u97 (R u65 Z1685 65) 97),Z2420⟩,⟨⟨Z477,Z3635,Z477,Z477⟩,(R u96 Z1207 96),Z1850,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u6 Z642 6),Z3951,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1373 u123 123),Z2038,(R Z2752 u125 125)⟩,⟨⟨Z860,Z4038,Z860,Z860⟩,Z1500,(R Z2274 u112 112),Z2858⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3413,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1069 6),Z4148,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1730,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z3699,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,(R (R Z1263 u73 73) u81 81),Z1905,Z2675⟩,⟨⟨(R u70 Z677 70),Z3983,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1403,Z2122,Z2784⟩,⟨⟨Z900,Z4057,Z900,Z900⟩,(R u96 Z1523 96),(R Z2326 u125 125),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3475,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1110,(R Z4164 u56 56),Z1110,Z1110⟩,Z1777,(R u121 (R u97 Z2528 97) 121)⟩,⟨⟨Z556,Z3821,Z556,Z556⟩,Z1298,(R u70 Z1946 70),Z2691⟩,⟨⟨(R u71 Z720 71),Z4003,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1419 96),(R Z2169 u122 122),Z2804⟩,⟨⟨(R (R Z945 u67 67) u81 81),Z4075,(R (R Z945 u67 67) u81 81),(R (R Z945 u67 67) u81 81)⟩,(R u96 Z1563 96),Z2346,(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z162,(R u128 (R Z3311 u112 112) 128),Z162,Z162⟩,⟨Z990,Z4110,Z990,Z990⟩,(R u96 Z1627 96),(R u48 Z2387 48)⟩,⟨⟨Z440,Z3585,Z440,Z440⟩,Z1158,Z1827,(R Z2589 u122 122)⟩,⟨⟨Z609,Z3927,Z609,Z609⟩,(R (R Z1345 u59 59) u155 155),(R u71 Z1997 71),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u1 Z802 1),Z4025,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1476 u125 125),Z2252,Z2843⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3373,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1032,(R Z4128 u56 56),Z1032,Z1032⟩,Z1705,Z2425⟩,⟨⟨Z484,Z3644,Z484,Z484⟩,(R u57 Z1223 57),(R (R Z1875 u5 5) u33 33),Z2626⟩,⟨⟨(R u6 Z650 6),Z3961,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1378,(R Z2059 u112 112),Z2760⟩,⟨⟨Z870,Z4043,Z870,Z870⟩,(R u96 Z1509 96),Z2283,(R u128 Z2893 128)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3424,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1076 6),Z4152,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1745 u66 66),Z2488⟩,⟨⟨Z527,Z3742,Z527,Z527⟩,Z1274,(R u6 Z1915 6),Z2679⟩,⟨⟨(R u7 Z688 7),Z3987,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u96 Z1407 96),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2788⟩,⟨⟨Z907,Z4061,Z907,Z907⟩,Z1534,(R u48 Z2330 48),(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3495,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1122 7),(R u97 Z1784 97),Z2548⟩,⟨⟨Z563,Z3854,Z563,Z563⟩,Z1307,(R u70 Z1951 70),Z2695⟩,⟨⟨(R u71 Z727 71),(R Z4007 u56 56),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1428,Z2185,Z2818⟩,⟨⟨Z951,Z4080,Z951,Z951⟩,(R u96 Z1567 96),Z2361,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u128 Z3247 128),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R (R Z976 u52 52) u148 148),(R Z4086 u56 56),(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1573,Z2374⟩,⟨⟨(R u1 Z385 1),Z3517,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1130 7),Z1800,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z575,Z3900,Z575,Z575⟩,(R Z1319 u122 122),(R u7 Z1968 7),Z2700⟩,⟨⟨Z739,Z4012,Z739,Z739⟩,Z1436,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2824⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3321,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1000,Z4116,Z1000,Z1000⟩,(R u128 (R u96 Z1633 96) 128),Z2393⟩,⟨⟨Z460,Z3606,Z460,Z460⟩,Z1193,Z1837,Z2594⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3937,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,Z1351,(R u71 Z2004 71),Z2730⟩,⟨⟨Z845,Z4030,Z845,Z845⟩,Z1481,Z2263,Z2849⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3382,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R (R Z1053 u69 69) u81 81),Z4134,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,(R Z1718 u33 33),(R Z2432 u112 112)⟩,⟨⟨Z495,Z3663,Z495,Z495⟩,(R u57 Z1232 57),(R u97 Z1884 97),(R Z2641 u123 123)⟩,⟨⟨(R u70 Z664 70),Z3973,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1389,(R u57 Z2070 57),(R Z2776 u56 56)⟩,⟨⟨Z889,Z4048,Z889,Z889⟩,Z1514,(R (R Z2302 u61 61) u173 173),(R u128 Z2902 128)⟩⟩,⟨⟨⟨Z315,Z3445,Z315,Z315⟩,⟨(R u70 Z1093 70),Z4157,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1763,(R u57 Z2503 57)⟩,⟨⟨Z544,Z3810,Z544,Z544⟩,Z1286,(R u6 Z1924 6),Z2684⟩,⟨⟨(R u7 Z700 7),Z3994,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1412 96),Z2158,Z2794⟩,⟨⟨Z919,Z4067,Z919,Z919⟩,Z1550,Z2337,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u128 (R u96 Z3294 96) 128),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z980,Z4102,Z980,Z980⟩,Z1579,(R Z2379 u112 112)⟩,⟨⟨Z424,Z3545,Z424,Z424⟩,(R u71 Z1146 71),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2570⟩,⟨⟨Z579,Z3909,Z579,Z579⟩,Z1327,(R u7 Z1976 7),Z2706⟩,⟨⟨(R u96 Z768 96),Z4016,(R u96 Z768 96),(R u96 Z768 96)⟩,(R (R Z1454 u61 61) u157 157),Z2214,Z2835⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3326,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1004,Z4120,Z1004,Z1004⟩,(R u97 (R u65 Z1676 65) 97),Z2399⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z3613,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,(R u96 Z1200 96),Z1847,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u6 Z635 6),Z3945,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1370 u123 123),(R u48 Z2016 48),(R Z2748 u125 125)⟩,⟨⟨Z854,Z4034,Z854,Z854⟩,Z1490,(R Z2270 u112 112),Z2855⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3388,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1063 6),Z4138,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u97 Z1724 97),(R u48 Z2444 48)⟩,⟨⟨Z507,Z3690,Z507,Z507⟩,(R u121 Z1246 121),Z1892,(R Z2645 u123 123)⟩,⟨⟨(R u70 Z673 70),Z3980,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1396 u32 32),(R u57 Z2083 57),Z2781⟩,⟨⟨(R (R Z896 u66 66) u81 81),Z4053,(R (R Z896 u66 66) u81 81),(R (R Z896 u66 66) u81 81)⟩,(R u96 Z1519 96),Z2317,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3471,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1102 70),Z4161,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u97 Z1773 97),(R u121 Z2519 121)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3817,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R (R Z1294 u58 58) u154 154),(R u70 Z1940 70),Z2688⟩,⟨⟨(R u7 Z706 7),Z3998,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1416,(R (R Z2166 u105 105) u122 122),Z2801⟩,⟨⟨Z931,Z4072,Z931,Z931⟩,(R Z1558 u32 32),(R u48 Z2342 48),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u128 (R u96 Z3303 96) 128),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z986,Z4107,Z986,Z986⟩,(R u128 (R u96 Z1622 96) 128),(R u48 Z2384 48)⟩,⟨⟨Z433,Z3555,Z433,Z433⟩,(R u71 Z1153 71),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2583⟩,⟨⟨Z599,Z3919,Z599,Z599⟩,Z1336,(R u71 Z1991 71),Z2713⟩,⟨⟨(R u1 Z795 1),Z4021,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1466,(R (R Z2220 u105 105) u123 123),Z2839⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3352,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1025 u5 5),Z4125,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R u97 Z1687 97) u105 105),Z2421⟩,⟨⟨Z478,Z3637,Z478,Z478⟩,Z1212,Z1851,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u6 Z644 6),Z3955,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1374 u123 123),Z2040,Z2753⟩,⟨⟨Z863,Z4039,Z863,Z863⟩,(R Z1502 u32 32),(R Z2275 u112 112),(R u128 Z2887 128)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3415,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1071 6),(R Z4149 u56 56),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1731,(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z3701,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,Z1269,(R u6 Z1909 6),Z2676⟩,⟨⟨(R u70 Z679 70),Z3984,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1404,Z2124,Z2785⟩,⟨⟨Z902,Z4058,Z902,Z902⟩,Z1525,(R (R Z2327 u105 105) u125 125),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3488,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1116 7),Z4165,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1778,(R u121 (R u97 Z2531 97) 121)⟩,⟨⟨Z557,Z3823,Z557,Z557⟩,Z1300,(R u70 Z1947 70),Z2692⟩,⟨⟨(R u71 Z721 71),Z4004,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1420 96),Z2170,Z2805⟩,⟨⟨(R (R Z947 u67 67) u81 81),Z4076,(R (R Z947 u67 67) u81 81),(R (R Z947 u67 67) u81 81)⟩,(R u96 Z1564 96),Z2348,Z3211⟩⟩⟩,⟨⟨⟨⟨Z163,Z3317,Z163,Z163⟩,⟨Z993,Z4111,Z993,Z993⟩,(R u128 (R u96 Z1628 96) 128),(R u48 Z2388 48)⟩,⟨⟨Z442,Z3586,Z442,Z442⟩,Z1163,Z1830,Z2590⟩,⟨⟨Z610,Z3929,Z610,Z610⟩,(R (R Z1346 u59 59) u155 155),(R u71 Z1999 71),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u1 Z804 1),Z4026,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1477 u125 125),Z2253,Z2844⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3375,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1034,Z4129,Z1034,Z1034⟩,Z1707,Z2427⟩,⟨⟨Z486,Z3645,Z486,Z486⟩,(R u57 Z1225 57),(R u97 Z1879 97),Z2627⟩,⟨⟨(R u6 Z651 6),Z3965,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1379,(R Z2061 u112 112),Z2761⟩,⟨⟨Z871,(R Z4044 u56 56),Z871,Z871⟩,(R u96 Z1510 96),(R (R Z2297 u61 61) u173 173),(R u128 Z2896 128)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3425,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1077 6),Z4153,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1746,(R u57 Z2490 57)⟩,⟨⟨Z528,Z3749,Z528,Z528⟩,Z1275,(R u6 Z1918 6),Z2680⟩,⟨⟨(R u7 Z691 7),Z3988,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1408 96),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2790⟩,⟨⟨Z909,Z4062,Z909,Z909⟩,Z1545,(R u48 Z2331 48),(R u128 Z3097 128)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3498,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1124 7),(R u97 Z1786 97),Z2551⟩,⟨⟨Z564,Z3866,Z564,Z564⟩,Z1309,Z1952,Z2696⟩,⟨⟨(R u71 Z729 71),(R Z4008 u56 56),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1429,Z2188,Z2819⟩,⟨⟨Z954,Z4081,Z954,Z954⟩,(R u96 Z1569 96),Z2362,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
