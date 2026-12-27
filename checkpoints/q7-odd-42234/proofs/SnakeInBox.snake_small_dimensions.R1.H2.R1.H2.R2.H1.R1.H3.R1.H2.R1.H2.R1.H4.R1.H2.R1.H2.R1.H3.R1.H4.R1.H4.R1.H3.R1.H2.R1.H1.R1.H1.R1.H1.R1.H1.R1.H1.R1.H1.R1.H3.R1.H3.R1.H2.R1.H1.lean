import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 9298240007368015970476) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 12483354682) (lf 1351717) (lf 1351717)) (lf 855787295844221082) (lf 47834326425623)) (node (node (lf 1433745) (lf 68726725247036) (lf 1433745) (lf 1433745)) (node (lf 8560118005452542083208) (lf 126454038577176) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1564833) (lf 139103053766869)) (node (node (lf 47830433718291) (lf 3244321) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702697) (lf 138551887888456) (lf 11879702697) (lf 11879702697)) (lf 44535120453641) (lf 59930162520133)) (node (node (lf 120409073868947) (lf 3309933) (lf 120409073868947) (lf 120409073868947)) (lf 101717107859607) (lf 1695823) (lf 136905372803273))) (node (node (node (lf 1220741) (lf 132507192090831) (lf 1220741) (lf 1220741)) (node (lf 125906229469349) (lf 1966215) (lf 125906229469349) (lf 125906229469349)) (lf 12685107357) (lf 119311441764553)) (node (node (lf 1450129) (lf 2089213) (lf 1450129) (lf 1450129)) (node (lf 128654538801323) (lf 16107503656) (lf 128654538801323) (lf 128654538801323)) (lf 5570650179) (lf 8523604055)) (node (node (lf 118209782161559) (lf 3178801) (lf 118209782161559) (lf 118209782161559)) (node (lf 3959840803) (lf 136353804124246) (lf 3959840803) (lf 3959840803)) (lf 119311039013061) (lf 130307766132901)) (node (node (lf 10537361557) (lf 1187845) (lf 10537361557) (lf 10537361557)) (lf 66524279119913) (lf 16040714443) (lf 61030076801099))) (node (node (node (lf 79791760605864921497911300) (lf 9372026984762365821102) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628540203047) (lf 12483436602) (lf 56628540203047) (lf 56628540203047)) (lf 34638576148527) (lf 51133398278171)) (node (node (lf 10403111059) (lf 3318163) (lf 10403111059) (lf 10403111059)) (node (lf 15906218155) (lf 139650057355316) (lf 15906218155) (lf 15906218155)) (lf 125907840344261) (lf 140202699579599)) (node (node (lf 252219172996694036) (lf 3277119) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 33538930286629) (lf 128658296356966) (lf 33538930286629) (lf 33538930286629)) (lf 58829979607107) (lf 60480052314150)) (node (node (lf 4228112411) (lf 14228168788) (lf 4228112411) (lf 4228112411)) (lf 12416622745) (lf 1080978823225868432) (lf 1071986469458493610))) (node (node (node (lf 1417349) (lf 811059) (lf 1417349) (lf 1417349)) (node (lf 252224121671548936) (lf 1966225) (lf 252224121671548936) (lf 252224121671548936)) (lf 17114325167) (lf 6241869909)) (node (node (lf 86321931657363) (lf 3293455) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449600047) (lf 119859250413626) (lf 7449600047) (lf 7449600047)) (lf 56630687883331) (lf 1859683)) (node (node (lf 7969822190145161560200) (lf 3178833) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 828761849185206420) (lf 6241787981) (lf 132506789404901)) (node (node (lf 1318945) (lf 16912523388) (lf 1318945) (lf 1318945)) (lf 34638576115739) (lf 50583239802900) (lf 132507057873101)))) (node (node (node (node (lf 548883) (lf 69826438324327) (lf 548883) (lf 548883)) (node (lf 29140078338083) (lf 14228185172) (lf 29140078338083) (lf 29140078338083)) (lf 1548349) (lf 47834259308566)) (node (node (lf 1695879) (lf 2089087) (lf 1695879) (lf 1695879)) (node (lf 58827831877675) (lf 138548666662936) (lf 58827831877675) (lf 58827831877675)) (lf 1548449) (lf 139103053717709)) (node (node (lf 30238650327059) (lf 3178789) (lf 30238650327059) (lf 30238650327059)) (node (lf 132503030833321) (lf 125358553464916) (lf 132503030833321) (lf 132503030833321)) (lf 360328107062231048) (lf 59380406698052)) (node (node (lf 1286173) (lf 3244399) (lf 1286173) (lf 1286173)) (lf 855785096552530070) (lf 5302214727) (lf 9150666052579048063176))) (node (node (node (lf 73735) (lf 132507192058031) (lf 73735) (lf 73735)) (node (lf 1026919682362613892) (lf 16912539772) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 139100906021045) (lf 119311441666201)) (node (node (lf 1812111379) (lf 2072825) (lf 1812111379) (lf 1812111379)) (node (lf 3020251173) (lf 100067638165556) (lf 3020251173) (lf 3020251173)) (lf 55530236715075) (lf 52232909938767)) (node (node (lf 118209782210711) (lf 3195187) (lf 118209782210711) (lf 118209782210711)) (node (lf 12550840499) (lf 126458467762266) (lf 12550840499) (lf 12550840499)) (lf 128106595131529) (lf 1062977070778040484)) (node (node (lf 12684894365) (lf 10201636888) (lf 12684894365) (lf 12684894365)) (lf 11511308765289750265880) (lf 8781650092566125297862) (lf 495455339819909162))) (node (node (node (lf 7379454313395251101828) (lf 132507192107217) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 100617059377319) (lf 14228267092) (lf 100617059377319) (lf 100617059377319)) (lf 69823216705567) (lf 414381199000682522)) (node (node (lf 1220629) (lf 3211529) (lf 1220629) (lf 1220629)) (node (lf 15906218149) (lf 117659958689846) (lf 15906218149) (lf 15906218149)) (lf 1026932878649892996) (lf 1144036915530088606)) (node (node (lf 88520954929301) (lf 3195205) (lf 88520954929301) (lf 88520954929301)) (node (lf 270246767524986900) (lf 139653412798566) (lf 270246767524986900) (lf 270246767524986900)) (lf 120410416455883) (lf 131407277777095)) (node (node (lf 6375858207) (lf 14630821978) (lf 6375858207) (lf 6375858207)) (lf 136901614280857) (lf 5704933395) (lf 68726792478821))) (node (node (node (lf 918828892453732484) (lf 1851570) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716168335525) (lf 16912621692) (lf 101716168335525) (lf 101716168335525)) (lf 140200551866551) (lf 68725718605909)) (node (node (lf 117108525670547) (lf 3227925) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040468655) (lf 16107651130) (lf 16040468655) (lf 16040468655)) (lf 98531217821735768159698950) (lf 6778806307)) (node (node (lf 50031738707987) (lf 3195219) (lf 50031738707987) (lf 50031738707987)) (lf 34638441930791) (lf 7315628109) (lf 136905372803303)) (node (node (lf 10805829789) (lf 1187847) (lf 10805829789) (lf 10805829789)) (lf 279255615845777434) (lf 121510599237781) (lf 130307900350637)))) (node (node (node (node (lf 1204359) (lf 69826438324271) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 14630838362) (lf 55528894308389) (lf 55528894308389)) (lf 68723570860077) (lf 119311441649815)) (node (node (lf 927837191354318982) (lf 8523595838) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994520702001000833058) (lf 102265856147496) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 855787295642878112) (lf 1135028616763637916)) (node (node (lf 84022336846697872777953286) (lf 3162407) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1466419) (lf 136353669906516) (lf 1466419) (lf 1466419)) (lf 114912455614661) (lf 59380406452260)) (node (node (lf 6241361947) (lf 3252619) (lf 6241361947) (lf 6241361947)) (lf 1515577) (lf 7449731143) (lf 9150666052579047833768))) (node (node (node (lf 1122439) (lf 131407411994799) (lf 1122439) (lf 1122439)) (node (lf 30239321546787) (lf 10201735192) (lf 30239321546787) (lf 30239321546787)) (lf 12685058205) (lf 136903762026649)) (node (node (lf 3422740499) (lf 3162371) (lf 3422740499) (lf 3422740499)) (node (lf 4094042157) (lf 117659824472116) (lf 4094042157) (lf 4094042157)) (lf 46734412161093) (lf 69825364451359)) (node (node (lf 7896026205551489900678) (lf 3277113) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12550824083) (lf 138553095848026) (lf 12550824083) (lf 12550824083)) (lf 7969930299079227113608) (lf 1062977070777794724)) (node (node (lf 14832607389) (lf 12080685108) (lf 14832607389) (lf 14832607389)) (lf 136901614297269) (lf 5436448841) (lf 130307900334283))) (node (node (node (lf 368669) (lf 16175194321) (lf 368669) (lf 368669)) (node (lf 819750800968704134) (lf 14630920282) (lf 819750800968704134) (lf 819750800968704134)) (lf 11732696719070832476190) (lf 121510733373595)) (node (node (lf 46732801122323) (lf 3244301) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719399) (lf 128655075131446) (lf 3288719399) (lf 3288719399)) (lf 1630279) (lf 6376103969)) (node (node (lf 119307817394325) (lf 3162439) (lf 119307817394325) (lf 119307817394325)) (node (lf 101716973740197) (lf 139653681234026) (lf 101716973740197) (lf 101716973740197)) (lf 119860593524939) (lf 127008828350631)) (node (node (lf 14966595743) (lf 15436128358) (lf 14966595743) (lf 14966595743)) (lf 136901614182553) (lf 6107586627) (lf 68726792478765))) (node (node (node (lf 253959) (lf 16711884985) (lf 253959) (lf 253959)) (node (lf 128105521160359) (lf 98966247473176) (lf 128105521160359) (lf 128105521160359)) (lf 140200551833759) (lf 8389369941)) (node (node (lf 117110136316053) (lf 3227927) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226791) (lf 116561655005256) (lf 12819226791) (lf 12819226791)) (lf 127008023109831) (lf 7181459523)) (node (node (lf 102815008792731) (lf 3178845) (lf 102815008792731) (lf 102815008792731)) (lf 30239992635415) (lf 15906480331) (lf 136904835915945)) (node (node (lf 2617548835) (lf 10201653272) (lf 2617548835) (lf 2617548835)) (lf 103916399648939) (lf 990910679573102740) (lf 132507057823949)))) (node (node (node (node (lf 172037) (lf 13503584176538449985582) (lf 172037) (lf 172037)) (node (lf 88255274414894044026257412) (lf 15436144742) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 11658617006051033448476) (lf 122060287959190)) (node (node (lf 401425) (lf 17114587327) (lf 401425) (lf 401425)) (node (lf 129204361732267) (lf 119858042454056) (lf 129204361732267) (lf 129204361732267)) (lf 6644342851) (lf 6376087631)) (node (node (lf 100615582834835) (lf 3162411) (lf 100615582834835) (lf 100615582834835)) (node (lf 3557187603) (lf 125358687682646) (lf 3557187603) (lf 3557187603)) (lf 119311039013063) (lf 130307497681093)) (node (node (lf 4093878293) (lf 1105925) (lf 4093878293) (lf 4093878293)) (lf 31339772715033) (lf 14966989007) (lf 61030211084331))) (node (node (node (lf 1122313) (lf 140203773452463) (lf 1122313) (lf 1122313)) (node (lf 56628540153895) (lf 12080783412) (lf 56628540153895) (lf 56628540153895)) (lf 139100905971885) (lf 1117012018962530456)) (node (node (lf 3025491222364862709779) (lf 3227907) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 7315365933) (lf 128654940913716) (lf 7315365933) (lf 7315365933)) (lf 97926090784102505085681668) (lf 140202699612375)) (node (node (lf 13745439023113) (lf 3309885) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339638579221) (lf 16107995236) (lf 31339638579221) (lf 31339638579221)) (lf 8560262142083443753096) (lf 61029808136231)) (node (node (lf 2214846487) (lf 12483338298) (lf 2214846487) (lf 2214846487)) (lf 101717107875993) (lf 132505178595529) (lf 131407411962027))) (node (node (node (lf 1286289) (lf 16175145169) (lf 1286289) (lf 1286289)) (node (lf 1384489) (lf 15436226662) (lf 1384489) (lf 1384489)) (lf 17114325179) (lf 999920078253801626)) (node (node (lf 46732801187861) (lf 3162383) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243499) (lf 139650191573046) (lf 4228243499) (lf 4228243499)) (lf 56630151028807) (lf 6308986912)) (node (node (lf 7969714099905612644488) (lf 3342663) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103915996881045) (lf 138555109113976) (lf 103915996881045) (lf 103915996881045)) (lf 5167996997) (lf 8781695141208057757862)) (node (node (lf 12819095703) (lf 1966213) (lf 12819095703) (lf 12819095703)) (lf 34638710399019) (lf 51132995625029) (lf 13429788191944845393964))) (node (node (node (lf 647199) (lf 8389492828) (lf 647199) (lf 647199)) (node (lf 128104984289417) (lf 116558433779736) (lf 128104984289417) (lf 128104984289417)) (lf 12819341473) (lf 68725718556749)) (node (node (lf 7822230220957683957892) (lf 3244315) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1450033) (lf 126457259802696) (lf 1450033) (lf 1450033)) (lf 1035945575865442438) (lf 15772459235)) (node (node (lf 120409073885339) (lf 3309923) (lf 120409073885339) (lf 120409073885339)) (lf 252231819058266134) (lf 14832738501) (lf 132506789388457)) (node (node (lf 2886000675) (lf 12080701492) (lf 2886000675) (lf 2886000675)) (lf 105015911276699) (lf 990910679573102740) (lf 139104127590573))))) (node (node (node (node (node (lf 155655) (lf 9298226494919463764140) (lf 155655) (lf 155655)) (node (lf 24741763391523) (lf 13422362631) (lf 24741763391523) (lf 24741763391523)) (lf 855787295844155546) (lf 52232641372183)) (node (node (lf 1695889) (lf 16980484317) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034123400) (lf 128653061865496) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1548473) (lf 121510733455517)) (node (node (lf 30238650343447) (lf 3277089) (lf 30238650343447) (lf 30238650343447)) (node (lf 132503030849705) (lf 139651399532616) (lf 132503030849705) (lf 132503030849705)) (lf 44535120437257) (lf 59930162520101)) (node (node (lf 837756402579759250) (lf 3342701) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015642841255) (lf 5436465223) (lf 136905372803241))) (node (node (node (lf 1351813) (lf 132507192090799) (lf 1351813) (lf 1351813)) (node (lf 125906229502117) (lf 16643981319) (lf 125906229502117) (lf 125906229502117)) (lf 16980091067) (lf 136903762043093)) (node (node (lf 1712273) (lf 2089209) (lf 1712273) (lf 1712273)) (node (lf 128655344107691) (lf 136350717116456) (lf 128655344107691) (lf 128655344107691)) (lf 3615931174303144902723) (lf 6376054815)) (node (node (lf 100615985488019) (lf 3211569) (lf 100615985488019) (lf 100615985488019)) (node (lf 3959840787) (lf 138552827412566) (lf 3959840787) (lf 3959840787)) (lf 128107132035269) (lf 128108474179749)) (node (node (lf 12684861595) (lf 1089553) (lf 12684861595) (lf 12684861595)) (lf 66524279119897) (lf 14966972615) (lf 61030076801067))) (node (node (node (lf 110512261243017) (lf 9372026984762097385646) (lf 110512261243017) (lf 110512261243017)) (node (lf 88858040197222780681601030) (lf 13422362641) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 34638576148511) (lf 423388948615282762)) (node (node (lf 12013723795) (lf 3326211) (lf 12013723795) (lf 12013723795)) (node (lf 11879686309) (lf 102266795671606) (lf 11879686309) (lf 11879686309)) (lf 125908377215173) (lf 140202699579551)) (node (node (lf 252215324504653832) (lf 3309887) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 33538930286613) (lf 16108011622) (lf 33538930286613) (lf 33538930286613)) (lf 12175256455500821782594) (lf 495452590436827174)) (node (node (lf 6375596059) (lf 14362001413) (lf 6375596059) (lf 6375596059)) (lf 16711622837) (lf 5839167571) (lf 1062978719843958954))) (node (node (node (lf 1417373) (lf 679987) (lf 1417373) (lf 1417373)) (node (lf 252227970163589128) (lf 16643981329) (lf 252227970163589128) (lf 252227970163589128)) (lf 17114325151) (lf 6241869901)) (node (node (lf 99516071190675) (lf 3326223) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702699) (lf 125356808634426) (lf 11879702699) (lf 11879702699)) (lf 56630687948871) (lf 6913040483)) (node (node (lf 1269787) (lf 3211601) (lf 1269787) (lf 1269787)) (lf 846776247694688404) (lf 7315529805) (lf 136904835916005)) (node (node (lf 2214846489) (lf 17046683653) (lf 2214846489) (lf 2214846489)) (lf 279256166205636650) (lf 46734747664404) (lf 132507057873069)))) (node (node (node (node (lf 548899) (lf 61030076833871) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 14362001415) (lf 55528894275619) (lf 55528894275619)) (lf 33539064504365) (lf 51682885550102)) (node (node (lf 1433759) (lf 69826438225983) (lf 1433759) (lf 1433759)) (node (lf 58827026554915) (lf 139648178307096) (lf 58827026554915) (lf 58827026554915)) (lf 1515697) (lf 139103053717661)) (node (node (lf 47830836371475) (lf 3195173) (lf 47830836371475) (lf 47830836371475)) (node (lf 16174686381) (lf 126458065109076) (lf 16174686381) (lf 16174686381)) (lf 40136872591368) (lf 59380406698020)) (node (node (lf 2214830107) (lf 3285391) (lf 2214830107) (lf 2214830107)) (lf 828762948696850582) (lf 6375989323) (lf 9150666052579048063144))) (node (node (node (lf 188423) (lf 140203907735727) (lf 188423) (lf 188423)) (node (lf 1026919682631049348) (lf 17046683655) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 139100906021037) (lf 136903762043033)) (node (node (lf 3422724115) (lf 2072817) (lf 3422724115) (lf 3422724115)) (node (lf 4094009387) (lf 102266661453876) (lf 4094009387) (lf 4094009387)) (lf 46734412128323) (lf 69825364451415)) (node (node (lf 6715326495144419672198) (lf 3277107) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12148170899) (lf 128657491050586) (lf 12148170899) (lf 12148170899)) (lf 128107668971721) (lf 8707908163813707907236)) (node (node (lf 14832378013) (lf 11274616837) (lf 14832378013) (lf 14832378013)) (lf 12416639157) (lf 1712209) (lf 486447590205374506))) (node (node (node (lf 237585) (lf 16175194345) (lf 237585) (lf 237585)) (node (lf 127005338443943) (lf 14362001425) (lf 127005338443943) (lf 127005338443943)) (lf 69823216672815) (lf 423388398255423514)) (node (node (lf 29138736029715) (lf 3227913) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906349229) (lf 119858981978166) (lf 15906349229) (lf 15906349229)) (lf 1026937276696404100) (lf 1144036915530023070)) (node (node (lf 101715094462613) (lf 3227973) (lf 101715094462613) (lf 101715094462613)) (node (lf 252230719546621972) (lf 16108044394) (lf 252230719546621972) (lf 252230719546621972)) (lf 129206509478091) (lf 131407277777063)) (node (node (lf 10805829787) (lf 15301640197) (lf 10805829787) (lf 10805829787)) (lf 12416524441) (lf 6107619411) (lf 59930565189709))) (node (node (node (lf 253969) (lf 2039929) (lf 253969) (lf 253969)) (node (lf 92919941079177) (lf 17046683665) (lf 92919941079177) (lf 92919941079177)) (lf 140200551866543) (lf 68725718605901)) (node (node (lf 117110136283283) (lf 3277077) (lf 117110136283283) (lf 117110136283283)) (node (lf 11745452199) (lf 136351925076026) (lf 11745452199) (lf 11745452199)) (lf 118211393167559) (lf 7181492323)) (node (node (lf 10404224882845128286226) (lf 3227987) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638441930775) (lf 14027432139) (lf 132506789404873)) (node (node (lf 10805829785) (lf 1105937) (lf 10805829785) (lf 10805829785)) (lf 105016045559987) (lf 119311307415701) (lf 139104127639757)))) (node (node (node (node (lf 9798992004) (lf 69826438291535) (lf 9798992004) (lf 9798992004)) (node (lf 55528894341157) (lf 15301640199) (lf 55528894341157) (lf 55528894341157)) (lf 68723570860061) (lf 122609976533143)) (node (node (lf 1187857) (lf 69826371108926) (lf 1187857) (lf 1187857)) (node (lf 10994736874783114616866) (lf 109962437656616) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 4765294659) (lf 1135028616360984732)) (node (node (lf 84023517438318590189256710) (lf 3211559) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691421747) (lf 138552693194836) (lf 3691421747) (lf 3691421747)) (lf 119310502125765) (lf 130307766132963)) (node (node (lf 2214830101) (lf 3187075) (lf 2214830101) (lf 2214830101)) (lf 31339772813353) (lf 7449862223) (lf 9150666052578913616040))) (node (node (node (lf 1237127) (lf 140203773485263) (lf 1237127) (lf 1237127)) (node (lf 56627600613411) (lf 11274616849) (lf 56627600613411) (lf 56627600613411)) (lf 16980091061) (lf 136903761928345)) (node (node (lf 5570224147) (lf 3187075) (lf 5570224147) (lf 5570224147)) (node (lf 7315267629) (lf 119858847760436) (lf 7315267629) (lf 7315267629)) (lf 55530505183301) (lf 69825364418639)) (node (node (lf 7896026205551422750854) (lf 3309881) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 837769598330101906) (lf 139652607492186) (lf 837769598330101906) (lf 837769598330101906)) (lf 8560226109437932765320) (lf 1892455)) (node (node (lf 8117414157133615939732) (lf 12214255621) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12416639145) (lf 12396576851988690042896) (lf 130307900334251))) (node (node (node (lf 630813) (lf 16175177961) (lf 630813) (lf 630813)) (node (lf 1035923583082487942) (lf 15301640209) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 12819325111) (lf 122610245001371)) (node (node (lf 29139004497941) (lf 3260685) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228259887) (lf 16107618358) (lf 4228259887) (lf 4228259887)) (lf 47833655337027) (lf 6376005665)) (node (node (lf 119309428007061) (lf 3211591) (lf 119309428007061) (lf 119309428007061)) (node (lf 103915996995749) (lf 16644964472) (lf 103915996995749) (lf 103915996995749)) (lf 128656686547147) (lf 131407143297191)) (node (node (lf 10671579287) (lf 15704342533) (lf 10671579287) (lf 10671579287)) (lf 9150418326558640242840) (lf 6107586579) (lf 68726792429645))) (node (node (node (lf 385031) (lf 136904768684216) (lf 385031) (lf 385031)) (node (lf 128104984289445) (lf 100065759117336) (lf 128104984289445) (lf 128104984289445)) (lf 9371806279240076607646) (lf 6241820701)) (node (node (lf 117110136348821) (lf 3277079) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452263) (lf 117661166649416) (lf 16040452263) (lf 16040452263)) (lf 963883583378350214) (lf 7181459491)) (node (node (lf 120407194837147) (lf 3342685) (lf 120407194837147) (lf 120407194837147)) (lf 34638307581975) (lf 14027432133) (lf 128108608430249)) (node (node (lf 2885984291) (lf 11274616839) (lf 2885984291) (lf 2885984291)) (lf 103916399648923) (lf 120960776315028) (lf 132507057823917)))) (node (node (node (node (lf 303109) (lf 13503584176538181550126) (lf 303109) (lf 303109)) (node (lf 88255274414894044227608580) (lf 15704342535) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 11658900734477227884572) (lf 118761685827734)) (node (node (lf 663569) (lf 140203773386943) (lf 663569) (lf 663569)) (node (lf 129205167038635) (lf 125355600674856) (lf 129205167038635) (lf 129205167038635)) (lf 5033746499) (lf 8523604059)) (node (node (lf 118207768879251) (lf 3195179) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959873587) (lf 126458199326806) (lf 3959873587) (lf 3959873587)) (lf 128107132035271) (lf 130307497681061)) (node (node (lf 6241361941) (lf 1089543) (lf 6241361941) (lf 6241361941)) (lf 66524279136297) (lf 16040730831) (lf 59930565173323))) (node (node (node (lf 40134926082057) (lf 9372026984762366017742) (lf 40134926082057) (lf 40134926082057)) (node (lf 30239724199971) (lf 12214255633) (lf 30239724199971) (lf 30239724199971)) (lf 139100905971869) (lf 1117012018962432152)) (node (node (lf 10134659219) (lf 3252619) (lf 10134659219) (lf 10134659219)) (node (lf 11879686315) (lf 16107601972) (lf 11879686315) (lf 11879686315)) (lf 97926681079912863791333380) (lf 122610245099679)) (node (node (lf 18143619768329) (lf 3162431) (lf 18143619768329) (lf 18143619768329)) (node (lf 33538661834789) (lf 136354743648356) (lf 33538661834789) (lf 33538661834789)) (lf 1663051) (lf 60480052543558)) (node (node (lf 4228128799) (lf 13422362629) (lf 4228128799) (lf 4228128799)) (lf 136901614297257) (lf 132505178579145) (lf 129207851638955))) (node (node (node (lf 1417361) (lf 16175145137) (lf 1417361) (lf 1417361)) (node (lf 22542605918217) (lf 15704342545) (lf 22542605918217) (lf 22542605918217)) (lf 12819292335) (lf 120960977551514)) (node (node (lf 83417800140907063963435012) (lf 3211535) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449468971) (lf 109963645616186) (lf 7449468971) (lf 7449468971)) (lf 56630687899719) (lf 51683221176352)) (node (node (lf 7969822190145161576596) (lf 3162443) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 6936804533563976614036) (lf 139654620758136) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 6241755211) (lf 1044962122311188646)) (node (node (lf 14966579351) (lf 16643981317) (lf 14966579351) (lf 14966579351)) (lf 34638710399003) (lf 51132995624981) (lf 13429788191944442740780))) (node (node (node (lf 647215) (lf 8389492796) (lf 647215) (lf 647215)) (node (lf 6789194545579406164104) (lf 117657945423896) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1564861) (lf 68725718556701)) (node (node (lf 7822230220957885309060) (lf 3277083) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1369121227842879504) (lf 128656283091016) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1646665) (lf 15772475619)) (node (node (lf 102815008776339) (lf 3178861) (lf 102815008776339) (lf 102815008776339)) (lf 279253966913847318) (lf 15906480325) (lf 136904835899593)) (node (node (lf 3422871587) (lf 12214255623) (lf 3422871587) (lf 3422871587)) (lf 105015911211163) (lf 1761367) (lf 9298240007368016167116))))) (node (node (node (node (node (lf 286727) (lf 9298240007367613317292) (lf 286727) (lf 286727)) (node (lf 29139809902627) (lf 13422878792) (lf 29139809902627) (lf 29139809902627)) (lf 846779546229620890) (lf 51682885648454)) (node (node (lf 1302663) (lf 16980353213) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034107016) (lf 16107372568) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12685025441) (lf 139103053766861)) (node (node (lf 47830836387863) (lf 3293473) (lf 47830836387863) (lf 47830836387863)) (node (lf 16174686383) (lf 117661971955796) (lf 16174686383) (lf 16174686383)) (lf 43985364631620) (lf 55531981545509)) (node (node (lf 981871590655615122) (lf 3162479) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015642742935) (lf 6376005711) (lf 132506789159081))) (node (node (node (lf 1613957) (lf 140203907735783) (lf 1613957) (lf 1613957)) (node (lf 810742502202318980) (lf 16644104312) (lf 810742502202318980) (lf 810742502202318980)) (lf 103916399665325) (lf 119311441764505)) (node (node (lf 1204243) (lf 2089201) (lf 1204243) (lf 1204243)) (node (lf 128655344124075) (lf 138549740404776) (lf 128655344124075) (lf 128655344124075)) (lf 1613893) (lf 8523604047)) (node (node (lf 118208171532435) (lf 3244337) (lf 118208171532435) (lf 118208171532435)) (node (lf 92484965266054652776169490) (lf 139652339056726) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 128107668906181) (lf 130307497435301)) (node (node (lf 14832345243) (lf 1187973) (lf 14832345243) (lf 14832345243)) (lf 66524279021593) (lf 16040714439) (lf 495455339820105802))) (node (node (node (lf 6198790635083801870468) (lf 9372022478413690945710) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 88859811084653856798556166) (lf 13422960712) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216705591) (lf 423388948615282714)) (node (node (lf 12013756563) (lf 3350935) (lf 12013756563) (lf 12013756563)) (node (lf 15906250925) (lf 109963377180726) (lf 15906250925) (lf 15906250925)) (lf 125908377247941) (lf 1144036915530088654)) (node (node (lf 252219172996694024) (lf 3350935) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 33538661720085) (lf 136354877866086) (lf 33538661720085) (lf 33538661720085)) (lf 12175328513094859710530) (lf 128108608643271)) (node (node (lf 4228112407) (lf 14362386518) (lf 4228112407) (lf 4228112407)) (lf 101716973658265) (lf 6107603027) (lf 1071985919098699946))) (node (node (node (lf 1679517) (lf 6577340466) (lf 1679517) (lf 1679517)) (node (lf 252227970163572744) (lf 16644186232) (lf 252227970163572744) (lf 252227970163572744)) (lf 105015911309487) (lf 8389369947)) (node (node (lf 117108257235091) (lf 3178773) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702695) (lf 126456320278586) (lf 11879702695) (lf 11879702695)) (lf 98530627489893313900199942) (lf 7181475939)) (node (node (lf 50031738724379) (lf 3342673) (lf 50031738724379) (lf 50031738724379)) (lf 846777897163456660) (lf 6241755205) (lf 128108608659657)) (node (node (lf 2214830105) (lf 17046741118) (lf 2214830105) (lf 2214830105)) (lf 279256166205636634) (lf 50583239688212) (lf 139104127639781)))) (node (node (node (node (lf 9518817198302440767492) (lf 61030076833839) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078370853) (lf 14362402902) (lf 29140078370853) (lf 29140078370853)) (lf 33539064504349) (lf 122610110881991)) (node (node (lf 1695903) (lf 8523726942) (lf 1695903) (lf 1695903)) (node (lf 58827831894059) (lf 98967321215016) (lf 58827831894059) (lf 58827831894059)) (lf 1515681) (lf 1135028616763703500)) (node (node (lf 47832446984211) (lf 3227941) (lf 47832446984211) (lf 47832446984211)) (node (lf 16174686377) (lf 128657088397396) (lf 16174686377) (lf 16174686377)) (lf 43985364631560) (lf 55531914428452)) (node (node (lf 1946378261) (lf 3309935) (lf 1946378261) (lf 1946378261)) (lf 855785096552431766) (lf 7449731147) (lf 8855486620552901755048))) (node (node (node (lf 319495) (lf 140203773485287) (lf 319495) (lf 319495)) (node (lf 8412526040113757855876) (lf 17046757502) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139100906021021) (lf 136903762026697)) (node (node (lf 5570207763) (lf 2040049) (lf 5570207763) (lf 5570207763)) (node (lf 7315234859) (lf 109963242962996) (lf 7315234859) (lf 7315234859)) (lf 55530505150531) (lf 52232909938719)) (node (node (lf 7895918115861830975622) (lf 3178809) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12550856883) (lf 16107913306) (lf 12550856883) (lf 12550856883)) (lf 128107668906121) (lf 1044961022799544484)) (node (node (lf 12684861589) (lf 11275378728) (lf 12684861589) (lf 12684861589)) (lf 101717107974313) (lf 5436465229) (lf 495454789460115498))) (node (node (node (lf 368657) (lf 132507192074449) (lf 368657) (lf 368657)) (node (lf 127005875314855) (lf 14362484822) (lf 127005875314855) (lf 127005875314855)) (lf 69823216672799) (lf 122610379350219)) (node (node (lf 46730922074131) (lf 3178765) (lf 46730922074131) (lf 46730922074131)) (node (lf 8707709976289488486564) (lf 125356540198966) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1026937276964839556) (lf 1144036915261587614)) (node (node (lf 119307280507029) (lf 3260741) (lf 119307280507029) (lf 119307280507029)) (node (lf 270245118056103956) (lf 136355146301546) (lf 270245118056103956) (lf 270245118056103956)) (lf 129207314784459) (lf 128108608413863)) (node (node (lf 10805829783) (lf 15301910628) (lf 10805829783) (lf 10805829783)) (lf 16711622825) (lf 5839151171) (lf 59930565189677))) (node (node (node (lf 385041) (lf 16712016089) (lf 385041) (lf 385041)) (node (lf 128104447402149) (lf 17046839422) (lf 128104447402149) (lf 128104447402149)) (lf 140200551866527) (lf 68725718605853)) (node (node (lf 99516339658901) (lf 3162391) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226795) (lf 138550948364346) (lf 12819226795) (lf 12819226795)) (lf 127007486189767) (lf 6913024067)) (node (node (lf 10404368998033204142098) (lf 3277139) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638307680295) (lf 13758980293) (lf 132506789404841)) (node (node (lf 10805813401) (lf 1187975) (lf 10805813401) (lf 10805813401)) (lf 105016045559979) (lf 121510330671253) (lf 139104127639725)))) (node (node (node (node (lf 1089541) (lf 69826438291503) (lf 1089541) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 15301927012) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723570810925) (lf 122060287959238)) (node (node (lf 139273) (lf 17114718431) (lf 139273) (lf 139273)) (node (lf 10994736881380318609451) (lf 116559507521576) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 5033730115) (lf 1826911)) (node (node (lf 84023517546408279781031942) (lf 3227943) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3959857203) (lf 139652204838996) (lf 3959857203) (lf 3959857203)) (lf 128106595147973) (lf 128108474425541)) (node (node (lf 4093911069) (lf 3219847) (lf 4093911069) (lf 4093911069)) (lf 31339772813337) (lf 14027448523) (lf 1925227))) (node (node (node (lf 1368199) (lf 140203773485231) (lf 1368199) (lf 1368199)) (node (lf 30239724216359) (lf 11275477032) (lf 30239724216359) (lf 30239724216359)) (lf 16980091053) (lf 1117012018962530504)) (node (node (lf 3422773267) (lf 3195139) (lf 3422773267) (lf 3422773267)) (node (lf 4094009381) (lf 125356405981236) (lf 4094009381) (lf 4094009381)) (lf 55531042054213) (lf 69825364418591)) (node (node (lf 1253401) (lf 3178813) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 126459138850916) (lf 1482805) (lf 1482805)) (lf 8560262138234951729288) (lf 61029808365639)) (node (node (lf 1302559) (lf 12214902838) (lf 1302559) (lf 1302559)) (lf 12416639129) (lf 114912858317001) (lf 130307900137643))) (node (node (node (lf 630829) (lf 16175177937) (lf 630829) (lf 630829)) (node (lf 1035927981128999046) (lf 15302008932) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 12819325103) (lf 122060556427466)) (node (node (lf 46731190542357) (lf 3293453) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449485359) (lf 136351656640566) (lf 7449485359) (lf 7449485359)) (lf 56629748359235) (lf 6241787937)) (node (node (lf 119307817394313) (lf 3227975) (lf 119307817394313) (lf 119307817394313)) (node (lf 99517816152213) (lf 16913399932) (lf 99517816152213) (lf 99517816152213)) (lf 1679437) (lf 1071984270166999238)) (node (node (lf 12819095707) (lf 15704563818) (lf 12819095707) (lf 12819095707)) (lf 1531963) (lf 102157552558725185994768402) (lf 68726792429613))) (node (node (node (lf 647175) (lf 2072701) (lf 647175) (lf 647175)) (node (lf 101716168319113) (lf 102264782405656) (lf 101716168319113) (lf 101716168319113)) (lf 12819341497) (lf 8389369933)) (node (node (lf 6641530511650192507012) (lf 3162395) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040583343) (lf 119860189937736) (lf 16040583343) (lf 16040583343)) (lf 1035941177416278150) (lf 106993846205060452603936802)) (node (node (lf 102814874558611) (lf 3318163) (lf 102814874558611) (lf 102814874558611)) (lf 279253966913945638) (lf 14832771277) (lf 136905372803301)) (node (node (lf 3422855203) (lf 11275395112) (lf 3422855203) (lf 3422855203)) (lf 103916399583387) (lf 118761551593620) (lf 139104396091565)))) (node (node (node (node (lf 565253) (lf 132507192090855) (lf 565253) (lf 565253)) (node (lf 99517413531813) (lf 15704580202) (lf 99517413531813) (lf 99517413531813)) (lf 12685107381) (lf 999917878962077846)) (node (node (lf 1187977) (lf 140203706269886) (lf 1187977) (lf 1187977)) (node (lf 129205167055019) (lf 126455112319016) (lf 129205167055019) (lf 129205167055019)) (lf 5570617411) (lf 6376087583)) (node (node (lf 100615985504407) (lf 3244331) (lf 100615985504407) (lf 100615985504407)) (node (lf 3691405347) (lf 128657222615126) (lf 3691405347) (lf 3691405347)) (lf 114912455614601) (lf 125909316706469)) (node (node (lf 6241624093) (lf 1106053) (lf 6241624093) (lf 6241624093)) (lf 66524279136281) (lf 13893198023) (lf 59930565173291))) (node (node (node (lf 79790579942186610048679940) (lf 9372026984762366017710) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628003266595) (lf 12215001142) (lf 56628003266595) (lf 56628003266595)) (lf 9298010295745849426076) (lf 1117012018828214424)) (node (node (lf 10403094675) (lf 3260675) (lf 10403094675) (lf 10403094675)) (node (lf 11611234469) (lf 136351522422836) (lf 11611234469) (lf 11611234469)) (lf 97926681115943859833552900) (lf 140202699612367)) (node (node (lf 18143619751945) (lf 3211583) (lf 18143619751945) (lf 18143619751945)) (node (lf 33538661834773) (lf 138553766936676) (lf 33538661834773) (lf 33538661834773)) (lf 58829040083011) (lf 60480052543526)) (node (node (lf 6375612447) (lf 13422862408) (lf 6375612447) (lf 6375612447)) (lf 136901614297241) (lf 941365585509941392) (lf 1071986469458690250))) (node (node (node (lf 1679505) (lf 8892402629997261095088) (lf 1679505) (lf 1679505)) (node (lf 2066251531580122365960) (lf 15704662122) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 12819292319) (lf 122060489179290)) (node (node (lf 83418980732527781374738436) (lf 3244303) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228243495) (lf 116560715481146) (lf 4228243495) (lf 4228243495)) (lf 47834057990211) (lf 6308888608)) (node (node (lf 7969822186296669536392) (lf 3195211) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 846777897163571364) (lf 139654889193596) (lf 846777897163571364) (lf 846777897163571364)) (lf 7315497035) (lf 1071984270166769830)) (node (node (lf 14966841503) (lf 16644087928) (lf 14966841503) (lf 14966841503)) (lf 33539064487963) (lf 46734814781461) (lf 132507057873125))) (node (node (node (lf 9961593105864873607174) (lf 8389361724) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123428) (lf 119856968712216) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1564857) (lf 105181121517887267174711324)) (node (node (lf 1237015) (lf 3178785) (lf 1237015) (lf 1237015)) (node (lf 97318524526761) (lf 16107765832) (lf 97318524526761) (lf 97318524526761)) (lf 44535120453701) (lf 128658297356515)) (node (node (lf 120407194820755) (lf 3195245) (lf 120407194820755) (lf 120407194820755)) (lf 279253416822489110) (lf 15906611405) (lf 136904835899561)) (node (node (lf 6644129827) (lf 12214919222) (lf 6644129827) (lf 6644129827)) (lf 102816351084699) (lf 52232641470535) (lf 9298240007368016167084))))) (node (node (node (node (node (lf 286739) (lf 1957999) (lf 286739) (lf 286739)) (node (lf 55528088969251) (lf 14227767303) (lf 55528088969251) (lf 55528088969251)) (lf 855786745484361882) (lf 51682885648406)) (node (node (lf 1433735) (lf 139104060407996) (lf 1433735) (lf 1433735)) (node (lf 1400875) (lf 136349643374616) (lf 1400875) (lf 1400875)) (lf 1548465) (lf 139103053766813)) (node (node (lf 47832447000599) (lf 3326241) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879686313) (lf 119860995244116) (lf 11879686313) (lf 11879686313)) (lf 360328107062231048) (lf 59930162274341)) (node (node (lf 981886983952629915) (lf 3211631) (lf 981886983952629915) (lf 981886983952629915)) (lf 855785096552530086) (lf 7449747535) (lf 136904835670185))) (node (node (node (lf 1105927) (lf 132507192058063) (lf 1105927) (lf 1105927)) (node (lf 1026915284316102788) (lf 16912449543) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 103916399665309) (lf 136903762043081)) (node (node (lf 1543675923) (lf 16980582641) (lf 1543675923) (lf 1543675923)) (node (lf 1417261) (lf 139649252048936) (lf 1417261) (lf 1417261)) (lf 46734143692867) (lf 8523603999)) (node (node (lf 118209782145171) (lf 3309873) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282405043) (lf 125358956118106) (lf 12282405043) (lf 12282405043)) (lf 119310502109321) (lf 1062977070778040516)) (node (node (lf 10805813397) (lf 10200743941) (lf 10805813397) (lf 10805813397)) (lf 11511025036863824265240) (lf 16040845519) (lf 495455339820105770))) (node (node (node (lf 7379382255801213173892) (lf 16175194349) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 88859811120685952352403462) (lf 14227767313) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823216705583) (lf 423388948615217178)) (node (node (lf 801725406134829203) (lf 3178761) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 12684992677) (lf 116560447045686) (lf 12684992677) (lf 12684992677)) (lf 954875284611965060) (lf 1004422578034032798)) (node (node (lf 252219172996677640) (lf 3178821) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 270246767524986916) (lf 138553901154406) (lf 270246767524986916) (lf 270246767524986916)) (lf 12175328519692063703115) (lf 128108608643239)) (node (node (lf 6375596055) (lf 14630469637) (lf 6375596055) (lf 6375596055)) (lf 136901614280873) (lf 5704933443) (lf 1941613))) (node (node (node (lf 1679533) (lf 1859763) (lf 1679533) (lf 1679533)) (node (lf 97318121824421) (lf 16912449553) (lf 97318121824421) (lf 97318121824421)) (lf 105015911309471) (lf 6241869853)) (node (node (lf 99516339626131) (lf 3195157) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819243183) (lf 128655343566906) (lf 12819243183) (lf 12819243183)) (lf 98531217785703672605851654) (lf 6778806339)) (node (node (lf 50031738740763) (lf 3162451) (lf 50031738740763) (lf 50031738740763)) (lf 1499191) (lf 7315497029) (lf 128108608659625)) (node (node (lf 10625473221738958618640) (lf 139271) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 270248416591036442) (lf 121510599237829) (lf 130307900350669)))) (node (node (node (node (lf 1204357) (lf 69826438324303) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 14630469639) (lf 55528357437477) (lf 55528357437477)) (lf 68723570860085) (lf 122610110881943)) (node (node (lf 1695919) (lf 8523726910) (lf 1695919) (lf 1695919)) (node (lf 58827831861283) (lf 100066832859176) (lf 58827831861283) (lf 58827831861283)) (lf 1450145) (lf 1135028616763703452)) (node (node (lf 47832447049751) (lf 3309861) (lf 47832447049751) (lf 47832447049751)) (node (lf 8855234388183685070992) (lf 16107864148) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 43985364615176) (lf 486444291670442020)) (node (node (lf 4093878299) (lf 3342703) (lf 4093878299) (lf 4093878299)) (lf 855784546461073558) (lf 6375989319) (lf 9150634525732254580904))) (node (node (node (lf 581639) (lf 131407411994831) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 10200743953) (lf 1368103) (lf 1368103)) (lf 12685058221) (lf 119311307448473)) (node (node (lf 1812127763) (lf 139654890193136) (lf 1812127763) (lf 1812127763)) (node (lf 3288703013) (lf 116560312827956) (lf 3288703013) (lf 3288703013)) (lf 55531042021443) (lf 69825364451407)) (node (node (lf 7896026202252887867526) (lf 3211577) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12282388627) (lf 136354072559706) (lf 12282388627) (lf 12282388627)) (lf 8560262142083443769540) (lf 1062975421309026468)) (node (node (lf 14832345237) (lf 12080021509) (lf 14832345237) (lf 14832345237)) (lf 101717107974297) (lf 5436465225) (lf 131407546245323))) (node (node (node (lf 630801) (lf 132507192074417) (lf 630801) (lf 630801)) (node (lf 127005875364007) (lf 14630469649) (lf 127005875364007) (lf 127005875364007)) (lf 11732412989545260630046) (lf 122610379350171)) (node (node (lf 46731190509587) (lf 3195149) (lf 46731190509587) (lf 46731190509587)) (node (lf 1433647) (lf 126456051843126) (lf 1433647) (lf 1433647)) (lf 8412670172896167501956) (lf 6376104017)) (node (node (lf 119307817394327) (lf 3342661) (lf 119307817394327) (lf 119307817394327)) (node (lf 270246767524872212) (lf 138554169589866) (lf 270246767524872212) (lf 270246767524872212)) (lf 129207314800843) (lf 131407143526567)) (node (node (lf 12819112095) (lf 15435874309) (lf 12819112095) (lf 12819112095)) (lf 16711622809) (lf 5839151123) (lf 68726792478797))) (node (node (node (lf 647185) (lf 16712016057) (lf 647185) (lf 647185)) (node (lf 128104984289447) (lf 92369177608216) (lf 128104984289447) (lf 128104984289447)) (lf 140200551833775) (lf 6241820749)) (node (node (lf 117108525703317) (lf 3211543) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452267) (lf 139650460008506) (lf 16040452267) (lf 16040452267)) (lf 127008023060679) (lf 6913024035)) (node (node (lf 87421711769747) (lf 3342675) (lf 87421711769747) (lf 87421711769747)) (lf 34638307680279) (lf 14832738507) (lf 136904835915977)) (node (node (lf 725166411895472272) (lf 10200743943) (lf 725166411895472272) (lf 725166411895472272)) (lf 105016045559963) (lf 120960776315076) (lf 139104396091621)))) (node (node (node (node (lf 73733) (lf 13503516619794991923246) (lf 73733) (lf 73733)) (node (lf 88255274378863047984037892) (lf 15435874311) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723570810909) (lf 999917878962077846)) (node (node (lf 270353) (lf 17114718399) (lf 270353) (lf 270353)) (node (lf 102816082665643) (lf 117659019165736) (lf 102816082665643) (lf 102816082665643)) (lf 5570601027) (lf 6376087639)) (node (node (lf 87421443301523) (lf 3309863) (lf 87421443301523) (lf 87421443301523)) (node (lf 3557187619) (lf 119861129461846) (lf 3557187619) (lf 3557187619)) (lf 110514274869385) (lf 128108474425509)) (node (node (lf 6241394717) (lf 57349) (lf 6241394717) (lf 6241394717)) (lf 66524279136309) (lf 14027448519) (lf 61030211084363))) (node (node (node (lf 1630343) (lf 140203773452495) (lf 1630343) (lf 1630343)) (node (lf 56628003282983) (lf 12080021521) (lf 56628003282983) (lf 56628003282983)) (lf 16980091037) (lf 977398781112287384)) (node (node (lf 5570256915) (lf 3219847) (lf 5570256915) (lf 5570256915)) (node (lf 7315234853) (lf 126455917625396) (lf 7315234853) (lf 7315234853)) (lf 55531042086981) (lf 122610245099727)) (node (node (lf 18143619768341) (lf 3277117) (lf 18143619768341) (lf 18143619768341)) (node (lf 31339638579237) (lf 128658162139236) (lf 31339638579237) (lf 31339638579237)) (lf 8560262142083443769480) (lf 56631493189671)) (node (node (lf 2214846491) (lf 12482723845) (lf 2214846491) (lf 2214846491)) (lf 16711622839) (lf 132505178595533) (lf 131407411962059))) (node (node (node (lf 9887797121271134814212) (lf 16175177905) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1035927981531652230) (lf 15435874321) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 12819325087) (lf 122060556427418)) (node (node (lf 46732801155093) (lf 3326221) (lf 46732801155093) (lf 46732801155093)) (node (lf 3154468903) (lf 138550679928886) (lf 3154468903) (lf 3154468903)) (lf 47834058006599) (lf 6308986960)) (node (node (lf 6789122479188201341064) (lf 3260743) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103916265447573) (lf 17047617662) (lf 103916265447573) (lf 103916265447573)) (lf 5436448843) (lf 1071984270166999206)) (node (node (lf 14966579355) (lf 1966085) (lf 14966579355) (lf 14966579355)) (lf 34638710399027) (lf 1744981) (lf 13429720636300764741676))) (node (node (node (lf 385055) (lf 68726792364093) (lf 385055) (lf 385055)) (node (lf 128105521160357) (lf 109961363914776) (lf 128105521160357) (lf 128105521160357)) (lf 12819341489) (lf 8389369885)) (node (node (lf 7822122132367603810436) (lf 3195163) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8781505959783715651750) (lf 125357748158536) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1035945575462789254) (lf 15504023779)) (node (node (lf 120407060603027) (lf 3228003) (lf 120407060603027) (lf 120407060603027)) (lf 279253966913945622) (lf 15906513101) (lf 132506789388489)) (node (node (lf 6644080675) (lf 12080021511) (lf 6644080675) (lf 6644080675)) (lf 105015911276715) (lf 120960574849172) (lf 139104127590605)))) (node (node (node (node (lf 1122437) (lf 140203907735787) (lf 1122437) (lf 1122437)) (node (lf 125905692598437) (lf 1966087) (lf 125905692598437) (lf 125905692598437)) (lf 12685107373) (lf 122060220711062)) (node (node (lf 1319057) (lf 17114833137) (lf 1319057) (lf 1319057)) (node (lf 102266259734699) (lf 128654135607336) (lf 102266259734699) (lf 102266259734699)) (lf 6644359235) (lf 6376054863)) (node (node (lf 118208171548823) (lf 3309867) (lf 118208171548823) (lf 118208171548823)) (node (lf 3691405331) (lf 16107880534) (lf 3691405331) (lf 3691405331)) (lf 128107668906183) (lf 130307766132933)) (node (node (lf 10805813403) (lf 139269) (lf 10805813403) (lf 10805813403)) (lf 31339638497305) (lf 14966972619) (lf 59930564976683))) (node (node (node (lf 79791760533807327459983364) (lf 8855513644349823500462) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628540137507) (lf 12482723857) (lf 56628540137507) (lf 56628540137507)) (lf 1564735) (lf 1794139)) (node (node (lf 12013707411) (lf 3293443) (lf 12013707411) (lf 12013707411)) (node (lf 12684992683) (lf 138550545711156) (lf 12684992683) (lf 12684992683)) (lf 117111747322053) (lf 140202699612319)) (node (node (lf 31338296188937) (lf 3244351) (lf 31338296188937) (lf 31338296188937)) (node (lf 29140480991253) (lf 139653278580836) (lf 29140480991253) (lf 29140480991253)) (lf 58829979623499) (lf 56631426072614)) (node (node (lf 2080595991) (lf 14227767301) (lf 2080595991) (lf 2080595991)) (lf 12416622761) (lf 1080978823360118928) (lf 1071986469458690218))) (node (node (node (lf 1286277) (lf 811091) (lf 1286277) (lf 1286277)) (node (lf 252227970163589156) (lf 1966097) (lf 252227970163589156) (lf 252227970163589156)) (lf 17114325175) (lf 1810525)) (node (node (lf 83418980840616371454885892) (lf 3260687) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7449468967) (lf 117660227125306) (lf 7449468967) (lf 7449468967)) (lf 56630151012419) (lf 6174670880)) (node (node (lf 7969822190145161576584) (lf 3342667) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 846777897163571348) (lf 5436448837) (lf 1071983720075411622)) (node (node (lf 8191210140627843104918) (lf 16912449541) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638576115755) (lf 50583239802948) (lf 139104396091627))) (node (node (node (lf 1302673) (lf 68726725247036) (lf 1302673) (lf 1302673)) (node (lf 8560081976655523119240) (lf 125354526933016) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1564849) (lf 121510733455565)) (node (node (lf 30238247673875) (lf 3211553) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879702701) (lf 136352864600136) (lf 11879702701) (lf 11879702701)) (lf 40136939708425) (lf 1876069)) (node (node (lf 120409073901723) (lf 3244397) (lf 120409073901723) (lf 120409073901723)) (lf 105015777091735) (lf 8707854109071898132676) (lf 128108474212521)) (node (node (lf 3615787041520735256611) (lf 12482723847) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 855787295844221098) (lf 52232641470487) (lf 8855504637150434525356))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x18bc4dd8c2b135e0e5c64b89b3139e09341c6843f08be315a615cbd1134e2fbc31789bb0a2e270c07e8ca113662ffc64b8c2a9943302c1b585171386275c4528c5697df2f8428b89c318160e4407e8ca3135e0e5c4d98ca11376325c4e7824d17de0e2a653c807111d32866058be1194632844d74ca597de0e22651c39117a2269c07e89a1002a03c40ad85f50be606ac2bc8069043a12241b245179946145c4d74ca381fa2f444d386250c36134400e80171946142c4dd4ca398162f84650c39713660e445e889a701fa010c0af8bef09020e2228bc0fd17a2269c312861b0c32168c60583911342266400a80f10a2e05740ad85f50be6010c0e88579012213d4264848f04962fea64fc9ab07360e844d989af064e3034078847b06bd326641387549817326460589af180a26cc07e8be9186226da64ccc0b135e30144d98bd1076a269a64ac7c70e4d323e3b6885c99171a5c36c451797a2269c07880fd1332005430d86190bea17cc28a85a30af213d426487670782145a605cc8f19162f444d38c95185a26fc078862f1376275c64b89cf181632644d94c0b81fa0c9c1c5822f049a302a64ccc99065226dc64e88a513c532762228c3c99330d7c2048c9913c6227c4ef887b10d22e6437b8c9b93a61f244e54c99987a111420e89b6992f007400b8bd6992b2f444d389c30c4a324e4df8c1d186d323e6458bd1134e03f46478c2d137e03c40ad8999002a12241af8c918656004a647c01d0032270c64789bf0bca19c461b4c8f97a2269c07e80f102b617cc30c81e10cbe323634a86d88a2f2f444d380fd1342266400a80f102ba17d430d85170091322e5e883c1134d322637d875498c708bc1c54c098c5621ca5efcc89139d2f4607e8bdf13b62f4408389b318120e8c63189ae99132fe44e54c63981a10fc6314c8780fa113c46f898b128130be11087790e5130265e88107136603f460489e308be30344d7801b0032005c1a5831107120e3c1d9822f185d302600d8019190e30244d74c87981a321621f8c3c99071bac63fc4db0e75315637c886897a303f45ef89db17a231544d983a300360064604cbe9069626dc1888c3108a60ecc1c789ab045e302262acbdf13b60e8c602c01b003231ba5e8cbdf13b62f444d980fd135e303419383ab071631541d289ab049a273c23d8bf9180931565e889b301fa26bc4e18c0d08be278c21f8019002e224462a8146989316146244bd193862f4461bcc3713bd2f4663f8bd0983b007400c8c1c99030ca420e835c98ff26bc444801700322f7c4ed839d028e078443a80fd003622bc62a8891087e0dcc22289b7083a30bc63ec3bf061a124262ac01d0032005c34a86d30da217944df86190c3e18842688c54918b01f446288e298f7103c1f24c798b961a5c3224c7790ce1efa63ac1810cb931ce409888c98e31a5430f4c6f86260d2a636c3b110e531ae0c0840698d31fc40344c6788660d72632c4c30e4d318e61e89e318c3117c6064c5f8dc61cea62ec6e30e7d30c62298c3098b709343ab4c59865a11a42004c57987a278a62ac5071375314e37b8c5189de1d52627c019002e051a626c2f10121312e35286dd1893161c4464c47879a21ca3a1c8090e8523d64c988f4988b1e1c5fe4c439122164c4474c418d82024247bc99511ed30fe1968423080130f6350889098772234170844e98730cb41c48483080130de45589d6986b18142c8888c986710a42004c31865a0e22617c261135530b600e8019184d30ae12689ce985313140344c278b86178a612c32707620e22611c6b71843153c32e4c1f8ff201a260ec6710bc9306e34a888c9833188c4394c1788f60d7260ac76310e5304e22c8b7a98231a6c4484c0f8d2a1862606c32707560e22605c9ab1813006c00b8260980f1aec30f4c05939608841ae4c03861a0a0a600c43500d12ffe19383ad07152ff61e3887297f70efc110827c97f31b8c00e801b0e192fde35c861e97eb199443e4bf389b21cea5f8c6e30e192fbe4cc8015065e004a5f6c99112292fae188886497d30c545f3c01b00320d2a5f2c4ef17a52f8e261853897c3276c5efc8ad13ad2f7627186050b261cea5edc8dd17b326444aa4bd789b6142a354c5cb0d52138c3024bd589a21cea5e9c6210c352f464f188a513ad2f3e00e80170a16160c2874bcd862a103c1a34bcb896a1c325e4c6e30e152f1e26285eb06c610c45e2c42f00d12f0e311861897831cb4394857b0fe601a25dfc72d0e5215ec2634bb78b4a2eda5dec8390b4a02425ddc81d0f892ee637287c90f492ede17a8090976b06040094bb38dca1eb25d8c5710cb52ebe087810d16e12eb606485e0975708043974ba988da1b0c44e4ba781920d2a5d2c40103ba195a5d1c1810cad2e8622b8400973f041c1bb4b9d896a177a5cdc23906e92e6637d8868970f00341098b86972f1a140344b958662004a5c9c8db1723015c5c7c8b7119d2e36458800c971703645c4c00d170f015c458899311992e1646c899312c12e0e462896497031fb43f5806896ff153c5bec6bd0ca92dee194841d08012de64338b6696ef11144474b758b46184c3664b7389de18525b8c23f04822dbe0068b6d80fa22d44ca88da96d7236c03e4b698242186a5b3c24d0eb52d9607585f496c703c42fa4b6184421cb25afc021017a06840c1807f00d1) (ReplayFast.packedGroup 6 0x34a60c986d89a4f016c4d282249a4b170c65e4d2393da26940094d218dee21a268fc211069d34761088bf09a37041c3034d19900e217268bc5c30bbd3456403873a9a2710fc4484d118b861782687c1e30db93436372870a9a17154c32e4d098dfa21a2681c8090e7533fe350888c99e3170c672c6710bc12fae5328915915a298245bc31b06ed22ce1d8832706b9229e26d873e9103028404e824d04f521fe2118a4090e3202439e435794ba1b9445b8a35042228e443f8871114e10241ab843314d21f243848d03110122c632f85f6914f22dc51a8871042228e445383c11461229e45388b7146a21c41c8887f0bae084451c82070402297437289e9134233c41b18311064e2fac51e85cd0b9e041c1bc800d19ca096c45881451166064c48a4cf1914e22dc51a8871042228e40648ce5020e33c267ec4b30e1133e62e68b8c99db1a5432a4ce58722050c12d83ab147a0de443186070d4233866628a6c90e321fc4388a65114e17ec45b8a35042228e41008ce514620e94670835d06ca0c4419380c9147a041c1bc825b0285338620488b7146a084451c843319c1339604f809d00fe27b4078836102ae0cac193813299c333f452e487f94ba22dc51a820f040e084451c8871114e292467586e51492170c5f585fb040218e467085df0bc21c1c064836106c63394204887f14d1338637285c317d627a44d080930ce219cc5348057119a22cc4588ce519c20d742578429001a2904674c32310c933960a983af06c6339451e48a7916e28d41088a39149a33a41e08a4d19d222dc51a8207041e08441008a5d19da29244538a6919ef1f24677c67110f1229e10088b7146a08441078207149a33a46768a49146228e452e808300ba01644d28cef01920d5c07b80a5017a154c67589e91342024c45384af001a22c445988cd00ae19cc0f285e10b8a2944646865c914f1b9438488a70f8e197c4434cef916e28d41088a390dfe33dc219805d00b633ba67bc8b7146a084451c820119f133b65188a4d146a28e43108a450076297467f8cf70bd633b4683ca691a0b22ac5304ced8dca1f2443c87090aca12a46764cf799ee0d8a681c65f094a17da680c7c7110d33fe204843319fb29a467dc7c910f533e667b888506c533de4f689a5192133d611c873e99e30eac51e4ced872227a44d0809310f2197c33b85f700ae03244668143116622c400683ab01fe28f2674c8b7146a21c453282111472081c107820114ba1b944f489a1012633b453487c90e1212946788a31074a33a43108a45007612cc2548ce710f221ec02b865f081223342fb835d1166032419388b1028628f407f800c99d333c45248ce9081219c44404cf18c5218945228cc1149133b645b8a35042228e4103820f040229744f489a1012633b451886290c4a291452484b519d633c406485e50bc619cc679c5c70b922e22678c43306c933b645b8a35042228e410086ff19da10cc02e805b06ca17a4677c88711561ffa676c135042228e4100843319d133ae37287cb096e1c22674c059134a0d741b2832b01ed229e37287090bca177c3e58ce890e329743728871114d33a62e388c0914f1c243e48a69114e2982670c6e50b862fac2f180c906c121c645b8a35042228e4103820f0402297437289e91342024c02c89a519c229344388a450c5a18cc5248a31096e12bc2e188c10bc219cc02b88cd116622c400680a501ee2fac1b083b1147a0c7c43248c193d2268404980cd01aa2e22438cce10e0e22dc51a82111472081c1078201096612a45308871149a33a452e86e5118133a64f489a10126173c00688b11166233402b8ce7114e29a2673c67710f123065f5835d0812229c4604ce588522904671c31b10c933863138623148a12d452448b7916e297453086e50e121f2466fc8ab14d122de45b8a60916b265445a4cd38722334a5c9cb9300f933762048490918321ec53448b7840222dc52c80a1013a1db413f824d118228f266cc1070c11230637f8cd914da22ac52e87070dca1bfc4d080a30142024c02e805b14d2200c43c887b0cee21742b282b5100e015c3d3888f16ee23540f982d90522230448f4cd98146028402e805b104a227c401885c99a70de41898cd2922b239406f48b7916e298245dc31306ed22de1008a5d0dca336451c820b04262294536880904b227a44d080a1013a024c39e873b045e09fc3c28a4509aa1364446888f05ba072403e88db11ba22dc45d88b51236257448a800d04860c6422288650522174c66dc7ad0f4e15742a14cd994ba0efc37280a1013a09ec117873d1012335e4528a6c99ab034c1a44c2781ae309a669c3bf1471334613f8807045e1cf2667c6950cad33364668056999722845364cc98142027c1c883970922114c51e4cc790ba2982662c8a514c1330e06b85e0998312d43844cbf894a14ca5c6c8b3171932f626d86049977035c1a44cb9911e22442c986a7196f01f440b88e112ea26324adc99312b532d62b684cc9967030c0954cb1876632be1268282980310dc6004cad8aee15cc3934cab87660e1a64cc4f1193132a62bc84c6994715e42664ca18dee1cb264fc39f192700ec0a34c578c32146430f4b978d0e2e5a615c43306bd302e276875497df189430d45179926302c1c88be117a2269c07e8c9f18160e445f08bd1134e03f428b89c317de)) (q (ReplayFast.packedGroup 6 0x14c2703ce071c2737f45884e118f0e34e2703ce07160a28241d98c31024e27040094e079c0e2c54707c8a5161d382e2e58b069c0f0ecc1968387049a2c2c1178c3101fa381c57884db0e7e382642f86089c0f270450483b31862381c4038b0f061a382455785fb10d603f43c28e0b14f218e41d186a10c16134470681e1028a1b7401c85ab0a6d383652489c1092222ac2048421083e2c4c43d80690f8e16ec42e4e0b876630c408c80129c132dec06080129c0f0ecc1968387049a2c2c1968387045e1cf4702c6e110d1380e26087269c030e441cb8aaf083a1242634c7c70f7d1ff63f98c688ff71fec03387fc92a3264c4a84dff8e161c4437384b89bfb22b45874dfb849a0e1a6fcc31b088a0f926fbc06500c61ffa6fac1d903ba2f0a6f9c4db0c1537c6083860a9b8319dc6e0887c9bdf113435a88909bdb13cc2cb8deb8b4a2172345c68b0d1201a213ac27704ea14e26f4c69f0dba160c3024de7890611ec1c34de586c20d740d680f69bc7117408e8388977f2efc012872c9bc30c444344c4d806a31326efc021004a17d26eec5c51739376e18a83131585376631185f29baf28940484dd583b2187a6e9c6e30dca2d026e8c99311b1373e01080250bed332e6658a609b9b116444e4ccb9996335a6e4c76b1b1d332e4f68a6914aa32e404989a10cbe1a8443e88790dae1b6467f8c3d032a0ae43e487d318920b8402b8817119a26164c9898493db29544f689151aee32e43408a490b8617ec051809d0cbe177c6e484a5096a18e4522853109a2332c3024dc9997235dc3408a490b86197c2ef84b5095e17846e48ccb8d42332a6e4c13513d2024c30286070dae1b642c181b90326139c4aa89911202079a4f6ccb91aee1a0452485c30bf6245452a89e90126268432f86e313da18e409a8dc90bbe12bc2f0873b17ba1cfc304860505be2ebc05386a31b9701f408888df131623ca6e4c4d11aee1a0448a8cb90bf6197c4f686350c721ccc52485c30146027c04e88a114da1a842ef8607094a03f429985e10192055c1e588ab0f15371e18a834693db295452487330b8617ec051809d13da020c2ef84a5096a291427c85309b8b11a41c74dc386262e7a6dfc7c910f136ee117873e9adf028c04e84d109b635ba6d1c32706bd362643185e099732fac5268d051971354e3108b72997329a432f887d081232e46bb805900ba1a4c6c48a391abe354c5204d89934a27b419383ab1b75354e1968453080206046914cb9947a29a46d18d53198a29b4530865f10f232e46c48a4099731f1c3998a6113d2028c0508093088a0c6c5bb8375100e0b7c42e8cb90ec21f2452a4d898f8e020402d89a513da36fc52a87c91b1e297442586fb1b1135ae21f8d6a9b7f26944f686f71b8d354e51e8cc514da29a469589a513da197c52c8d53087e1114520887910fa1f1c2048dc314aa37146df86e11b8f2e544344dc58102016c4d289ed100e202452e86f91b11370e15c8409147a1114520844b089a10fc4f4809313421b8c3e98dbf1026222c03e88db132a233c02b8dc1832a1b626dfc0a1013e124451e873d0e7608e42688a350c3e0f2c6ce4dbd8dd6202469a4d539aa603f4695805913da020c02e861f0c321a4c31084f49aa7296451e8a6900b226944f6805d0cbe1a4c6a9887d06f60ddc204823906220c4c51a8a39077e36ee1af80eb002536e6075835e9b1321a46c487be9b6f03046854db590d622ba6d9c7bb080d36c6110827a9b5f03140c14dad81ae17926d5c6f71b1936a619688689b4f08bc6554da5896a1792648c9a513da32444344da380b201746a986929b430f2c2484d9f887e223a6cec07f13da366e0958cb31b3303042004d679ace0d2a6cbc21106953656051809d13da020c27c85369b2729644048a5c9b2305645184d8f814602843e387c910ba207452e4d8d864e21a2696cd531a5a28f26c5c7630ead2f8e051809d17c536265ca829e9b0f0cac4344d858dee08843b3872c9b071d9c3934d8186e61d026bfc8dd00f935f626d86089af71d843934d7981fa055a5b6c00d046a2db26bbc05900ba34143484d758ef228d26b9c07d11be262c48181e69ae306046854d6f8a6229126b6c65f10f135ae07e83769ad31f1c43c4d67842228d26b2c0fd0c15358e2e58d1a9a5734ac5304d61912a1ef26afc40f10f934ae4528d2a9abb219c2004d5b881221f26acc785146934ae695808300fe1b326abc6e319e9353e42187bc9a7f0ca42004d2b9a9e020c03f86cb0c9e193469f8a3d1a5629a453686950cbe355c23e84830102016c446889110f2201c22287c71482100420188670f7a0a826abcd4f1a5629a453686950cbe028404f889110fa355621f8cdc9aa7027c04e8391072e0e7451c8a310c4a03c40b04d3f9a9e34ac5348a6d0d2a197c050809f010601fc448887d087e102436584910c9e0eac51c840f1a7e29026a8c453148134ae695808300fe1a043654d4f80b2017435c88a10d21353619683fe9a97134468a4d45819235126a4c0eb06c5351e0908bee9a8b12942fa4d4384222f22695cd051a5535063dc84069a7f0cb42004d3d900e223269dc7c70e112f6e5ed807c9a73189c4394d3781ae0d2a69ac2390e7934ce04f809d1a6304841da815e9a5b027c04e8391074634b2697c6fb0f7934b6518812102bd34ae02e80590d25) (ReplayFast.packedGroup 6 0x21e41898e6b140e201c4a48e6d0daa01f44098591101e2c2c2868b0d0eda1bec09d8e0d0ead399e7038ac71bfa2c4458788a5162a22ac5898e6b061a291c4df8a071cf2223c446844b0d4a01f446d8995119e399c5578313072e39cc7378e7d10fa105402b84090ac6124473fc1e10dbd39f633a887700ae39ee15b83469cf3381c5638dfd16222c3c4528b1511562c4c0b88af11cd60c3452389bf140e399c5578313072e39b4739894903c21244204887b10fa0d241a386750daa0adc02b88cd11a6264c4c588d9120601f40f38591027a14324a4ce7306260e5c73688071cd6096452389bf140e312c03e88db11b226544c988cf1292231c73787c71cea2c243bc885d0b561b7436f888b0cea21dc73b8377069204e401e4e778a1a143c24984bc9ceb1f4c3ea80569ce719dc738c41710f939be43d8879082e105433a80569cdb0b8416f83749cd71134734c6a71121399e50489c1083a0ca45bd8013017a0d7a732c6fb0ebd398e0698417069139860cd83489cbf346c72dc86306f1235602b897511a938d635585cb0c09357642f870898e319945834c538626041c1ca8378972b0ca44344b8f81fa0de2471c67510f123763be8872916b127439d472b8dc62c221b9c8b5001905c67038ac70e560efc5578313079629e41c888dd16121dfc471872b079629e47038ac7077e2abc245848307222374584877f160a05c418984fb04b2291c4df8a07171e2c2c7078b15111a223c35386a5089601f45ca88d906e6264c46380410286032c5b886ed0e76310624e8864972b0de43a080fd09a231c4446461d81fa134430e4b8f8efe13bc37b875b045e092c6204171900e383c58a8b0f02e2314c5854171900e282452489c110122c3437c87dd0f7e0a6c42e829d0b7616e4034809102e22e5420048dd8e560e447038ac7077e2abc18983cb14f238d446e88e3820e0de41bb88e31c1e33fc58a495580ae2e3c49148e3845e041c4038e0f162a222c30584d10e72238a46ece350e560e447038ac7077e2abc241848b06260f2c27d8a09148e281c5828b0f114a22ac58a8b131cb6223c4468e330896113434a86a5160e01f446e899112aa397458584ef0c3e03f46cc8379025608bc0bf8d5d0eb53976371873b10ca12742724e5b89f6291c4df88071cba2c2c27787550dc21bec4328b0d0f92396a72ec80709f6282452389bf140e29244e086e3102620544048865161a396c3e387d30faa21742dd85b918ee0a7414d809100d206d40c48b9298ef31dc1ff4e5b90f621e43848417082a19d424b8e5980ae12e4468894b9322252a72bc2d305a20dd272ac4091ca703241a44e5192c6393e4ca89489c93201c4458e489c9b13443054e4b817a068407c4e498c1613443ac4e378086055a395ce370e55391e43386f91c8b0a841ff4e4389a21d52720c0430c66057a715c66510f1380632f86d891c71d74585472b9c0e2b1c3958e3511c6102420e8489155e0c4c6fe8b111c020d1c7158201045e0a141bc80431707041c53c48e39c0e2b1c39584fb148e281c24881e11c1e2c5458788ab162633fc3508c4b1bde30f417086dd0db201f433a88e3170616ca718c2bd07fd387e416889c9b370bac203472b9c0e2b1c582872b161613bc3b98d9b0dee389c69c875b0eaa2abc588822f0496201c189839718832824524837901fa187c6208c1b1629366e71b8d9a988322546204e0d845e0de26cdcb09160a1cac585877309de28245248e0f162a387c6cd8e4116262c3c7188409091233ec706881d161938c63b984ef092238c4433875b1932187c12581d10121390652484231c62219c3aa861f1c4b201c60d4d9b94922824582872b1616387c70387731c4a2c4c5878d9b1c1a124440e840919f62c32712c4231b36124270fc77309de18a402182830a6e092c30d8615023e1664048472b960a387c3958e249c7f08fc377873c8e571cac71bc30d161d1cae3bf8e27155e381c56383131a722c441cb8e3f141229244e08b0f1c6e10242108489083e38ac1a387fd1c1a01a41178201100e130439e86e10e5538fe314804302ba057c064848f069638e610082849c4b38945848e351c1e2c54587830d1c7138f634d8e3b9012223271ccb0f11562c4c5048a49138238dc20484210912107c43e8cfb00d2383432f8665161a201c5838c1b0a9a195271bcb951c612e162d98b8500f931065d48c41113938d63c28b0e9c671a6c4464e31880238742484e259612387c58286290086057c2478b0f0f0a0a0c142822f04023892717c32907fd3896371873f09a23892716c78710e5387e5828e1f0efe381c5638e27155e0c4c07e8e2d14f20e541bc822f1c562c3c1868283092200e40f081449c5b389c557877f0c52010c4398b11072e0c4c1bc822f05060a042478201174e0582715c409090e38aa713c2211901387e7038ac71612387c5888e0f162a1b8c07e8a09149227047138a79073a2c3c18687851c5a07840e6848903de05146598063034e00e41af822b050938b63c2830d1c0e2b1c7068491100e102420e873d111e2abc117836d1c570d1c100827c9b3707342448d9a9b330cc46cc4e298d2a1852713cb051412270408d80129c4b14d4711c4a50e19388635c889c9c3f38445824e1d8396067c0f74e1b8d42181270cc1e10db93826704873a9c2f32045574e158b56))) (q (q (ReplayFast.packedGroup 6 0x1b32762c84b10a61ef2761c22706c9012604e80489d8321a46e7832f1a4601a275fc2eb053e016c0084ebd94fa041c5654ebb9d6e1a442f74eb9804a3ab275bc5f5035e17ba510cd2b0cfe288275ac12707113ace332896c943b0cac50e4eb18eae1d7c28f87929d5f008401285f09d5b0ccc019803507193aae03281829d53008c01083649d4f00dc01a875e9d4b1b8c11c8ea390ca1cfc750c60106f130fe43485f3062202fc0648349131528b63df8a2993f21cba512c21117992886326868313fa01a250ec0eb14330d841af82c7044d28560dc8dd09423153432684c90bdd28363168a098ede21ca502c62d14031dec43949fd8f7a0b043e249f9857a08924fac20f1791004e4ec801293e327144fc49eb938227d24e4c9b513e126964f089ea933327744cc499593ca26524c9c9d5132526464de8990931726c44c5497d935225f24bcc9d112f125de4e6897692eb26b44ba496f937225ba4b6c9c912d926762298c3e81232694048496b934625aa018c01f0061009e4cd8026928b00544a2422b804608aa024c01f0091011600f8044808f007c023403f812a00fa01ec0950079010604a8040807f00a401f403d805200f2020c029008102464ce80908023004404840139442004a4fcca0d002527d6504801293e327f400949eb9452004a4ccca25002526565168012932728740094991940a004a4c5c9f9002525f64f8801292f328640094977942a004a4bac9f5002525be500801292db2844009496b93d6004a043c087002502160428012806f00dc0094035806a004a018c0310025009e0138012928b266400940898112004a019c0330025015e4a28056801b25140064907928a241a03ec97500f922fe4ba88be920b25d448248d39316234a461c98b118522f64c588bc92af262c4ab494d9316253237ac9910de9237e4c888de9173264445c490d93222432478c99111e123a64c888e891972644465492b932a24aa46bc99511ad25a64ca897c92bb26544ae491b932a246a485c9951215239e4ca88e69253264c494493b932624ea48cc993123124464c9891091db264c47646f592ee1bd24b3c9790de917564b685d4925725a42ea492992ce1752470c96f0ba9237e4b585d4864b24ac19248d792520c9203ec8e100f9234e46f807c80af235c02b48d191a2015a461c8d300ad0036461800c917f22fc00648bd917a003245cc8b900192f1e0128bc6975f00ac5d74b71805a2dc26f6c0371bd93a7e0628d089d031be47404c3988d230e23a1c6eb0e8539061e88e409bc70ed46f14c33865230ca602c39718092ef601b8bbc822700ac08942fb81320bea5ddc6fb1775079e04b81e681bb006406e40df8032037a10cc01b0431085600d82148437006c10d42178036085a08ac02b022904460158110848b00b41224243805a090a123c02d048d139601784e489d300bc27444e7805e139a25dc01d097512e600e84b8897b007425e403f802e00fa01ec017007916ce04d85b28083005c02040db8032036a74ec77b1a7108ae15e822a9d370f0c6404e27877e389a654c0251951328e0128ca2996700cc65944f9806e13e2279c03709e513de01b84f689eb00dc27a44cb804a132a024c0310091170605185c08b7b028c2de45bf814616fa07ac02101e903de01080f681f3008407c430f81420c3a022c0310089011e018804683df027c0f74bb7806e2eda5bac1db16e904ae019812a825b00cc0964131806604c2097c033025d094601a8250826700cc09944c7804a131a07dc02101f508b6011822c84ab00d412a4257806a095a129c03504a5133601284cc8993009426444cf804a133a74cc0230455089e01182268453008c11442258046089270ec09f1c39392e0108e4a9d2f15b42a94cb5804a32d274ac32d1bf5385e021815e976b13c43af417182e2116458a843f176a2c2470b888e976b05c422c8b15161e2ed43b68a091492115422b8091087e1bdc74a4e1782e2116458a8b0f11562c4c5da876d1492282422b847d08aa024421f8e171d2b326461e8b049c2f05c422c8b1508a62b1c52389bf140e1b8437d8b0d10221f243858e6b0402233c70b4e938a9e1952748c54f0df620bc3de4bb582e22c2c22c8b151412292422a8457012210fc4e0888f187a22444048b050d362c345838bb518453a3e2a785a89d1b09ac2994e8b8896223a744c04302c13a1e10f82849d0b256c2a14e6f8f6a196a46dc21f0e51233e739880f00fa236c4ca88cf1cde1f443e780569d0713043984e818fce1ef42b687269cfb075c2004e798b962c1273ac0cb0281399e3f087e300d1383614d83fe9c0f066c43e4dd19ba201f24a4c54b0f79236616082a0919b140430541719c0e2b1c6fe8b1102e22bc4587830d114a22ac58a8b131cce0e441e583bf14f22abc4668e73062639ac12c8a47137e281c46c888f111a112c352807d11b62654467890b1cea39f443e841500ae158c2b386df0a1e04ec09e8379069607c410b48d9862639ac587894911b21a942c385910dae143443b813d069123661898e6d100e1f1c7398b0f148e26fc503807d11b623844ca8975119e263473a8e7d161221f43bc841510ba015c2d585670f9e1b5c282881711161ce41ba48cd9cd6291c4df8a071cde23344c988d91c1a223c446844b0d4a01f2706c9bf148e39bc466899311b2) (ReplayFast.packedGroup 6 0x3f267e08fc90b8e177c7e5c49910c93f2645e88b911f635fc0b682db07d13f1e6e88b6b199a3e3425b85e49f8b3974446888f0d4e1a942238fc39ba235fc5b58ccd1f1a12ac45c8fc18b9203442f044ab8b8e12ac2ef4f2986ee39b479481129f7f177c37084a50e5d3ef647e88ff1ba23e347ddcc490dad3ee61e783b714e53ed62e186069cbb0c5420680d9069114264038efd00760b541308b6b045e2e443af84b30b621344284453d802200d212dcb13154a2d6472e86a10d4a1a9c34a83a11f160c5429e888b04b610341a4818d07c9096e4038b23154a2d641d089df14ce289c589825b069624ac56b837706ea39b4053822f04722dac5a388e717221bdc6a9875f01ba2c0426881391f7124ae1a58b23162618fc7b68a89019624ac7da4fad8fba2d52495cb2314ce289c58988111f5a2dac00586f31256219212dc807154a2d641d089df14ce289c1028fb715ae0dd4736822f0472096c5b58b4717221bdc6a9875f160213447dcc5b10a193ede5528fb51f5b3db4544836714ce289c4048811168e374403e8d531242245c58082fb048e3e4601d82628a7b2c8c5528b5916260e847c5863f13be299c5138315111e2ddc2238ad716d6374403e8f6d1242245c5448f91068e0d2410280cb01a63eb41b98b910a7a1bc443287a5093a15a42b1873b05f61b7c1238fb3827a098a7c8cb2316ee2b5c5898f6d1512299c513888f088e2dac5528b591f160e844ef8315081a0f6c1ec8b911f660d2c0658fb51f621bc47c84fb396ee2b5c18a83451f663ed65a786f91f5f3ebc4344fb393be27845338a271f62217c3788f91014a02e407e80370c3d3ec63d3855d0f59397635086a50d4e1a545528b5907423e2c4ef8a67144e0c5459e82111f36103472e8f411ef22d3c5a386fb10d23ebc56b8e6d196d3ebe19789a49cbb2c8c5338a27111e2ddc2238ad71ba2231449089591eda0bec5448efd160239746a98b469f5b23dc48d829307ce02a40b64fa19626277c5338a270c7e203c7d08b6b1ba21a0c5c888fd1f5217da7d5c807154a29a44f08201069603247d58b4f0df227e43e287bf0a9a1fa439280690d0617da7d5c80714ce289c404880f16aa2d1c6e887610dee24843ab82fb045e097a7cec6f70fba3e727d4cb13094a130c58085b112e6143c01d81e69f4f201c4f088091f422d545a380e90dee1d8401a87569f4b1be43f4872e9f4700ec2874fa194d227844048b55168e1ff47cfc6f71f3b1d843944f7984221b8c6a188151ef13d0637288111e813e6e1088dc69f331f1c25287109f2f0844388497393be299c36c86dd0ac2015c4b9867c9f2b167c74b4f938dda1bbc5b74f918de60dcc5b584471022223a7c7c81d0ea93e36339866f17213e2e1d08f53862a3d4a7c4c34b0bbb217c2ee870c9f0f08141068cf29f0b19842e28cc29f07171c2e48b8c9f0319bc7ad4f7f9ed221947bec5d311713dee10886e31a8631cc7bcc70d16d6159c5c84f77869603242f98d450cbe217c3224f758fb2015c4c14f73892613a27b8ca57142e2e4a7b7c2111a8b1c346a2834a9edb18947b5c1210c313da63788f678ba221927b2c1e70dbd3d8e11b823316dd3d860f18dd1128d3d7e31285ee9ebb198c7adc5b10dad3d666a98be518a2169c0ed86ca9eaf1cb439382c9044932b665685bc9eab04841c44f53881608341a34f5184ca098c0f882469e9f174c2e8816716dd3d3633085e09e9711141bb4f498dd621927a3c5a509e53d1668d8ad28f431bdc3b187548deb0e845f48891088e1124446885f0c0a181c799802f093e1cd42c88f371afe08143d086f49e871bdc3934f358b2e16f23d0c8b90f423cd27a0c70b16d61f2c5c84f3f8892111c5c94f3d90ce0e224aac95505f505a60b48b889e7723a44684f37838a3ccc0178447111a16444698dd111d6240c79d86450db2059479b4f3b862a199c3318ccd08160d346e380a7073e037279cc56919993cde1ed81e7073e371a79ac0af0c952f6e0178447111a16445ed84e69e67026c04b86dc9e632c6434b8b2694a32944008896c9e5f12ec006894e9e57127c2c185e10bbe034427e855f1e553cb618a88649e2b3c540b5418b837202bc0c5816a9e5712ec4a38951171a1bbc2734f2991e235fa793c1e71186240a792c02f0b123c8e273800d12b13c863378f1f896e177a78ec6e310c93c6e559869715613c66583869716093c5e47e81e69e2b23dc5b54f138db2312c3378b929e233c441cd83a115513c465468397151d3c367868f0f8d361a8458b4f0d964a1a5c5994f0b86360dd2784c2990f813c1e3328b2e9e0b16642d185368a431484292885c9e0703cc218835e9e033c0454783a514e53c061ce839b14dd3bfe56887c915993bf61d2803b04c93bee041807f0d953be60e881ee9def1ff403484c50e5d3bd656a8aeb1da22d6a779ce670f793bc6047859f1ddf1f144fe829e9ddb1dac3aa4eeb806e00cc30d4ee983b604c2773c5a309f121c637588709dcb19945954edd9dba3b8e5a887c9167d3b867688ad29dbf075c0c14edd96a23b5459f4edb9ba63b663e487089daf264c4bb8ed58dca1c22769cb4b0f922ce2768c44511213b3e59f8aa71692355c56c4ecd8d8a169c365808b03b6210c3a4861a9d97169c4218ec981161b32364c02300420d82362c6c9011a1b12763c089010a)) (q (ReplayFast.packedGroup 6 0x420e4d29077915627627a9d0771ea60e84840cb5920ff22ac5a950778d4241dc83ecb2320f722ac58f5077a0ee007400c85e4a0ef41dc1da9078a0ef10fc1ea9077133641644f75077888e1a94353869520de37445c888fd03ce1b7c2d8907720f32a244558a84a0ef048430c862920eb2c04839c8ab15f941c6208887b055a0f8a837c449088e2daa836cc490b221432835c7d513e93d2e18d8f4aa0d3116c82d50679122111c224887d10f21b5c7dd84110ac62e4a61fc3a5146e27dc4d7844716d62e44208887b0faa1f4415982b7156a2ae477e86f9155a188461f50658c5e40626bccd79156d418e1bb906181fa186282fc41110f941762b585bca0b728e4008898a9f6719c45b58dd100fa3fcc5c88921131a001c00587cf0ac6159c17d88170dbe17947b18fb29ecb3eec6e8902711fa158c7b2505982420e241978eac98e319c463850579e0e357a82ac6f718c93c5e7998fbb0db237440c98f16a0a70ed47aa5051949e283c4e39010a09f15144af805713ce0032826cffb160e404e3328d5e837f06fc057816c836f357c2078315069203247a98b151f362cfc7398a6b13c6197c33a85f711a2130c47483e51606404c05481bf036e037401d8144a09716bc26b850ca08f07140dd8144a02f072434f8b6a9883103c6af8e7310f6197c33a840f162a3e6c59f831514d628ac4f18dc71ea60d2410288d111aa0324474891f0bee12942618b03208e037480b803b0a16127c6205047815202b41f3886505b2409281dcf11074640ec5374fcd862a371c1f1888f056e3f32814cad520522a1a80fce73062a411c015837713f5313e627863f1abe197c80f904113b6412660289b2989f18fc6af865f203e22446af86950d421b448208c4f13863db44d350478d4a1a9c6af86751ea62e445b5888f062a103c16d83e2a08b3cec06e5043948e26fc31f8b110742410618a840f1abe39cc1f288910cea1a9c8094f5b8cea3d6a815ca8f14de40ec2078d5f10f619d444687c71ce62a3c537903b13e626b44d58a351466201c4678a9f20562a5c8028b91054e1f545508a9b0df21ef43df854d13f201a439481ed01de1d843bb8a9d00922a4c6bccd791be540fe2c8903d8c1618140598110a0771a543508f6d152d39d64f989ab1466111c2248315081e40ec6af8e7310f6371c1a48675056e032c73a88c3199a235444688fb12322604467816d0fae0f9c1058292a07727cc4d58a33081e357c739887b1b8e19d415b9026a073029c2e78606a04f2e448138b6aa06f20245a25035819217ca819c8ff16d6079c818c5af0db940be0908389071a0cbc01a502d83d6055a815cf6d02421aec35b8389071a219c3df82eb0a7940262228ad5150e40a45318a2313b6111c224863f062a103c6e090051abe21ec804867517220ab41f3816d014a2662814c6950d423db459050278d4a3eec62486751e4e1b72812c79d05253f9e00c801717a2050a73ac447088a112418a86a50d421b444698b6b189e23ec4798b91055a0f9c0b68fe71ce9408e2618730a04304840ae4ca59abe197c652901f862a103c5238f9b14a6025404d8349019217dc25284c3203b143c5214ca5862a2f9c6528d5f0cea103c43d8e73088e112431f8315203a00ac00280291ea6404c0a288d507ce1b4448f888d0f320a4a80ec63f2023357c33a8e73088e112418a840f1b8e3d4c8098205172223541f38b6b123e1a9414988cf111932966af86751ce6404465289ef134e3ae622384491d71404618a86a120362f9c808501b805e00ac30550119abe19d47399010a033130c2f750179b8e3d4c80ac20517114046350844708924042805c5cf015e181a652cd5f0cea39cc2238449194a270c5058eb99ea62e445b586a5200932966af865f088a10fc1ea8ca52016281c4fd83b50c4a04841c4832f1d7217ba652c9b3076a04846525013862a3d4c1a488c30152403e47d816ca017357c32f8445062a103c8078449088e39cc6af8675201640468028f531721403e56386251ca617ca806c00700161752802c8ff200a2daa805c44708921a543528f6d16d62c447c58b90a01323ec47a88d311fa401e35290059892079c36e500383761b62800c7a3052530d63598c349fff16443024ffd8d6631ca7fdc6711abd3eee3528fba895737442558b6a819f37445b58f8d1fd217842ef84b7095e333406783729ff312d42854ff78ed631427facfe90bbd22de314861901fa048445b8aa89fe737445b58f8d1fe63fa42f04ff381aa0334255cccd09560dca7f8c95d16d53fbe277861e9fdb1ba437383729fd71a847da4fe98b8e17241b94fe7815e04527f2c6f90e51303e07e8c0e9f8b3d4c72e82051f923f14224844711163c4a7f1c0d901a233344688b8d119608cc01f82609fc3170c5924fdf865e26527eec1211fb13f6e7de861f0d6e14f27ecc62909de186a7dec4f10a793c4e7de81e71e253f5e18a834b01ae03447a98e5d17ce223c44886a70d4a3f3c7e18dd116d6231c47e8921199a23dc7c681e702da1b7c1f485b103f200fc17d825c9fab025404c82649fa7058c32b4fd1896a177c42f8bca9f9f0b5416f825e9f9b0b6c5c9496790ca178c24c89669f93224435286a7111e3974102801b062a3f2410682050422006c18a866f1f1a3e1c46a8b6b10ca204440a82db12ce12641f183450bc5) (q (ReplayFast.packedGroup 6 0x14ec44390990dea1f1c45586071696217c3d546f582020dcc2e68865093e181233ec3a104b622444b385d7062a19f45ed909b1e26172c43286f517d2181430382111e6d2f6e1d08891088e22347c58be919aa3ccc7898bdb20e600ec8368f5d21512f6e768909f0bae13ec3fa907b0c42377c30c81271dd51fd679988910892223418a85cb10ca181437a86e70e6a2f6a33ec3a1062a0f5434086550cae19f43fa8fd71da2224484f81351ee617dc2b68f33074233545f48f8b088e112444683151e2e18ec83d84c3200a16042c88c4b0aa6182c09b83490696102410888870fbe2ce2802c07d131a22ac59c82111ef23d0440b4f73834202f407a4f178c4241cc01d90a512e341b479f467d9e660e8444884470892223418a83d5213641e480d8f8b17d21fd431790730f463ae4802867d0b6223f436b8dd10aca164428247a39122111c2248315081a3f1478b83488cfb2e440f385b10db9096e12d908085b7188430c425b8d36259c2eb82db04b62cc216dd0950f461a6c4b38f8b0cfa223c16d8f1289d300ec2868f730a1d0b6e1d18cd517d21a5418a83d50d021fd432b816307d20f9416d8097012a051c1a28fd485b71a5434086570d4241ec16d862120e63f5c01d83a30d421a94353869516d635fc03e88ab17222f6449385b1214a0bec286850f15a6098c249823909d119f67c583a319aa1a84353869b0bae111433e8f13074633545f48695062a0f5485687f48cfb0e8c04b804f012a42340a381450cfa032c4b888ed022942b6350907b0c421a543408657088e111435290730076427c85290a99722248c83782fb005a098a852c135007616c4286850f09a2129430f85f7024e068407a50a1888a418e11c8f0a8feb1a046e785ef0be6195c32a80c9034202f40c1856d0692023403f84090aa62e0444347a38d421a94353869512ce0c543fa8a2714ce2a945448b2307423db456b844516ee39b4794837706ea01f405980af0472263443283e90f46205a3fac7f50d363c4c32f86a10d2a0c541ea86570caa058c85083a120c628bc5258f6d0c4a28ec2f785f31bf215b40648b5f08120d2c44382110ff2294a850c6950cae058c32a8dcf0d420f5451a8a9714de3db43128a8f0bde17cc6fc856d01de03942048183110e02345c08552a0c71a8434a8315074242b41d08fc517d23e2c34a865f0cae058c36786a10d4a1a9c18a90a1111e0fa416d8b6b1afe2e445ec85651156418a849c0dd0695418e84990a91e163ca42828239001213a27e2c3151f891fd634d8f530d421a5418a87f5154a2a2459183a11eda189456b844520c51fd684686950d02195c32a81631b9e1a8434a90a5146a2a5c5378f6d0c4a2a3c2f985ef1bf203bc2b6840900d2221c3fa8aa0a14b1a8434a831507424294856c02b005a27bc50583791eda27ea852c3a117d23e2c35086a50d4e1a5418a90a5111e0f941f4840d05b62dac4698b911206079c36f85b1115642a2855c2111e8142a68498b1f15fa3c2c6a982391685429635090a18d2a426e22288ab212741e4847cad31eda2c7a77ac76518a1259e77a9093212e423c8458f8521422cbc339866f12cd424e34d8f5396623c4e4558b2c9deb3bd47a990971e26424c84550998fca221a849c6730cde42044b3c0d7073e22442238449111a0c547c58be906963ccc10882052132235403a8c73101e3e1c4b34f139e26422a7e2c40d1cc13c4e33990811122111c22483a11f162fa47998f129ea7197c18a86950d4e1a947a98a33135627cc5518a950cae058c7e28a6f0746035c1a4840b1f1a41bc8494fc593e626ac51986a50d4e3f14849c88f1f930fa41f282ab05b63e345b54fc5888a424c5474f539ea6422c1cf86d101ae3f1404a81469f8b18fc7e44f53a1161b3c35086950c7e0c547a98fc5012a298c51d8a2f14960e8422283771e1603f411c8a571fb2422430f508789a214327e2d0810d4a0c541d08f8b17d23e347e2844513f641ba7a9c6cf0d421a5432f90871ea602545178a4b0242186430f8629211313442868a42a10f0f544ee8a871642048432b86191c9618a40248121076a055c24090589ea71a8435286950c7e0e847c58be91f1a422421f906f133627bc50583b502420e2430f832f006d3bd61ea8f5321363b4477a8a8f158e28ec8529086a1370c5435386a50d42426c51989ab13e62a8c54a8a8f1e2211145bb8fc11e523c2c73680d719862dac1a581f11fd1426e84d908b211a18fc840831521523f167e2802b005a0df44fd4fc587422fa47e250a9888a429e56b909f91562b4a7a9cf53213e425c852d08b21432244223844921424202851c205069542868468fbb2131427e84d9096a13b1f94397509ba136422a66ac315081a335284dc63f211a3f2684d908101ae0e7c35286a7062a42640398fc90695426e22386a50d4e420484cc0d7073e0c547c58be9069608147f9802b0052050a7a9cf53212f2a9484ac8ab1541424e3508a97135a0f5421f9091876a41627a9cf53211f422c7999081210f2244223844907423e2c8438be91e2742147894f539ea6422e58988ab161d3d4e7a9908d21153d4e7a9908d8136025c36f508b8c7e4204844c3a117d23f14842ca271faf22ac50f4fc587423f147eb4f539ea61a848438a87210a2c82843c3a11cb9421621f83d5076a04841c4832f1d5a) (ReplayFast.packedGroup 6 0x26c41ea843f088a424455450a98c523daa45bc891187a1a5445b8ab0a14b06dc82ad055157d426e37782330e7942562f7908f8ada132283dc6571ee617da82ac8ab157540ee3b29054836f096c81d8aa7036e415e5ad9051915a2d5a620c65f0be506de6af83a11ff6199462081b6a09b232c46850438b8a177a820c8ab16ad40ee12d8b5d115640ea81fc4d317b540ee12d8b56a057130c8125029819217da812c6210bdd407e0538112a03718942f9501185a6098a804c6810be53f360e280b883fb07f48124fb98306195a504c6331401096e12d8a09189f22b45504a09989e096c5048fa89f6f1ca4397877b098d3ea64568fa89f5f291c7d5c67121193ea66af8fa78ce22c3a7cdc4c30be92f6e2e686049413096c62788ad14121a6c59688ad17b63e9c350869513ae297c5428b1f1f363db41c9901e9f4f1a8434a84451f353e867b68a4a9f37423c5424bdb915a04d43508695163e2f6c7c5c65f1abd3b062d885049413096c6278a09115a3aee8098b2c9413096c6278ebb115a287c7688fb9115a3b445698a850c6221cc4488447089228247608afc9ef7217c3864ec1950a297c4eb840f1b8240cc7ad8d5f10f62e4432f82a70faa17cc2f78b3901de131438a8ec0941318c452f89d71122111c2248a0914022d0c59c8c731ba23dde2078d5f1ce621ec33a87d519993aee12d88ad143e096c62788ad0c7e22441cf89d714be404275cc3cf141139d62e18604941318cc5044b738c4e2dca5eac4c30e4e14d43708bd4994b2fc459e4c4f92ce096a5edcdd91ee6195a5bac59d0aa525ce4568b5492cf22b4495c8a916a919f633e865484b7096c49589731256096c4b3905693c31f7439349679256096c551896707260e7c81490091121259e4b389739ff62c424b3caa312ce415a4b8c37320dd24ae12d892b074225c47fd8a9492e324ac1d0825b12e60e8481d83a3072e0e444488447089210fc815492b84b624ac4b88973a0262a624b8c9f3135628cc31f8e751122310c3538e73081e357c43d86751f9924ae12d8ffb125625c48099043160d25c68268ffb194924ae12d892b0d36259c82889c7149e41024b3c5d7194a313a495c5d711223294809905091db1cbc4fc87c28feb0cbc43447a38ec21bdc3f787288aaf199c2ab46f5969a1b9459d455782ca1912284c6450ab6192a12dd08104b63b444b385d70aae289c53389df154a2b5c2848a89076a1e8c7b68b231d721bd23d1ca891da22b5c55289e1112210fc1ea8bdb15123b4456b89e1112210fc2eb863f0dea40bc59146f58742299c5138891088e11244468ed11f161e8c4b981e711fa23b481f8dd08a13155c55283a1115e277c5338a2704b6259c2eb8f8b19aa2dd437a8b3112561fd42848b2292572234448803b1eba25c237acaa5074233547c58ed115ae22442238449062a1bd45918aa50742277c5338a27111a175c75d8b4718e63dec59e892b040a3eda75dcaa50742277c4f08a67144e201c2eb8faf169e3e9c80d8b3d1f563e8237acaa5074233542eb8f8b0c7e25cc7688ad713be299c5138891088e112444683151f520e8466a89df13c2299c513880708920c547d78b4f101e406c8378b3d0ec21bdc3aa84d10c1604dc85186f496eb155c552825b115e259c5ba86c50a132cc41d08cd51f16277c5338a271122111c2248509168e31cc7bd906f167a2e442aa8f5d160218842618eba8a130e8466a8f8b13be299c513888d100e22442248509169e203c80d906f167a2e4437b8ef51eba2c02284c3a119aa3e2c4ef8a67144e2234403889108920c5437d907b167a08447cd83db1eee1884580803b20da142283dc6fb0fba1d8477a87270eaa2c0425284d120e700ec2854b758aae2a941d08cd51f16096c7688ad7115e277c5338a27111a2244223844912ce175c18a863f16ea1aec35b8fa914d2277c4f08a67144e201c7d78b4f20362cf43b086f70eae093c29e4faf8df621a41978ea696eb18fc2ab8aa5074233547c5825b1da22b5c45789df14ce289c4488447089222344b385d7062a2dd47d4cb4718e620247bd906f11a62d3c59e8b9112061f7437c8fa91f561cba5bac3a114d2277c4f08a67144e201c7d78b4f1f4e406c59e87610dee1d5c3aa824f0b463b1c5ba853d065e075c063501b901e42aa7d3c0c9069608041088fa716793ebe37d8fae8aaf155c84a4bdba0b21b1233ec1d70cb5155e4b3825b0cfa155c5ed4eb98742224422384490f463ae433186d91f7635ca5edc8911fae0e8422384491da22fa43d18f331d722f6c469890303ce3d3e36e85610db12f6e84f901b1119155e1d08891088e3e2c5f48cd51e663f5c5ed8f1320e641bc5c886630dae155c321864707b63d3c1028dc6a0e71b14446858118e61b2c0ed900520e62f944558b42a00b00ec8364bdb9da2224484f8f33074233545f48f8b088e11244468bdb203641bc5c8900520e616c47d185650dad401634086212032401280dcc73101e22ac5a58b430df621a479bc32f00253c5e127875e97b71a041d08891111a0c5483d8bdb0b22203c625860b026e0d241a58409042222ac5a5909916712f6e83d86811e660e8466a8be91f1604d48378b9117b641cc31d85b10bde12947d14bdba0de1a041d08cd517d23e2c09a844708920c5480284c30bee03247b983490696196c20483d9040a))))) (q (q (q (ReplayFast.packedGroup 6 0x2e4479f8b6b064e3aa444789b5072239b28bfc8a513ca45cc43c887d057245944e687d322c61a9c7dd800f2272266418889a313360054194832d131626d41cb8e7322fb2e448bdcb6b22f3112c736888ea2c73eec44688911346266c00a888b05c237048b186d8a2ef153c0485175853a1efa8b9c00f0cbe19c46e789eaa2e31a042fb516fa2d621e22ecc5d910c945b640e8ff6a2d7219438085dea2d30d2c38385e4a2cf16cc0f286dea2cb219c012800f00461cbc3e387ef10f226928b1c1bb172545863498654a2b3007c0119158a2bf0844385515d83ba075c201515b8bee1a0434d896ca2b30c3414251578fba1cba8aacf83121208528a9c7550eb620a412851518dce1ba45c6514f8b92171c5c3514d914227928a5c00f0ed21e0c4bc8d1d12e94086010801f2041452642f85e2a28f0f3c4395145915226928a1c23912e945062d0865ca27f1cfc0828f62a27b12dc89dc4af171144e60079137915a004a89ac5c31a3544ce2cf865aa263008400f81eb023a055a897c2131a193c8e43286090c0e0c6418b84930b1e3c8a896c7e90fce01a2895c2390dda0de408688b8a2530f24893c0f106bd200e03280631005449627084e316dd448e21c843b00d144860bc865aa23f1a7c6f8511d8582101288dc401057e101a88cc2d703f20a4246ccd3f080a0bb446c511784421ca288ac6e121be1c22889c70b222321841a3510f88d20ffa886c5590971442e11087e90fce0d741b081ad00d12e1e1058b869f1f1bec7c75109882a441e3ea887aa20b1ba418b8864a2070ec41c350ff805e43fa880c6230c2943fe5c890f6a1fb21941bb83750dda03fc0818b70a1f70f0464050f983a604aa87bc58f03922daa87ac37705ba0de2879c5cd09a61822878c24d07760a02877c0cb06320d22614c5f30bea06c46144bc59e062f12777c8671ddd43b625f9024a1d7134c26b8970a1d31abc63950e7903a1d5a872c61b21c7168c27a50e18b4a13d286fc4a50bdd43762628d7aa03b026c04a901ca1b70bec7a850d98b8a191286bc0bb01e9435617d825ea1a707cc1548292a1a3139c30450cf83ee085a866c0d70285432e1f18799111d43262e18a94a18f145426450c596d6430e7f68864a1831bcc45c50bf8192178a85ec029005a284c1088260983f1fdc60f50bb9faa084452950b9805e00ac30450b79ba242ce463803ea1630994857c26105a20bea855c05712c93bd637b8ef4a0b312f44569058a14b136c848c73b10be181282cc1b7157535e633b8c3f882621f25eac94b11a122de6e08f5b199912f68528875036e2b0451b89f7135e2a3455e88af097a2f5434a86a70d4a1a8455888b7155a223c61f8aa91e220c6c1bb8f0b1cda41c407e823116d6374449090ab0c32187c2688d7914e23f243128aae9af3242c01d8efd01fe142c10c84a906e530fe3508ab10d4a1a9c34a8a3713ee26bc61f8809102a2dac6e88969124242ac6bc8a711eda2abc338887d10f210442098f649af30e9401d8efd04c61ce4285850d0abe1b3c43e887908221c1c3eb4c3f86ce28dc4fb83d5156e30fc82c8a70987f0e9401d8c3f05aa0b7c1314c3f9ba235fc4908bed21563d4245bcabd146e27dc4d78a8d111e30fc5548f1106363c2c73688b720e208e41188a71156e3fcc6a98aae987f28dc4fb89af151a35e455b8815187e2abc338887d10f210442098f65074a3eca61fc621187e18625eac891097b2af451b89f7147226bc5468449088a111c55484bd0d2a1a94350888b20de37446bf8ab1121624845f6909114e201141d28bd5155a00ec8558efd1ea2098c84d90af0dc6086420882b710f542be01d873b09a2135430f8f6301fa0c8c0a180ad10c942ae17d82b320bf104443d4bd5951a28dc4fb89af1af22adc84d8bd5155e19c482f8ff297ab188430a84d10e761b8c3758ab515721ddc3ee8bd49af313bc30f8c3f824e262a25ec4451552111c224843f157a28dc4fb8a39135e26c454690ab09f601246e09067111a3d6c3388807155e12f45389027076a0a9c208902f10f62ac43e387d10faa2ae455a86f90f7e27e43948ef70ec203bc0f68d78897b26bc51b89f71b82419c3388aaf0cbe3d6c44684490076401461f906f215e3cfc5588e4f0822136c43d86050a161f542e684bca1572a344468aad088e112455e8a3713ee26bc85583a514e23704833865f0cea19c48138aaf082218bc43d90190faa2ad2857cdc120ce19d485750ab955a11145548447089210fc51b89f7215629c41da90b1102637446bf88c7124223c401f90b3216b098c13082af05f542ce5388aa9045e1ce41c68121207a2ac2858ca71155a11145548447089228dc4fb89af156e42c46e88d7f118e24845f6803f1ea20bec0288055215d42c63b58807147226c42c0880f15721bec3ab824f1d4e14f41978de2a15728dc4fb89af1b82419c33a8671155e42ac404881315723cfc208887b0f8e1f5455a87770df23192855c9af146e27dc6e090670cea201c2238ab70ed642bc625880f0b2242ac55c86fb18a21d5c558822f0c1604ec1308955855e2552857c4470892231479f898f0822205c856c7d110f542ae4038c4b101e164455c86fb18a21d5c558822f0c1641a609d82629f930c6c1bb8f290b92029c0578fc90bc14166090905909e2187a82cc9b1076a416422e9068a123) (ReplayFast.packedGroup 6 0x2712012c589139a003c23b89eb05ae26648fd897907221b244c583a1135a1b8c00f8023074626a48fc827b045e1cfc26880b9004a00840b090211d5e07844e2865f09b61b7c70a8990a3f3008400f830d091e47e40b051fb8722003c23b89eb05ae2664364898b074226b41d189a901723aa48fb8dfaa3f316244e686e30e66007c011862f0c4a26f43c489c509b636ec14042d78722003c364898b05ae18c46ef51f788be11e216bc97d073e0b5a23cc0b908a626e4007898b08f206da8f8c6711a2d11de23b91388d933aa436450f18ee243c223bd1f1135211dc1c8800f00463aa4010835b13160e844d6847923ee218c19c85e10ce247ce79c89a488f302e48988ea900be003c21f845f08a6116c4f281830122224461e888f0d3627c44b6812118460e2c4ea824d101225e223bd1f113520e4400791f313160e844d691ef134a108c4dc831523ee02e400f802308ee11e41c2827aa3ef16244e680b91d52003c6fd838912f2048437189c523eb170c43251f38812003c8cb91dd134947c61c88ea90042003c01183a31362465c1ad89a523df10248ee51ed8b8618228f5c6550b4e1ef28f4c8330d7a22728f3c1bb037a22428f2c84b1139467e1da9193824230c28acc2f104a51626007858900252776370873c8b13162445689dc8b1316244e88023004a32843b091b4a2af0c644324f7f84a60e3a2c4c00f22b225d48c980b9004a008c8cf898b13b2479484d91570dc21be439d873d13aa16243988777137a135426c8f7f087e117c44789e49eff08bc007919f131602e475489a3133600541c3838f076a03f44be803b0286051406581e31ec5162600787c70fde269443c887b081e1e9420a84170b12126c7bf5157801e45644ba919f1316479484d89d9004a008c397872d22ae1f1c3f7877713aa26944de86eb10f221ec207873b0e7a1e9420a841709aa13647bfc55b1efd47964ec80250046479439788530e59479637c89d5101222944f251939d520e441d09192a2b3003c00980b907661de48ac4f7f9346266c00a88d1199a24644ad91190f5a150c45c83191efd427637c909ca3c715a436b51e1863e172443245858dbe16142d951df896a45246605157804a008c8ab51dd8ce221f28edc42906c54766334887c9e773cec06d51d78b8a19a42f051d598863ca28e9c29d080d47462c7873aa39f0bac3df51cd97da09128e5c29d08d6101a80ac20d2029472635984d70c09471e37388b8a38b073409951c38ee221ca8e0c6971a35314e11c8c52817302e489cd13913b90b5e4d682d7002545ce8ac801285af1e0c8ac40b985ae3aa40108023017226c420e83629daf09443af4e57939a003c4ea89b58f923b5a05cc2d7136a46b44f2800f22e625d405c8e57139945ae4078dd09caf009400780231cae274465087610025395e012800f004608e443889930df21cbc3ee8012817345c4108839706260f544d1801522120d2c1a38417237a2e4466688d1124623d44a591bf22d6035c065816b0172217c386849709723bf472b82faa37f11341bb81c7112146f63e98f9722fb159443c516b842245f48b551bb815205aa8b5c397221200541898347082e268c43c87d311a223a41a5899b22d6037405390f51ec945ae2ee916aa2fb0e5c1088313068e105c1a591091346266c00a887722be3e5c37486e70aca2e3405390f5204d45ce8b8917322f902e6189899b002a219488286e7171a03fc06580b8a373113408183769c930de41178e48a36f18842f8517da2e246b44f289b5236a0e5c18989a31336005443e88791ce639ac7dd84150f8e46dc4e687d322f946de01280230ef21cc28b8c00f2105456e012802122e1451634d88910c8a10fc0b18400a287035c4d180151986178c0ce85651f93106c46189369e7322ac00942d7936a46b44dc82d7228a3ce44d489e5001e26644d2919713160e5c8a184451346266c00a8c3d1cd2223c6218fc8a287003c8cb898b072e2794222831b0042007c4f5825b07960ddc07e815d0c4a30f44e24f39801e269479c915b13d53ce64f2800f134a26641ce91971316111418d80250046035c1ba91b51e7227343f78f9f0e6225e43bc9142a36b003c0094f39869608bc4d1899b003e0054007802303e2084c10889ad061a09fc3c2876d137a25e425a86e30bc617943848e5d1f063ce28adc9e5004a0084007915b1da1451600782d7228946963e9867910f10b5e4dc800f05ae46944c542d7a35a27944dc89b5088a0c6c75489a31336008400a802306c20d8c1c8840910fa35e483883e31cd6310c1ba8675199a0b5c6e8447586c211d41b151b38b1a46c624a8542a35f356c20051ad801e46ae452801288f3008400f847908ea055a8d4c6a32005469e0878606a34b003c7fd8d5f13d6468e32f8dcea343230c49b8418a33f3aa4010802306c246762418362a337187c31084f4a333108c1ff51979d520084011919588660d8a8c9c6c91361464620e83fea31f003c32f86551d6539a62248e688ac3157c2b08d16a31b06740cc8d10a317082c7f4518987e20a7a8c3c24b230b0c0417b5183881e21ea899d1330cad4606124845b07193aa60078ea9002545fe3da84029d53003c754916591562692754d173114a279418889a31336005443e887922ca102415c89cd0fa63eec8b186a722fe26e42078d791362)) (q (ReplayFast.packedGroup 6 0x34c06589e510be1c2c3868567092e2f565c888d11246252c25c803b215e3bf24f2c01f01720ecc19a89e510ca16244e6899b002a1ba437388bf127248024f2c025001e007c05c8589139a0ecc4ba8211004227444d1899b002a28944b7845313ca1c2c37486e7237a2e224f2c00f0b122734512896f08123aa43e388770f9227644c9840107fe207437d8163053a1ef429d864912da05fc8bb409188120094007801f017216244e683b312ea084401089d11d52268c00a886110c60c54385870d12de1f1c2b384530d9221dc3e4841713b2264c20083ff199a207437d8163053a480c902849513221924776896d09da05fc04846c9801e3aa44d286c912da221c450865f228a27924eac589139a007c01280b9001e035c1d9897504220d2c1a7886110c60c5438585e1057221dc8a149c189b626f62e586970c0926e635d8618935b13d430f40618076385202fc66d10f90086399801f01723aa402f800f07560ecc01089f1235a01844d6896f08a626e40c2899d080226942048eb310f926e605c8ea9011604a47bf49ad84de27921adc6b111210186007801f01720eac4c583b512fa16244e683b312ea0844371802522be01841ad86c9801e26948ad89c101ae0d2c1a78863062a450a359c129071d0d6e05c800f003e0eac4c583b312ea16244e68025144a25bc22986e322be1f244c9802113e246b44f283b512fa08440308bf10ace3aa424183ff08020a740bf80910b021adc2a7835b231e1a9c8b14021804216244e6800f003e02e41d5898b076a25f44d1899b002a1acc448888d05c21b244b685cb23f64414302810502024492364c589139a003c00f80b90756262c1da897d076625d410886e3004a457c7fe86b317e2159c4d1801506b6018408291e71be6182c7da814109c212e40698bd48d67003c00f80b9075600941d983b512fa1acc35586b512da0d6e2c489cd001e1b8c4c5897522be084405c83671346266c137806106b61cf44478479846e321a030c589139a003c15c9109069e269406b806086b7268c4cd881516d625a44048589139a08445f88567002a3de43ec841701a60d3a137c88920b1007e00f8021a35a279200fc01f001e008413789ac8043003c0108974804711e41294021a2e2009405c8ea9001e1b244b78453070e08bc01089b9131500867548021004610741ad49b98b1227344d18015042246f48848e7304be235449382fb05aa0b4c44746c9a2e216244e68025144a1b244d849ad801e45ca137c785002501868ad89ea803f16244e68021003e003c4de914b00c2270425a826f138a345c31a89ad0ce226a44d2815d01fa3fac8a6426f937a01844e0800f017209bc810897d135b16244e684b51346266c00a800f135a26948cb898b01ae477c2f285e30ad219cc42f914f179526b62c489cd1d52008400780230ce247bc6d2835b01ae262a137c061229602e4754826f0712048431e447985e6473a137c589139a26f44e084b5001e02e402f845308b6117422f8183012209bc4d2919708f218f2137c589001e395c611896d0b8a19a42ef406193aa003c8a580b90d92262c030826f087e114c22f89b913ca224434d8f8a84df377c00789ad01723aa402f83890252183c0f7826f210621d46e78409234621f26e7c49110b622ba137c0b91d520e1c2c4826e935b482c05c40618d9202e47548061135a03f48fb8388935b018405c9131001e452c4e286c9131627544de8ea9135a279422f838705ae25b405c845f137a162413780b90d2a1af46f98091049e27424d6d0f3026a175c0128589139a268c4cd8015001e47ec4b6915b134a44243508e730c0e22dc7ad88c310c6173c5c688eb0416424a3a5c8b110f9018600789c513aa02e475491b5241203f4096838503a60734030899d134a373c21ec65f235d09be44e88a50e961e22030c00f0d92262c0128589139a018402f89b9241a279445089a5087a2894248826f1359483600791fb1f1725b48ad8dcf1f1626928fdc5cb23f5482605c8ea9071210fc22f8c3d13c9452e4ea89bd001e452c4f5886d1bbd46d605c8ea9001e0e1c1c5916588ba04b28a5c00f0d92262c2c489cd096a003c8a58012a27308446cb88611795275689c800f13aa45cc4d649d59d52008401189d506c226c24eac9bd236a00942c489cd001e08449029209096a12cc4f589d517921c2c4e886e5241a264c884920f0fbe26924eac589139a084419a800f0f8e48444ea87c922c9484e404888ea423003c2c489cd137a12d44f5825901723aa4907897924220e1c1178c5d09fe0982908c86b0172114c22f84bd1371483e4de80b9103a1bec7c78757045e097c13082f9007637b490589a8a41b16244e680b91346266c00a800f10be218437486e30dca0d1c1a589d1132606647c78ccd09a22e3406580a7135218244f8920b8c4a4082904c589139a08440078f970e1a2fc43e386e10dca27444c9881d1f1e1d5c268822f0a0a097c903c5ab05f22172902c4a90dce1c32901c99b002a0c6418b8b8ca403003c4d2841b23ff228482c51fd8b5614ca631c0fd18c547ee3558606a3f3201c3df4eaf918e00f270ac4d50a1511de355889085af172c34b8606804b003c23b89eb05ae26641c886c913160e8c4d483a1135a16244e6801f004647ec4bc86e323f209ec117873f004a18bc31289bd09b6) (q (ReplayFast.packedGroup 6 0xf2c0648d6720b5134e66381f50c0217342e7886310be2d7c52c90df14aa332c3508be3148a36445248891111a0b840e2808100fe020c51e90eb20b6134c2c3850514c212943b685f1146a03246cb44d393d2024c4d08b6b1afe0dcc478820b207a1c341d184a5017203242f841f596be296452a86a117c607d45228cc7112222341708807038a27a4049808100fe268404191c90c0a2dac6bf84d109a6430c51e90eb0ebe416c1269105146a22e41d08211014e0c641a550c393d22684086836f218543ae3508cc7112210fc07e8c0c9b2303f404f809d0b8612d42f18d91019228e40ac8a31020e28f4192c891087e30320faccc701fa2f8c5228b5f14b227a404989a100ba1b8437b8d2314aa332c26480a50d4217bc52485c3096a18144328d910e1a2244269836f03ea43ac45e8324a1bf2f8c5228b5f14b2028c050805d245e1b8437b8a551996132435085ef111a29244038a6121be3302917cbe316be2964350888d100e48ba918ce2704a148be2fd808309e61d526c8c09f013a170c2f180c901ae3642663ccc71fd62922916c16102be02ec099522b894a325443c50df8f8e2172663d0df17c62d7c52c86a10c16134444688070eaa1bdc663521f900e1d7286fcb5f14b2437c90ac76114c1437e5f186a11f6a331c5244e1b8eda2982663cb5f1996331c2f74d978742365a663c05d09912f8e5af8a5917c61dac5304be397c61a8452a80a30142027429b853909a21294302885f111a201c38487c7198d2f8e5af8a59014602743b28be30a6e292426885c31c352d7e3508b5f1aea437c5224d7593d2028c05080931342136c65e860b2122217c2e785cd100e202440988910e7e298452e81c50fba3d8c6ba885c96bf29545af865f13da488453450df8e6617ec6ca8d6f8eee29825afc6a114aa17ec444808300fe1b345af8a311ade1b8c86f870d243e1b8c39985fb0416084451a922b09b6291490a8d94a45727a404989a10c0a182c39f90910b9e173416f8813187a22e4914c1c51afd2d7e52a88890bf601fc04186cd1ade17cc86f8b5ea44b195c5284b5f826a1b8c4f48093010201fc4d080830e121c343e382b7244a29445af8a6919fe37043e98ffd187a205402b8b9112ca2dac0e291e71be6489e2d986dc96bf016c02e88870cae2d7c2148f72a44b1b8c4f480931342172c23b91fb1c66219430282e1020a04040fa91249adf020403f80831492170c3028d6f094a32d42ef86612447195452852218d4227a404989a11b8221e467f8ffd187a1f543e9881523522e4a90fca39243b03c42f9521b8e1a21841a5521989f214da90bcc5d09b6291490ac78514c14846229920f03422dea907c3ab06bd483621b8b809c5f10a47174ea190c63a82905cac315de36f45735159871645641c4520186c20d740d69200a4130ca41ae9203884a109c0345201859601a28fbc2e10d423fac2e181c50c0a164465b51df8d422234302859109cd473e19889c897fb1dc45fe513fa1221814305881310be17342e7913ea36b10840bc81b2a35f0adc19f8057199a21944c1870303ee1f5c3788b8ca35b0bd4239808d1081468e35d817d0cad465e31185eea31f196c32a80bd0c1a17c28c4c57d036201a27bec5d11ef945de34d8e330bbe12dc25a90d911223eec36b81c105c22e1278ac64b0c8607040c88f14a2e71db48b8c24b0ead33f63e98cfca2c7103c20a844f127633328adcf5b0dae1b642d781951725453e51e80111391377e1958ddea29b007400d8710a297478418e88b8a287015c4c187d6a2631c0c888512d946200444be512386263c72885c6730db142be58d906315bd2f6e2928ca8978b124c5ed400f801e2f12849c00f2245307e0078c1ea107003c8965077801e442a614c00f185140be007902e9f7b003c7de453d801e14f27edc00f1fb53bde0078ef6810f003c0434ec7801e3b1a779c00f1de528860078a20810b003c0424033801e00ca756c00f1d5902260078088806b003c01a4eeb801e3baa01bc00f006d3a9e0078ea68d17003c34547fd801e1ff2733c00f1ccd37960078de49803003c6004b97801e2e5a5e0c00f178101a600780689703003c5c05021862621927c5c1b1034a100a7bfc86510f239cc24b86750ce23962791c57b09913ace355888c9d531b944324e958c5e03d26efc00f1bbd395e2b685509c2b0afc8c44ddf8c463baa6d8c1a303052e1e15e829e93cb06ac0f749d9872e0c4c1a349d5877e36c24e8c7df002527361f481f90489271635086d6935312dc2578b868eb31bec40e87588d931b8c4cd86c9134626a24d8c6090b1e181a364cbc913ea1b224d4cf6316d6097c1598b90934708dc7e7873c9337083c364c207171116261d984531d2904e6007803500660c441898315139237144b740b984160c5c1a5409188be007e1d9838c801f02e400f800f076a26a200ac6fb106245d2007c0b9003e003c1d589b0801f00542c489cd001e41dc88489a4804b074c09640218eda316a00ac00f0b12273405c802113a2007c01289a3133600541d98975042202441a783471b8e034c430886312de1c2c38687c70ace3334901920513221b2467d899313b21bec40e876b1fee1d5c4e2822f1e4604e413046c9801e269421186c881230094007801f01720edc4cc8589139a0ecc4ba821113aa268c00a80910696) (ReplayFast.packedGroup 6 0x20403f80830e1a1c243e48a6114ba1bec69180bb01d6186482d8d9504223562668c5ef01061bdc80c84f50c2a352c5264b5f91820324422808100fe020c02e8b5f0df2154c32a922496bf19c446080c90bc2230442286710bae2954040807f0106171443c8a510f92195c52e8efb1c9523065af8a31108a0d5c2f98a490ce2020403f808300ba334452685c30bc2035c51c85df14c2364437c88c10aa6488a6c8c35714921294051809d14aa12d477d8a450dfa1dac29c4cd1908a0d5c30c8b5f146217cc5248671010201fc0418d230182195c52885c5118221e46618a550f9228e477d8a5c96bf027c1ab85f3149202740ac8d2306ae046c08c8b5f14990d5e422808100fe020c02e83570df2154c691865514a233445268d9114623cec52480e51a9617da79dc5cb1a46029437c8a5d0dee296404989a10cd217847a48d1723b221e42b3918d067a1f4479d513b91d2036a88ac0c923ad364603f80810106211402e83570df2154c32a8a5119a229342e586f714b2348c02d82a114ba219c4608a491e92352c2fb80bd01d6416c1898315147a290422984069a971bdc52c86e10986291426d873b14c2201c88a4cd180fe0204041884500ba0d5c37c85530caa294437b8d2300b60a84433913b14622304524862109ea199430f887d0176030420485f7080a1c7452083631abe416a460c5c50cd21bdc52c88670dc2028c05085e10192035c51c85df23b221e42b3840905721f1c53083630e2e088442e8a35100e426c39d849311810d5e422808100fe016c0418a5506ae1bec52c8d23014a36441c8919d20b63a64668919b149246946a58a4d227628c406b91d714a22e8c5208315235f103c1a4513b8c52046c4d64d4ba21244ec06b8d4a9fc71f4c43c4d4ba21244ec06c85c313d2024c4d091af096a12bc4d48d4b1fc628d28d7c0d90dc227a404989a10e1246bc386513b8b8627a404989a1017234442f1867b0cf244ea8cdc083010201fc8ce905b00b60d5c74c8cd114aa1bec52c8d910722442469180a5108a1b842fb80c9017a02ec05c865714a2466c52685cb10ca0c54520923724731f4c3358878a3371bec8cd523790ce1b842e58865062628f491b873f0c0a08bc355838f08d229b291bc9e9012626842708b8d246b39cc6664cd194aa0d5c37d8a590dc2028c050809d00ba129426487090e1a14943e3821114c228d4668885ca33b0d5c77dcd23246a3644433805b077e089c8ce4d4b8dc2028c050809d0e162f2c53087c71a95364652a86fb14b2348c43386e10146028404e8d911df648d41b082010e161c3453087c7094a17dc5248bcb1a9729143c285331a96217291ac845010201fc04180c9017a03ac32b8a49244b475c5284efb908a219c040807f0106287450c8a49019202f48eb92249b23295448a8a650df6296469180a50f2a211443386e1010201fc02d808320b63a646c887d30faa298477d8a3504a60e8451282110e1a268c2528e071f66124c257873f149208e42fb8a3d01760e2a7d9c9a1012623444f48fb3246708cc45c4e07882e381c1a74fb393d2024c4d088d1199a22e448c8317052a07fa77dca591a461b84050809d0102020c142827b0f0a08bc12b8a4509ea1cfc26d8a4d1b27049c30f4d918df6296469180a5108a1b844f480a1013a024c040807f1342020c43c870b0e12350c109820b094a159451a827b045e1cfc2498b8d199a19ec3368a4914a217dc05e865686af29543708356908b1b8466288451b2629546c886fb06af29741ab8d9d8f921c2a6c8c915198a29b44228d9314aa1a5443380a3014201fc0418a5914c222344488c73100e202421f8a5d1a46367442e86cd1df6183c7d9878f245e28f47688d91148148be43383b307113ece48a80a114ca331453688451b26295452c8a6101461a544468807112231cc4048a5d1b3a020c03f86cd0c1e370442e843f102a219c4f48093010226843c28a3504a61884314906b071e29245188a3d1e0219c42268fb310f1367621f88670dc227a404989a10f8e1ecc43c887b0e121c2c204819d056a15941ff8f3f1481364e53686951b262232422ca61108a291448a8a65198a29b40fa8a4d0d2a1b8405180a1013a0204041888d1122201c21f91150bde29246c98a5519822f2c3e387c90402217452e86fb09ea1e3c691861b024e046c51e82571da209ec52084831b39364e37b86f91b25445605180a100ba132438a871910b921165309233198a028c05080810106445452a86f70eee48bc4225115a46629743e4911519de2922919ccc514da2984691891514ca07d452686950146028477d92330bde17cc05e80bb0cb62f4c3d887b70a2a2172919c6fb14b21be452a8a611a46029437089e90146027404989a100ba292426686710a6214e426887851b821cec39f8a3518e6224436c8815046641ac0dd84aaa45f028c04e87770e3214cc29c860d1dcd43ae072863aa1bf064c855d0ab0b65430e4b185b2a14719a443c4845908a21726c8c1811b66196a6b3c1810cb535460648146998f0c4c18a8d5114792f8e061886896bf17ec04f809d010201fc04185c30ce21784064815901fa04cc30382d701821a5491246018cbe1782269c317214507d65af8a5921be485466380fd013e0274040807f01062954350889103ea218c269836b020e28c40af81590782)))) (q (q (ReplayFast.packedGroup 6 0x1c341a3834b1a6e0ae42b3849701a62f520dbc87f14b2020c040807f1922416c25e8a35042227a404989a1036e29a47399109237a441446889ed10c20c648af88b9240a29846e48a4493db2684049891514ca020c040807f1922416c02d8a31074606dc53491091ce612f451a91bd11a2441410889e90696219406591c6836f1bfc43f8ccb122a2994041808100fe324482d8889097a06dc5208a350422016c51883a3084627b41a58d37019229244438f990bed27b6041808100fe324482d8889097a06dc5208423146a2184680915e90ff020c040807f1922416c44484bd036e290451a86ff1a861f1c43f8a6913da2736211888690ff21fc041808100fe324482d84bd146a350c1088bf10ace1b8c02d8a3113d2024c4d08e73221244144328ccd00ae0c645c689650926481439d88131ef216cc0f186a70db921fe041808100fe324482d84bd146a350c108891514ca2fc42b3805b14620e8c37189a3111206dc4318497068e0d2c20482b901a6032c7d98d010f9229a225ec083010201fc648905b13d2024c4d084bd1cd2334c43f8d0514d23ddc4408dd090ff245453284bd19a6016c5188083010201fc648905b07463354734831504b227a40498a5910fe28f42228ed116ee0ddc785869b1cda2dac6bf88f717da06fc4e6487f8142027443f4cd3814202743528c731da2296451e887f9c3632c225ec083010201fc648905b00b628c402c80a1013e024c4d08a411a0a29a47399109097a01e403d86a51886312c7dd8c73111a10fc33a8a59100e164446a8a6112861db42278d8f1be221ec526840918a212443ab8a45045e41b409d8cd2897b24545328083010201fc648905b00b628c41d18d0514d24424739825913d2024c4d0887f0fa6015c46a8b9112ca245c25e8a3d0766114c19681f51bf6102452c913111022dac0f186a70dba22442d98cc7a08e140c280870d0e7e082c1214881902a223c16e9240897b0e8c4f48093097921fe73983a313d2024c4d0887b10f2102433a81f5172228f425ec313237245ea0fac0a1013e0ecc229849080b7020c040807f1922416c0fa887f149a331c5248135122a29944f480931342016c51e83971cd612f41e58a3504220d2c06c80d10bba21947f688ef11fe044c0f390f518962daa25ec91514ca020c040807f1922416c1cb81f510fe293466380a1013e02746aa8201042228d413d822f06ea0de421f80fd092239540ab405b90fe29345248c91122a222437f80a1013e027402d83b51a6604840ab8629186203245228a41096a12f474c85e511020a143388cdf0f11331e1888cc70626414c51e487f9492020c040807f1922416c35085c31f6a30f44468c3510fe0dbc0e282e1062a467243fc5c30d4227a40498c3d111a219437186e523ed07d6041808100fe324482d891514ca1bfc050809d00b607d4312862f149a29143508cdd07220e5c1d08a3d146a34b443f86e91d32220413d8a59045e229a696c05b0b9e32f452c8e99110121fe48a8a650106020403f8c9120b633741d0839103ea189452686a10c5e291481f813513d226845c68373118e00f48258d2d14d230f44f480a1013e024c21f906f10fe1242696c083010201fc648905b0126268488488b699bb020c040807f1922416c0fa8625149a1a843178a45207e40cc6968d6b19ba28f2819c6a113d2024c4d0886306320c5c61e888d186a181c45c82e124513376041808100fe324482d88890dfe028404f9035206628d40db821114820d1c2298cdca06b016c74c503381420274440828504f6296411792169ad734b4041808100fe324482d891514ca028404f809d062635541008211146a09ec117837506f210fc07e849102ae10249114d558626028404f809d13b20d2c20480c9092235ac0ab4d2d83ea189452686a1122a29943178a45207e175c09a8083010201fc648905b13d2024c4d083cb076a28d451e8211062627641a581992072037447288e7171a08c41ba844b089a40ca0fac083010201fc648905b122a299404f809d03ea293465c8d311a5a28f41898d55079628d4108903506953556050809f013a057c0b080fd244635541bb51078822441a648c0591921492e91b87bea493080438552478dc61c22680c6ff13da34026aecd5d0bbd48de040807f01061a5434d8a51246e195a922c5690ac61b7a921c127018d40c63529030a4831b8c39e5103864e440a91fc7c90dca33ec385840904020d7291ec6651b7d48ee74c8284a46f020402d8d2303020a7a912c25704f5488e064834901e228e2910c03b208d469626d8e08a33b27a40498c86a337210c3df4fff91223cee0e286069df719ec43e4d958cf212c42ef4d9184a60e326bbc7270e5e09dc3c84d59876637ea6a5c5931ffd34ae40a888e992b129464a4ce1818a348a5b3c76716cd0166530805919bd33461b080bb1bc92d7e0f186d89183030432b435788f6221a02ec38f04e20e2202cc35716be230402e805910ea1a4a5afc7330dee332a460c3571aee245465c85fb1a56197c433808300ba29644608a550df2154c691865d1ae202f45208b5f10fa357c6a58409147217d41af83c10c752d7e1ab8cb90bf6020c52c88c114aa13e4051809d098635bc29948c186ae32e432f922119c121160c0840486af01741ab8b5f149217bc4228cd10992295425288c10dc2) (ReplayFast.packedGroup 6 0x6948b1529f8c324a7605d812aa53711ac1ff82ef113939f60ee8e7c9ec339dc7b086dca53313642d7850ca52f0844386529585e60942949c4cd00ce3a62948c70d10be1b8c7f686e712a6477a947c67f0cb54a363e187bd05de0a7a945c059002225ba944d2850f814a1e47388eea50b0bb414f5283835e0d7a940c05909864064393872d1d6e15f41648068a4ff22b455d527d8b3a154293dc127071d49e6198898aa4ef20e444e51778cc217148bb516383a6458a93ac1dd24d149ce3b08756a4e312d4282526f807a142a936c199172149ae3728cfb0f9236fc408870b19fa067415a8b910d4e2daa934c1d50cad499e0bc8404a4cb13ac30a526390122ae27b8c7851ee149861ce8aa8a4bf08e411f8214a377192432181c3237549760928084a4b70764063505d8b2a41721bec44506360df292cd0591555495e0ee8388a4ab09246555253816a05aa928c627147949361278756a4970b1c1ff52379122223432182e10b1a32da76cc6e51db1485e555831b155148562b78552a38f1a5c36b519d95c6084454851818cba19540d28182a2e7018c34951638182060a8a5c059002200ca5c5c5c704162e2a897c5950ad616fa892ccb50cba19540d285790d25443e1248386a21b0bd441f50f980b200444d250f78a6a14dc2b984cca1bb1f1c3de8ed2a06b07645db4f8780860a127b8c04305053d8e179853d80b214f2795c0590d8600448a78f25806a00cc1c74ef190be3caa6b7c3351add3b6e12c826e99770e8c65d425b866a096a75ac7951db5370e1ca8dc29ccb1f34897483d865e3ad241dc059034201a2347c83b011e20f2346c68d00ca1a3a6bac861229535ce20b91629adf096482c499b8036266a4d4c01b1351355601791249a4f006c7c3425b9112096a683c02d1ec5341604b8d729a07273c7b84cc98fe24372648c49b1e4931362d38ef098171bac6814beb905245ca5c7c02f21ed29a64168e6494ab0ecc8c04a49892a4432522c32d221d07f615681fc94830bac14f4a3d8b3a13d251ac7191e4528c606090f893d31bec4c941f580b200444bc40a398160282012c0c10049028602c80111d4d027e551824d1689027607280c681070164626408196262d747f58b2280ff0894397405b877a282202ccbeb0146291402d8a5500b228d43bf807f149227a46ba407f80b228d4683805b14aa028c522877f0106020403f8c9120b6028404f809d1aaa19c43e38a6903ea28f41898a4114620f2c1428283040208bc1a580c9171e38da520c083010201fc648905b00b6295406b8d370bca0804252873083eb020c040807f1922416c6af8a411ab607d2534c6710106020403f8c9120b6357c5208d5b199101666b78d0514d235543e38c9104b2016c52a80591a4e1ca26bac0a3148a016c52a805918c935be0518a4500b635bc52a4d338192348e26185f699c30c6c1bc4cc5864e0eac22f8386997311147854a6d81920d7a48ac0c90bc9028e48a80a294cb35e479f40a3814634ca530c87d0db20ae452ed1e722b5296634d86650dad028e6838cc501450d46065834a814729845328a6d066a40d412d8a4119c20cd4536825b148235543e3835100b6295405180a110ba1d8452c8d75197246744048a5d1a4631528cecd550f8e0164040807f01062234719869514a219549258e9699c335543e3805b14aa0164040807f0106201c4258cff111e22347198cb9087e1a545288657246e33841ff84090e5236a410089d9147940d65368d550f8e016c52a805901460284040807f01061de442e880719fe22347198cb90d2a29448ce8656949b3a5c32a435186a2016c52a80590e4e27a68e38a6086a3016c52a8351206a29921a8c05b14aa48541a849a1865231521a8c35114c126261968469070d0d461a88a4d14b2136c02d8a5500b21de48e38a35242e28f41cd8d750e5e080411c89e913421cfc3a0885f10c21bac3778d4b1f9e20648958988a42f471c02d8a550ef2016490b80591b1935d602d8a550d4235d251cc6a10c150d4602d8a5514c21dd43bc876114ca28d41a8839107420e941cd8a39146228f4911c32710ff04848ac435194c2016c52a876114b21de451a8081244628e4129924d249e28f411c805906a203f443f435180b6295402c91c70e5e027c04e886906aa0d440ab524f864e04841d7838aa49b016c52a8059238e1cbc1008a310076098411c8a3d14620c9c01d83ab07160e1c07e843f08be29b4130888f1122051439c86d30a19488e53091c700b629543bc9222a45304841da8d90a4470cd402d8a5500b2485e693872ea38f016c52a87c70fde471a8fbc32719a245628e3cd5514d146766708868a2f703f47f5513181ae0e541a450358eea298270dc77d1c3540ce3528c729f6703c47ccc3c506c13dde1108e55877e0d7270dc6311bc30f444394dc9866221a26c7c2b50562097a6aac87b00b221a46aa8d238662348a6b5c32d18a93556520840f1a67324451c4d2d85623bf2680cea11a35337e3718cc099bb10a44434cd78c5e17ca669c4b504021794064836499970f1431780f11d112f56271911e80b7016c53049ed864e2e6243fcde106f112f61898378836f040c0a2405b80b6335a069c6e903e21c2a049c45f1955016e041808100fe324482d891514ca024c4d0805b14620e8c25e8a35042206dc42f886322be)) (q (ReplayFast.packedGroup 6 0x196aa11cb3524262cdaa10c2f505da1efaa0fc891283b2a9c5ad8ac107422a9c5a48b9b15b1506e9f18b5aa833226432c541783ba075432c541584b62bb45488ae327ca2b9aa09c1a1030550463ba877d281f4164574540da0b22bb2a05d05915d5229e5928b49114e2c0aa04c5250be52f5e18a8c7a807309ec01c8b4315fa2f5c58f54078dd61cf2a02c5c31ff62ac2a01cb0f0b862c7aa00cb0f1576309c54253ff9802221a9dfd3bf20b24fe29fed2f327f70eac1ae53f995be170c56e53f78a4a4fd628a8614a7e719c458453f191224f829f7cdd327d14fb659b8b19166a2bdc9f5c4db18154fa63868eb51572084454f53e78782449a9f2c7c922bd4f8e5a6921316894f8676e8b5ca06f40dc5a653df966e202459a53dd96ba4ef458a53d5a7aa2b029edd3d3168d4f469e88b5ca7b31c3459e53d78e1a2cfa9eacaa7252e2cfa9e9ca1716162adc9568b1aa7a32a9c59f8ee322be2b029e7c36321f603da68ecb3d168e2a9468e8abea79b2d743508b22a7971a8458c53c98d422c6a9e3cb570d422c7a9e2cb57168621c45a553c39686136c57e4dd39ba62cdc3758b34a7834f0459253bfa77e2d529e0d1f116294efe58793bd8ce2177a9ddcb5727732c7c35093aaa76f1a8459053b596962a8459c8abb27671b948af53b1860e0b329d7c43f275b1a549d5c89116ad4ea6372870ca74f224476e53a5996a19529d1c313173543f62b984c69f2743f4432844b1f254e865b88374a73f4cc48a781f5002243e44bb894512d6009c43c887d188639ac440939d8fa60ae45c9539b8afa1ef29ccc0690a9a3bca933d20324cd4e5e0e980c102654e563bb8c64a72711042218b6aa72308849c7c3bf06c94e3637b861b21c618629c5c1e30db2071c0a25389846e203439e5387846643529c2c30d0eda0a0a5c5cbcb1f8217945c585dea3b70ca48ed5383a2663a5c32d5381a5fe0d8a729ce530bed4dfe68b85df0b8a2c5a97cc06925e64be29bec57925e54dee9b88868a6f3219c1b053778dee1d543af876704a14dd6092861ea6e71bec4168c50a6e30cac01b4c95992a14129b7c62524394db610e8364a6d7185430c84f1023e452a962c0f125894da63af875d0dee1e4a9b3c11b0c3d4d9637b87670ead05a60b28168a6c7068c0c3536185e209429adccb50a654b8637b92e0a6130cbc79c4f2ba6121b0c3608899112a4d6c795886701414d6e36186c126b6093c9af8867006e1d7a9afc24f268d4d6e1978011049e49ea984d3091b264d6c237847126454d6e6c9832f113a1d4c93d5309a6b62274984935d806e187a9adc46f08e2225c9acc08900664c729abc8f502d54d469a88406a6ab04849a9c3b507194d46175838ea4cb1884932534f84920e3a9a6c24907194d2e2fb814d0bdd4b3641b92cca69304741c6530982524c229a3c38f24f600ca359c4710d654d161dc804902b14d0e7b1875a96cf1bdc5b35341825211741c7533f88ba116c991533d87664bda99dc45308014ce65f29337824e00ca99ad0351ab14cce0ee85a705ea4cc60088994a65f117404183270756116c8a5838aa65b03344cd532b906220bc8a55329904e20a48a55327921a2342992c327075a37ea991c4f1002200da990c01113e14c7e19383ad25ed4c7696480a10e8a187a98dc24f1f7a187a98cc8c700813f4e32f8fd2a62f20cc44e5315864e0eb48874de59bca03dc0318226a6270e9401d8142a6230e9401d8260a61f1d5c12780a2a61b0b0c187530b8b2e13ca984c8371072452a983c22324021cba982c4eb0c2d4c0e234889ca603208c181885ca5ff0cac4ca52fd853e1f028b5c81122d54bee1da8c30a5f303b41af52f7849a0e2a97ac6690c91216e42d885305994bce218842f00d13d362e28f4ca5e308bc11c924f15994bbe32b865502f24bb62a68068a5d710ac7064bbd8f0e18b41dd88728123093422f8091195604744338b79177a316a7a3c7571e8e1d6a974c8a5163d4b9e20281d503094b964048b1aa5c7108420f8068a5c31d9405152df885a10ac03452dd88a60e1a96dc88f188632da96cc82110460042906c0e519ad016602c920ca31301648c4520180b24802904c0592411003e02c800ea12701648494c1f80b2307a841c059210541de02c9076985301646144fbd80b23ef27edc0591fb53bde02c8ef69de70164779401180b20042345c0590d151ff602c87fc9ccf01647334c0180b230025cbc059172d2f1e02c8bc6977b01645de4bc180b22f02022c0590089011e02c8046976f01645db406980b201a25c0c05917014b5e15c91a0a5ab171c2e48b70a5a7159c46852d184262f2415c8346a59f1dac41392cd89da1d72965cb3108ee2d72964c0590a7a004401b875ca58f0164341867f00d14b1631285f4a58703c40d585f2a5670ebc9594d9d8dca3672960c2c71d314afe16483629baf016435e86bf1bad4af602c868b10014aee2bd857d0bed4ae602c8221222e1cb42bd9200a56f33d495ac86106f1480e02c9202a56701640079126a5630b2c16483649d8703b41e08ec2a55f170c2f086d92072064c09b81e701b6239c47f52ad8d42170c3388cff1ce61b646618fbb1122479c1708d04a55701643b785330a5e18cc02252a980b22e043df52a78c2a187c314812aa06b01641c5875b206a1d5a952c5a1254719745fb86552543) (q (ReplayFast.packedGroup 6 0x51840ee864d0d6e3aac8a584cd17a61322a30c3570af2431ca3085250c2951862bc84cf211e1a0c2f394a8a87b4bcc1af485b90b61a54a518357293a1a04a30485b86ae15e4863949d0bce528c30a8681087e1294a1e949d295a528c1ab868110b617b43c29451295e527c23954b188fa0d7aa57c57925e6525ca52920ea95b0d5ca53c579099150ce126875e90b70d5ca4e8579218e528c96386810cbe129426482ed05e20bd4a5393e1087e526c3b5942308f650cc42d54ab811e11caa54c61722c619724dac0111369529e370875f1ba5528ea4e83570d02528aa52c32f0111528e32f94a1914a526aa4bd49f1d2e0044a4b549f811a075474b865ca93b328c1ab549b96aa5266a138878a92f0fbc32e52699626345c59143f990f22d521f7c1a503aa060a1abc43f06ae49a41f78715284249d4a4c949707f152661fc889b0f7e0fdc43443f98cae0fe462a5497a75a51aaa4ad20306c50fbea4b927524d20fbca4a93ad087e51aaa4bc89907dd525622a926887df49a41ab84a517464bbc32b897705360fbca4b94990f7e1b84a4a5499932a10fc653549788b249a2a4ac70d0402216c009541f8f021dbc42154178f820fec32d5269a82e49a493a83570e2a508439184c5283e313421f9495002251aaa4ad26924ea0d5ca0b87150e46131444c941fa84210fc32b86551d26058c0c1854f12de018c0d19285110e1efc4d2889708e6003c5eb905aa4d30d5ca0b87152842129493481dd189a5224260941f27fe43e2a0fc1dd00221a5421f941f292700444f586b9292549a61ab94170e2a508425294890a4a145426092691d2600cc30b93ff29293a4e7498010a92b27ac4d29493a3e227c2a44d47f2892131aa39c9eb01124c842e184a52779505ea448357282e49d4a489493002244cc2d39439281251caa49d48924ea524ca4a852528b63b1aa4ad08f0cb6060c03284c8a9270d5ca0b927511325242a39d08f28e61322a48c6550cae423ca1c9408a9130d5ca0b9275011e3aac84780870a4a14542f994390176195c5e988990d99521618a8348a8f31c345718acd1da22cfaa0bccb5282e3aaca1f86550b4e1334a39c067251150fe65a943ea893019c9464eab85ea3c2494443579d560d5c38a9449270551ae4ca86951121507e4488994a75b00442cf8d66982f1d84a174a4d9746519c32a435786ae51cc755872328f2305c2628a4d275a11cc043948f28214eb60079410949b51e421f8a4d275a3aac3918c17098a51e4a398a4d283e11cc043808f1d2e0b9c176865902ee5214034541fa8e610fca359481277529367558c17098a51e4a398723087e1de43b0948908e6021c5268695283e523e9798d4986563522526d473149a11caa44d4791d561de460b84c50e4610fca4786952912003e19383ab001e0d72a47c45b054a3aac60b84c50e4619549c1946702ee01a4185948588f60b32a41d21315ca0c5420790cb2305305ea3c8eab0e46305ca4287750efa503ca398473011e3a5c1e1847b290552365a78ad7168e36f45524fa79f4e21f2a43c61f0c2a18ac5185485a8f2305c755843f28d61a54a4294872755522e34a8767291341644488aeea90f1a543bc8761283f507c82c8ddb15555216a3c9473182e11cc0478e971d561c8c23d847d29070d94a1c865aa4172b949058a90a8db2bbc56c831b2839305ea3c843f28da1a5460b93aaa85f21040504c179d561c8ca3c946d182e1c543bb877928fe1a5421f88690622196c0b19059285e2bb260bc3270756305aa40c69508b610fc35b933100224a2c997898b27561de412d547f8ada131aa3cceab28f213149c194732872117c75587230e2a21a4062833325e651f623e8364a8f3118438a9478a15f2b248578a96a8f74bcc1b15479a8e61294a3486bd0d72004487c932123e227aaa3bcfe7134d51d69fc8adf1a3629d2a39c08d1d2e505aa38cabb04b62ba2a37d05915dd2fa65f489b6a8db3aaca35c71528d321a432b8655018a519a755c43f24ea3aac9c1818128ce195422a84591d8e1a5435b88912661519e0448e969d570d5c7555465a43a17cc94e80eb28c700dc30d5461887e12949f8545f864e0d82a2ed19d155550f69dc93e0a4c7498c55b542595b20e5c56053a587562862755d4251d5610fc252943d2749516e35b80111dd5516630c8615024e00daa2bc51509e546be57491af157529360478a4ca8ab3b4c8c18abaa8a703040965451a0b22b9c5718aed15222aac9d9c7c92765513e5a78809168d509644c9424a89b0f141af54259d564e969c181d5287219542b6940909913aae7558cb5284a4e92a25c229059951060088012a74b51049d2544987f221a29d2d449087e1294a1e93a4a89332d4a0b84a516fa511e0089445a1f226d64c989b512ed51067558cb5286f196ca0cc181010d3aae65a943728823aac32a869511565062a21c3271855506621f93aa9d5732d4a0b8b7d1d565062a20ccb5282e10fc2529441287a1952a20ccb516fa50fe32d8eab80223aac266543d8d2a4fc2a1bccb50cb650dc32a543b840209eaa1cc0bd282550de04584cb0a52149404794311132116c23e84810d9a186c0608a3128260582a1aced310f550ce100870ca8631454265542f91222bbc63d8ac0a85b1834279542b8e222ce2a14c87b15c6103c55a54279da62d52a12c88707de) (ReplayFast.packedGroup 6 0x20245a5437f87860d7a1abc3eb06fe0d5c2bc94db29c64eec38a87230ec63edc96384591be94eeea7183570af20faca6d837f087e431c26684c9258e0a6c22c94eb0c9a44049dd54eb8f820bd4a0f85a729d331d404454e386ae15e41f594db06fe538c38a94e790d253961988012a9c70d5c2bc83eb29b6197c26694e18d02526aa6fc709167153761948228a9b71dd43c084c8a9b319740d28692a9af2c3c68b8b1ea7c72b341cb8ab491330a6c3e143eb86ae15e41f5868111324f8c45794d38ef21e1426453e386ae22645ed837f087e4f8ca69871529a24eeaa6ac6a11639534e1bf835707d6115c22a93e30d02197c3c5949b1d225102a68c869299f0cc477553ef8e2a21a29f1c35707d61a0444c92c7054e17b41bf85790cbe10fc9f787230ec23b5c229841f06160b3414d941d27c6532e788948d111e2244621887910fa498c20b94cd0d4e532aa66cb41153e4e8c56854cba4261f3ca64c8111a05507656c8ac1062650729f7c35707d61a0444c92c70bda0dfc2bc843f094a13243b5841f06164fbc1948ed704020af4202886903021b84a59c70d12ed4fbe68e93ef28970a6ca2553ef9ba64f449f79422a94728c430b549590ce528aa36c6bd10663a3aa2dc6b90c293b5e194949487d70d5c1bf8ca319521c54391877711320faa6fad42105361efc3e1854f10850fae4578b9708fe0fac434489988b20dfa1fbd48b13e10fae1fb83eb05990fbe35c889886ff0d5c2bc837f0e2a1c8c1f794211dae2f6ca2d87630efa1dec7db80490bda51b423981d9039e37d4a54815920b252065618a9115562b9456f8c5314e951b63be9421296636344348fdf294a0cbc4b7825b20b5516e1ab8bdb1dae0fbc1bf8715284251b4a4081dd1442169ca2d86cca8db0d5c76b83ef06fe1c54a108ca90eca1ddca3694c78c9a1ef42d3884297b7179c5ed54819dae0fbc1bf871528421c8c1ab843f094a51b426185ed0bce1a04963948108e607640e794a9298e1de445754c7809241640ac8a9115de2b6c53a803b0a1630f4268861b15bd52066c6948107660c1c434832f070600c413d5481887e41645778c3d28b22b7aa36c7230e2a15e432f84a519522f6c28a877f290211cc0ec8617295251b2a40c65f0c2a4ff4a364ed787de0dfc38a83572902228c76b54818c9a226c3de547d95d6357c55e53f586ba0d9419580f69daf0d5c1f7837f0e2a50849fa86831dae117c231886918430ccc6d78c2100213b5e1ab83ef27ea4b1c2f6837f09861c54a1085791dae51f4a5e8790a8fb0dfc38a83ef0e46207c3df82bf28f93b5e6c68767105a4dec76b53f587de0dfc38a835719521d943bf93f52901522e68b89eaa90350842bc846311421a4c0d2865d0a9e004482d928b21f23fec4f553f5887e36344348311065625e44cc897513924ebe1cd8b9a913332a45ed93f487df22641ab93af06fe0fbc0ee86950e4615e421f948b29021b34a55800f29821de49d554819132522c1ab93af06fe0fbc34a87230af210fc9d581dd087e1de4a609481291e021c239548b91320dfc1f781dd0ec21d9ca4586cd281e36aca55548b86fe1d8444c83ef03ba1c5421f86b7010650bc17a875f26f6522a44cc89907dd4ebe1f7835706fe32a43bb8899275d531658985c31645530e1958eeaa927021ca494da3961a368c58a54bb9abe2aeaa5ccaa924c62dda6d1d2131615216e0d781b106c50fbe1bf872306ae216c2f694b907de368ca5d94109b471a042f385ed09861c8c32f843f1b461e44a6194ab09ea18549dd54ab811a52aaa61d4af235b0eb4a2f4da38e461c542bc87671b4646b4a07948f1d4d368e3b38dab281d0fbea5c835710b60dfc3918579087e1de43b094c1291e0fbc6d154c1a0b22b9c572921315dd52e6a5c885aa97f2b7c0838a74a97b4bcc9c854b986ae4b1c1bf872308c211fc23d8eab854a0b3242dc37f0e461c541ab857919522f6c7db85150eca1dfc3bb885b1d562e5c600847f059a0bb4152546da0b24efe56e93f90bbd3aae2bc843f1d564efc23e946d25e60d7405f8012a8db51c4a3653bf8af2129434981a529724efca5dc475002552e630b81d90cba11cc0478e96a96f06bc34953fd864e4ff2755c45b1d5552be5aa9497957651866af8ae890b722842bc8fb70c2a216a948c3af28bd3aaea4b94a510d1216e2bc865f087e12943498b53035e06940d8845f16aa21f442d83630656368ea33865c90b73c448578d171576103c56e4475865611d21bfc85b06ae368c3268eab03ba328c96385ed0c9e51842bc84a5099214a494894af0d9a11cc76385a7294a1f040638b8705760dfc1c2948f04f6503aa57c1dd295b1af4a20529183ba1e1444c86cd08e63134a5286e1274a4164571945d0e19368ea30885b06ae15e486384a5294e14942948523194617b4a578da3087e4eea6d1c4fb0f021dac3c28da3087e11f42408161295a02140528a1d20b251b44db89ff15c62b7ca2e9290a95b52b42394da39b46208c410845d25164164a5ac3272749368e74794b308b611f4945847b1b464162a59c1d903aa021419780c6a95f0d5c42d94a70a4615e486388a508c61184a4fd49f10665102a56d4211d56021c09888670ca2031aa54cd870109528e0638084a93f3a3ca20549d97362a42831caed15ae2d1c8318aa4a8c3216c1ab8579218e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17cca229538aa6f42843a395092a661e241ab85250a52308428a852328da516c94984bf0d7e54dca9f865f258e1934aa0949721f1550641a8f08aa7f42843a395092a661e2429285150a4651b4a2d8c210d7e0d5c2949293097e54dc2f99539819254e40348357288220d417e829905ee09b412482cd242e1024a9ecad3157654ee1cb8348aa7303a40095537a88a17b4a9b92c6a88b17cc9ecc0eb00254a4e35f84a51946133465a806500ce196ca8d81631b5e53c441a928d0f821b841438a4105c651149ec9293242e09ec1e59539184f2c8c5898abf184e2a22a9cd49727e61c24574887707cd4f661df835f06c21024100870d27b24fcc43e4c21a142308445755178116210a610d0a10e8e5424a998789224a148c28a852906ae1294a8b868318424b1aa9bc21d28f5527e41a82990f7d3086a36889d106a30843db865d2a4253c2610c307113a20d4a368869293e308404295350186031412b81df091a09ec1008b390e1a1b8c5a15535865e0212610d14b1ec6007c610549fa952527aa8bc7472a1254cc85087890a4a4494a8b85f2aa671dcc74886fb2892423c26494f90f7a4a3c032883103ae53c2a84c74721420d5c3c9878b0a2a5424a77d4ef1c3d54263c586fb281e361c00954ef8df63a4435f889514d21efc17580a0a8a71bec748861517ca1aec8a5932b0f7e1d7c14c8a40a8931bec2668cb528914fc6a1393f0a88b514ca225429a84e2d543849428a8a709241c3838f0772514a857c83904961d7a76cc89d28aa19523a3d0a106ae1d1ca1f90af094a54b4a77938328f21a540eb852509921e2403291631b5e542476c93e0a75708741ae4ed996aa3b649d5553186be09dc1b1552d961e54ae5aa91858ce2526a857d43f2a561294a7790af0a4a511c26487891072092c03382a3230954aea1384a509961dcc6e993f1a9362d5438493f28e8f42841ab87930a4a1d1c9f8943f28f353bc9c1950d0be551562d08e96857f0afc1b153f18f16129465184cd196a019432a865b0cfa1a548b18daf2a124fc23a3d0a10f2614941ab8747215e50fe32f949aa15f53bc9c185f30d7e50e23a3c78b094a328c2668cb500ca019c32a865b2a3619f4a238daf107221a415182270e8e0bdc574848716aa0d8ca2a50a1915642bc25288a5287e15e465185ed258e1324a69876b2a5654b4425952b2a42021419580c7143a523c9d281250722080415e87bf0dc251e49eb93c90e1a2b8c3868acd21422a6aa96c57909921dac65192c70616534c857884b0af24bcc2648ca3258e17b4252952d0a9e1934328952f0f7e0b34370886704024fdc9d293e70262031ca59552fa5e60a6415e8011266207d4945947b06ca4ff44ba8311072254944e4552d9e121f047778b8728f550fe857943f0cfa423c3b585250a9a534c65a88a5094a17cca9580eb010954ae82c8ae328ba2fc4572543f914a42bc1ab84a5287e534c3c2876d061a0194033856d099653e432d951b0d2a058c76f80c10be64b6494687c10dc248bc1438a41053e023c16786cd0c4a011ca3c8201003609ec1c883bf242e4074a958891238a54b44ff8ae315b62aac5728ac3221231cc45b91bf1ba154b676883e7081e2aa2a95caef16ba2b04a91c40f07cd50fe45290af2a46201c4118821266250fc60d9490aa4742bca8c85150a4a2294a9194910be6546c2a786cd2a53186c05d8eeaaa4f17cca8d854f2a3e0a6415e8011266207d49458975133241649fe921d13923c048505525888a2e6aa91c4cd196a019403386550cb61f0476f80c1053e186c04786ccaa4305f4042551f80d20a7c0748086aa3b4cdc30d551b8caa543432d5519a11e1e3c40e8d2eaa2f195ca4880bd010954565c688b6a42f376c90b551380660e22a88c445158d40269c190092a1b075ca1c50af915642baa84c8690e8e0e3aa82cea10e7d5146127838ea88b0044019853d071d42be8578695114a0d5c25294450a4a14543b587852a121a54a82950d28a2374ca0a9510a8a3544ca288a1d1d8d544e41e8eeaaa2322341d59262aa1b12949f055059946133465a865b00ca458c0eb861b0d9a023c129838d07565142a22c695094a423c26484cb27c201942aa928f1dbe458c0eb80c52a1a1db4a2286b729e24d3ca82550daa1a4fc2a87c3c1143954363c7838f0e8e361ca28550b87362a7aa84d50527c1541e2f185c316322c8c75a8b1caa0b541476c8890a88b374c80e8891111a4f7c386870900360adca278eb514362b9c58e8b411ffa370479f53f1a7c24fc476c91c595da111456b4ed9a9fe111476c50af914a53e43b5878529f214a429284a5224a5114a7785ed27c24fdca2890af0782058450e91c502b942bea0d8dd3215d5116a7c9125097e1294a22945125e60eaca7785ed06bd42be780920b291a53fc18d84451da23d2c43285ff215d54165768b47169e2b5ca81c80916ed3b6676c8ae2a9ff53fc5665501863611146fc8b771e9646fc8388c43082639b40158b929db33b6457354ff95a23bfc76a54fd81d600caa7dc65529de32d2a7cd08f099253de2bc865480bb458c02e541b95d62b54222941aa9eb084455f54f38d02328aa23c6bd0d7e511aa78c011030553be32a9491294b023474b5445a94a0cbc0438085288953b65848b1927e6345aa75ce9f0305538e3a38868a77708449d443eb9686) (ReplayFast.packedGroup 6 0x17b42bc92690f214efea2d90e11c4149a632f94bd295d0fbe2bc8723094a1a4c1f7865f277e49a46af955710b6506e19583f699db04748a540398e8e00e44438ced098a3002676cced0e2a51fc32d867d2a994c269848868a3ef341c39f4ced8982300201cc0390e8e1c5425294812aa61ddc3b0877919da47dca0d958b2b0a1294a0d958b2b1a4dbca348f0115ca2d1c5a08acf15f22a745408445063635e48388fa316ee46fc62185b12991563682c920aa8d31294a0d958b29822024446869528d1562e53589e314562bbc5ad8b5d16922a9c5818ad920b24dbc1cd823906362a2c5cd803b2622110c220929904c6143c5b58d79055e16c45c8541baaf2506cabdd20b2af65304404956996ee55a44465583820e3d2a8fbcced0e8e554c3bc87610eee520401c872323ee560cac2cb4d15462d146de8ad4ab0747dcac186952b09560ea228e3b29832b9c54f9495aac22b428fbc4a528de4bfcac14ced80721d1caa987610ef252041b38ced20b253044ff8a3f15ce2a445728aef10121bac44681c90d4a4e246434ced80721d1ca40949519da0d5c39195530eee1d843bc91f7098a4ff28fbd58b0d2a47dc82c946f15ce38ec57251f787560c9c7aa91f6ab072d7458a86710bca560c43e558b898e0194a3f865922c636bc30f838f09ea55ce047825299db00e43a395530ec21de43bb94810e4633b426293fd20b22b9c56d8ae515de4fac56f4ced80721d1caa987610eee5204252947f2ae633b4446958910122d1c58d91f1161556265a78b1d23e22c32ac3c53d22960e3272ad2f31ca95616a3f8654ab0710240648362ab03458c32b557f95ce21c4572557d818200caabdd3c9288955e65a48aa715b208e4abbcb5116921bac453557595da19c456e55739fc24f72a4ad481292955be1f5956d95a62ddc57455698d422b229dbd3b716b5557e0e9861eaa4f10247d34fe19fc22c52a4ac08d1d2e19f2a40c0390e8e1c8c38a84a52aa61ddc3b087792ad213148f5956d290252543df956f0cae47ac36685fb0d2a52543df85d70c7e549c31288690622557c82c8333136e27fc51f8aeb15b62a445728aef15864a2c53a80a51e22223473582cf200a01860308f932ae3237c6bf555fa91e557aa4ac82325b2453c0fa928b266225d4ab08998a90355b43a387152ad2131401c95530ec21de43bb8357011606d442587bf2a42195c34a81d10d76076c43494a90622385482c8dcf010a52544db89ff147e2b6c5488aed15562b94577948115860e4415381351736112c7398f5b204d55b63a387152ad247ac26280392aa61de4391956d27fa416494587f5010d55bea008ef7053253c2ab6c7470e2a55aea9a8868aad31d1caa987770e2a51fc762419f833e36baaafd55f25fd559e07785f2a3d7153c8f555658532558e17f82ccaac30c6c1cd9524aabf25bc4e4844528d555760198035003d556e3508adeaaab0c9c1d6835caaa700e4457554f8e6a2232aa6c1a32a91551e32b865b0d7a3a5a01cc8a10071515e0e0816c9d7f2c6c68d8a80984f0f9c1f282d9052500e601c86bf13ab548432b4039914a309caa38b7f0e8e130c26287230e2a0d5c25288692a9a1ae444a94570f7e53bc3c8954f13aa02fc0088ebf0be60b8c31d83cb00712f9e5f389ae93ab00d4043803106660a7c18389d4aa9f363419783b31d5955365bf8657113a387ca1c80c51ec620d43c8914b297a007c19955478e8e309c2618357270650e42f988a528721c544348ed91b5e031435c81a3033e18ecaa393972a9a1e441e5815704f21242aa6c8951d4d551e6c683b51d59527e26d8cf4a91343e49de89eaa8e72c2c5828cbd15e150060318177010e0a7a613c7470e2a55345bf9489098214a4292954f2a8e1294434955328e61a5444a87bd2926194c05f80110656030ca4f80692aaa5004613555981ae178aaaac1ed02b15006aaa81b303da4284a00840f2aaf2ac48f88aaeaaab10240d48159280321f4a009550a8e71c544348b7f2a8e0d5c32b889d018a20d4a3955539b1a0cbc4c589a513d63fec4b755518ce22c12a39d47321f1553e38a8777291155361ab84a52a9a3b6435e8e970cb60314a49c6bd29262692aa6d3ef0e8d55266d78868aa8f1ae432a93f728fd54ce9938214a9f7178c0cd85dea0130c6c56a47478e8e53cc804808d0cfa3a5ca3ac54d27fd514e0868d54a8932c9458a8ad9226a2a2a850d47515854026804874729e64284a2487890a4a1454a2984bf27fd53ae05d8032a8a753cc65a865511424a4aa24d0090e8e53cc85083571d225124a9987932922149428a945329de1b32804c74729e653ec85095470f12149480484cd196a0194a75865aaa8f1d1ca7994fb0d2a42841ab95472a92221ca3c9383034614946d787931ab2552ea9b8b56aa93551c3a394f32142132c3b988870866503aaa3c8a10e8d55161df8360aa871ef417787c2aa7f0e5c1d18a72aa732b8c5bb8acca92b022c034829f01d252543df4747a1421d1c457553795a654267688ae8a88b2b947688acea527328c2668cb500ca019c32d867d22c6186c76586cd18431f04047829e8e8f1d1ca84953321421e24292851528b6308435f852328da14a41ab929316a654dc4339445258e527ca205445a1421d1ca8495330f12149461085150a4651b41ab852928b64a4c5a984bf0d7e)) (q (ReplayFast.packedGroup 6 0x25144b5897912ea26544c889a5139251ac11c844d089622344098dd11d8e2fbc4be88b7041a4c42a77cd6729de1ef2ad5c695103e1ae4a4487bd13e225e44ba89910ca6136c62c89c919ea217c65e4e158e2a213c09c80392b36385434a8c552b530cc41f889951a7a1efaad2c65b07ea1f0a70ac7150072207ca4487bf010e385462a559b8e2a539c01c54f583b6031aa44c6bf066206048e593ac909f04e401c8ba30caa195c2b6854f02fe213ca6980872881213ea44813900724bbc14d951906ae1e2c20f83ff18ee537442782cca91304e401c92ef05361c8ca4494f52761522601c813925de0a6c38a87bf100e1c8cad4865702fe19542a78ba32a320d5c252959b07fe0b34196884f05d225e44ba89c90f2234d4261885f2911566e09c803929eb107c9775493953a202454f52338b863d2244fc3eb111904e6a8c8039149a1a547ca8d6712f2264c9198039027229347ca8d6729ea021c252889f288d04e639187152a3200e40a584a5149a1a547ca8d670cb619f44c58979132605e4acd87790eee25d44c88139246738ec4ca41398dd625ac4a280270d2a227c35c8139134a27c426d949310ca3bdc6e085cf0b9a0a9c39f8f5b24662342acfcf952b41565e019803507220e5c1c689c8aa33565cacf95a50ed61db4a8c55a980724bbcad3c42b110d5696acb80390df6539aacfd59700721d84a728c54ab2f565c01c959b0ed6423c0a5876d1ace567aad1cb4d166e2ae454f8ad104222762acfc4a52775566ea7a8038ab33168c2d3875eab2f00e43b094f5a70653b60c08012a777262c4bb89752776264a9dfd4f515494a4e94994ec9f33021c0448085285d38c63a38b0e87ef2d5458f91f1161d052e01c83570652052c1fb85790bda4b1c9018e311dad0fde1fb886d02960fdc2f980eb1f321da40094f99829617cc075921d00720fdcacb832906ae3e6484784c929f24a3c9df8ec70d6e13d4acd8a310c354efe34a85f301d6487419493bf2b3626444bc897d13e22724a32c4db1be13e660799597065212fc901806907fe21a414d86fc87ef00e40a5832906ae12941fb85250bd6519484784c929f24a3c6b380671f322e6404382a1232152ce194841d27cd3e6634a83290f1e3e646e99599040252caaccd5450f1d3e661948037006625dc4bc86e30e1a08041b18f9907ea18ec3e08bf729df201c4468994a8cb1c8c50ac4c51dad0fde01c8cdd02960d5c25285f301e603ac1fb95972b32423c33e94650eda54640438a14a8cb052c2f980f306ae00e466e83f72b2e03acacc94f9211e19f42528793264a00dc04389a50112519436694ef1369566619484a5097e480c03483ff1a7e0a6c14b817f142b269404489b489973bac76343f78072052c252835719ba48742f980f301d603241fb84cb0ada4a3c70e84bf0f1e004c20e8c7c89970ca4901806907fe0a6cacf897687ef004c19487150e46130c26287791dee482490182a707220ffc14d89991322009c4a2896b134a29344be897912ea264c34a86eb00764c4c45b9299271228540a3414b80720ca41ab84a50996197c2bc8bdb194632a490187230a2a34fc1b1835d10b6060432780f70296185c1fb55899a2e27c29f5cb5d168e2c8c5a793eb16014fc63388b0ca5274fc437295888997566401c84cb06ae4a4cad187851ace13340338065044e4f3aa76d4ed1679568e01c8357252656866b38012ab3f264c75a89a4ab3b22045c95507aa0e2c22acdc3b12a25566601c959786524fba9e7c329083a4f3aac8c81f2731553604494c98f7a550c4215293865215b465a92030e460ffc69f8ed7030220ec14d94668073377c01c92932a9a1dbca64554d807222b4aa64ec9811e3b22aabc31b2aad553601c92931bbe5534ac8908f0992019403385792b26188cacac6550cb619f47658edf0d9a308474f54c9a11e53242645593aa3617caac8d54d00721e1ca07929300721e1c6ef83c3143a004aac7d5291d8d56361278386a86353ac8ac52938072377c265876f0f0214942668065286232d4651954d0caa196c9498e9f1dbd508e56684452845377e01c954d1bbe5042ac5ca8d1a6a2aa2abdd51b27063a5ca34c08d2871377ea3484c500721df4391954d0786523c9fe92f306ca0d74078831125fe377c4b7897513e227244be84452aaf0e645cf4d4faa8647ac6a754c98af25322aa6c8a300715326a8d886d0be5520619383b1143151a601c877b0e2a32a4a3f87231f6e01940308868a8370fbc5854f65aaa22c8a3a3c67116a90fbe3388b4680c3196c33e8dae80731d1c391803917b601843408ca90efe1ddc1f7940f0d0215e432f84a5283651a4aa643ef9142018601c80610e8e1d9465487610af2197c39194af0ec2523c009406187de00e45ed85790e8e1c8c38a84a529021ddc3bc8ca90bda01845759059291e2662030c65f258e53242fd82a70bae18fcaa6905928de26dc4ff8a3f15b62a445768ae515560e8443c8e731f76555c90b8ac31cd62e6c4b7844b014a01847b2555790d20cbc775555389a2302aaa6d4c328f55326153901d0616532482c946f136e27fc56d8aed15ca2b7ca97c87d19fe30f435088152352456aa64d48f25e64ff49c082cd010a0224a97957aa9030fbc457541ba83651a606485e5161d506ea0d947aa4d322945a943ef914a00e43a383ef0986) (ReplayFast.packedGroup 6 0xffa03fd1730cbe523443e887908120ae4a65843f00fe219c7238181080101fe03f917380ce45caa2dc3ff0802507e0c0941ea88f112c681541f810e0a82723c0871c8d4fde019861ea74719742b7920323cb34fc20282ed0541377e61a8d0297b7262c4e48979133225d41cd93a2936b28f463a80368d1f0b1c20144cf968a302c5a643578786286209cd2f3059900e61ab814b288e133c70f889d106e479409c80390af235c400944cf82721a3c340814b288e15e432f84a5136a431c26785250ed61854a6b49b582721a3c340814b0af21d94263468f807204e42bc868f218e511c1ab8bdb0bce4b1c30a8ddf0ca2446c4da886727ed377ea23865d0302004ca23814b0d1e1daca7c4bdb97b61a3ea23813906ae1c5434785e7258e00e4a688ddf0ca226d49fbc29b2b51377e09c868f029600e438a92c70ec2511c32e889903023e62347c14b0eca1a3a28acb0b1a2e2c6a0a5c14b0a2a328c09c4bdba88e449228ac5151bbd148e54b8b1b163a2b2411c94068a2b148c45085232b7e052c2528bdb0a4a1454a2d83f697b7052c347d447027215e4a3f94d88a4756fc39187150296511c09c85790cbe0d5c5ed8b970d0e507c26385150a46347434795c3094a35c49fb948a97b7052ca2381390af2197c1ab84a52b8201a40bc81b11f161004198865d28ce153c14e8bdb1dd6522aae1c5a90ca226d2a45c08529164c82ae0c14b027215e48b955bf829604e42bc8777098d566e54a8239158d537610e8360a9133b5c19482bd29114fbe3718c7e829704e496394470af20d5c0a5803927de4b1ca6e959aab7b356c1ff559ba58e0a6c44c865129c9052e1ab814b288e4792a69c6eb0e7d052e09c86810cbe0d5c0a594d30072526c9638d1d29bb219ca76911aa9a7052c09c92c7288e0d5c38a80391a3a4fbea7689b49a3b226414d86510a9e446cacd8402829704e42f394470af2052c68e90c70c2934760a581390bce511c26180391a3a19740c093bb806e00cc30b4d1d947a18524dac65d22360cc4a33414ba7de04e434092c70d0615e41ab84a50072052ca6992e32b7626d42008181277526d6a6e8331283e022468e8085136956ee14d82292b794fbe09c85e706ae1c543bc80392b764fbcad4d2c70f86194488d8403066256a44f886a1132956f618592e3059956ee3bc92c70bce0a6c9f755af8d4238ea9f7d5af06624fbaadcca9f04722b42adbcaa116862b4c11c93c4ab6b2a845aa8b3915d22aec5428211073e2f32ad9c695113d21be4378490ab632d2c6df8b38ab5b0cc476355898376456aa79c29729cb4b8c20154478272197c1ab84a500722f6cad6944729e61a049f7833113d63bacac454478af2511c26684c727de1ddca7254478af2193c5ed92c722360cc400994d3094a56bc0439447099556be26193ef0ec20cb48e7897913263bac4ba89910dd6527c4f855ad82720d5c01c8bdb0c9a197c25295ad10ce0cc43e18eeb053627c4963948aab5b193c20393ef05364b1c65155ab881221eaad2c21d1ca956863388ac6ab23564476a8ab8ab233b547cb8a9ea83f4b8ca0f8068ab1f0c341d98490aac72bec54f9311150554667f08cbc84e30c04248827105ed53d655782111529385670a8afaa15f42bc3c954ef820e12f2a6dc4090599522690183fea8d7107ca0fc2972ac54a5e40b8985116d47ae9ef888c9c2b2c345a08d251639358643b85e4909f0944acc4781963e2c3c5699135150904e63c0813900722934451959f1f2a213a4bece3b153d213e3b487830eea359c37e8993132a25e44ba8da91b7a27223c0c13900721e045d186550ada536c009478180721e044279489007256844be8357007204e42cf8db3211e1dbcacd886892fb00e409c87150ec647acacd8c548f03213c09c80390eea1e04847946a909f04e401c8357109e25f45d1865525de021c044829b18ee228c421941f0ec6423a4bec84f06ae00e470a95a0909f22b409cc1392a3200e41ab884f12fa3584a7a8db31ace196c043808907ea1f0444a88429ac325f41ab80390272213c6b08db32b413586a8c897d0272213c8f592971ac2532294bc97d06ae00e470a884e92fb00e409c929712fa534c2b6946b8cb60fd442587c092fb4a5c1ab80390272213c4be814b081251ac4338db31ace26644c58035006625d44bb838f042227644e44db390ce194c6d9546bab4a15b4a77881f28d61efaa77d5a50ca61a54ad4840728d70a6c2108068a52f25f442786950272546401c814b06ae129494b94d30f0a019403385550ada359c33e88871332262c01a8033128a25ac0438979132226944bb80892b2e1b8c38487d528d6219c1c789c9246a265435c932109b637cc81f8c5d0a0a16bc5d75235862625ac4a2802718e622048df8dd1246951aeac893991a7a4cc294bc97d0072052c1ab84a528d61b844338401030225d44c5929712ed51aea8c897d0f1e1454292884f027200e41ab88a50d2a53bc3298cb5080217cc198958e92fb213c09c951900720d5c38a91eb12fa1de4a3594f5ab4a15b4a4495a50ca647acacd840705360a7403481ad002653d49d6559b86620fc4043919aa8d751aca44d489002551aea648e158ca65394200497d8e2a213c09c95190072052c1ab8e152132566c3bb91eb2b5613d434a94ef0ca651fc2008331065a49e44cc8033004e))) (q (q (ReplayFast.packedGroup 6 0xb3c6e08f5b1c2a2b641cd823919ea501c2c884d51b264b14545803b262225541314e15865a11944ca81811b3649ea4dac65f258e21f436c82a72b1113f65a4869509fa546459244fd96922a9c3758b1527122d7451589e314d61a541ea86b70d764cc46e08f5b0ce221f443c86d908121f440f0915b0376078c96b8a8b08aa0cd46e783b52839054e03f87770ef200e44da81530d2a13f47b08a57142e273c5a38af914ba511a27ec3350d2a13f20a9c9b500fe1ddc3bc80390d2a38549f58f6114ae285c4e78af916822adc446889105c210fc4678a5d036a17bc2fb86cd0c76054c2cc859f02a215fc9718dce9ec322344488c731012296c4e98afb163a2a7c81f84db1be64f7465e4e159ec222344488e15168e2be45858ab716360b8440785c31f6a36540e292430cf6340c856c4152159490e688887d01b210546814f61911a202470a49b580fe1a543bb877900721adc35d89b506524d2c7b08b4515462d34438823915aa26640c080eb24853d8696285d70d2a1bfc44688911e660b849ed880f1012285c4e78b47153a2be45408dc11eb60e9401d8a5d208e3d842fb8d0301921f440a386d510f14f6e34a8f331436274c5a78afb14ba17dc0758992a69700e43bc877700fe1a5435b86bb136a0cd427ec3d5111a3ccc27e8809139e2d1c57c8b0b1b820fbc6778f81193f4b5c43e49b5936a2d145518b4d10e208bc11c8ad5065a266493d8465002126d64da8c9f14ae285c4e78b47153a2be45a08ab703ea0b3c44688cf112229740e285ef0bee189406493131501327e4da86ff0bae22344488c731e660b8493188091436274c5a78afb153e37047ad8a5d0bde17dc31280c915064c4c01d8c9f038a3d845b586d51722400e20a887c94bb224444682e10cbe4b1c43e86d9054e2972530cb451c762d324dac88d11223ccc170926309fa202450b89cf168e2c2c46783ef200513f6448888d05c23ccc50d89d3169e2bec586867114c233ba03fc7770ef200e403f84fd16ba26d4abc9577045e4f6c2f785f70c76054c9a594cb88a60e329edc32d0cbe21f4204845308020e3c0c08032936b2d245538b510dd64e2458185d70c7e17ec4da8ad919ea134426c84d51b26391c9fb4d9396922a9c56c823916b60e6c5158a6b1582507418984bd1e920714059957089fb01fc3bb8779007213f46c98e4712f2264c40493daa88f17bc2fb80f10c754f6e4c889f10d4242926c9cd93168a2d34ad78b209b274fac6c98a57142e273c54e8b41156e4f2458d83a11122223421f8811119e07148d486070cbe218c2f785f71ca618ec0a9840902a2373a6c9d3db0caa14ec6c98a5b13a62bec58e8a9f187a1a8426d8ffd1be632f481f93dd838a217c2e791f69b271bac40487a50fa2364a9edc65f258e21e41538d9314b6286c4e98afb2a5e2c729d1c8151ba1364e4048c0b10e2484c3e78cff111a0b7452589c3156239cc87f44fd80fe13f472389791b262662723c32903022e8c07593a30cfe088c76b4d938eee01fc01c84fd258a26d43bc8d9315f62a7c5688a8304724c441008993174603ac33f8ed69b2713f41948c0b2426134421f93f703022e8c88d93a289fb1ddc4da87792b0a1ddc03f89b50ef213f49ed86571746391c6c953db959e39aca468ab71ce62d0432f92c710f23eec15387cf288e532a723c6252775364ea46803907a63dcc70e85f70cbe4b1c43e82a70812532c21f8dce89fb13f44dac9b516db364c9fb44fd96da484c27e843f066206045d18da3a2364b1a5b6cf11153e2b4455c94cd062608e4735844b06f203f45b686250c312db654f8afb1436296c54195630076083494c82630a07374449082fa89fb302c26893f6899f189430a41498cae100c16392c680ff1ddc3bc807f09fa05242679578829310741948453075648445bd83ff19020d7c6e78181044603dc0a482a105d60e3227ed3eb09fa2d2458a95792aee2c0c5928ac11fc219c4229822f09b6182466180fd26a62a2a27ed3db09fa2c743508e1489fb2024605887119fe22342c78f651496270c54b8b0515e62ac43538fc109aa341a03fc7770ef20f5403f83350a06133c56c8a6b13c62d2458a8b51154e2c0c5ae82390ce21bac43e88790e7e1f3c96b8199032a179427e86de899f133cac245038756363438b8c80899f0cd41ea948d099e295c50b89cf153a2be45a08b0b159e0fbc677839b1cd621f47dd87cf25ae06640ca85e10bca1b7c2e385c90a06051c54090fb040209841188b6c899f133c5d189c912ea36f44c944cfa91a1bfc32f887d10f23eec15c84cf087e223c6d18891242620543538a5b14362bec54f8ad116d60e6c11c837512d2218c6ca87d6899f45cc20e83291c8e2dea03fc7770ef20f5403f8a6b13c628ac5a48b1516a22a9c5818b5d15821bac3388fc11ce621f443c938908120ae43e78b9111a2333449e84cf065a114c1ff8287291622e47c184a727b9522e102945b862e507e11981fe899f2d6c5608aa707422d24a0e8ad908a20c4c11c81c506f101fe3bb877900fe2d145518b4d1b7a2b542298b4d168a133c43884d1045e18549aa863c80ff1ddc3bc803900fe2e8c32a8a3d27ed01fe32f917300fe516c43e8409283d516e4ef8a6716262d1c5a78aa516022afc7dd8809181621c47e0888d09aa1a9c683541f88a60cb4a2d4e47a83e) (ReplayFast.packedGroup 6 0x20244e58a9b27e6223435393892b92484aae7d5cf153a2adc9d98b34ab9f374c404888d0d2a490cae6ca9b1a6a2b32ae5c6210c29490e6df92431771572643c887d1b7e1f3c5298d731569571607e814497570e845d55581a65e0e22983c067260d51d6572880915cd11e621f94d680ff01fc8208478999f03ac2fb48c1999e560203fd56308f223043f286f90e5e01fcae2821f251a2e5ca3a55c5aac611e446087e50df21cbcae2807f28e210ccac0c223172e4262667c2c70fca1be4849854d25192306667847911820c9c1d5843306ba1c841118b97110d230666795c500fe11e4ae483eb29ae227c21f869511821f1c44186550a762d2c3d286eb16852306ab195cb110e10dcac0826d0e5e2304aae5581ab02007aae5c685172e221410f83070e5e0b349178013054a023c6db55c9ab8a01fca3855c7872256a47804ccfab8a55bc03fc47900fe307c34381792b8a1f94667889eab8b22ac23c55c38c5e2d8a83bc2210df241dc39755c1823200caadfc32728620d82ad4c0ed06c9562655093af16855616376873aa34b2b4c1cd8aa08a3f187c28f86189757460c5e687c71755360626d8d8123494f7641d85f688f311e445748c1918248ba914caad072e2b12905caaf072e2b1a23cd3dd24161be423c922925fe21a2abfc03b151548a65ae877916b61f74ab18aa715822bbc20783150df21cbc1d08201068d11e690586f908f248a46c38998a45311e490586f927ba1de491495798df23632a97c085010e0eacac35229a45254bcabc95611b0e25d2abccd8712f1492e079924aaaef05dc32b552f9b0e2722914cd8712dd11e69ee877908f2502a8fcc28723f111e69ee920b0fba1ddc3bc95632452416423c4a2d881e0c541f144798df227fc51f8adb15ca2a4456f952f06ce28b47fe84db234a223c4468741038e11e2a97cffd09b62aac1d08a3f13fe26dc90b8ac3173646fc67a844b290735fc895c6ef225548a6a8c948320b248a2a81c3a1074a29c2914c6f9145a2aac5488adb147e27fc1b3888d111e1a5421f950314ea048430f8a3d2a8648a2a81c6a503920e8401d8c87202308dc8085483aa06520c57255038df228b45bb8a8f1ade2aa2a41d2171e222f9c37c89ff147e2a445558ac304722e6c1bc844b290628b64038a2ca907223439e909b0e822e3c3768373014e2eac1a541bd874a00ec082860b037a0512905d48327ba1ddc3bc920b15de54bc5a48b510dd62c0c5538b5b1456278c535957915b217ec18d839b04722e6c22184411e92501c67a837910161354059939300fa35fc1b9892711e20a3c0ff820302260bec7c8520ba9061de490595032919482ea4193dd0eee1de4ab19503241555c6208841307b23ec479f552f8ef2540e1d594c1864e363438b943126f1482e9059584a75b2a441cd8ac2a417482ca8194c116822b3c18d8445275a432c43d53ad96822b3c5bb8a1714ae0c6ca81839b237e45ac2229071139e104ca978ccd0cea4eb2a60d4c11b7a20246058871242626cc51d8ac51906136426a84491592341c1918f490b9202b4059959b26264b1453955638e3e052aa81ca9d153e540c547552f94ae285c4e78b41159e1f3c18d91bf16ee45ac6665483a7ba1de43bb946f281a502c92c952f20b226dc51f8adb15ca2a44573957f1012520c605888d190613442c784d50d2a072456f8d070632187c7a480fd024202b49898a74aa5f482ca978ab9156e2aa46de8a8caa5f54bc6b78a9caa5f53044048b771ade2a3aa8cca9d156e35bc57254d9a5c64cea737ce6f08092f6e971865b0f6a5394422843f17b5535e1f5888ea99b0b041ff541d8afa19529eec8af10a601fa99dc32d26754eb643c948ca6a74b1c32b4df5960219c45784d1da75a2e8a216cb0109b62c8a03fc03900fe4f7437c872f26a6507468e8b97213210b4034854d1ace553268ec6f9058e37d468e9098a83b1be43bc884b13f21efa9eed41d27ba2d5aa0ed41d27ba0fac03f89cd172e10ac6cf886729da1002a0ec07f00721cbca0e821f2999507603f803927ba5072a66cb9713995076397935313f20fac11282c7108a264c4bc89750dd634d46d489c8a7bb22ac03f53db91224f2490994d4908b0cc4422535399ba088c5cb534b8b4a5322925d2c70bed01fe03f88aea487197c29d86549d2b06045d1911b0802197496381b10ade1a4a514c8670dc200cc4bc803512ea0e3c69a89c893430a1c1ff41498bee3a542f7407f80721de403f814913421be40a99175266205fc514843f08ce5072514c72f0d1f27e434782248293052403f86f90ef200e45ca8a289c4b0f0497c4a298df228a471287be9ec300444cc414980fe26840a44d7d8b8635f20a4c07f0df245d40a987770ef200e47b086f90e5e27e43df87c3100e223c21f854d13f2490c0bf865702923e2c349524393f207d40089321044a25d44c884db058e1d041ff8239239f0cb48e75175904645d27b0c7770ef200e437c872f02a627e43df87c3100e208c2a6888f087e13f40bf94e49c2b492c1124955947a187a27ed14b1359054e2a788210f7901fe0a9877716061de45538b511692278c535807f0d2a00e427e89552af22c94abb84db1be608bc07e9091207e32f440585cf1a0e04145458d9388a64d4a4aac5d716921bac5ae8aa716b6278c53586950c7e17ec35b86bb2662)) (q (ReplayFast.packedGroup 6 0x223440a8813112229247fa4e0180fe1e3c27d80510dc62fe48ab888d102a204c4488a4907ae1e548b38b232ba22afca0693bf1a862fc43e38567095e56ec9f492ef03763802ae8c43f25e642a48e283ab064e373c7aa8c0d039a38744f28656a2cf1b8c8ab8bf922cd4f9679f8c3f8cf630fa8b3d17d1feb3fd430e50a9a4060ca47d5c40107fe05e49084051915601421efc2a70fb101461ef869500fe1e3c27d805114ae285c4e78a9d16162d1c1f793c919de1a94353887d0fa61f547d58faf1f9e0e6c1d28acf21522a027e7cfcf111e0b4c16e825e9f5f081c38385e50bbe06646794fab942e295c6e889f51a0501461ef807f0f1e13ec02889ab13e628cc54a8aa50d4a1a9c338917d19de22043ea8b6b1ba23ebc5c8896122cd01461ef869500fe0f5c3c7805107360e94ae88fab279a2b5c8548a889f574bc48358fab27c9574634a8ac714f21a848548b04a7cb45f4371915717f213ec7d7c6a50d4e19c46e8902710fa27d64b081950d9316cc36f4051a5e21b8c8ab8bf90f2a13ec7d78a67279a2c4c2fd86a50d4e4f945b58dd11afe014402a89f5041e0acc4638bd90e1a099412f95d1095e00fc11782391fd24fa43648ad7157e033419383ab0bc20e2c36880fd02813ebe7d7906b22fa4bc4371915717f213ec35286a716d637445c889610cee16cc43e95dd832a1b7aaecc3ab064e13ac9979587907a544a9f2d2f10dc6455c5fc86a10d4a1a9caec93e51afd4bc611b8815248149b62b48708a4230a6c034517d8fa645f49235157805e00b439f4ff58dc657248358bf904223bec3868b91199a234425789532ba23e0c8ab88b89fe728dc1d090ba87bf01fc1eb878f166a2a6c4558b3d07be2c245098a5313963fcc370885f1fea4fcc35286a719de21f42ef85e116d60ae42b3926c9feb0b3c40a888f087e111c2258ae3159a0ca420e8b7b24220eac0bf8e6702a6561a7f9cb091426294c4e5879509f64fcc9e586a10d4a1a9c677887d05723fcc40a807d1afe2dac4c08bd90fae57442b38ff49fe7284c52989cb21361cf411b92f11fe629faaedc54d0afd4b4e2b3887887bf2cf45848a1314a6272c55a83df10be1bb43778efb27e633bc7e0887d0bbe22e420a92d29df7105c77d43df9612284c52989cb09f64fcc73986a10d4a1a9c7e0887d082a0f7c40a8d7f09564f965ec95d087bf426c39e823709550f5e03f878f07ae2cdc54f83df11562d3c5a0888d102a31cc4e98a1b14b613ec8358dc121aa3f8e33a8fe2a1ab015c5c8896516d616cc8f386dc9a77129469d814a993f0af41134a499f6a47d42e181c5016218141b7807d1aaa250c190844e8c3b33bc3388dc120ce327a1efc3d7168201fc59b8a491ba61e3c4558b4f0d2a2a7c1ef86a1163a18741cd83a515a23db4541461d8d2a1a8458e90d5153e188430e945915a1187611c873f0c3a0dea86ac88b27ca53521efc88120d61a544e98a1b14b62c34ae483df07220e6c1d28ad115060c9c86a8c432bb642a458e50d593a6286c52d843f11163d5439d8b1d0b1e576a1efcb0d110241ac4e98a1b14b60f7c62186a72bb201f41038233124e4352aedc6b516d6575c5c855d98d4e033a1efd06b07bd575e33d918d10f95746005823309ca1cfaae4c4b70fa61c221efcb0d13a6286c52d888b2ba10f5e524807f07ae2a7459a83df2b92273c50b8a57066a367475a8dbf19f6083c2b2819d2ba7230c49b888d1122203c79f841887bf2cd431f83df2b9322ac5a343df939e285c52b8d9d1d6a36fc67d82b50aca067402b8ccd12be0f7c5dc86a722d50f7e2c591b087af292403f878f10120f5c1ef888d115628cc4d58aa511af367475a8dbf19f6302c4409213056a15940ce90fe87bf374c27d88ab2426302c5fc8809248208e444688d70392163c11c8237005a01f46bf894317b2113ca8383df10c9541e2c785fd093a139246bca3b14ce0c9c1d5923e87bf0c8c1ef8d0709362eca1ebc8ab00fe2a6c4048a491ba61e3c1eb888d27ca4f2a1ebc33509f62c2459e8a1314a6272c4048dd3111a302c9c48dbd2136484c2c78b8f0392393c7f48d7f10ca2f64a8388d707ae4772a83cb09167a002405584e50bf63444a83867909754fa61d08dd112f61f6402892d106321b22524c8ab14913976605858f10e23994675921303920b7487f807d16d6397406c89430172113c7f490209adf44643d64a4980fe29245138a67168e2cf45a78aa5289e2afc4469241046e08e46b78c0a949301fc6e9878f09f657242eb8a4914b6274c59b8b4115722a7c8af87d50fa64fa4ae98b1d0d4239cc02b8bc52bab253c25c55d3a2be1f4c3ea89d31436296c27d93e5102639cc7bc805723ce1a9cae7c965244d4f9644695d50e7529266e993e52b9e0d9c2eb8dd309f618fc40495d327d236745fc8dbf19f62ee42b282b5033a29244a3894f12b6015c03791b0abab134434a95ca9eff0cec7bf55d39012294c5098a9b156a223460593891adf484c2c781c91ade321aae4cdd32b92296c50d89d3166e2d0455c8a9f161a0e848af82110faa1f4c9f48a2528b7268c25786711ce63f0446a88d1123e22e414a945aaba3223439d909b111e163c0e480ce9ef3204c7bc55c99ba657249f2ca9d156e4f9459a55c9ab9e374c404836720b257246ce8cfb0f92517420487a713430cb422989a0ab93) (q (ReplayFast.packedGroup 6 0x2984977800f061a1b8c00787850d2a29841df81712b96153463a8991006200d4a1d8bcaab971074194928300d1329e194926707fe153421f8ca70f8150260bc865ca4cf0ca4933806894c30c244258a6115f22c2c5a383ef156e12d42ef887d0bca0d142ee4a618536019c37192e314c205c2737c03d0ac6143a530c2cd108a08045e5899090971094184829b0fbf0874166400f90a6003a1efc329240639ba007c8ab001e0f7c530807f16762d6434a8b45169a202492143df801e212ca05807f0f1e003c42587df07be00e4ae54e8f82fe446c9a947df801e212c55e8b5900fe2cec5a286e31546298c51189db0f1e13ec58883df0ce2572483587de9b9f06041988e951846101c35d829d00211f7e7398c73111a015c5c8881512ca2dac2d991e70db50f7e34a9059276e2bac1ef87df133229261988e949097003c03f80390f1e212ca2595c314922bac7478dce9a1f015c5c889651a1d4bc640984e30e75343e5b585b31a1d373e97988911da210fc56a832707563c0c6e781ef039a022c6c84e8f8d2a50249db4a49a8960ca490190a90fbe153c4108a49282d212e0078b5900fe2cec5a28aa30f1e2c444258aeb1d1e31cc97855e1845e56ee19383ab070d4bc683586e32b92298c51189db14ca2242747c00f168a01fc59d8aa316b22c443c786e320d6212c57595c914c6288c4ed86a50d4e4bc45edcb6b1af22e42425cbdb1a26212a5edc695276e0f7c3ef884b87ae2dea3efc45508ae3d821efc8210b7213ac74743d783022662028d0a91b3e298c51189db102a2dac5c881890d262e8c4cc400f80fe1e3c1eb805128960f7c00787c70fbe1f8c7338b3d258e212c55a918317b62b8a007c3df00fe1e3c1eb80512896003c34095d12bc6579a007c03900fe0f7c02883d70f1e003c82c8ae32b9601fc1ef800f07ae014482c8ae30f1e512c34a95bb2a0f4b1c977400f87be01fc1eb8051167a00e459a8a1314a6272c3c7944b2a0e37046398891087e42a457190671da219d45668a65001e0a9c11355078d2a4f2ca04c6210bea03ac9dd43df9156214c1ef4bdb82f2108499d8bda90974b1c92580f328110f7e425807f0f1e0f5c028944b00720f7ca8390592b962b92a83cb47139e285c52b80392b863704448843f21522b94a229067064e0eac979865f1b9e3c0c77c941287bf01fc3c783d700a2512c425803907be2a94a8390591522572e448843f2b95541e51989f3135613ec6e0917d110231cc86a82a71fe7492c03443df80fe1e3c1eb80512896212c01c83df09f63fcc448843f2b96503497886e322ae2fe4a8355cba8964b8c7d595eb2b760cc48128ec725dd2e9e5d385f687bf13ec97986e30f2a2fe48ab92f118e6224421f90a92b96299c57691c520de0c9c1d5800f12d2373c781820103c201a45e48f4f07bd572e7999507a0d645f46398dc121a927d632f92c710fa0a6c2048c76909701fc3c783d700a2512c34a89f52792188442587e3258e4d4c41d85f2909701fc3c783d700a2512c4fa8a9d2792188435386a5168e273c50b8a570072212c57290591af2570c75b85ef150201a432f83a5054e21e43e98d031e7e3f3c447820105be003c7858ace909700e4425944b8fc215342dd84bf0cfe15fa4fac853007201fc3c783d700a227d455286a1152e188435386a5146627cc4d5917d11022dac03e8d7f12862f64a258a911af22e4475b82a700d1512e37184fb07aa512c4039241111e1cec2278f79aa0e0db61b688649097212ca2549f580721b8c03f878f07ae014434a8bf922ae4bc4af089f511161cec69a84d12bd241ac8be8f790d42572c5254f798b1e072403e894314ca113a4fac6e322ae2fe444789f520b250347f98aab20d639cc3538f7893eb4bc4371915717f21a54a09865f258e0a9caf6908d13e957b69e686210bea57a4075803693eb310c27d917d10fa1a9c5b58dd113ea2e42af0d2e32896201c4478d35087e473c7d5544ba5c61a54af095eb25de0c2ca2555ebab764b1aa09c657199e17dca909412abd31a54ae593ccabc31a54901832914922e8c81286a113e12926963829b2bc21f02028c07f0f1e01445248b3511562d1c58589cf142e295c27d83ef1b8233bc44688911f761f4c3ea82e121a929264558a48abc74b7c3ef8886a1bf197c2ef86d70abe578c86f55e7a0b22b8aaf2c01112e9578e40985830e75437e32f8b970bc21b6436b82a721bd57863288404abbf1b6436b91e71ba225842d984b70ac61c22ae8d093110d2926028807f0f1e13ec52489cb14a6284c5848b3d27e63704677887d111a31cc36b82b9102a158c86a4a4980a201fc3c784fb149226ac4f98a33152a2a946e0917d19de220463987d521a929260288f3300a201fc3c784fb1492281c58989bf22fa370483592f118e643529f4cc731e7e22429d2cdd122cf1b747fac9610b6538068be861c94931b8c028807f07ae1e3c27d888d100e204c40a8bf91a76455c4488a491c023fd42aa87e10a9a16ec2bf865f0db21b5c8f38b849feb224421f86e31a7613ec8b38b230d6e1aec87c8ff5157e50346a192e3053a1f1c63b4ff5887e42a48e283ab064e57647aa8c0d008a183c42c85309c0301fc3c784fb00a2224421f888d100e0f5c700806500ce15542a6939910ce19747fa89a51d2a02f4a0693a523893fd63718bf922ae) (ReplayFast.packedGroup 6 0x2d1437195c919be1f54028484b8fc6212a1ebc6a50d4e35e45328ccd2746223a13bc29b108a2662028c6950d4a1a9c028854d07ae1972067c07f001e1e1412c863f019e374c13b8a5314262cd49ef8af7166e2cf44388c0b24260b742c78b8f09aa07246bf891b12ba2fb466d81f90486111488c87d1055621ea13bc0cf00fe374c007878504b218fc13b8a2714ce2d1c5a78b01289e21c4605921305ba163c5c784d5039235fc48d895d17da336c0fc8243088a44643e682a90e1509de13b80cf001e1e1442d878511ae2b9c8838bda90b321642bf4bdb94b6286c4e98b4115ce45f444086a50d4e2f6a42dc69511ae216c9638ba31325216e46b885310b5235e34a87c924864534404880f14ae285c9358af890b70a9c52d8a1b13a62d04a1d8ab890a7019c10e83291ca909de067807f1ba6003c3c2863f04ee272c5298a13166a4f7c57b8b37167a2c244388c0b24260b742c784d5171e246c4ae867119de21f43e887cf2ae2150c6b7427780fe033c6e9800f0f0a216c13b89df144e299c5a38b4f16022c4c5768ca710e2302c9098bcb096a33ac3e6885284ef374c46b82771ba6235cae483351de61a943538d7919ee33bc60e8a5b14362d043ea959c90b7033c03f8dd3001e1e146b089df144e299c5a38b4f16022c4c65388711816484c5e584b519d61f3442d4d6191ae358413bc67104ed358646b95c907aa0cd467b867119de307452d8afb10fa12d47608d6090a70b740f8858f21fe214c83748d796162c3452389bf11ad216e16e81f121fe2e3c429cfe929f509de6df887d15f62c3455c8bcb096a0d142f241398112154a067c8530d2a01fc09c885b019e4b1c8079352819f033c03f885b15c62cf413b9225956a4fcc6af427790b604e434a807f04ee195c807c6550a9a01a40bb897684ef003c03f8b3d27e621f42048977065609da42dc1390072033c3ca8695001e1e1412c8fb910b6277c5138b4716022c4c57686e31796329c15b900f066a455618a820b1cde21947c1856912f61f62807cb1316022d1c3718bcb194e0adc25a8aed14ce289c4ef87950c7e1a94353900f1e4253ec7ba500f90c617248aa81f103e64904445881507d20f8c469818f201d3ee696393530caa15349ee485b819e04e434a885b1f72197c912939ea4b744246664fb990fa21e415c940490b704e40678695001e216c7dc92258cae19540bb92ec9f731e1419a8ef30d4a1a9c9cf8d7910fa21e415c87d31f71463ea7d88d49de72b6c56e957515ca337c779887c90b7003c09c86950cbe463c43e832b081209de912854d00d206bc13b885aa44b0cac32e80bd2a6109de13b835ea31f033c32f887d001e1e1419a88791de6104c3e982b90d4a1a9c7dcc979004e25ac4a2959c9de71f4c56d8add136e28fc25a85e51d83066496b41398072033c3ca869500fe003c3c282a706123b044e58a53167a2b8c9e58d7902723bcc55a8d5f230619d48a14ef3a58a011c779865f28253bce10e8d5b2aca55541df9224827301fc5718b3d27e604e46af8ab49d83018c1538039019e1a5400787851f72496c5a38b01279a2bb435086a50d4e572c55f8315134a02947608127065e186430f8a3d09ea20848c785e91de6031a760caed062a299c51389df15ae47145bb839706ea3ca440a8cd50e722dc45b584a91d822e42779caed02c619448b187c11de60a1c1f4843f245e4712ae5c067043a523c4d2525b8d2a033c7dc803924b6540632b9501017a17daa80c65700c654840c1525b819e3ee4153800f0cbe496ca02c87d10f21f4c35286a714c2357c2098ab7146e26bc4fb959c94c326dc55589ff147e2984572525b8cbe08746ad8d490612496a7dcc063019e1a54007878522e63ee49e686570caa4f4e8b189549f73003c3c2917300c604e47dc86570caa058c8b1817d147a4b6474982990f7e2954370921710ca187c9fc940527a6291c4df920b158e45f4a804139a2e6003c1848067043a496c32b817d1d260a6409c525b843a496a7dcc0851f7139be4ef8a27168e2c045898abf0dc612d45e585df041617242e388b91f0635744bf88c70bca1f6406b8e6ea5df25bc6af898aa4b700c401a83bf04f5033e42980ce994f2d1c5808cdf1625033e34a807f019e2cf465395072bc6197c5d18976994f01fc0678b3d001e1e145098695194e4fcc43e84092bc64bbcae5829d12ee496c0c086930a9a1972af1c29b10fa1024ae5c84512ed329e59e869510964fcc9e5887d08124bbc653829d12ee060432e8c231d2a15340d78068819f1a5400780cf2a0e0a6cae58b472bc6197c5d18978abc721f4204884512f1572e34a950710960a6c15395cb083e2112ae5c98b004e25144b589a528771a94353917d14c339ccace40cf801e1e140678af916162d1c1f784b510fa177c2f28409019217741008345156e0ca41b140cf801e1e1403f869514c250ec06792eea73f19c44f540cf8dc6455c5fc8695273e0a7492d86930a9a19740c0898b13d626444b589a50d4a1a9c5e588812212082c067525b835e05e432e854f147a3a544c589eb134a021401992ad0c3e4c8274ac3311d2a496c008539f8dc6455c34a939f0d2615343e08821104619740c0817f131627ac4d284fd255a4c829cfc65f031205e40d88f8b080a211421f8867065a054c8ba8085273d50ee00787850d2a))))) (q (q (q (ReplayFast.packedGroup 6 0x2c7242cce3b15f521360678051001e1e1403f91eb00fe04fc1ea8dd30c7e213452b8a17139e2be45a087c90e16370467e8eb507be33ec44695d3095222dc408880f041624644ad82910a861eaa426c07f027e374c446889118e6202440a843f14b6286c4e98afb07be22dc6e8844d15a20cb430ec3b3107a00d465543df8faa1c2c13bc2b510f504fea27888c819f014403f800f0f0a04fc5a28b3b15fe2d640678aeb0dc631cc5318a2313b6052a0a8c6e318e6052e4488cfd07ad033e09f80cf00a2003c3c2807f112210fc4cc8181066229246e7911b1d924b1c68e814b03b6027431d85ee827f033c028807f001e1e1431f813f1396294c5098b3515ee2cf46e0889118e63d6c52e843f02a22b8c768906f1e7e2b3447b841110f61f1c15b82ad007209dc58c9447197a37cc55a8863037e548a13bc3b315c640bc4c58a7f156a0e8c5e6415180fe04fc59e8051001e1e1457b80cf112210fc5098a53139629740a5861d02a104fe13b83df019e01440078785111a2244170813f1e66213442c8a17139e2d1c5728b1b1cd235e48838f5b1a06409c2c8904b189604ec30548599e66224421f86e31a76511c42c8c730dc6455c5fc889122fa0f5c5558adf221237cc0e28a60909b3ccc446889105c225e4446889105c210fc3718bf922ae213442cd1c51646136c6f98c5d01fa08bc00f413f84ee0144446889105c210fc1ef80cf001e3ccc1868859136a285c4e78b4715ca51147348d79220e0ecc7ad8d03204e161c2c88c4b20da14140f0813f027a1294248898b0812521455b49b59e66224421f86e317f2455c6398d3b131626d455f8aed238a0c541d9902f15120e8c66a92d11e7e12cc2d891e30e1126d663986e322ae2fe4799888d11220b8421f825922fa0f5c5559109116e2984488844d23ce2b0c36e83b3205e29d41d18cc693174dbc2fb80f32a361534a0992f31df231f242ccf33111a2244170885912f3285c4e789b5168d2166446889105c210fc3718bf922ae21348e289a5076620f2426cf33136909de0678051001e09dc5a386e31a76224421f89a503020cc46e7911b258e054213bc277019e014403f800f0f0a22344488807087e21340a5897902a31e1418688590bde18ec1e592e3092205442fb4979912210fc6e78979112210fc6e7888d100e21348be898b0bde18944dd88598fc2153442c49bba2124b8c7d5832d2a7e48d44e4484da58e1f8c4fa4277819e003c3c2807f109609dc96380650fc21534947814b288e19f42bf936f03de21343e0941707ea31f24c0c09b012a292c26d850c8297052c84791211ccd09de425827687bf0144007878516020f7c3c28adb15f2290c50189bb220e31cc4488d7914ca19d483343df801e1e145808af9019e01441ef8aad22fa442473989bb1486280c639888d102a435246bc32d08a614569718faa87bf1e1442592c704ee15346b3899084ef4b1c854926700d20fec92583df0295033e3ca805100fe003c3c2825904ee235c0678515167a489457145158f2a235c371851513be289c5808b13194e2bb455f8bcb056e455228ac795130231cc28a8a07148e26fc56e8aaf062a103c8be8d5f220e22448378f3f1236066c0c8834d0416309a28ac6e318e612d45e5801b22fa330480e915711221f5428a93e5155526064dd8a0314862b6c5788aad22fa441c77d93e891af295c4e78af9166a2c2c5a38ab722123bec446889105c2235c6668985102e25a62c8858724e1235e67e885f1b29033e3c280cf15ee2c24448843f1a4a2c6430ecdcf12ed033e3ca878504b21b8c06789df144e299c5808b13194e2afc25a8bcb0426082c73785690fb225ec4c08f83231d033e371878517f222048ab8c731e66033c0b8917d0dc612d45e58cc1056e145430e40cf819e2bc228acefb041633347c1886507df0cfc2f142778f2a014403f800f0f0a09dc1f78a2714ce2d1c59e8b011626329c57686e318e62f2c15b889120de25a47c087d887df09dc028807f001e1e1446b851514ae285c4e78af916162b94883888d11220b8422483ef22b621f246bc3350f0a272c5298a1315ee2c247c0861c8a2b09dc19a80510dc631cc8be8bf922ae22447998e0115ba0f5e8838a6484ef01fc007878504ee2c045898b3d194e2d1c3718bcb056e299c51389df0f2a0144639888d102a3e043ec897b1302374446a91e7221509de007805100fe1e141eb827715f22c2c25a8891087e25e41f78dcf0a290f5e19a89cb14a6284c5848891087e42a42aa861c84ef014400782771e6605c437183351796006c8be91570c3909de00780510f0a2bc45218a030dc6220463980cf9bea577a028c07f001e1e140678b3b16b2014446b8b4c80a3033c5ac869500a22f6c13b83d7258e4d4c32a854d00d205dc4cc43d7968a0a9c5758a631446276ca3e867507ad09de34a82772a0d2f6e0288695001e1e1403f8bdb258e1954a7c854d1fe52f6e067800f0d2a01445ed8aeb16b201fc59d8b45054e3f8c5318a2313b60f5a5edc84b2a0d0146067800f00fe276c5118a63168a2cec3c28aff16b22c440288aeb0dc6572466f87d507ad01460678b1116b2003c3c28aff00fe2cec5a28a631446276c0288abd0dc6572433886e322122e2e25a8b8a84ef107c13b485b8bca177c06c8cf280a3003c3c280cf15fe01fc59d8b1116b2) (ReplayFast.packedGroup 6 0x1fc007878b0f1222ec663810b0b3618a49e3889e8b37003c03f878b0f1222ec663810b16962aec371859b161e1a0469d85ee8b37287c4eb8a5f0dc638ec34a93c71cba3dac1cb8ad282170f2c085842318020164342854d007215fc295951b09123a22085c10b0b3618a45c2d3c71119166e08586e30796010c2cd87eb170207b40b0815f01de068407e8b0f1a761cec7f584d1163e14c461185be8b3700e444386e30d0a2e5c18392410e7608bc268827b0a6208ac89785bf0b361f02085cabb143e275c52f86e309f6204c40a8b850c5e18a458793c7163e500c86f8f211fd6221c3e38b810e16491c0c4821313522e440858b6a970b20544098abb143e275c52f86e30796010c27d8b85110e1f1c5c0818903da058406480ef161e1c2c1098fc7248e1a9c25b90d4970b287c52f84fb0cbe1a045878b8501fa3fac58f811b00252e160ae815f019207842f286d90dbe12dc3538b849ac318bc2f74cd39702221a663c8bb00fe003c3c4878b08660efc6638dd307d637d466988870f8e37dc72c8d61190255541ae80610a761e94a6a95369cb30efc72c8c8106ba0d94195806101ee519c8124e598f8e374c9244df59ba610cc1df80431bea221c6b0835d1c030cac79c4df588661a145cb821d060e26d49fe825705d6220c1664cc7917610cc03f800f0f160efc3c48cc719a6221c3e38df5040233ca6facbc9168533ce2198cf306c935863e3924899e710cc4438ce99702039c79c4cd3877e10cc3408b970d0e08749fa4cc7877e10cc0218cd3110e331c5c0832701da07b40d981611c6e18a49cb4cd388661a145cb8883043a0c1c4da956527fa095a663c887289a03b45c04ca7887e38ba5edc5bf0a612e2e4fe950694c33dfc43d4a5da5624b1a45dc00f115d229e31494c3258a36549be93e68f1f0e5c45d41a9834e06a41af400f9156298434a807f001e2cfc5a486e316b628ac4f18a6b0c7e2d743c78785160634ec52e8b1517b62bbc6e08b8b1582103c18a910919f6219445b88f51232329c59288a71be640fc2e781bf171a07e4a914ca7958218fc35b86bb26620b3c6538391284a0e8c22d902f1515329e18a840f179a0d2410590d3015a309ca2b8a2c97b72cfc5a486e316ba2c0c52e8b150d2a28ac4f18a6b17162b045ed8b25114e32f46f9903f0b9e08bc07e9109116e2e3411f8ad90766532a5edc3d516062cfc5ae86e319fa1a544f18a6b0c7e1adc35d9331059e11546538ee316a24f84884870b095222dc105891912b62f6a653cdcf13292e2e7008ca694bb19c425a8bcb10fa1794100840901920d149c78ac0943b02b406e478f801e2d7403f878f15de28745778b150ce233a443e478f80fe1e3c27d800f154e2d745308695167e2d243718b5b13c629ac5c585d7198e2b049e882110742457ca2587d30faa4b8c3868a5d164a2f147038e5894bb1adc35d8a5c998f2cfc5a486e3065210746b08d3b194d2e2e1ea8a610d2a01fc0078b4916b62c5433886d9198e2b041d08b8a998f33cc194841d1cfa0cd434a933b1a7e2b6421f8455073608e4998837b0d6e06e49578b2494c322ac03f800f167e2d243718b5d14c22bbc6698d3b198e2b048c18d5f1dc6197ca808fb8998f01fc0078b3f16921b8c6fa87851a76334c5308b5d077e38042fb944701e639bc91f8cc716a139be03093d30cad38061df92c7085e4bfc9d54df5801e334c5308a1d15dd331e7338cc69b2b18bc90e4a1d80fe003c82c8aa70f1e2cfc5a486e316b634ecae18a8b074a26545538b3f143a03ac1d585f515b2188418d8ea51649334e0078a6115de2d7403f8b3f16921b8c58a86711abe21f4560840919d21e141df8cd299d32c546bc8b3f16921b8cae489e314d61044666895110f228ac3c78aa709f63ebc9eb84af18ea08cc190909b18ba45bc2c885c309c931d67c18ce9171929962688c5c94c3003c532800f16ba01fc32f8c75162a4b1c530841f1adf0a6c422899498eb197c0078b5d1ab6197c0078c7515820f545ae807f16922d6c5c5942508a64cec0c0959697172cfc6df86e32b922b0451589e314d644245c58b030f0a2a9c9ea821128b531d60078b5d00fe2cfc194841d18ea29946b0c65f258e36fc5a8829b19e6101263ac00f14ca003c58a8b5d22e631d2669cb0319a62f2a63ac00f00fe2cfc5a486e32b920cd46b087851606337c3ea8c7523b9358603f800f16922cfc553906b0cbe1b8cae4833510fa31d61ea89e314d646840c480690ade31d2679c181132931d663a8994998f00e4a094ca7999e26525edc2910f4e1eac405854294cb2e8c4ca4a619dc621e252ed331132a0a7442242ed85da10024fac5c3158d26ee7c48864936b0efc10e827a93331bf46e4498b9236257442cd11919b52136432918b0e19003e455800e827f0ecc067c83d2ab9014638685670fb1003e067805100fe47ac02880cf027e01fc007878500a2033c42c884d1ba6262c52b8a17139e2be45a08ae50f9233f41ef8cfb2306104cae9498b80fe003c3c28051019e21644268dd318e645f45fc9157111a2244404947514b60f5a42cd3eb27da374c42c8a57142e273c57c8b4116361f243858cfd07be36fc67d903f033a574c666820b06762e344bcc5cf10c9216642c8c7312f2136c6f980fd17f226046058c5d112240fc5d7822f087e007c56849799c76)) (q (ReplayFast.packedGroup 6 0x4a2c00892c712ea3e945d5822320b503d6310851f10d217d475b94c32296047c06180f493ab017477983f716aa558c0078833106a3bcc3c88fb90df22754042817d0cae197c6bb50d58f8e420c3d7887902e6197c32c4d77801e118cab18ef30f223e2437c887d10f210243e38d770e5e09cc94684910a9a07a403449d580224acc9cf822113a93ee67dc8f89843e3e92294c6ed0dde0dcc6aa90170c090fde1fb8ef316a90fde0078ef31d5601749d1877f1f122ba41fb8529112f43545a143f7801e3bcc755858100ba4e8c3bf8f8915d2225c9358fa71af2104471883f710f24a9c2b38ad30886110486a8d02a54f2ba4569831b2b1149ae0468e210a3e13ac23d847d254e030c06080bb0cae0d7c9774f89801e0174755889727a2558c44e846308c23e2400887c724d54f4637c854f0f8a1ef414387c727a24f4e21f889ca7a321e432f95752b42196418d816307d14e8e44b8ef30f22003c02e8e3110fa1024ab192ff273611f444e539b90ce1c5c718835d292d4bfe43c87c70e5e0884a4b52ef8cbe525a7bfc6f91efd4ace008939f25dd41de1df90768a5314a40074897912e017400795632566227286acb1f16962b4c86a8aa0a55f197c95792c6a5db1a0c96390831f4a0af43df52b39f5e118c23086830cfe463c66349d59ad21cba4aad5631de6197c4ea92c68a533884294895508c2147c27e4897801e0174ab1808d0a564b1c32f808f1de63aac4ea877f011e225c44e52af90f21f1c3978223292d478e2a789fc912f10fc23f847b10f21f1c8d28ad3112e088ca5d9217293a2b928c7d0831f113aae22f889c93ab1e4410f830710fa21e420487c7112f3e9475541cf839e07640af405d9de62d54779805d13aa14b6a13918e80bb3bcc3c4805d13aa003c29688970f16478c5a1526ba73e21e28f1c835100e49ac574944116721b8c9208ce3045e478a935c83524cf147c92e914aa497043c3c75249877e50f2296cef300ba14b2912c3bf06bd338ea018ce315a547ae2a6939a8a5b14b400749d59de62d5477989d500ba489441f808b23d548960079225246b118c44e52259de627548f5d4271ada2df2296c52d1139275677989d516a9478e1d99535070d27560078ef30f16017429689d4a3670c1c24849d5913a20d4a2089d5113a20d4a20865f258e0c1c8d987b7010a361ca4b51b390fa102432e81cb092245761df949696fb5244295452d88c2118ca20452988c225548a5405d8a5a3bcc29494271ba61e2c007915d23c646cc046889d0b4219745be81a51b5e01728f1cdd3284e117c8d9d18b231f38c443c518b95da2c4c5918ad70b86338a8aecef30a52509c3c4800f0a3e13ac95186150b4218a444e845f1462195c1fcc65f07f114b677985290ff600e4046943f0a5514a6779800f0a9e14a48ae941d0a5a20128aecef30a52153c0078833011e1f0414f852da2e62dfa294c54f001e20cc047808d0f121e2c5bf865d0d064b1c6d79439060e227422f847d08f6095c1af915d059209ec29685290be9457601c87c10bea08ac296827aa2ab11b4890ca490109054e37c8152a2170c5472950df84464b1ca2350d58dd63a8a836c56f0cb9403e82d840f25153fce19392b29f5f195c2fb81d5287114ae29586569f131be4a108f7f8f7e2e1c3974b8b8a9e2e2a779c8a5001d3b062e786a316e13a9673381529d470e6c11c831b1d45295e18d88650b9a173c5d78b710d4637ca4c0ca571302290a737c3131ca539766df8eb519f61f246ce801d0aca10240ce82b507fe3334143895b0f4e46cc3d54da38c9e368a6facb710e7d0dc639f837110c9342e9f88b4e998f53c468549558d7207640ea89550cb925c65c8880b101a2daa4aac51f12a922ee55589d9158514aea1c85f68a37018c92544b7823600ca007c00f00fe2d5a085c0ef19ad01fe03f800f1672003c0858b52881b1b8c5e489a90e11042e0078b4300fe003c3c5878909f622ec663810b0a3614ac2068abb0dc637d473793830a4a3dcc2f9440d801e01fc3c4878b1176331c085851b0f8e2e0455d86e309f614ac52f89d7143e1c2c1058d3b248e10342fb90251ee606b49e38b1f0cae44cc32d8bc525e21b343da915d15d23cb49dc85cf12e110363e38a850e16084c1d18a1f13ae297c5c0818910ea2c3c20684b713520f5446a90ef1272106a295c2590d022e5c3f68dd31cba14ac55b4e5d9bea2aea28dc10b198e01fc00787890072146c6e98e5d16862aec737c3eb1bea40945c24df587d637d45874e5d801e146c03f8dd30216331c45d878b0d022d0c20683eb157605c46faca5f13ae287c5428b4b07463974446451b801e146c5a1452b95020e8c4e78a1714ae197c3408b9716160a9c06b8cc3017217947f48f83096e2324666804103ca051a28dc8bb00fe003c6fa851b0a560194033854d139a5652295c8bb1bea4ffa28dcdf50072042c45d807f001e1e249ff854d2bb6196c28d852b0c365474518440d94be275c50f8abb150a2c3c57483a301ae0c5443289bb0692171c2e4820b0426103445c89a911a219bc2f24df591762e5c34286810cbe1b8c0858cc700fe003c3c58c01060e2aec5878fc11be9396655583a314e937d652f8a1f15762a1458783a301ae330c43189bb0bca08044d482cd19aa0a6c574410b801e042c5a9459b85d6095a085c00f1686) (q (ReplayFast.packedGroup 6 0x224a97548980ce5222a91c5ed2af54e263759388a68b4d140ad51c78cc2471a951c6b925453f6e1278fda82171a0c08549b5860e26d2a45c6ef291550060bc9400a8870c54a9152bd8afa4af2269c3a109a53ef61278fbca85b0eaca2153338b4650b28d8c5592361332637b8cc8833f072c0cf489b91364cca93cc32924f1462616591889f0f0f2c7c34fe58fca3f92a8bc88d0e6a47d2a89c80d0482501a0a9c7dd02a554460548c26870722a41c154dd8df21f944608728a4a31864928861ea3fb13448fe5413a8062c7c54293c71e893afe75f8acea56315c43ff4b8397062c121c1c38307860f344518c21915a503a1c1d4dd070630849588e9d2af2504aa6ec8a30706308402e92b110e618ac74e804729ba0c9ca8091590c222db2a80c2212aaa121c14254dd915a505aa6dc22129870a14140830104ad4ac645692b116a90e0e4568b1f18420e0c45694cb29865276abc949ca9ab356c1ab4cf98b9e33e2a65c8a320a10e0e4568b1f115a2ba402e8c212996228c1db88ad20b22d5ca4e86f910d21fd47568383006211fc14154cb915a2c7ca61c8ad11462d5c3509536a9832d5ca4ec3eb19fd52461008364a90b038c1af53f5aa864fa65c387c2a5670f4450452158cae485432e4c21914622b461083c3079a503a610cc21254b22b45a14c21915a2d544568c2125494ac645692a5961e4a0e338949698434a94456805d10e6189c9e88c21290a521a610c05d10e6189c456917310da004c1958c210ade1a4c9799282a54b22b45748b5727364a9419393b9087e0e2432b80c100254a9619388ad15d22d5c9dc843f27460e24a758fd30ade492207bc0bd034203da421caa71e962a3a1abc31110c62eb41af415185924ac41ab835c80bb0174454815086af02fc07b415182a24a945a1415180ba228c02e815106ae50420a8c05d114601741ab92a527d2017442192b300ba4a941ab81510f0e228ca074151a7ea4a945aa92a516724a945748b5713ae287c52f8afd278e0542421d3f51085521e32b8655147a521aa42c655147a2db29f4c787281d4f46a1393e91671210e9e88842a8770bc412b5405811a545a9e8c05d0f0e4a94a0293d098433f4c30f84f50b4a3082436c57d1009210e1ab92a5281d0d5e02e88a300ba0d5ca1d92a52ac6146c421886d0efa56da421d5632106210aa40c0850112021c663543ba8760d5c02e878729f201741e392a50026333c19580eb29ba4b1a5edc03701122f6aa2dd539167d50ee1ab92a50f1a50ec01c84bf100a0b2c164943d9a92004aa1dd2a500ba1e3431693d90be94c1e70e849090db0d5c02e83b1064e50ecab1877d0e2e4c1c963886d0bdd1c5e38b95bea87701741ab92a507624a9c3c394f90026333c07592c7043a517a7bfd40500b90d5e9fa8f7f254a0d5ca0bd56f16ad0d5e02e83570efa0ec4a604f7f80ba0d5c3bd95791efe504e37c926d295221a4315937b1966187a7bfc357254a2d5cabc93d690871be43978223251a153c4218d87010d210e4218f7ea7af4e6c5744357a7ae0174a0992a506ad504e3c3940590da49b29fac8a300b94faea758a18a7d32c3c66f8afc8a3f12d458143578f1a017431394c30a3e53ac1ab53e5963e33c458753e1802225da9ebd2a527ae01749eec8a316ad4f5e952805d27aa1e1c9d18ae8a7ab22249e8cb1f161e2bf49e38d24a7474a9c9cdc88925ff4f1c77052b38c4649b2864d0c9152d4abe193932f2a2549b69368618a54f0ec4193943129014a96456805ca543544456e526d8c2a28f47e9526b964a202458e5267a4c62b028aed3df167d435658688091629418e1c98abc9fa71954950865c9f73041c1cc83789b6f118444e405d80ba3bcc5a943f79686500c5a583f7157535de2d0855298f708848d64bab9bee221a514c46f1139068e0d1806880bb0174450800e93ab15949364975956a1b8c55b4955843a5552096c3af0259225e18a94971fa631ea389c08d011620fa1fbc6eb1e5903d62d292a480bb03d41fb88071de61c4c4aa910d107e0bcc02e897516aa275471894971b1a225a4eac8671452060c1c78897912e2ba24bacef301ea255438987910a3e00cc0c1c0c11b6e19742b7865680bb0fdc77980f512aa20fc045805d2ac614ac33f85530305255677983f700ba2d542d0808d12aa197432a81a52a91255643387170cba1954a1c865f10fa10241b194968307558c295865d0d06060c5aa867f0cbe4abc38b948f292d1c4e02e95631de61c4c5aa8e3110fa4bfc204915d27351c4e1fb8ef301ea255441f82e905de022c02e95630a56197c9638b55043e4bfc43e871329b5255602e83f72ac63bcc2d0895516aa38c497f88670e2e004c32e80bd2a8a525a4aac08f011a01743bf95631de614ac4aa8b5481eb0fdc40380f5168e01744ea877f154a426c0078833106a43e40da8aed14ce277c9338b2312ea2b5c18d839b04722e6c1bc87410882514a07ac0f500ba27543bf83f7001e20d441986f92ac63bcca2090d50e5e52a4042822502fa45cc32b49758df255aa07ac05d13aa1dfc1fb800f106a20cc37c88072ac603d44ba8b2321f206d45528aed168e299c4ef886929520c44a9a8f1115ae418c11c8d3508821d041bc86ef28a525d6007805d2ac60fdc4ea877f1de620cc41a89750df252a4042817d25de195a4bac6f90a56) (ReplayFast.packedGroup 6 0x2b646e18a8aa9db0844549542185361f8c3df4d71830235c45d14dc9915a372283fc75310b93726265907f011e372437d808903022e8c32e856f115245cc34982a1036221126e4d07f1b92022283fc4cb20fe1bec836c0132c8606046b8d06d1ae141feb2b84cb08ae1154b2e942f29da132c3b188a92cae197432b856f20fe1a4ca1081af1d2a004ab2ed63f01062edc3ab5657915a595ab2dc57510b9596601a80370eb54aae27692aaacaf22a4b2aca490025594e67f8b1caca32d54b27c4092c1159365868cef169d592e5248782ac932ad41898accac8f2e8c0445645806e4d0e9a18ea6ac872e8c009564196122c6459f93cb1ce958fe3ad8f630ea958f62d0859d0ea958ee3ab85a50eb558e627980350eb558de2d094e8ac6b0b0442254cd8652480ca668800ac672d0c5a596318dd61e9ab17c845010d31ae1988c6aac5b2c6457b8b35159a527c54d562b85923a62b14c7dd0df245d2b13c6f90536420c3e15625ac421c9c2b8806893eb27d45645131862644c2792c32d1e49588e8c48404ac431cb41648726ac3f088c1b1554b87a22372265c8a300fd0e0e07b836280ff22b403f84cb07061a54aa5546196aa19c4a30561b8f8e531e5aa887b27ef2ba4307c40f157501fe03f84cb07061aec35b83b7115a510422d883d0025132e265860f2c3622b4adb50d5a1aa2c2a9e8c9d31436296c5c952519396284c5298b929b9f15f44004783806e4fda265c07f11521e0c6e792510c4e132a6e7c6270c2a186427593bb29d6373c22a8e948f0722b43c152518d761adc6e7845500211e0e45487828c1f01fc1e688a90c1e389c70888ad27a21e0e92894c68c1f01fc45483cd1c221e0c35b86bb115a49449e888dd0c56183c00983310302004417680c7084203eab0ecabf15ae0c4c55f8ad71512521e1ca8d36a4a301fc45686bb0d6e22a4a2084551b9e004a3c1c07f079a3844454961b0f06587403f83cd1c2222a446e877d0c56011c928845508fe4d7612b8282a4a301fc524808502564d723c1c07f1152586c1e68e11290e45ccb0f9251008e531c3c19604a98f01fc0098dcf0302115c22a8c2309f9494603f88a9079a586c62a8e9d115a0cc4a4394c70d2605e432e803324a1587e03f862b2c21587645693d0ac37114c19683b72b0e01fab0cc453019d390609083bd1c823d52b0bc30304920a0ab0acb47167a1b8c5e5561390ce0e3a176c2ed0809584625b8618ac1f046c30d560d8f922ae2b05c1292295582643e887b1a161f249f9560786060a0ab02ce99298557ee30a861909d657eaafac6150c3228f4afa56038a6e14d42b985be98130f2460456018f0e57fe1e88c08abfb1df41e394daabf728c490a53d1a7a22d0a887c32d08ca443aafcc59d0cb957de3438b97183e236aafaca310cb957ce30a8a3d0ca954b61658bb09c83020c1c5407f80fe33c64568b1e80ff22b47208b0f078621ac03f8329083a0d7c0648cf112553ede454952c9c83228c7db8b0f10d601fcaf98b4315a62ce47208abaabe70edc61880fd1fd62d5a7dbc8ad161e22a4435807f1f6e0f0c194841d06be2d540648cf0a337153c32d4fb7915a228ca6088a3161e2d5c37c892b2a9210fcaf9886b00fe531c9718fab066233bc3e38fb70112021c4fc919a9f6f1be47db55f392561be43be8b8494130f3c50453e5a7ca2d52af8c31f117157be0718117018d2ec6402886d176157b63f88e02abd701940318800abd3018c1118bc0aa9b480c034817923c926566b38994a98f1be43f3854d2a86353ca63865d03025532904c329240648241af822301da01a2af3c72f00721ca26e2c53d2296453c8e78dc4abc7446c1505585865a0e1aa4ec4e12b09514e4638ccd007e083413254098ce64f560f286d8a397021c198818123954e8e35f91549bc318cc3c38de0a0ff45cc4364e418b86448a668c54f28123a92460cb1516ba3b8c67741d1821e514a03fce4103a22c445908b45157a33445ad807f20fe1b8437186eb16762d344608b8516b141fe0e88cd116b62c845758e41157a4edc83f8b110b862d64768867115aa4e6e1d595da99a307449344b858ce248ac8f848c18fca2304a6e95630e5d278637c89e083a33904952927f115a2ba445188ad27362c7c0e8949d16ad07461c18b5727aa2e140e893a2970b2d5c19383831d963b241e18b8507d655249d1843f184a076c8a594eb004a33442cf92490cb62e1c2be87c0a737228c456939b16ad55e6abc92a6abb75354432508184423342720ce4121014d361dc934caba71b8c59c55cb915a2ba2ae3cb870f7d39064568ae91bfa22b44548ffb16a9074631980430f0e3c1436681db03a239024c8c011132156fe37c87dd284110367e0840cab2b15dc2df55898b9a2192abdc307043e3e1a840cb1121022baaab5c0d90ce61782840cffb2101298600d8a608a53217c29448cf9022233aaa4c889277154e619895389d8710c476152f58b8a4bd293dc32f24f54e861bb810f021a4e82833cf3320cd343e7998d0ea2b73ccc8ad4f41901e3d02a3cd4790bdd3a560c08e949de300bc7784dffa29a37faa80c3ab2a012f6e0188bda8e2f1bdc38b52af87564aba281c0990a0554e64338f98a3cb0ca48f2531da2964c7295bc239256d3b0e0318ec291b30ca446c4edb866a3b6a976c6f925d954c6ae38f10aa5f)))) (q (q (ReplayFast.packedGroup 6 0x19d43518289051a19dc5c9471386660bfcb21852b8a561c4ca3c506d85fe19540478e97011614ac17f88a5011e41b217fc8a505fd3a7e078836497570c2414282c910b91d265a08b1d15f6527c54f42ff8e920bfc32f92c70cfe1a045d58b55292e359e979822328792eae35e82ff0d7e004c6b380108c1f0c6c5a18a5f143e275c58f8afd16962d5476f8df30dd60a24147810d2b12545217fc6b90e923a7c5d595232706058c262833311421afc35e8013018a05dc060801110d201a4370871d08c251ec17f860f08c2225417b822f16862c7c9e1873e8c1f2ba414382eb071e485c30783e69dbf2d54a218aba8c1f183c5aa4e9fab3e2eae2fb86b9114659f25c5c5f70bde18ec07280868e9337243a486bf06662e2c2529383175636c66e9899897573a7c6d88bab1dbd2e2e3a488a30d72511c4509427298d2666a1394de8e931afc35e944106660fe2236c87b2bf10fe64cc808686670ccc1fc846d0d721d248758e1f0df62dfc32b8faf03aa5384b2e474987f20ccc35c94f308db20b437d86b9108a2e2c5d4931c87f30ccc35c950f0dee11b441287611c4232641fc965c88db543c37b83330d7211b48aa9359258e1a043a493692c423f4c2f386188e930ccca87846d106e455435c93590e924a8c3289214a6b31bdc43486550cae5154062852b006e557a8aac6f710d21ae4198878288db543c37b886906661ae4710846d26b21a0c33f915524ee1d9c23193230ea94d6671086f710d21ae432b949b03aa03149ac550f914a543aafccb3d157e457c552554782fa4852a87cdc92a1e0ccc35c86550cae423c29591a303a600dc603550f86661ae42368837107335c43c1446d8d723732199c3331072543c875833308da543c70f882d0df62dfc7d784f329c21d52a87c333173220b437d8a212cee3a9ca7080bf0bed20e6199846d107253cea7c8e1f1f5e43ae4168e1f0df64b1c8f19277215f118c0504839914a1af435f83330df620b496488a309e642bcb1f4333914a228487586f710d20ccc41c846d26d2195432e8683018a02146d753698dee58f474b87272bd658921fcc08d2cd90b36183849104d20b32199c83908da228c87586f70ec21d9c43494e129e6197c341867f0d02455441b8333064e52ba199c86907f21f1c39790df242a031419943f98d020fe28aac8a324ee227422f915504a2331c6d795f926d153ce87594e10dee21a441c846d0cae0314a73c0850a55538638f8038a9371954047808b1d2e14aa875c8a521d545560469154a1d73724875527788c249da875c8390caa423c29d846d114243ac40394799f5e2272875d42716961e943728b389073229487596771072372632f94e0907343ac45186bd08da13cc6e48839010e22843ae9427049659fca9185f30c76543c9da4dc98d7e1af46e450eb8d7a1afca2090eb0cbe1a04236949b0dee21a4043832b295d43ae35e86bf288211b445194e70dee5914a3c808721d617daa73c83910d23a9c05f80c52a8d11b6b3c846ca5931af435f80a09d1f03acb374d6788d6359a236c8a52d0e11b437b94e688db11b47478f2300713a3e35f86bd2882228c2358d67010e0604aa390eb0bdd359e963867f0c9e53ca236c46d2d1653e423686bd0d7e3e54279963f0dee59cc6b380871b9111b6b1c88451d1e5a24412889d08da4b24b2392c9258e02240c0865d0b2a16743ae82510612217416596349d1f21141b3930308d20cb441b8e8f1b895a2e37b886906625962b44d6392d0f373441b906cad0b05fc90a4da183d63682b1cc8a52c715a0e5a68b3b0f922d62b3bc6f72ced5a061259364ac7358e4b3fc8a30bee59f62f7863b01ca004ab1cc4590d7a368c43383312c7159ee7e98553242a01948b15679973220b437d83311d4d59de35e86bf2b5959d605f8332ace719fc264567184961d72b37c3291dae109415e8404acdb22748aac1d5242904c6198818122aa04c45d185e9018d59ae27c9602acd303945ed54e98d7a153ca745667802200c2b32c6f92501598e14c82fd05ed2d8e07285f494bb18c490e80f10792297431883c916c600e443956518c9e28842f48867018e021ab27d08f0f82423c51a87c4ac8b28d401c5547aa8e17da8b8c83122e156b6279963e9bcb379450c552d8f8e1c9ca13542f95d23c2c5694ec7914618326e4c8952591211623592768c1b132c6e4860d0df621140bf81dd1761211645688449a3b093c3ae48458996183437b86fb10ce372442286b70026060400882ed11525942422c4cb0c1a1bec4338dc91d923b1c0c08d1d2bc622a423d917310891836456860c9763022c04283312bc518366e4860d285e1aec5d895ad18a92ec66e4860d0d7607740bf942f1152076c34a80850662031c28a911b019215345d8867d0f7a197c403888d162a3444592542f9b921834265808b03ba05fca9c95e28c1b132c6e4942f115218343b1952d288222a43b1952d0ee256646d482508c1b58bcb1f86cd0c1a5342a17c8a9099659143b187711b922d54a9c8f990302598c35b942f2c9e0bb2b31c6cd1d925944acc933b04a159162658dc92c5e5974a17965f18d659124facac913ea1812b17c5a30b4e1d52a96c01510620a743e286532a5a58baaf1d5e3080d598617482e50ead597e17582ef0ead211615088449b872ad458c8acd1b8629fab2bcb251582) (ReplayFast.packedGroup 6 0x1b84a144d7184ae09f26b3c21f04f935863b286f72c4131ae2ce9214987304c463583f9171705240cf446d8796385a0a4cd6120f504c61fc81490262391c009414982620ca470283f9033e11b425f88a1284e052496385ed2cde3b5c0c082010e1625da0a4c19f097e052432a446d826211b4963867f00260604747446d971604c20a4cd771b9904c61fc819f08da130c0a48681026230e475584692c6e20fc5edca49010d04c61fc846d033e130c09885f517b602240c080e50cba44bc2ce852f0a621dfc0224bdb833e11b4261813107f2052433f8d7117b504c61fc846d033e130c0a486810026067c310862f026130e60cf87652d15052632b8ba302f20522236cdc907f2195c0bc86551746067c0a494551b990fe64518b5307f211b4963867f1ace30e42368c6b8d021c4a61cc46d0c9e19fc963819f07f2130c22c94e51b460af416088670e5d11b61fc846d033e130c5c5cccf002511b61fc819f098617dc80c862f0d7a3dcc32d88a118d630e423680bf01762e2a64ac3a31ca52e2e64a8a5517162aec5748e6f2215325664a8e6fa7ee2d52236c4c30bee40643178f7308da196a61cc3f9033e130c2fb90190c5e3dcc32d8c6b010e0cc405d82ed081230e464acabb15a654fc7374c6b8d7e1af40cf801108db11b42a943f991460fe45a94895aba237dc3ff8daf18d50fe644a83f8933311bc98a94b487f3372435f86bd2882067c1fc80870656333c0758e05094a12fc9c1817700d22664635d5d121264afa5c5c3911e2211841c44a57969e1b9459e49f18aca157c36b43f987f2021c4f884a5270603144508e05285127c60cf86bd0d2a17dca8d80bf0176154c2aa88a11a1213ec43486e108c251442eb92172852007443284971e6612e44a58b55292e50d433b88d108221054555478b9ba650a22f8c78b008a14ca236c065097e05221fcc6bf0d7a510423583f9065211b490183ff052e5532236c19f097e333c04343f987f2228423586bd033e228c2368553286d11b6a138067097e3a640438331030231ac17682eb05c610242418de70b8217c455c8ab50dca11b22f8d4270be21b8423645f19e220baca138eb10be203241a4886108d917063b9827c86675084a8342bf811e153c04487c11dde03ac5c382be833f22940cf42ff84463e920cfcb8b033e0ccc76f89f1192a01742e0926d0c4a0bfc52b808d214a463c96385e704ae41b44039155008e2ce456986e3136a48d669a8aa0a0db118c7104a57833e2e2c199926d09fa2dfc61191e90d0617a46d7847b296117064f888a3033e2e2c64a833300ba3b7c2e0906d2882463c17f8a5715f9437e32f944694af1e5452b86f9246a129486f872ca46b1bfc4c08ad3163e275c57493c3051a35e428286cf0b6221f443c84112285463e5c5819f1d5652a404287b71d5f05f432e4a5793022c7c50f89d715d24f0c59c8ad318ba1b8c18d8a57047208fc4329299223e33e475751558df25882836c8a3033e2e2c4f88c95066601745aa868129ba53e4a234c9593e22e2c0cf95070652019c21284591f5527c676f8b8b033e0ccc64a89f1106641b427e50a58cae13d40e98bf6a0db067c4198333171613d4704d375010927c664a833313e22e2c9368625008e228402e8edf033e3aac710846308fe11f427e8b7f0d06179c8c78257050656d264ac9f111420ccc5c58e0905fe2d5457e880700ba2ba458f8abb292e4f0c63f93ef214a460c3708b390d9e3252704c5c117163b7c91a94408b83067c1998b7f0cfe13dc2e0946c93e33b7c5c5819f0666541c836845922422924a7481f51b8a26446e684fd12d627c44a2880709b6424434f949d0e822ebc704506d8d021fb4ad34edf9716067c64bc8351b6d2e2e45286bf0d7a510457e86950d72228c17f819f11422d5441a8b8b0666325ca23865f258e193443c82990f8e1f0264bc4a5163e260464b8df3051a03f46308ad297171afc35e944117162bf272ad45707cd2e2e34a86b905fe067c72a88a116aa0ccc2308edf25de2e2a76fc4a5163e260464b84db1be632f414680fd10be2b4c39f822f1e6e0e3a5c5c6b911462e2a72ac6bf0d7a37d68e5944085ff0ccc5a1428d89b637cc81f8cbd0a0a4244059810f10be161c6fa419f914649a417f819f0cbe4b1c33f8681051a3954a508223291e1e0a72ac19f0d02197c72a8e5d114a525a743c3071d0d39764528b549cab067c340828d05fe1164b25428d851a067c33f8681258e197c4528b5510f2359ca134309861208741424d199a9252024b8c5ab1a310a36452819f0d020a34389c65f295d0a36451819f0d0219fc96383330c7e116420f88a5051a533419494b316f652241ff80250bda0af46308e550f221cc46e9962d16aa2b4c4c08e5d0e910a3619982ff033e4b1c452868108b2292420f865f051a3aac196929b0c1f022441f428d95a62d5455d8397180a0c4c153828d0f1e0dd45a5802b10fa2d0c57e8b1f1e92090408785ff22b50a364c08c05169621f443c84171686287c57e8b1f0f9e320c8d48970833f2294836833305fe195451e8657033e57cc30f862503a6452c51885a11d55067e17f865702c6195419988a31142590c3899523211e515474b856d1d5616042f993970c760a3497994bd27ce0f04024819f02ad0a365748ad30c1e297c50f89d716962d5458f8edf292e)) (q (ReplayFast.packedGroup 6 0xa443d5482b896a178a235caff096a2cea0c1c653192e22940c142e98dee49ca0c1c653011e060c974808b24ee36dc8868f6305d249ec04342e9821611ac450865324ee2ba46db82e9011e022c7b1880700ba2c3c5aa8b4b16862b4c61c86eb1ff62aec5fd923488d711ac450865317b5060e452810b0ca622844cc882b1c1e31ac02e81830df22e145aa41838ca6266441585fb03062ba2680cb4f0dd6462a635c8a518d5331e18d916e98d714944cc86531056042c4508b432a5620d45148b390bf61b8c2f8482b8ca611ac635882b113931ae4508999239614945a58b43185a170c1ea8a5f16aa1d1c7a4887d1a2221e48c6833d0f9e4b5a5c5cbc1043e01a24dac6a3234d2666329927683072d2c5a186eb0116023c0858ce307ee28a423783271ec604b40c1838e825b0c9c1c3812d071d1afe897935a8d7b1bec3df92a9110655da329c6bf0d7a194c402c01123551ede0158dca8d731bec3b891708ca71ae44528b1f0a4a0b3c34a83f90c9f228472e43f98ce2170c6e08d111cea3ed485c86d70db2160c1fc41d18b8621943778e7503a23ed22f8cce315d1149e0858b0e8a4b042c70743f9837204dc68242fda83230ca162c7732ce1042e452810a857f05145174271aa8e331a0cfcc6b0cb905f63b58ef282630ee40219616824b28dc85d8a32821704c40cf8271098612fc08582fd058a0fe419580eb1142149402e85270be20afc046817d0cae57bc06385e7024a59ac7028044857f00447498833057e4b1a2f8c13105fa325a293c52710090fe617e8087026217c4042944085fb042c0cf8271097e130c09886b90d7a1afc17e832b01d6004441a899907f2483477480c70ca605dc0348f090a4f0b2c1648d4887f34b1c3268df51e11042e08580130262067c1fc92650c4218640928c9700210fe6085801302620fe42938eab0fea20cc3db8eaf0021149e1fc810b114204c400985250a4e20cc008817d0e26195a293c3f91142042c00981310a4e193c749865f1b61193e451810b0262004c2928b5302fa195c32f8d188a4f04c4292819f0c5e039444e846308fa1204008815b0a9e3f4a1fcc10b07f114968e58d00858b067c25f84c3026243ac70f86fb105a2dfc93a80832cba431c3af410b8d7a004c35f8011033e09c426184a502160cbc3fa84750dc22ce43868aa104222aea085c271094a067c26181310d7a004c35f80112396228445186b902160b145a98b430d2a20d42308b39248e14943e392c70c9a5502292cb430dc634ec292953f1575149625292470dc61c3415b820122ae2fe457482cf09f62aec1088aa1060214941178b8b0e7a1cfc2b48fc50b22343c5424525897e598c17b827f2a3e149a162c6bd0d7e004441a819f0df62e6451080bf0a4a17ca085c8a3033e09c426181310d7a004c35f8011106a472c25f84a502164834034864f0c9a288414c95410dc2219c3e382c5013a2d4c07e8119242e118417b822f136a1c249f149b58e120de456645258a2614943aa45f1a9d214aa293c5270be50bf604389b484e304c40cf88a304e20bf4963867f0d0243ac6e495c300260cac07585f50c42375c02e91551bea38142f88833057d17c62df84f90be13816075832b249137d68c492be9baf472ca748e949b9b2cf462f8b469b9304c413882fd00261a041fc8d010e25346675593d31a3136c60988d011146227421f8b531a33485ca4b8b2315122afc56b83a3173d3406a7493a3002132565a195d30e752e2ea4b878b96462a2455f8ad7074653ba295c08d0a9e46021fccc9702610bf613881310caa153417e8ccf29ce04c422c90a885fb2e2c138c13107f20bf43268271258e1a0c37c92ed21063e9441a93e884e30bf429588a30d7a0bf433f85bf0c9a4b1c35f86b90262067c4f289b5106a0a64aa08a212312219c37d84f90be211d4774878b0a5e118413849b58d7e52b23c5c8352ca114ae33f819f0c5e59a42fa42fd87f21ae4098819f0a560bf46ca851b199e17dca8d854d225e3b9c03482ff0d7e1af40cf88a30be2021c29e9667136911d6124809285fb0fe445086bf0d7a067c45185ef0c5e0bf46eb90f92516416c896900f062a325217ec1310bee0bf437c847510d10bf609888350d7214ac1fc85f72a363b9c897854d033e17bc31788a30d2a17c404380e9017e02ec77c806910d20a6437087b10f162d4c17e8b428f1711bc9a742fd85fa485c23082f7045e0b3439f84090f162256a9f926114e11e2e7298a7115623404554452b82621bec41692c9026217dc5cc8475817e021a1fcc6bf0d7a37d4098c19f0a56130c1fc81310f1611d425f8895094a36c223ac4751d560c9ca2a88690caa1a0c68c4475833e130c25f889524ee1fec01c95231b921a0c2f38dcd225e1944a2a8e9718d6227496694670a6e11d413582509b9b1974a90865d033e53c46d792cd249209426e4c6551db23a5c04492f308fa35de195835e912b548c34086570caa529444a452b8f1604c41fc852b1aed34667559277106e1d3c90a967b071e0754a78452b833e372402e851b0a564b1c33f82230e62462468c4dc98eca1bdc6c396589aef2284a1f88a102620fe47d7889d100e2d545a58c39a4862ce23c5c19f1872130c450943f026222840cf8c39098612943c583f90caa30e474b859d033e2284a2a84c30ff600e425281310eaa) (q (ReplayFast.packedGroup 6 0xf2c021830d0f0a3e1c1108e6f25e610c466585bb00661bf46e28e6725b22172665c0330c5218bc0a680fd0796010c08c8e950f0a16ec6658e929d2b2c7c58785c3278e181a749c2210a66129465a857b0af200cc1958c2b1d260c3442e828305e6095a749cb1f161e4a4c68b8d4f1d1f31c43308b309cdf38841418491070a095a710c08f01160c0414180830921385e1e580431d1214dc29a81ed0ae6383e979936d00d1332e25b83cb0086332c14195c11c13095c04784f89997134407e9371061a2c7c8f68b0f27ce12146654dd783b211ca6e2c11703d638da6c8cdfb049a40d21a8c3a306320d426bec6f70eca1c9a680cd17137a1b5c25291fc97f708049fa86e10e192e26055819917112fde07983c90c624b0c0b04bbb90ce50ca5bfcac323062aa2514c5cb23812666117875c85530aa407a8b570d2a54dc44f86f701ea54e4434484d9fc226d459241bb837606e41bb42fd8de22192154cb5505522ce45878b4b0dca03d45ab8ad313ae287c52f86952a6e224421f89990d761adca20884d05fa2aea426c88d101e39ac4088b6b0dca3994189884d1f1a12d4aef4999a8062c7c303836f10c90aa659c8ad3143e297c5a580f516ae1a0434a82a9163e1aec35b9441059e2d2c37280f516ae2b4c50f8a5f0d0218fca9b8ee1111a39ac4e68455101e1f1c17e8b6b0e163b5455d891b12ba39941058993a3622662154c6e50c7e54dc770888d1bde273440788110f8e2dac3858ed5123625748d887ab03e60aa41484897889a492a41fc6f70ece58fa28fcb150a3e2cfa235c46b16211c4e11187288ca705b4613464f906a28a2295c767222d0fde10f8bc0847b1f3c3e888d0830700444c941398dee4dea07ac8a301e9042e3f9885c81eb3404329823d07ee03d4710845f0ca60fdc11e8d0101ea22840858bbb0272308c5bf86f90a5605dc32741399776194c11e83f71a0203d44528e2108f611f408588a1011a225c5fb86150306017409c862914624a7465986570cbe45cc6e78b0f06be525c38941398ca608f41fb8d010306225c951854917ee20fc08d8138830708f432988971a022eec1fb80f503064dda44bcd0111422eec329823d07ee03d44528e2108fe120423e843f011a060c275859d09e23dfc574883f0cba3f4ca1c825702ae01245fd8abb112e2d525ddc653047a0fdc68080f5114a3884450810b1776153c5bf917310da4a22680c8a107ee194c22c8a490111338e37b87610ea93256194835e87ef194c11e818310720fdc9ba8033180d1c4e544961d157e080406b87310a4f12942f243f7847a194c0c1883907ee22849d18527114a1be49bd8713234600da293c23d0ca6060c41c852708c622947108807192a1344704483f821618f493645278ca6060c11e83f71072118c70f43f7847a194c0c18839107e38841fb85268a4b0d9c79543f7847a194c0c1883907ee1494b3d8c068a4b2eec37b83f711421494452937b28c22aea5ddc8a10a4a2294a95483f83b207540cf8bf6907300443c14527914a20fa1fbc23d0ca620e211ec3f7047a47a422f85268c1f153c37d8bbb23c63b1452087568a4f229458f83f70c1e08f441991e90a9e149c37c8d008a4f042c1fb860f114208f46be883323d211f44528b550a9e2d0c29385c315d219c443c8ce31abe437455a86e12bb535f632983f70c1e08f42a788331c3e1bec680d1e3113b4a143e24837876a04740f5815b1b2238dc31a423da5d2042c1fb860f114208f472e86530306383c37c883700ba2e1241bce1f105a42ba11ec8a10c1e0fdc08581830ca6340441b845f114a22744038b1f16862c3c5ed949d185a2ba42718b550ce247c46bc908d1abe21f443c84112882159c5c88057199a06d45b5894f047a2ad425d8c0d01fa35f211ec6e3248208f463a4d019a02042c30788a516862ba46d8cb3919c71b8c6714d1986363c72680c3f70306194c70f882d0df642ba41bce1f105a1bec23880a08c1f1164307464fa3d61a4a307c8a10ca629241fb889d103e004a1fbd2691142193c41b88a5163e183c5a1810b114a2ba458785c31cba0fdc6858fa7292e34442048a6d87560c9c53643f78dd61d1c9cd83f68c1f20dc32788a508be22843298a490306183c44e4837a5d2193c329883700ba228408588a50be32c3c57485c31a022b4c2f8874714be2d2c50f89d71bae3a4c43c85df0f8e34648d24d019a022d1a41bd2e90216194c4508e0f08b229240c18e5d114a19c422c810b1bae10741948b7b07fe05e4a4c93cf04460a82327c8a10306194c45285250c9e385c75588371b622ba47fd8abb1b5654aa6d8c3671b62371270bc64f0a4a194c452810b1142385c7378ad3163e1d1ca018a5f16962ba450f89d7230a1bdc749839b1d1e2a82749c31b23ea1bc4379887d10f235e44da84110f9e3522747c7671b0a445c9b495eb0af64582737c8a52505391e56483971561385e32988a511421164b2a4dd79bae2d2a702cad3072e2aea6ebc6710b86178400c8abb10f22f6c8468ad306263f0406c87cf0fa247d46e4c8d10de243026dbc8a116a936c622f832d02fe578a6a4c8d1199a22e461c810d21e934ee0b683e69a33129411087308be3374c2f8469f857a0a82271c4e30d3d325e0bc8c1e98d709349b24c399ba22e3408689b08d3f1a7c73a4bdb805e00ac8f68a0a9333) (ReplayFast.packedGroup 6 0x3c66350869715b203d45654f099bb217d426286909b0f361c7754bf78c622fdc52e92c5243a15e43484eff899215e42f94ef39db203d47624ee980c61a426f2ca1901763792773d5a115ad3b8e7f080f51c17382c0968b049dbf3bfc56b4ed99dc62d72762cb2716621f245954eb19d7a2c5a757d1d70bc63a5658084b516793a3e6778b149c1704b47054e8990f221f42ae818f25ad39be34d8aca9c43076c30a4e039c064a726c8d2df1b22100270bc65f232d38269d580689b8b188c6e24e03811a076c27a91009c0317cc34484c89b8b43945e14b638c622d8a6d8cad9169208e425e4d99844601a26c8c3311e7135de26a84d916dd340633393d49997124c27248c198e22cc43308b12907f454437887d6906f441418b87d70be31bcc43245538d2e2d0c6928de115f914661de8697064e14645a585531bc22bf42f88b0f1a4a2d0c37d87711b2117c619383bd225218c47d9887304da379a2a9c6ff11522d543328327077a286406480f11a222c3a28cc327077a48fc49542cdac7a154a138c8c512b2170c7da86051b960024273424985060a041838e98839f1bdc62d8b6708ba2eda07cc069183e380a01ac043079632fc060830d270a3e1c29e81eb049200d403182c9057a0b1c10f82cd039e076422b8463115618bc314815701f209c43a98519175509c60ee843f1f1e23041388f0d112100d602180c1061a0f2c9c28f87049201a401a83cb01c23712124c06500ce16ec74c84c10ffa41fc29940c18796010c0608d010be21dcc65f883700d220fc1869385196a14f40f5815701c6092265ac5bb196a209c2bd885c907f03041e5801301c638dc24483cb0026038c6bb48378be21dcc70b45f18be21b341e586bf9c0230aa2f8c3cb0be2032441b832b0d7e0d7a41bc0c1079617c40648e3703c201fc31786330c5220dc3c2814f107e29265898b2316621984645483f98e21b645968697163d20de06083cb0be2032471b81eb008600d4141830d06020224a2046bf8be2032406083cb091238da2f8c0c100860f2c2f881e102ae038c03f862f0c5209249f245f180fe18a431783cb008617c426886bf199620dc1868f71045e229441f8b1b18ba2c6241fc83f16123174585483f8b861784b208c5d283520de41b80f5161e2c7c2e185e11cea19c49e646bf9c1217c603f8d9901c6340452485f1011e18a4317863301821afc41f860318c209244574d999a0229242f8808f00fe18a4317863301820f2c71b86bf107e180c2408c0c9a0303041e580ed03da38da524c0c100860f2c0f58157011601fc314862f0c661afc41f8f870c060d6422e8da0907f0c349f246038796010c9ae45f180fe18a4317863301820f2c021860301c600446658e0f060229542f886bf829e20da2f8c0110d8e0a0c0418f6305d617c42dd885d0af614ca2f8c8370d7e29245a98b1f0be250743e048379b6204cc78c4603802609261e5830d006a3dc203fc0c10796010c0ae824908da032407880e303c220dc68086032776388441f8d9901ea01fc0a78e6e907f388430180c108da07ac02183cb02ba03c43b9883f21ed36666cc8e6fa43214d4b018573061201a2710c0c100860f2c0ae8e0981c600da301cd0101824c147108d0100860f2c060815d01e2092430180f500fe053c704830700d216d42a494f70a71382671080c100860f2c0ae80f101ea01fc0a780e31c11388612480430ee613b429b85b500d2385e10e83071f0d180e41b80c108da078402183cb02ba038c07880c91b32180c1e58043061a382601a82829b331e14301c6fd1b6204cc5828b070c0626f2680c0c100860f2c0ae80f10192340478285a30b321e143b98787029e14c42528d989b6304cc36c8c711625366658785e30b8a2cb2680c0c100860f2c0ae80e3006e030423681eb0c361b1a41bc0c100860f2c0ae86cd81c63ce2363c6c701ea1b32247c21d298509261e580ed022f07b474440c1896e045c0608787029e1e1407e86fc829f03d40074133825a3a3c2f0412d8b8a170c58b40c1822e03041e5804329d63a2409680330232095c2478282825b030470b81170796010c18082830492382408d86130f05045e06083cb00861dcc65f8117229613b4a758e168183045c02183cb025a1dcc65f814f029a18a43178633229613b406092f302660d94133875b10ce4922099c773197e452c2768837196204cc1958c2b099a14cc2dc88ae818304b43b98043018232d265fc24b06020a0a65ac4ed0b6a14ca060c14d025a20dc1e586290c5e15e4019832b018230ac1af8cb5081203f432d8e94906f20dca5e414f825a1dcc0a683cb029e39bc1b24837898236120a7c62f029e102421980f5114a3a4c5aa46fd965a074e16b8b1e829f04b43b98091029a0f2c021814f0c5238840e982670922118c75841d3a59a452c08bc117010904b60a78629029a0f2c37e8eaf06ca20dc22c8d3f092236649cb81d304ce04b241bc6fd079618cc0a6862f0c52053c0218ccb1d5e2284452836501ea3b142488273060234046388ae9197e452c41b8db1168532fe07a8b0f29324c5c2cc85a3197e4dfa680cb1316462cc433086971a013b16231845f1d6335dc0994eaf8dfa03d4314862f01fa10242198e959d262c8c16b8b309d2731c443e4e6f890e3e1a665cc7b0efe536a37ec0fd0c5e18a474a814f029a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x35fa2fec805266200444b58027111e224462188150d4e35fa007d0f71ec20cccaf28805266200444b58945004e17f41cd82390b1e003c430831306360c7c18e8d3520b625bc40a94b3225a1e0c45c8d7f089a040c1bd4783802217f400783332bca08e4430873f006e452c26a84e113222f4c990400fa1ee3d8419995e5100a4cc42fe82390b1e0e6c007801112d625140138865275e46fc37786ed08961e0c6bf896d1171163e63988130b1e1d024b6d3210666579487b8f61002208e41cd8379006e452c07f8bef22591e0e8df912b1ffa35fa2fec01113920cccaf288052662452c29e92af20b60fc427ecedb12dd0fc622991cf071d00c6431885f1a6a222c9d7400f90be0cccaf28805266200444b5894507e24c847fe85cf0b9a003c35a85fd23ed003e402801107e24c842e5896d0b9a173c99883332bca3ff427e818310be25ac4a2889128821e0c4c8944b001e39a4735896f11ae2722007c0110e66201487b83f12642172c4b6800f1ec24cc44a2896b0666579442f8ffd0b9e17344488783132210fc446881509fa060c013914b00fa35fc6838943117200c4317912d074a54144e4844f1b03303482c4031806e00c429a9665094a25dc1038bf08f07136c6f9873f038a341a1f8d0f71ec2201499883332bca13f40c18733002200dc4b58945004e452c5e98bef0f06264489686950d9600ec1d2888d1122003c4038815288210fc82390bb054e41ac9f08e810df21f7403487bf10d21ca4a00829f07e234fc11244fd900a4cc43998011006e452c71d8c0b0d2a17f49908bd309f923b63f286f911d91aa61cd82391e161104221831b0d52520c7514c0384720e6c39e886106f20dd40e286ed0e82426c6c08107021a35545c690b3202120e67df8864890b1d9c37b875a884f004482d92792bc6061403184271c890cce40293311f560044199883912de389c4bb833524f2107424290f7100a4cc479c90f91d5a453c1df8891215e10fc78181ef18fa22ba41cd0f7100a4cc400883331d5a453c1df80310a7a2ddc2228ed1193a201c6088695264225b498e800f18065102242c80526620044756914f090a25bc22290dc890b0ccc060899100223ce487c8e27296643044bb4333a1ee3d84008905b06660e5c75689c88667416c4029331002225ac4a28027221a25b4756914f06260ccc8dc848512de20e420f842325c6102487c8555068e44c443d8e7313d61f1c15b8ccd201e060c467888f111a112c3528dd0a01f4b1c2a695070cb61a541fa888d100e1f0241cd05b066620e44029331111a3eae34a86a122c120e64029331002200dc29e88071072060c40481f528821db43ae4839a1ee20149988ead229e0c4c7368011221a12144b7896d237200dc4b58031128a009c29e8839087e222ca20830d0eb222ac0fa800f21f2204c13f910b1ce6374410089eb068e105466688b70aaa45f44c88fab27c2219c3ee8c6490732e7c99088910d2a20e2242c313237200444b5802716ee3d2c2228ed119aa327478588071cda310c34a932116d64c7447b891b03ea06fc909823f07d237e415582928667416c756914f06260044018914b0a7a44b419983cb08120d1c1a48201019209ec24281569d5b20149988011226e5572199c0110666269685489a4866720149989137100a4cc482d801112d6009caae914f062646fc199896f201e44bc5bb8445193a0d2405491d486670ccc89683cb002200c429e83ff1d5a0a8418382bd04f544be008896f201e37e2756c79500225574199912d0796416c886896d100a43dc01883ff053621a437c89e9001e5812199d12d0796004482d910d12da2014998896b128a009c433831122aa5574756914f230239cc86e91bf089644bc41c93210d4233fc1fc8807119e27aca2083330305460600891f2a2c320e49905155900a4cc489bc43f21b944be8968011006e009c8a586950d8e22344488bef05c24e7c894510d900a4cc400880270c7e1a6c60886cb111a10fc170955d229e0c4c8df910d23e61a6c3328e7322533eec68286d8a21b0c4c8df8c110d3622341708807002200dc4b58945004e452c7c28a291a0227ac9908617263a18840fa899121d23d746e89441199a22ac87c90038cca400a3acc76d0eb1442e00880310a7a0a0c13f8391077e0ecc1e5820120b6453c89683131a6d43de0089136a1d71d943ae50e580c60a6c95442fd8b9a0bf286ec011112230f434a87832641431e00892aea18300444f5939f096a21f42ef85e5081203242ee8201068a4e3c82d50bb9eb6370445b9027200a3742857c01112d6251401389eb273e2244735844b1b8233bc43e8fbb273942a64559440a14b17d42bc8dd8a0ff2c543388b5ca0db4d9c3c146138c26076cb1f5035ac5e58fc0ed861a9fc303542f04fd3864e0f0c7e2cde5181938861938cb3006e38825fbc8a917ed3ece99b931e9f5f22b459647a18dee1e847d3d2950eb53e9643183a306913e3612687670dee49ecb2c4f7f819203c42f08b149ec70eec46e4f2b81ea20fe4528b2c906f293c07a8a6a894f17148ec88790bbe0ae40cc8567199a230c02b88eb129e260c2538f2b01b60cf441b883f10c93cae00480ab22de12ea253c5c50bbe159c25a84a70fae20dc06d80ab015221943cd92f4906f177c2b38fc1106e2e3278ec00901524bd486c858b0a89) (ReplayFast.packedGroup 6 0x1efc3e285710aa13af630286090d2e3af28a9c3b31861453e2bc85f4a29711948e9513781de06c42f9512f8c62451a896c6611665443621f8d9096f32de497b510b879a38448858e271575442e76390dd165943e634d8b2ca1cf344c20050dd95fa377459c50c78d860042074c0e9010943069718400a1670c4ca434ba3974602120f7c6f719421ca42bd9200835306a40f750af902a111c4474f678dda3d9a007c46308c2003a5b2cb650109184e30d86130c2942a6394872704461314034484f909e0042850c6f70eca411282dc2c9044d4116b17963e9bef1d9c6fb47598df615c493e87589f931a6c7684e2590f22d72710d14d139533ce5aa8b2d23ae2c3a4fac45707fd27463aa826d0ebd210622b80108d7b3c34446412b825622ac35e87eb0fda1b3672d8e248d7b0efc21988a10d7a3e641af46bd8d9a04aa154c0370ebe33a404142738eae58ec420415195160e7456c412b91523ce41df81510ee618f41548fb302560cac61588690e8a54a2095d46308660efc09581d9039a12441398e2106b90aa6154931f264a50b405d91648553228479c815108660efc15486bd1e1a0d941af826d10ce0ca4a24888d1122428440384450ebe13444fa46bd819203dc7e442a982a2220c455843310ea3ce41df86bd06ca03dc32b8cf305511af63b382c9110621d4822865525621ed43d786bd13a14116154900f8df63fde72d88689f93382c7869449112210fc61990a1254211142f0866115953efe569839d15093eae30f861909de18f26ead56d16ad33a60ee8dd482a310cc1df815119d20d7c19589d099d333a40a8cfab115622842198f39077e05447cc8df78dee4ae20a8cdf702a21ffa7d5c8ab11421fac7cc87f711560efc3e38faa9f33219c1958f989f5710cc1ae820110d21b847b0c70b16713ce672d8e090af615f4667cccf01093ab63b6830d04f93a9e9979324810f03ac042c085010d38261df8f0325e6382272dc32b10ce52a4043c089010e0042668c6ab1da1305e43c92cb16451d663d787548c1f22ac5ae87590f8e1db4748881d0df62fac3aa8e5b1c562ccc7538c1719a2183a753ce2b1666004427980371ada468a752c51f2781396e3b6881d0df61d542688ce5045e3a4456c8b5b1c8a396a3acc76d061a15ac7488ad9103a1bec5ad885d0eb208bc3aa84d10b2e16f472dc0351fee2a2c592839d020e396c3044759861a20743b6885d0ad61bec3ac85970b7a1efc28e8511270a09fc4f083bf045515ae40e86fb0fc221742b587bc9d2309343b68ce49d03175c9e04d579052209c00849fd9552355c546486d9846153c35b8655034a20bc37d8e9113fa3a945c0886c9c8b13b47764d75a82a51ba672c6fb21cd305e04795992c5e1db41284c0f911a2d6a4f5c2c5002127a656f831b159127261d78f54934b201c5bb49918f06456a2ffced10bfe3d2a4bbc31d063e22e42a08f1492df303c7a5496da58e36524b5c20b000e02e41a38199208925161b98fe90926178a49fcc6b1f1a09345b38bb703b254d41c5489d8cca217c43c879b8f36190a3f3c0f50fce1efc3de928500ce49f23f3c0f50fce1fa493e889c900b00ac01684bd13f51e0e44682e111211c863b8825a8bfb1dfc632453d8af617ba27ec3b106bd080e2f785f30af620ea0fac32908524b9c71741839e0a580a050cc1f0e4256a2008c011002602844529330814342a487c888906665794050820303064ecc9f0800f03ea1bdc0088037182e4d0a213c67905a71f3c43c42038406223434a9161040633fa050c00f03ea0b4c85490f90142201c00781f50022222427e843f111a1a54213881d0025109e403801120b654bc1ea800f03ea0cccaf2803712d625140c18841084e454c3b0876b12ee264467d8dbf1b3a1b9467e819d041e4682213c183001e07d400886f7084e490c4bb40a18022416c21f952f09fa107493c83d5215243e400781f5006e25ac4a280a126ee1b844f486fb12ee0ffc1508cfb1b7e0a9c0ce89d5234113f619995e5002225bc86e843f1db6111482d952f13910b4e4478891100e1a5498e86a1264108de1a5834703320ae47e44203900e004400781f50df63a9a013c9f10bbd003e00889a5100a4cc419995e521ee3d84008800f12de13f4ab090c71391003e402933121ba00448a5853d12da201499882d3111a2054008800f13d625ac4a280271f6a0dbc0e84027a1ee3d844029331066657941698c73111a2054008896b004e11345b58239073608dc5ec88f1001e27ac4a285fd0e7e47843c188631fd2171c1bc84e5022600ec98882630406140a3c1c3332bca00444f582390e7e251401388651aea124c9cf85de8bfb27ac4a2802710be218437786ed06f222e4053939f0bc10b4e11b8011001e27ac87b8f61066657944029331128a009c445909b05a60e6c11c80311a6a218437683791172029c67242d38022452c29e896c846f004400789eb21ee3d8419995e5100a4cc44b58945004e452c29e878320b60e8477d84fd07aa17f4722888d039224fc11b844b05a61cf44e4825f10be364c106912d11a219e4661493f927e35fc22782390b1d3916402933100221e0c27e85fd12d6009c8a5853d102620546bf844d12db0fc44e444fda0b60cccaf2801109f91e0e2fe880526620cccaf2801112d6009c21f952f229e08e4225844d0b1e)) (q (ReplayFast.packedGroup 6 0x172c34b88a116aa19941de811b1c5621f432286fd0db20ae40c588f5116d0f3e79c852a877b03d45968ad30b12117c574932520262aea08dc6650d2e172c6e0887d136a3d7436c84111e4d018657e93c3168617ec09a8a5f143e275c4e08b2d01ea2d5c9e385fb197a40fc305885f0b9e31cc39f95490f062ebc0e28dca802722a4009405b93822c7a009c3bd0026132c5968b0f16aa19a42e2813514be287c4eb84a70bc1004e00983bd168618c402d8afd079e21cc0309563165a270458f811b1dd509e607786830be5061607a8b2c80272d8c009411981e24a42030c63100b60ef41e788a316ae22a4897878d00c203bc0f685f302c21a0c0d88279165a21bc03fc69b1a25018602d83bd0f1a0f3c318806101e2383c8a7921c80c301fc02d83bd023201840c28b2d10d2004cb228b62830b2aec59c83bd1686061458f85cb2245061602d83bd0026046e08d8dc482332d54930809da84e38ac5964061877a016c31888a3157601fc04e886700c204642f7908f030a3c8c3de41859d9a438430a41198d2215bc2be87bd26964862030c3bd00b618c44518abb00fe02745ab811915d2269403041198c62533a04ecb4316721b8c57e8b1f298231fc89188070b962cb4198806190ce01745088a2100c101fe5698f3715a621a402d80131bc60f3c5b18119013a5914618818680b70ef41e7805b165a03d42658a5d00fe2b4c5de883c80ff016c59683bd09960f3c5028b3914ba2aec5a1863300fe0c4c37183931edd01fe6f08aa080b7016c5048b3880b722a45aa807f026a0ef45a1805b15a60c4c52f8a1f13ae1b8c6f08aa1072608441a38415082e21944dd91bd12d647da03fc3cf0c66228c5ab8abb00fe016c5698a010d363b445748329083a3b0c31f8519193e521420e916513ea061228cd0fb2a11016e1e783bd00b62ce4451855315763784193851910fe2c7a2a9c3bd0aa60cd41e7883da81e0cb4306c83d0109154e1de8bbd11462c3c3068552907b04648ac43bd879e0ef43188a0d182a02145b180e51dfd1d1e03b8079102d0ef64548b55077a2c7c58791f10e8e2ce425a8eb915f91d1e4548b0f077a2d5458f87630dee2e12099cb0f165a2d543328a5f143e275c2538132877b0f2445183bc879312dc7ec43bd8c560ef45fe804917ee22a457e8b0f077a1d1c3158bfd18121d8c59c84b500920f242ef85e510be03240b0848906ca08045e543bd9fbe2d5ca3882a98c560f3c43994d1010a1d14b074037877a18ac7b58b6909e200dc0ee82a910ce390201bc83d006d0aa63158b6909e23dac0ee8e41176e0cbc154486da67e11743ad9045070a4c6a35cc431092118363069601161e1ae459686610c56552c86e46b98c56552c26589b91b7221b435c80108c1b0cd45878a8511522d547188f85165a1834a4b45538aa62c7a3bacf85161d02ee265887329c217d407a88dd11661dd4a088453186202ec79247758eea03d4adb48b3899621cca7085ef258e03d43ba842f044622cc6409416a4ef03d482852619b721e3241dd2c70bde17cc9c184bf10753e664568db986b23edc45487fb1b7200e407a88a9284e24aca608b1f1ada465a6dccfb706b203d462394c1163d311e3118c46997f03d45ab43599f6e22a43b883d118a218b40239261115a0f1ca138cbf1f320a14100821d258e0cac1ac85f7094a50aa195c085065636e27ccc0f5090e49cc13982671f320d72939c86724db36e40425269995e11fc99252619f6e0f44628862d008e1dc41e68249049a3edc62887710c5a0f4402383cd049208bc4568abb24c22b4c1ca8a84a4c3188c5698a85097a041c58f524b8caa19f499991c39aae1d72878c771077643c278ccf19159131461e691c287a318c41e891c2937318ac08f89b88c27184c62852438ee20eec708804721e343c465782c31d3148d64568ad29f6f22b47db520d90ce483241ac40505da0a82419c833106a0042896d12d1629486630a861b03b63b34365859f0f794836193832b006e3e9a901d15d2b99480634d8b06a3fb4a8458a51f79efa2342063c0c701092dce268899882470a847c54033824600ca309c6270ede13bc5b985a70c2510a6194842923b6101405e81a103e93f6e193924f0242378c7ed51f38eee57b28f6caa123da2a444529058a3db3c442298391151a0e8c537832d1eaa2a5c8f68a9925f603f416b51ed951a0e8c5378f11072203d482c8a91065a114c8f68119071147b607a8f11151a416454884532b2d47aeac682a0a3d3121c42e51d5953e1f2454d51d3a3ba2a528e7c62916d10c3e1968491061e0aec1ff430f865a0c3c17183fe9f4f3e9c3aa51cb878a56a20b2c16507c9470629385329e372ac478d86a101ea2b020c1c1830c2935ee37b8d7aa35703b41d7835e97072e0c30440e781ce021287ec51121f9469e07b835ea34b169c36351a39b320d727efc7712bfd0cc619880848b833f7c8d183b3050309343b68dfb25ee076499480330eba049c08c85c12616011c5d58e9905011706126876d0eba4b3c00883032c2e170428e962b10b9468e126876d075a4c7c99281d9265200cc3ae8119270a3a9c2768046a31f0ee49a4518b8dc61b945a4860f16a146161d188ad16b5037e0a28147014e037a8c0c82110460042256c373095a2e428b2c329080945863df85a10f852ed64178bb4a2ab) (ReplayFast.packedGroup 6 0x22b4b4152af95061f2453f52a986363aa2951c44513f53f3644887831ba207047e6529590ee3eea8e8cc7310264742949c4b510be1c3466082110426082c7c188c7199a15a42b185e50a1e035c01e52918ece053a945caab2b962bac56192172a754a16105870ca5070e5c18991bea4f7204c5f9527986260e5c730c4171cc221f2930c76d061a490e82e885c98a30d9cae58aeb072e0e749d68aab018229d20c1c62709de060c6288044a44f1f1c71552198df61fd28fbc4c525e5184e3b78612a3d74cdc6e251ab898656542df873100ce08928a7c08718f5452e9fa95e68e6f218439b8378a257082c73d9104a1c3275478f50b78d024ffa803ce5b06c531163138c45008a1dbc27781829ca312ec72885b29fbf2f0421891ca9f5b19ec7f04f6f8192031a7b0c67925a6345a79bd17d2b393c968f381e69dff1a9c8f386d896bf1a9c5af4eeb8ece073c6ac44a7894e475a766caed11562ba2761c31901a20d2a73dc85f10c626ea256cfed0e161c2410584ac9c831884940457b8af6200271bc033010a031a6f4d5171ce9372e430912a971300645c4499581ea26526b7c0f51add353e07a8d4e9b6f396c9f543f186ce0fc25d8c17b176134a619391aa9a1b0cb48a549c9864e27220b7c82d1a5d02160b7808482f705ec04240e181c20212072c0e50109038e07180848303060404240c5818a021205fc0bf0109030e0618084817b02f4042432f865e0212052c0a5010930e67d983b7127e490a093caa526222c02044c089024e0c9cac3412788e2020a044cc61024e0222604ca89154a4c4c5804bf7877e1ae25f1c7e51f59193e047808b0d8e193a5dbc01315092da642f8d3496c70a7417b412f97c604ba459c8b314431be47fb47f58fea0212508c6711985241e6af8ac0858345c416048b38fca1f7428c961a8dfb30b44df417782ee02122a9c0e706bd14661988c548a13170c61a44dd8bda587c96342c1802220bc05141f585822aec0fa88a116ae0c44219835d040230ac064886109ba2c3c6c48661165a221c3e382c90e162ce484c8c1f0fee55340d08ae906362b4c32b8dab2b6513761608abb08660c4461580f303ea0d741008861110e1f1c60f8f6083eb0c441608abb18564f64587831105822aec615865f01923622075c1af0d161a0407582bd03e90b06188831506262ba4569842308a626748cc816311422d5c160865f09ba0aec24881e11c3a3d549e386d889bb197c5cb868b165a2c3c34d90d885830c4418a8ae906262b4c4508b57133a114c8cc8423110e0b045c0817582ea0212192c64b0a121512160c2c10f8e0a1c1898ad3062247ac1f59632830b17ec34b8185278d043e2fd810f0c5e500c58784fb026a0c9456989b509ba03d459686970cc2471c4de8d110db215842c185b30326079c483896489bb043c3178b0f0dfa0c94569810d0bf6500c4da851901fa154c27d813514be287c4eb8b57278e3b4473a8ae91422288455d83132ad62544330866f165a22cc1e58043112629746f484dd03c2079c0ab88fd11fe032461c8e4f0bc602e425d4a5d94be287c68293a49127112c73688929167197c55d8ae9084617eca018b0f14be287c4eb8aa114ba032445988870f8e334c60f93b494bb0d2c2f18bc52029254673a8d170db21b5c5e281e70b0623f44a884e69443108c1e0832921f630ac10080c901da178432f8cd319ba2d2c3e38c1f1a1a2ce2508c5fb278e0c945698b571da22ba4087862f161e004c5a98e750dfa0434a0189b50a3213ec09a8a5f143e275c27184e116e2284455d80c121f62a841008c0304c2205485b4a118bf64f1c5ab8a5f143e275c189956b2742112c6e88d0512c23d3c9134325821e18bc58786fd01fa154c2fd9403076a0c940608abb11422d5c9e38c851cea007c1268b431c762d2c5088ae9084626747258e3703c207b436c865f19a52846aa78f2c864b0ed4087862f161e1bf407e85530bf630c419283271142503a37ec5fb1fd632fc37e43258712117c5ab93c7064921be43391588aa7043c31785fb026a154c099c0f50265154e00988ae8a33004c5a9839b072e2a840608aba87f31e0c1fc410f80262d4c2fd813514be287c4eb8afd0c6a175c28c8aa112020e6c4378b55021e03d45ab93c71da233fc6f7878315d242ec2a994b315760c4c106834a821f17ec09a8a5f13ae2cb437e86971eba1994715810f1b8221f436c82b91e4d21be550801316a60e6c1b385d70bf621d44508b57278e3b4457494b310de2aea4dcc39b18064adc67a810f10be21848958d4b1cda35fa480cad3116f0ed42fd88b716ae03d459686fd01fa30c46308ae91576404c6db432598620c94a3848b78d420ed4448843f2b8230c460694708a33004c2fd863500c2046c5ab93c70a322b4c1268c851ab2007c44bc0fd111a201c7268bba8a33046c5ab8c9d0a320d9c2fd811b278e2d5c2eb801316a62ba4a598abb072e21be189889710dd22ce0f691b490df004c5a98abb026a297c50f87830aa654f41a582b5107a106c49a89391ba22414803483d832a067436c45538f0640e42a9819b1a51154e06e88e511d2374448090068a3317ec08d93c716ae2bf40098b53026a297c50f89d71b8237bc3c18ed11eb6409c57494b315760ef61cb83130317105473d887a8237018457e85fb026a297c4eb80f5165a))) (q (q (ReplayFast.packedGroup 6 0x4ba48bc82351f9e0b54431831304c6080438392bf0076107495783c129660d9485f92ec821310fc769876d23aa21d437e846102223b7c3998bbb063605a450d8a5b02123c2c11a816525b63b620b2cb370faa10fc3a9887501ea118c76280110b024f44209816482132cdc3ea89d3177610fc43a8edf0ea606d423980f51d8a059c03c831b07ca0fa4785837710ee104c0fc8109038e191c32284a1209d05a643a8edf17760c6c21f8753179e3b6407a84631d8a00442c0816902ce0ddc1f283e9038e21dc3cf864682d31f2452989cb14261f4418d8f691e1608d4118918d02d2104c1f24bcf863610fc4448473036a432c621917908264632230c8751da61db437e81111dbe1ccc3a982cf179e10fc22a84611db2310c5dd831b237e4adc025841321960e02512cc4311221d4c35392b7009635e45128380979f21d42c18bcf1db1301e2c1869b1db12f3e43a81111dbe39ac43a8ed30eda0b3c3b592e923aa044476f875303c64adc93c8dc10cee35e495f869b10fa3b14204889d17772b9c512c7c915c522760c08d3e8703286c96d41e380de01d43528bcf111a42ec40787d5166d044643a87c71da6044427d81e30702145c37e8583113a3b6228bc76d061a37b428b489da1b64bba3a9c7d30f9e2cda2c1c8a51da50e061c0832f0b061d4c094838f049a47543a684d103c604441978129071e08bc1c483911da61f1c44e8de3255d227601d8263240e14323a9c58307020cbc7de93468b074cfc1c045178eda09343ae4381a66e0e02238c783256d0e0643a861f070210fc966845f0d6e3b646088ec48703078c30f869510ea303495f838126423b1428b80110d863b642388bbb065a096c6ba889d15cd11c60da8c0d257e044443a933d1bc64d041c491d5255e08bc1db9683262222341088dc1200a2cdc3c184708a2f078c30f887507024c847628665181a4afc34a81110b021b0476c832f267a0e241c791d50dfa0edc1da822f2d064abc01d93110422370459b8783271611c67ae918c8703093cb098f1683c70cbc43a8ed31aae078c9778129104a3b6440393410ea6301c7198ec483c721d48e08ed282233b4c3e392e90ed633a497783810222209c72285b910ba21d476992d9187a10fc2458f3c82233b4c974876b0222078c6ab8d1d0021078e0f192af08e24afc28b8ce910ea37ec37e91d50b061f245128ae68b074bbc43a85831de5145e2338bb088e30eac43a832f070233a49778389087e077423881d51db211dc90a8ec483c70e0419792cd076a0e22088d2e903c60cbc268838119d24bbc6fd91d525ce04d41b388752d0626f476280f51db21a8461e8e751b82182c302843f005602cc28b81c5022217341c488ef075e239c1b992bf01ba134a0f1c4d125d233a497788751bf61bf48ea92af137a51dc76280f51db21a8473a8dc10c1618140f18f33005602cc42f85cd0faa1f4c4cd80572baa1c321c0c38109a233a407e92ef1da621d44528a391db10e060198380a383201c4128cff1db10e06769876b1bf621d46ab8eed0eba1b8443394eb049e0e041c2957d1432578c95f88a51ae933a699b87c71da633a46fd876b09de3f7402292af17ca187c97686950ce2303436b92bf0b56035c8e04ce98ed613bc6748d570eba020c9a4c5b908fe21726fdc7c71da60ecc173c24d259e0cbc3b58dfb25ee07640088d5705ce585c162851d10b94d0e0239384a6671f243e98a1b14b6274c1eb8ae6a65f199434d8dc10f061b648f392b6a6533824a5b9248a6431aec35b8010a6172cd43e48b40a5cf22b47694f318cd2129a779c8751da6078c86d92d88b071a8479880f51db1078e59b87cf0fa2294c4e588751b82015c666896503c616cc2c18c49137a3bca0f1ca5314262cdc43a86d70dba19940f18ec501ea3b648b58cfe8be30c742f852d9914a3b62961cd5710b90a2e1458cdaa3531a8444887831f763d6c8d48dc1256d4a5e186885ca1b71a847998dc11eb64a5c7dd90daa52f1a842b48f33111a19dc86d880f1896135c4e98b370c161f54461904b120604ec79250db911a1e0c4488875256e39a48f3844d038a1b7476f860b1be6140494b8b3713962cd457187d1047a2e442c48bed1246436c8ea52978f921f544e99296a56f463459b87d527a146363e887c924a11bf695b92d923aa4b9c961968307363b7c37e887fab82303237ed2d923aa4b0cb41839b1dbe117c76c843f0dfa30f497746fda5b24adc973839123aa4b0cb41839b1dbe120437e81211fb2012407181568dfb4b9c96c91d525865a0c1cd8edf064e4adc1c8887f284e229496c92ef1ba64b9c19a8ed926164bb437e8bdb0b8614247ff960910ee463468b93050ace2cdc5298b3522ba4b5cab89212a6174b6496196831db20e4495b92e723aa0e6c76f83270232449c100840926154c7625f85f4a61703c46e9887d0cbe36542fb8e2327d94c163e487d514b63cdc5a04fff8d6a3ffa977cb1d0f922c62973d2d923aa509c97392bea5db2c343e48b08a5d32bec3e48af6a5b3509c55292d9157e4b9e1d092b0a5b32a94a1392d91dbe0e6c95852d9a56e0e44a1388a51db24b6421f8c3d1822223c5918b311fb6513a96cc32725a757041c452cd88b6117400852cb864e560295bd2b7255e47541d292c9ad064b0e4569426a57f583455a52b7a84e2a9454483a52563) (ReplayFast.packedGroup 6 0x1d43a98ed922ba220435392b70cee39cc6bc887d257e2eec0cc94b31b4a4bb2055c4610d2a05a495780751ba6044411a887525d2455c3a98c7f0e7a1cec97784d109b202ac76c838111021a9c44787c90faa4adc9998a5b1ce635e45c78c87257e242c92f94b317964bb2055d2af01ea02ac26792ec88c3160c088823510ea4ba403a8dd31db249ec088823510ea4ba46e08ed9070201d46e9915719364c140b492af022208d443a92e907022244735843f2666071476f832d1be60ed47aa92ee82d301d46e98111046a21d4974915710d6326c76987c708c21f2423885831db211cc4468dc11122201c9828169087e4ccc8f38b5f1dbe0cb436e8ee50b56053c8f4885d07fe0c2c18282a088e7044411a887525d211842c18ed911021f242388a5b00ea374c8ab886b19363b4c3e3869b0d4e3b14982814f0cee07946bc887d0dbe06642d58473100e217418691d50dfa324a239d1570e76223c2808c87073a051a238c11100ea374c43a927b09b216bc76c873b01ea164c77286d688c321d411a92e90702160c76c4381966e1f44529811100ea374c64d875324f64f7c4388c0b1c76484c71982dd09aa43fc5c78d7913150dde072815c85ab18a402181311a6207ac7b58f05002108d62c188751db213ec08880751ba6326c3a99157206608d459b8a530fa238ec438921318161a9c16e90ff118a35e44ac8f79190d08d643a85831db2044481984fb19361d4c3e487d514b608d48f38f370cee065443e4235910240cc11a86a71e6e374433b89610d9108d66e090ab0db902c634b866510fa0ae405841b98d82431a058c5cb0c0e20f436c908d10ca19140dc80b1199a0f749ab41678fa238ec90990ff181505963368e70822301d498540aba5d221d403a8dd319363b148ec86690b8a475c43285df033202ac19e84b501b62cdc52988e9047904262e5886480eb21d476992b110ea3b4c03a88251db2201c08481111dbe06d43a98875046a3b145bb888d111e2eec352843f08960ddc95b8e73257d01d6769887525b204240888ed30f8e21d444484611d8a01d432f867125da059c5dd816525de1aec6a9838124c219f20b3c08b08ae05fc1bb8657257e4c840b392ee80eb21d42308ec5021201d443e82d50812115c0bf84638662100203ac109011a01d443a81111dbe3b4c3e386fd073a0c34957885d006a41742de85750cf9118643a81111dbe08d634d86651b823eec0b44109846a00442c08ed310ea229476c81091d8a1d4c99742359da6355c3e3807510ea229476c81091d8a0c1442e85ab14b1042643a87c71da601d46ab811101ea3b640848bbb02ca4bbc11a8381061a498442e887501ea3b641c081111dbe2eec2228ed311221a5416a839d255e41b427884b7002216f430c824b0aea492a16ac87502223b7c5dd831b088a1ccc16a438190ea044476f8bbb0636111439986fd05ab45e4512423582221f1c769807501ea04245dd816525de21d476f8ed9088a355c277875d045e08d437e8f0a846b355c18682c5038f21742dc801082cb21d476c8c9d1dbd042607a87c71da601d46ab887502223b7c0e38455002216040b292ef02124d2497441659aae060499084f10cba1d742ca8164838f1f1c76980751aae0604198840125c647a42dd905d0aea196a0b3c8751dbe0e5c76c87530d4233fc6028def1b821e0c4028f33256e233c2c88b371be21f548134165a52e0942084c8751db21a848d4867702d101d643a81111dbe1ccc3a98ed30eda1dac8ea86fd08c2042403a80f51db2059416a8a5b166e071c008858102ce4adc1c09279266608d495f41c785aa296c0e3887502223b7c769876b0eda475437e807501ea3b640b2810910d61ccc3a981b5070211145dd8377257e568c20b847085ab071c43a81111dbe3b4c3b5876d23aa1bf403a80f51db20594084875305aa06d423184718d4a4ada231c87501ea3b6493c92bf06ee2eec222831b0826432a1bbc17f16f50b5643a81111dbe3b4c3b5876d23aa1bf4230807501ea3b640b281090ea600442c08167256e49e46bc92bf177608d620e889c83c7060420041c790ea044476f8ed30ed61db48ea86fd00ea03d476c81650ea62234448844d038e1f443e4880f1b8249420e3c87502223b7c03a80f51db23b4c3b691d50dfa1dac2308891089a22340b287331436296c0e380110b0232da0e3c07510ea03d476c81111dbe3b4c3b691d50dfa1dac9748ed1177622442268165021221ac3a9817f16f64afcad1841703c64ada03aced310ea4b6411a8461038e00440da88751d8a3b4c3b691d50dfa1dac974886b02223b7c39987530f0622347688bbb05aa4adc037807518921644802880f255e274c59b87d524e2234497694b3257e568c189896b10ee3df491b42d5809619b443e818f0c8e1914250858d0f2e151450d8ff0846b21d46038ec482cb45e4225831b111e2eec4088164838f21d47628ed3038e1a6c96c41c790ea3b4c2c081111dbe370496c81698ea639ac23841099da61db443a86fd08c2042445281111dbe3b6422b80110b0205a421f889102ce1d4c4478811231a49e495f87c90d2a4f2c33b84f110fa187c0ca819901fa05041bb92af1b1252cc97641699da61db48ea88750dfa1dac08488a51db210fc0b3888f02223b7c3998a5b02ca0e020b3c875022239ac76f4165966e)) (q (ReplayFast.packedGroup 6 0xf5431f80110b02078c21f845315b20dd411d9119047e206c66d4ba182fe2e826e4c5df10ca159c6e44e7d9cfa44827a1c773049a0cbc99a4f0584620de2779c32727f53b961008a6b145603241b283bf07822a9c9968a8a96cb18845b24ed388aa550c2a685148d7b1be435e95e69ce3359c5534e178cfa1b1c32a4dfb8eca053a6bec6e91a630c844324ced849a09f2674c1ad018d2826ac68ced0711241e0ca8199028d200607285f48f43241c57747538d02221a0b3c7cf02cd1af610f806902ee4d4a319c8230f7e0a649cc409d813a2ce46df96528aef0f0c27e85770ede132c4548b0f11822d5459c8b2d1686171437195da8aef13f41e18d3910e618cc2bb84cb150a382c9538f0d1e8a2c7a2bbc3c31a72403c27e88a91cb615dc35e93cc8aef414404e85768d7b509c1e18b3910f248fc6854577911a4142289c43f1fa513f63a983c31d3a13f46989051013a1af227ec77b0ea60f0c74e88a91a622824828809d09963b1c37b8c152b9613f43d085132a5a2d542bb8cef152a29e49509557158d15de5bb8ac889fb1dec72d83c303de088c27e8d7d19d215dc40047538ea634c4828809d21f22232698cdfb0df21dec45987290e4e088c2608e5b25e634c403444fd89824bcc03480e709f937ee82c85192b9536de26085389b67265444c92c69b1703c46144d759abe572a698c0e706fd34768108ad88b4303942f945518f7e1f0c2d08550971f282450283c3079a01145c740398bde00e48a34105820a04045b74cf38bbe129464d4ce9876e4aac966832f2b1a0e2465fc03300212116047808b0d8e211263fc6f7222d31165928fb915b1283643389dd810e2862495c33110d114b604e93dc814717147a4409d925627745878bb7013a2aec06b852d15a6028c5db83950626035c8d7452d93ba2c3c5db809d1576035c43a83eb100e14b4a388c6b1f3233ca296c9dd161e2edc04e8abb01ae028e76391d71659027640383eb013a14b437b8d8b0146277400983c31cb64ae4128808b2cc20bc40d49527092114b65db80a315a614b458f810713ba283476391fb1659283644492ff2b9514b659c89dd161e004c1f58c4515fa12d45a586e510ea509c38440a393ba028c43a852c81470fac403809d0dee4934636832713ba004c506837f08f6303499b8033014618da506d4eb181a10fc436954893bb27741e1888918fe4f1c5069537083a0ca49364a0d911202741f58c7f278e224421f89dd078628340098047181a49a46db8dab07d527765db83eb1696297c4eb8a1f157611cc56988cf16be39a43328ae9165a0cb469089dc98ff02745a58a5f13ae287c60c83b707862b4c2398aba977b30c4012933a88e3198486e414b8b96408204ec8a9013a32fc5de876316722d2c5aa86e5284e31fc57e814b163e3b5425a8471161d052e5a58bbd0ee22a845aa87631672052c57493b31b3a2aec1008e9a82972d2c63f8afd0bf62ef404e80f514be275c50f880f0ec62ce45aa86e5278e052a04ecb55177a1d8c04e4cb7a84e38aa38ac0870e2a17d263fc76f177b0fac9ee49dd877636a419680f516ae114c1db958513ba56340c095e293bb08bc5a183eb13b90eee1dd88d798fe19fc46b43bb8776197c34092c70cfe486419794af2b4a4a9a1ddc32f10d20eec3d895932a3618b42fb92bb09910eee90c80f516ae0eec65b8bbd254e51c21ddc32f01ea2d5c00991970bee546c04394eb0a9e51c483d86c70776495a65bd21901ea423c26494f923d6019c7658ec925f932ae1d5832724d931fe6d48ba30302343432d9133002249d46d9499198fe26443154c9b8ec63d0a4c8c6231d8e572c64d94ba8c572cb43158a850c4e31fc57e8b5710fa21e415c8b5f0d36287c4eb899099370edc64d808d02524b2a64dc327076e132c64d92cd2b1a004264dc6b709e22db263fc6710c4637f2631c81d0f7d2e961dd926921e2240637b87f4907b03d4435918b0dfe183c5a48b5d0bae19c443e8409224a20f245bc4af0e1920f61df86b900ce018c8b98e0f017a195a35cc0c1061a0efc435817d116e1ae442e880723021ceca9084d10cba14bc2a6863900d2497407380c68d7316ac2dd85b90dbe01a400881e102ee1ae4073883c916f4c042dd855300d1225e44b82ed0cae196c2cf8010912f05fc5d2409381262c7c6a38f6d0b46046e96683b5205d024e1da8093165a03d45ab88b700c20934642838d112e32aa049c36712022bf42e58cbd16860ed4126809302362d5c64288970719024e57e85cb197a2d0c1268d59012610fc23b8b5698532f3c1118c29180f396c1af4bcf9cb60d825ddc0dd000e54425c7c4c30ef618b429c85350b2e46aa512c3311a4113f619384fc907b076406347f3887610e634584390fe510ee41e8c1f01e610ec2fb8725200d20f6043883c93174c4c6319310907b17dc26295d08fe71a2c1118087200d16b634c86630b5a1b5a3cfcfd90c52047c85086148ea7416476395ca8d931cc43fe87f3084205d441a46ad965a2edc7c28aba8b0719b446844d989b6336467a8a6e899f29f406b8b0684df09bcae544a18df636a2239ce6b119d11c63848879094a385a230c5cb0d5a041430343818cee21f216fc0e32b82057211ac73f05be1cea0b4c3af224d04467698875256202ae76988a508c202ac2c98169255e044411a887525d2) (q (ReplayFast.packedGroup 6 0x1fd2381c40f1f520cd4381943524322b34222872104b644bc6238dc28e07103c1ea91830f8e3ea419a87630dee2e3c394912f0402011c6e38bb728e22e941ca8ad28c1b1bec631452b8a5617a65318595915a297a295c40f062a14ac0648349074628bc7fd80e5148d14ae207852b17ea293a295cffb148e103c31f883710fa197c2f985f7094a407479986210d42292a26ec6a10db9129e064834d0402579c39886f92a450aee38190ce8437125c7e54209962a2d743348a6b13c628ac25341e38c5a38b20a9d2c71b46446c5188bc2803f03d482882bb1ed603d40f18b5d003e197c457820902a64b1c10f87310bda46b4560887d081e086c577415381ea2d740a987a106a721f411084092aa9054e07a8b5d065a21f42048152857703d47b58b5d115e078c00f865f10fa102415d8b1506a60cb40a9c81b2c52054c99884671cf90d4ea37832707560d7c0648b970dee50c215dc0f51ed62d7432f820910fa10240f1801f258e086ca37832709b9086e33f801f03025362104cf6b01ea2d7432f8d6883c703d47b581e30ec61d84457401f81ea0d4c0f1801f1ed62d720f1c0f520a2053a00fc0f520a203d432f801f06a62d2410486f916a221d443386e115b21bfc4f18a2b0c7e20dc43c887d0fa21f3c20482bb258e2c540f1881b15de0c6c2098865047a33345c885c7121a31d4147823f03fe0dd410d9393101634d215dc65f10ea03d4104887d081235a41a98b4916b6219c56c806700c61a4c26e8ac10f420c4c0c0911b080a10fca1d82bb275e11f473844dd8446137439844e3894a2452104c20901ea0fde43a8b66841303d41a98b4915b2007c32f8a2b24ee2d6c1048ac12bd24b1c58a8d69185e579c3938aa70402129411c825f23ba177c6c7885f10c6268c39e873f275e0de42c881c50a05082619a80f504122c541fb859528dd082607a8ad9062621d41a98b490dfe197c4f18a2b0c7e20dc2eb8ffb22e63f045778efb1ad214acb148153002206d422b91210d2a193499086d70db251243e18b251dc64f042b08135050e138c65e8e75178a3cbc7938b711de208240ff452b90ea03d46b48ffb15de0cd47a2872687ef4b1c34183f686a703d41a98f6b20a203d437b865f16ba22bc3b095e9258e35a4393852b094a4f047d384ef19510d4e07a860d158222ac3b0835315161bdc32f85e9162a035c5cbcb5d245617922f4c60d0ec21bdc96386831782087c2f4460d81ea18343408b67a0a222ba306c0f51582197c7b580f516ba22bc7638d7486a703d45ab83530bd303d44558b5d20a2372437b865f28de16548b982251ad23e7a2cad2c70d06107c5e082bd03020f46198840486a71bdc07a876706a61a04963868307a2087c5e088ae83c703d45ae8b151ff62bbc6ad81e286a703d43b386f72bee49dc56088af24ee03d41a987670dee57dc5ae8b150c1e32645f580111ff62bbc0c0833108ae578a1a9c0f50ece1bdcafb8b5d162a2e14592401f81ea0d4c00f80fba84a415a00fc353172e06bc07a8ac10c1a165407d8b670b4a0934966801f2b82435a07dc59506a62e5c0d783910bd2392c07d889b22824b322cacb97035e03d41a98ac10c1a0e4463585e901f64b341a980f51582183463585e907222e5c0d780fb1ec616522f4c0f506a62b043068fd3172e06bc96385ed043e17a43fe873081f703ecae0832f07113d8e07a8353158218347e98b97035e16642f487fd252d17a67b185e89fa71df40a74f6381ea1a1433f84cb115d17a65cb81af01ea0d4c560860d1ed61a4c45785e91ec516565cb808d08a650e407a83531582183463581af0cba01742b7859500d20c1c0858b56972f03d482b8b970f8e03d41a98ac1284a0e8c5458fd310ce570406392fb02ee2bbc60f918316b93f4e07a83531582183443592910f8e57dc740cd6d16b92e5e07a83531582183432f8fd32bce087c5cb92c716ba3f645ad92911d021c9a7ecc0f51d8e1e827e9c0f506a62b0430683910dee3f4c5ad88dd09962d5c318918515153f4e37b886701ea0d4c560839110d650941d1814f151657041c4838b1fa61cc47b58e809fa703d41a98ac10c1a0e44135848102ad18368288aa707422d6a1a9c39101ea3fc4803822304422e5c8288aa7115e2d6c1cd83a51b923f4c7ec8ad9151646241a985790e4e1bdc3065007a6f20d948c495e69fe303d482b80f51fe2088455383a501c62a2a7f8c1af072203d47f8835d10ce579c3fe8b569fe321ac8c495e70dee053c9be87309fb303d49798fd387220d7c1b2832704423e6656c839b154d3de62f685e718513a061c880f5066a0e8c1d0942515162a9c7408b15098617b42f3832f2b820e2424093449d03538443585d7094a03d45ae88af1d020b546544f6b81ea41027a2c18101ea2b0452692c70af21a4c0d8833103c529365268f950cb5206e07a81e315822d7483f8b5107aa278c31f883710f221f43e38ed90f9e206c96b4dc98ec2053a40dcec701ea2c540cc85e51a4212940a78731044606048f241e381ea2d7458a8efb01ea2d747638b5b20fe2c5419a8b5113c628ac31f88371f8221e443e87d1047637240f18ee3072250941d19193151508ee19e8d8883c703d458a8b5d16a241fc43c87d113c618fc41b87cf199a26144ad89191f8228ac6e4885f0b8e3e0c0f1818105d9078e5d080f516a2) (ReplayFast.packedGroup 6 0x1a0c33f8585003d18ce193920e8b0b2bbc828860f0df6207482c87bf0c664bcc5c380872701007e0be92c7054e19fc00f8b3f20a22d5c32f83f707522bbc5a4814f0b0a2a9c82c864115b219b619383ab13b919068288b5b13c628ac535831b04724ebc43c887d2482317422084430fa6104c2c88b928b0b0c2c1f692f3077e087477995651ae10fee72d8e0882fb007c59f905116b62d5c32f83f707522bbc43a89e3145629ac58a887910fa1e843e987d50812104c5c88ccd12a6258c8b98e5b19460fec380851f095e12d40be8c751afa3b8c2e1851503c2146c5a48583154e1ae463e889b061a396cb2d93288b07426c1198c5d0b22139228dc6fb22d914562c286d887f7177c2f285c71dca17721fbc3a915de0fb41fb8e6708621f1c74788b3167e399c3e3851b01e61294388820127010fb60388ac087530cc41d483ed0f621ecc0c096230cb50fb61d487c707da0a7422a95ab07fd0fb61d4887520a20fb428a87e1115d0fb61d487c710ea115c998854f0b061f141f683fb1d02225a2c1c3a920a221d442388ae87530cc42c1887520fe414458a88af10fa10245d091810c821ef43e086e1053a060499884012676308c23e8ee32bb60ea2320c54f0c8245d40084653877e32022c1c583030219044ca928f258e4b8c6b746418302219c3dd854d25c610122c1c3311da636cc2a6854f25c62e8400844a78df222cc6fd8c6487cf4b1c70b43a99a3a2b021a6c6eb16a10aee32a8e5b0a9a382215bc331112d0ab626d8107072a12f466c90f328ca2f547604071866a206c82c8d7904b2027c00d852b081e0c545fa918310fa0adc2b488c3057623ec43282ad00e2001c0f98e54855b103c43e809f145a2f5c0f9864100e1000e207887d0cee460c207887d0ad2027c15b801b0a560c5446188d111aa23ec486891f04b6096415d886500060ab4038800703e60f8c1f3844902d901c604f9183056e103c43e85690a56006c46a891f11a2243446188fb062a085c67d8c27016e05b403b81c11749000e0018071000a085c5fa8cfb0ca50cce1d98cec855b027c8c182b7081e21f42b4801b0a5619b42c141fdaafa187a04fc315081e0d3400c8dc70a56460c43e8569033607f437f8333055a230c8a188fb11d6027c1d188650f3a0f8c1f381c101522dbc0b6409f8a56103c43e91830ad20c541a6801903fa1bfc0cd82ad22860ccc40d84a716b6027c56a8865088a1af204fc315094e0ccc295840f10fa460c2b4834d003207f437f819b055a450c5b387330f8e23746e3839107522a1c06b839f16222a8c04f903b26850ea609a83671036129c5ad840f10fa460c2b48315069a00640cd852b055a2e4449783a91b8d1af63ce8a2c855b103c43e8671062a103c1a69183055a0f9c0549071038221f40cd8dc70d7a0e8c06e88e511ea2fd40b646bd862a103c1a69183055a0f9c054907110fa066c6e3881b094e2d6c58884450d7a0374473892f07533b6c1d446bd91ba460c3e381fd094e1f445a686f9272a0c54838881b16b6111456a8447081e0d3415683e70152058c0e083330192371c1c8852b026a0e7c0238aa30ef23a44b0b8b4510ca1bbc376832f13b6031c2c08cbe866707f418a840f069a21f40cd918311ba371c253852b0bb602b419987d1055a41c41f381c10c8205b447c88e901ba0e8c1ca8b4d0e422b52199c0ad0bb6066c32f8569019200641c888c311d6037409a83a3072a0e7c5888ad515460c343bc85f70be61314261832f008e0a1410f80691e0e18ec0bb9337018d07f618a840f069a21f40cd91830ad2237400c8dc71036129c295811103fa176c05686bd01ba0e8c1ca839f14462d6c59d8ad5154644247488b4506660f948198f3e8667230c47d865f02c619040b68b2f036a195c89986c706664cdc52a46bd881e21f48c18569103614ac18a88e511d623d44619109055a41c459f83e7089219040b641fd862a103c1a6887d0336460c2b480191b8e129c295886503fa0e8c0658a231676454492d41fd862a21948c181110f2a103c1a6887d033615a446e80191b8e206c253852b066a1af459d8a13167e450c1d093e3055a41c48f68e9107ce2cd405486ef0dda22f445f88fb11d6247c0fe8b6fa3b2037235ec40f10fa066c8c18569003214ac18a9109220a230c46a88fb11d6247c5dd8c270cd21af246ec40f1b8e129c5a983a3150a0e5c5698315069a206c43a887d0cbe032471885f30c5e18949e380928d7b3bec207887d23060c542ed80d110ca05b40e086bc83fb111c22481fd1a751af65168bd70d7a07f2336c40f10fa19b48c185690a560c5446e8b6e974b434c5164b97965a47645874b6f857621924edca2313b62dba5b3cf49168924563bc830d07660a1246ec6411efa07cca21481b81ea229475d42bb856e4c9c15d44a7894e532a381c3cd11b9129e4568fa90a56103c8c1887d0ad2129c37f910919f650d45db89d717ea19dc59688d511860eec48f88fb15a637e42228395145a2f3487790d30d7b01dc0b644a78e06103c444887d0cbe460c3e38fa9062a0f545fa8b3904b61df46238b2d094e17dc262881b0df21af43948ecb1d92571a40dcfa9081e21f432f83d517ea206c12d877d165a0c548c187c7094e17dc5698df902c64e0a40dcfa911120f5419a8b4328e21df462393c70e4238ec5a547218df2))))) (q (q (q (ReplayFast.packedGroup 6 0x28dc1cb8a3b074628bc1c888a514d63ccc35085951496291c8c986711abe28fa2cac6950d423e8215dc8a5003e28cc1c88595145e0e7451d88ab14ce0c9c037806d00d6013c04b804b01360134846865f0cca19c45278a47229e494491f8a5b0dba1a5415d459594d6165451d822d003e28cc06086b9087e272499289808b2b29ac2ca8a3f088a007c51980c1045a1ae604b809b203a30f436f84a5149619c49628a468b2b007c51980c1148601bc036806b009e012c0268e272966494435c8a4689bb209c75343ed865e3baa00fc01f0617292c04cc3ed012e026c26e401f8b2a298c04c83a5145e0e6c51d83a1146e0e4400f8259244504964378ff681331e84517806b00da0134037804b009e007c6818099012a16545318263047228ec7ea82010f620c2c06481250756517a092c3ed00d601b4026806f0096013c00f8d030b2a298c5258099012a098c3ce87390f4228bc71a8a4f061626044048a5b04b228dc09280d7094e291a3d8c06b00da0134037804b009e007c6818099012a297c4558a6704c608e451d822f0f620eac51b8071147e0cb422993468f631e84517806b00da0134037804b009e007c6818099012a297c4558a6704c608e451d822f012e1e8c51f8071146e0c9cae2838a8f470cb496e47a180d601b4026806f0096013c00f8d030132025452f88ab14ce098c11c8a3b045e0ed43d08a4b249e464c51b8071147d1e861f68c3d00d601b4026806f0096013c00f8d03013202541f682630f3a1ce411c8a3b045e10fc445935514960ed46b2838c8f3b0fb467f83ed00d601b4026806f0096013c00f8d03111e10fc04c809504c608e451d822f14961e745239355145e01ac036804d00de012c027801f1a06026404a859514c6098c11c8a3b045e025c185814501ae03f451b8327071d1e76035806d009a01bc025804f003e340c04c809507da098c11c8a3b1496223434a888f087e08bc4448259012e3db4517814501fa0e3c196832720b228fa3b4c32708664fea15fc0fd057d0fb63d08a67106e199484641ef8d36227a00fc79d146e0134037804f00da012c035801f27a209642ca8a6314be07bc92893b314ce08a41f641ef94be1e7451b81ef0ed21fbc5338071066228fa3b4ca5f0ed23e7c1008fd48f432284535479d9cb607ba3b4c1ef0bd20e841cd8a37064e28ea0f7ca5f03de08b64558a6683df0134027806b00da01bc025822d24a207bc100801f1b3a4f42116ca5f045a07bc37b82010ed23f520f7c04d00de013c036804b00d6007c9e881ef146e1e7453393b314a6297c37b876117823e7c65084a50f8e007c0f78a370f3a299c3d08a430986291c2958a3f10f2197c3348a4f02f229323d0c0950136143a3cec1ef146e16545318a5f07db0e84026806f009e01b4025806b0f4649441088fd48617025404b83a5028d07be026804f00d601b4037804b03de494400f87a114ce1e749e88cfb08120d7406483ec83df1e740648095012e1bdc18581ef0722297c5e0814701da28ba1f6c095012e0e441f647a18f421e740648095012e051c517843307820d723d0c39118cd1e763ce919514cd1e7600f8363081221ec3e381111f3e297a1fbc11110f1007e807801e84bb041c0a2401f94be007c12e8f9d14a5097651b83f719ca08bc1088099012a09741d0822d915a298a00fc6fb04b227e400f822d0592318c52f460d8fba183200fc25913f228dc1fb801f13c2297a00fc7250d7a299c37d82590f4203d400f892b0f391e8637d87bf0f8620bc72b479d84b628fa3b4c39b074228ec6c68a368d7b22ac52f46b9896a40721fbc3f70d7a298a1fbc6b907ee0e941cd83a1145e28ec51b871381c650b235ec8a90d730fdc18586b9074a0e6c1d08a2f147628dc1938de314ce3ccc84686950cbe19943388a4f148e52cc5be46b994c61da452f43f781320254131822f14be1bec04a809b103a1dac844875e87db051c1e08a2e87531bec3af932b07150c2e3b08a5e82fb2d74a278dcc803f0ea41fb801f02fa0c2c43386f9167e0fb4577807115823824043854d2a8a19062fb84a517f50fb61f6905106161be459f86fb029e1b840be83a915de2c540388ac1077e2d5c18686411606011c71c8bca8c830ea4577817d06162c5403886e115820efc43a864120fe3b8caed464187522bbc8288b5b06161be459f8b1500e22b0437d814f10ce05f41fb887516ae41fc41e869526421b5c2d5930087db414418586f9167e1bec0a7817d07ee007c1d48aef10ea0f2c1f68b150c822c0c0608ffb158119063708bcb040201c456085d981c64de21f6d05101ca17dc66b85f3211e53e426486250cfa15cc45791a5252d0c2e1d48aef1fee0fb20bec87520a222bc1d48aef20b2403c0be83f7003e0ea457780711582396c18585d90a9a01a4979817706be12340d945d99cb619f48c0928d0f821be464f8a1909064e02185c01f0752546c2a680e700d105f682883a915de2d240388ac1029e0fdc00f8875054e019c18592f302fa2c542c285d9019202f432b86950c82208c42e85ab20fe1b5a320cb1526422c9483f8d108bb30ea45778b3f0dc62a9c0388ac1270252d41008ad90e1a0c6c2ec86408b0b1be4389417d80ce2a9c57792f31cb632ac9f38ad915160c6c11c8c45010e17dc03385f32702188411184c8803f0fdc1d48b5702fa) (ReplayFast.packedGroup 6 0xa4017850d0b56142c252802d0916027c40d89f30a0e197c43c87072622073c4f792c513ed141e03686b9144600ac2f785f70c4a032498989ee89173f5c5138003142e201c40e888d14361b3c6df409f8d72288c016802910ba0be423f830d13e6098c1d0874313ed01fe5018003142e00a401786f70ec21c9c252807f1aae027c2d58506813f01b40018a170ec23e7c664809f10ba2374186848b00d208940f4ce5b0aa501fe03f806d0006285c37b87611f3e332404f85ed13ee07a485445ed840201b40e789f3043e01a40f4c1e90bd9027e0018a1700da3e7c1008cc91fae289c97992e313ee027c4ff45ed81d202140d941cf8d7222fc511407f80da000c50b86f70ec21c9c2f685e7039e3e7c10088a514562374963807f141d073e03686b914460e4461489f707420e8c4f981cf13dd01fe34d8003142e01fc448879d13e610fc5058c7f1f1a1ec246ec6b9144608040018a170ec21bdcaf4821f13ee27cc45fc3a100fd225e0368a0b0006285c37b87651c8120de25287610e5901fe016802904c101b60368897142501b650386b9144623744f7807f13e620dc5158003142e00b4014802b17b622fc50188e513f60e741be880506f2050c4ff89f70622032403648e589de1dcc1d9933716f1225e03f89f3140e000c50b889717b60ecc49f48dd940e000c50b807f13e62f6c1e48a03117e284c1e5893f112d22fe014802f1ff1225e0158837145600b44fd837d13fe01fc4f988971c4e1ec20e7c003142e1bdc3b686b9144600844fd839713ee08847ef40218dee1db41268021039e463c6ab489780fe27cc41b8a2b0d72288c016802b06fa0e5c4ff8e2713ed211e6f18d57261d01fe5038bdb106e28ac35c8a230006285c423839b074a0e844fd89ef13ee3f6c4e4807f141d211e12c8a07108e27ec44b89f7117e27bc8cf89ff106e096c51548bf805200ac8664897908e27ec014802d04c208045038003142e00ac1d58769144e225c5078fdb13de050c06491ef06c9225e50385c50cd247642048bad06c9211e014802d04c220dc515802b06fa12f41bc89f7062208044ff841d005200ac1b190fb1079206e0018a170eda287a0c1c76f1d72060a3a1c3a50736206a001c02d005e000c62e8a128007287c00189f7005a00a444d89f3117e1d0c50188470402088c44b88dd0982396c03485530722098246ec8a5145600bc4f08c0b1435225e00189f70e86280c01792f3090e1fc42dd91f310ba1b8468a48478e86280c00189f7112e211a45fc01f0dfe1ae450f88ab144e2294515802d132e1ddc6e48a03141e1a6c33288711b8221e443e8f5d0572450a423c00313ee1d0c50188bf0982396c9fe835d13f60e4442348bf8e5a1cc443387fd01ce0d8a3a1c8a5145600b4014802f0a161d0c25289e11435226e1df830b077e1de4110830d050a4bcc21887f117821cc49bc84c101c6011a44bd2f30fe23a0a423c02d00564ad48ab483d8192050c4f74003800628ac41bc8a5143d000e35c8a23106e0e5c4fd83910d7a282c1d189ef232627fc0019084906f00b40178c5d1426287c4558a27000627fc3a18805065a315450d481b93de27244fd47b1900a27da3d0d023043e1a2a3cfc01f0cca38ac43e86430c8a0ae42ae818f22851af635e8a0f0f3b172c85c46bd805600bc07a8a3914551ae64568a1e8bd30c74af8452b803e3ed4086850911221e0c1b790c485b705dc06342bb864e0eb498f94eb06bd08b60dc936a813719e478f4099803e005c8268040812f007c00b80291725007e00f85e8812b0cc41ff401f803e297a025c4ef0f3d007e4528a6b003e08bc0258a3b0576025c04d8f330d2a1a6c52786df0cbe32e45d18a3e809f18842618eb6803f026400f8a43012a026c843801f1e661a5404d80970dbe197c525901d094a013c5238661149e07f432b404f94960aec04a80970c2a18942fb8d51145d007e52f822d003e28cc12e8a2f0576025404b95c5003e28cc12e8a2f012e026c36e86df009e1a543388a4b05b6291a12ec30d04b90c2e11082bf9cb60d7212ec3cb1ee101be07e878e80db1074912406b82ea01a2027c04b14760aec04a809704b9012e185801f14660ecc0258a370576025404b86bd14ce14ac51f8c3123260afa026c5a32599012e00f8a33012a01bc036806b009e012c04d804d075a0c9c35c80c11486143c252879d24a21ec4523912701e217dc20484330cbe21f4533479d803e28cc35c82212aaa04643b48409148e477453346b9803e28cc15d8095012e28bc3d08a2f066a0d9c15d809500d6025c02586b914861e743d885fb028e051406f80a7250e045235cca2f064e007c51983ad06ce0aec04a806f00da01ac02780970096013427d88370d72340c41e8a4b028e0514053881a8d73007c519824d264a4c7c0ec86b9259e297a41ec3350576007c04a806d009e025c02586e3028e037c06488e511d60d84488894d04021c3425c800b09c2090c62e4837945e0aec04a8097028e0514066830b103701ac036804d00de012c027801f146603f498f8d03066a0d9c4f3899f0bf604545ff88ef11e608bc4858fed12ae3174272800b0926085438647b1812a026c25a850e8f43294c6a88c7a8f3b28bc15d801f1466025404b89812b8a4c7a35cc01f14660044966931485770aec52f459584421da215dc22d0576)) (q (ReplayFast.packedGroup 6 0x514a4d4c00318e90f5e00f800307ad267e00f91a09337007c5304529803e000c29445038006140a4cbc0031a1d216e00f800310b5265600f800325b5260600f8003272525b6001915092af000c00f916a92a3000c00f8f92929b007c96b4947803e4b5249fc003003e48da488c0032559237600f800322ed2356001801f1e29234e0018f7c91a3007c6b948cf803e000c89f48c58006456a461c003003e266a45fc003003e26a245ec0031b9522e600f8d54913b000c7f4489780063e0a41ec01f00063d0241bc003003e3f0a40dc01f00063f1a402c003003e41ba3d8c003003e349a3cec01f00063cfa3a1c003003e409a383c0031a0912ae001801f09551afe00190668d7b000c00f8f288d73000c00f9016801b000c00646a9800622f21b9c00306e5196600188b88c0f000c5c645ed8006007c5b545e98006007c6bf4561803e000c6e845578006007c46245538006007c469407d8006007c03e452f803e230a283c01f11a9015e00f80568933007c468448b803e2e42217c01f19990f9600f8d0687c7007c00188ce8753007c5d74333803e2dc203ac07510f10b1e2e586ab1a350b168048aea858351145a442498f0a14ba0c7c7730df60b02099c88d1c6639bc5bb8ae08157396c015402983d6047c0ad4005800a18a401483c101c6027e25b815a80e7007c001831b16ee3b442228f4b22f246fc2c98f2900fa02cc057891f10ca37e41f482ab200100a60718e5b078212241af4005805222840148005026a2294099402d883a3252014c073005225b4217802e8053007c0018073005a00a406083c1026a13ec04f80ab0492063c7b28d0b1bde0b1c8bc82fd058a2c4c3508cff0cee19d4407916b1a0a459a162c01f000645e46f791f50a12170c61686f30dd623146bf8959058a22e2163cf650413218c3508c3d06de181a0e7c01f00060c7c18e8861180632443d6418f831e073c18d82090812107443e8aec849313ec124840925e610742a682c7031e21f40e7831b15d90b1e32f95750636111476883e50d2a058c32c424984922c140c786a1193a2244aba843f1139092627d824904120b1c0648c06858f3d942848def185a170c27d85e30aca0b1c18d95750752146419943a98f061a545d14333803e000c18f831d1afe2dac2f48945095e5902163c01f000614246f78c2d0b8645e48fa821b1ba223145b5894712b212ec7f686e3058b043486842498cbe063c104c357039f007c0019179237e3eec6e88d7f16d6251c47881cf13862a5c5918cef041217247f481131e0908262ef916f0436159c25d41cf803e000c8bc91bf1f7637444a391f5138a170c6168d170d4212642b0852b0975063e5828b131bde1a8403f40ab915600b404f813509f6500c05593b90896113458f93c7161e1424337867314b902ae45583c10156032435f40ab8bc22c3a04fc13509f6410400f8b25162a278c83f8b5d1a2e21f471295d7109a0ae42b38b911e4e258c28a4073805a04d40398005013e2ccc4558208813f04d445580031c163c3446088910f06113403f8b3116462c4c86c8c351e9a29240c68d0480ff000c3c18dc12251001631780f1000a00ba039c02d018213ec0398f0d078204d47058db5086601fc19490fb18560324076809f031e197c055418f910e307c4488c9f194d02ae2f09145160d027e8968f7e80ff007c0018e0b1e1a54244f18aa7166644b458a8b2515de155c4da86a912a101ce1e0886b01e2396c61588ae80db0f8c1f4818f037d00be72d93e6805b427c016865f1b2a3b9a016d09f15ae21f42048e5b005900a672d83c1005600a41cd8409086610bc56b802f12da2fd4565402f80520e6c2198ad708123b9c43e40299cb600a4016c3c10057038c1af4029805203042198aa50812474a014c62f01e24f9c002d31d25e5000e35c8a23000a00a4016800313f60e6c1ce89f3018227ba001c02d00520e4400286b914463f5c5138003142e0c9c01589ef074a27cc1f68ea7049a0aec509808d09da10241d48cfb143500ae016832700da0014015802f114e04640b48a0b058e25b450785cb0c1100b60148391000a1ae45118003142e27dc1d08397074627cc4fd89ef0ee6010c1f6824d049100a635e8029000a225c5058fd7144e1ae45118003142e02ac28d8a1e8053007c0368003142e001435e8a0b1aa61a5444b84ef1fae289c0168029132e38ac50780f5264228ac43c887b111a22446e086750812201c16289f3217a09846c789f70402468477992a2800b1ae4511807f00da027c4fb8f3913e6287c7eb8a27000a0e441d2839b13de27ec19381191e0608043fe8e671426367450d4005803e280c03f806d013e27dc79c89f30f8e3f5c5138073005a00a4002802b132e09841318201055e0bec491890b0432073c4fd837910c233f46738b90839f01b404f89f7005200ac1d58119107a517a04fcfd7144e000c50b81cf13e6027c50f81cf13e60c340018a170eda0cd403f86b914460e5c1d189fb13de0084b158332839f073c4f786b914460e8450f807f1fae289c0368003142e00b4014807113fe098c85e880505f233243fe8453076a4b8c0f68490839f1ae45118a03143e000c50b802d005e4c441008211142641cc37b8836813f01c44ff8589100901fe50f807f1406284c04f88a51455027e35c8a2300da3f5c51386bd1416) (q (ReplayFast.packedGroup 6 0x189c2eb90510f02132c76383590df6572c30987910f0f22b477047819bc21e1c82885d71f5e1a6c45683cd1a721e02313c8ad25661c0c31387910bae1e02185c30b1b0a13049794baf9d8e22cc5d7947f193526461db88a313223052676c4130f3933a60bd840099cf40e44b64c7b962623046ee4c4d899648647db4c4992ae10ba5d1cc490ac23fd25afc4b90e1928de19694e30f451c0e4568703146d2d6e63d9158943703d437d882d0eae1d54276915511770bac128486f8ec65a2a3c8c8ad03091d4e06880d90a5510a682e87c0857b158452342b78d421a5c82880f51f5d09b6a8988b880c3018413688830fca2e043f580f3099217da14cc3c11d3d09b60308e5b00c210cc4438689114203ac3a988a911564f9c704808728f650b4100815d21f254da0aecb5b16062d245458aa715b208e4988414f810e30aa075c433065209b40a789cd0d160a6c975842908fa03ac615414f86521f945c087eb1e0603cc704847d23b6327c7174061915622840308299029e108c13682b70cbe1a2c15389d715fa2a145a190f9165a05747ae8b5f21d2340440a837a856f22ac14c814f08462aec13689cd19a642643e38189165a388457e8b4321f22ce47ae8c73248e2f2425284a90416084c2fb842f0932032430388d30632286a136c68119a605e415b414f91562aec45588a900c20a640a78b5313ae2bf45428b4321f22ba45968c1120660e8c6808f5d062a1e7415392d10d1609b459c414f8532018402388a911561a040a7909919a6221c0c487c716a62ba455d8e21062a2bf45428b43167239a481983a3215e491c9688561096610ba0a7c88500b2300424184370812228445488ab029e153494782bd0f22353c8b190592816517443788ba8f2310d4243848324750a66450904080c322ac0148061163d09e60e28a1684db22a445582bd21321e44204843708f6120c60084c5213a080413685f70192039486b838d112a0d3a0aecb2d1c662d5a014c8a10c4a2e8c0ae8ce704f21a2c3448681053200a4a074299853615420aec625174605744e684230d160a6c19880e5096e0ffc240847d02b50576312815d15d109e65d188a1110e17cc4e6840908f6120c0648029205e416494540298b42339c13c868b0d1203941e58029096e154414c8011189a1862673c6f901ca3804400415da3fe0f2c02180e5096e057208bc0ef022d09e634082792b26334c2a68c0099b3354c27786bb2089335e219812b110d0af637c87e51fca1c9c2628c01216e154484c82bd0d153336430831706321c3400695d49967130c40041178796045a12bc2570b36208c3df4ca78a0e249a651c8f10bd114de27685b90a6d0dde02183b92b820dda363d1330d8d325634d86951e1e2c1c53e8f6d15950e4e108831307260d1a648d051115a30c42bb826e97ff2ffc6ec4c7f93ce10ba2bdc3c31d3a22b4454877d044257fc0239501050a536c1838d8518fe403c2bd4c8793f2385263ac3292321319e047808b0d8d318e0e58186988f17a45f68242988b218c1b84c2fa0ee13147044c2387322e6a601cc0127612ffe7018dc497fb2f642f44bfb8b464a7a5edc057129d2f5e20382eb2bc52f36197933722b114d626185350a72165c27c4b8d971a15125e0c95b085d2e463bf8b908f431dfc815804f183e1e82360c6c124c92eee0338ee8975f22cc8a54169864e05a23a2c74526f52eb604385f2974b023c04595ac9747220cab38b80830b061458f4ba1811e0944b1d4b93a3ee17da5c8c8830f412e364ae85ec878b03c41e28221179d0f1e70d83cd140a011c1e395012bf92e2637c87bc84eb130c2be857504ea408a085c06302160b0c5e043c784422ff41e38d850bd62f3a5bec0f1075e18946144b799b324ff25b8c2210efe408a5b7cc991aae49340084b6b81de06ca0edc1db19652d9e72d8bc696230ca419391c4949b06045264a6b8a5a2d4a533c80718d60faa233c32d08ce0042106c20d082a2762531c9e3139e20244e94a61a4062cd20cfd321033e4402233c4672bc5297e5a68ab9072e2b4252ec7cb046d19f60bf867d26a60cc422b911a94a72cfc9208b488cfb297419881dd03b6368c529867c94bb0234b4281dd1761296e5ac8cfb1675294e0bf8401223615346748068949f14645d84a4b8302196a524c8791af2291e3e887cf085d290e59093b70d2e03d4597464b8c96191c4698667093128fe7888aa320c62b5245ec8610736281c45e8e6d0bd10dc61b88608947719942e589b500fd28de5c784fc9467327c3df4a2f8cb217a2354c6a911f51cae3958b0a945b098413182af0a0527ee32286431da227ea295c607085d0dee2b0842e855b041c1cc837a8007000c295401f803e0ab2515c01f2285289e00f8f269447000c00f9292943f000c00f8f309437007c0018fcc820b000c00f810482cf007c0b344738006007c23944ad803e000c2564a178006007c6434a13803e000c79b49b98006007c4dc4945800625124bbc01f000625da206c003003e10324b5c01f12d5283e00f80032029282e001801f1aed281e001801f1805280e001801f171109c6001801f04e127fe001801f227927ee00f8e88846f007c11b41d1803e07424fbc01f2a6527ce001801f1a9108f600f823c851b007c14649ef803e4e823dbc01f0f6d279e0018cf893b7007c7ba49c5803e) (ReplayFast.packedGroup 6 0x2b8420e84530802250670e958e904b09e41938391138e48fc6bc9107165639a47488b290cd71b8c8e88a1284f30e447d78b2f15660e841cb83a3153229f43358acb156609e41bbc62f06ed09e6565882515ea2b2c0388ae123262c5c59688a516663c3461e90331be61e0c13c48498e160d0443d466b9f5e2cbc1d18a7d072e2b2c1c8866b2326207a412cb290b12207e0388ae08cd72c1c43a88c10cd51f9e5968759914a2cca335cb1710fa0d0c68844eda39a17a2069c0d3063a0dd2267c199133d12ee3bf9664894f158c2454265960e44244e39111069e0d1c67d887d10f603244318313062e2cac32f8569165a2b2c21786070e1a09942498b170c0a1a54786881f260509963869205094a46dc57a412d8bae0cec1a28c7100e22b8477d85d7138e21e47e0812d0bc217948b485c70ace467c24c8a7d1296099425d4485959612140388ae10bae3b0c2538877025a467c2678d89069504b677d89c7162e04b49bf8f611a22126419e8865043612ae3778658894f175c74944858bae105474943e796520c4c0c58faf165e2ccc189917925063bec2eb89c707ce08fc24285ed0cd63f042554485a0662cca1f3c9c71f5e2cbc599831322f24a0c77d84bd0b1e175c2b085ed0aa610bc33588f31ec221e47e085671b5a044a166cb2701ea2cfa134c5e329f6036a133c4510aa625020d5c3cb01c2055a042c7650dee319426187c71942390467c80850fca420c0748d2304ce10fc0d5882d144a1f9c4e842678eca1bdc63280850fba1f94940862d115e1d9437b8c65010a4a0431684a719f22e6441687592d024b845278eee810b289467c84c31b0a1d9437b8c651ac2021495e8d231a420cbcb3a41ab8cbe1a0c60b40858eca1bdc6328cf90ffa341c94084c30fde33243178e411ac232843e3886917d612141978d0f09da0b3409780e9010a0f9c691865f0356099c41286c503be10fc60b426785d2099c1348491087e229460b448599f21d942618ca10dee3194671848510923a32687cd5725c1341e0d691891a45052634a8f0d258e052267ccd070eca1bdc6328cf90fba1ff43f792810c5e39043e384c31eae396c07985f70cbe46240d2835f0722229446c887915ae2c8c544810715ae2d747a58aec9a0f1d9437b84c31a420c9c7ab4d059aae0ba267cccf91cb62e643b284c31ac21bdc63292bd199d33e63b286f709863d5a39cc3bf0e7133ce40e885c996717bc2f984bf01d201a264dceff1f76285a648c29d002131b62278a17128640c44828f24989b3bfc03f4c398f8e1ff443c8e2b16fe03bc0f6865f236a2b2a60ac30d0ad60fea084c6e502112ebe9c582bc8f371994715879b016128de3718c5d046a311a507c8a515a51c0e316870293230f340f1497d89521c2235fcdc10dae21e443e86bf0ac62532459c62f196521ce54c80f5154d215e2b38a2a8cd7215c3358669137e122a42bc9c7160e19e42454265938e2c1c7d78b2f01ae099459383a310be218c2e385c91f4a398c1a58415165a215c2588873141e1de454c48738402271c25284b10e62126402b87c70fba19644af8b2b03e61e9c3d5858d2361215e58380d710ea23042f24265896a178c6d2867b1445005e00b801b04c91dbe1d28f908e73396c95c46ad844a408a31bc31321e918ae42b84908763285c10682390761189e4be8a9c8c27087c81142d38cea0b4a2bdd109085d15de39c8df08a272ae406b8a8289e758f427944fd81c62862223c21121650ec6281826284df39d46168ef1238d00b645188ad005900de44880371119027634d88910f0640cc32281c1142d00de3c186430c8a07042c68a16805b00b401b8791076209bc223809d20a2227c55d8ffb1ad6572a04ed0510ce22aec58f809d07ee2234403867110f221f47fd87c70812572c63b832d076e30c43d1829d0802094c6f08024888f414401b843f2a9109be27e802d0ce241441d8844704de0edc51b44fd805a175c8288037076219c422383b70a2613f46268c911f5e03f48fd8b1e8a2700b42eb8037076219c422383b710e618dc82c95cb0997570497d44478b12525a02dcafd00b62d0a1d8c037163e00b48289549087e45ec612409d95fa34945a14037805a41442eb8671013a0cd41d8803709963ebc34d851322163844ae5857b15fa2d0c8198891088e112436c8f810ac2275c5db8b3903ca10bc3ea8cde8a27132c1d883270aee18ac636878d0e2e21a201bc02d006e02747d9900f132214b401690510bae144c447409d813a00b43138613233e3082313c02d0ce226441fb86fb1b52525a309c5d709963ebc238cabb1f0a2a1204ec02d002630e42eb84cb0d5900b645685d7013a11c40168faf0c2614b47638dd48c27132c37b8bae805b414434d85c508e219c430991d70bbe032425288ad20a22234403889f2a6e1be445987270e5e1efc3be89f9078600b2309c4710b8a19c471587c719e50636054818d02d511c63098faf013a22b42384613a0a2175c7638613115a189c296956c8c4f403c26546138bae3b1cae58ffb24fd0d6647b85ec813b0d6404e88ad0bae132c7d785771576004c2e2867119862a1204ec6130c4e1dbc1ac90510bae1e44456809d0aee1bec1378ec7182a13b444688070eae455414e8250982b1bec3c0cd3d0ea9189e1ac85d7115a13f204ec6710139184e456818286b3)))) (q (q (ReplayFast.packedGroup 6 0x2bd47d78b2f138e0c7c0e7880721d609b459441f795321e540158133162e07dc174831d04ce2184104831b0bb22ccc570822308b231d436982a109b22114594426782662c5c4da802b05a60d9c4e382fd0d862b843698a7d1d7a3ac468d8b9f09ae43d478782668da710741948875078252cc1af8b071182032468846c3936a35e40ab89f2863b0b4c0998b17138e218c70585cd0b9e279c1b9831d29662b846bc8157085d0c760158367162e29f47588b9f007643d482590470bd90ba61b38133063a08c437981ff06f2219414786d283ef2a64015836702662c5c19a82010bb21b0c11881f706f2219417486d39d62382ca598ae08d8709dc37f89c70d8608644f3890884ef1f4413b45d986ce3ebc597831106362b8420e90fb06c629f475885d88d87080401582d3138e0bf47a48b290b5e1f1c7cf8b2c8b5f26d443c887b0cee0ad44f942e982662c5c64e87e682af1f4482f41339e262cc4596815718e20d9c19a88a516660ba42d786f70ec2338c40388290eb648c409945af866a31c47898b3105d22cb4594889b1b7a2a62174ce6b05a61e544e38b2707ee33ec6ce8677056a10bc4cf895716ed055e5968f13166220fc59986c305a61e540ab84d118e2271c6058b2909de20a41748e5b15ea2c9c76283f70b5e33ec6ce88c10cee0efc15a8a99085e081c6a446c389a21b0c2778b2918161f9a361cb2d0d862ca42688c0b0eb11b0e2788a5115ea31c43ca8faf165e49743a68a9900920e6c36183c101c640b2361cfaf09a23c4c598925d1cb629f401d90730a1a129436180c703ae3eac2fb81390cbe0fda361ca7d1f5e2cc492e8335138e03240438c931f56230436986c30d7e2cca3a6ce5b077e37dc63145af966248fc593415789a231c46b084ef0ea21d3472d8af502ae16bc54c83bf2572318e59386e518c648fc5984c639cb610cc615835d010e08045e58b068b5f31c41b3825904a1055e7d78b2f15ea396c11782cf04960bac1788a9900920e6c63a8ae106363c2c1bc844301fa16bc53e83c101c6055c06381ed18c516be988876f00760abc28685af0a053586594822f09a2534a6aac3ab09e2093c9918033259531c66a88795159635541268f131662051c6388dab07ed35565948d51045e2cb4438875885f30be45934d5195960eac19393370715353e5229303053a06e26a4cfaf165e271c3728ed522be12942548ab30c0e4b1418f8a7d10ca03fc05693129a7b2cac4ab888c8ab70b842ad4d3b987a2c5a69cc9c711221a9c3528d791a4f441c5094d1d863611140158ed10d4e34568bc89949a1f4dc430a46b3845e1aca309c77f0c25341e1968cf9aafa101a60bc94308a11546908855097830bd40ee85a700212df67a591b901fe0cca4e8c31322f124c69c486eb23a236f49098e3b0392285a483c88f0ab70b642ad406b853a0a6c0bd80110a9601aa3d4c29d05363ebc59781b525060044565854b00d653622c5c4d3112d156e3d387a90de2156c2c58bc10a85210622a8840904b2c5c5658a7d1d62397a3a5c17508011c0615985028da31f4c24545d981924c4a271c0f726750c2e1df830a85f3226c54c42d190ea271c46086be84f33034abe8b7a84c3051c193826110be382c9278121139208bc6f18c61087e2ccc44886950c3e4c6c268873f165109860a38b0704c2051c8f78b0684c3098453685e084c331c40a3c3ab064e3ebc781814714fa138c9f38d8b16fa2de4204862f098a437c43e4147828e4bcc65541479f5e2cbc0158a9904f22bd401d8147040209841178cc507022ccc77e82d1026a0eac4e385550bb20be443e865f098a0c9c2fb80c913150be617c833508120ac40e5899f0916160473485ec8bb3019c1134381920e0e020a3c03b1f5e2cbc01583ab064e271c1ae8c8128be4ff42048ae10192155443d887d2626051c3e380fd0daa1b446308fa316661294448888d087e401479e83d70e5e2c9a13cc0870c661024979887d097e22c20e5c3ab064e4b3424881a9039a4b2a015c27907223ebc59781cb15320e941cd8a7d159600ac2718b07165a1764452919316663c341fc8b168bb300ac593827903963ebc5978a99074a0e6c56584e3160e0e4443a88c123de209425a8af510f21c0425787d302221f545968a7d138e2b846bc842f135235f4705851b2445138e53e835381e252d2015cfaf165e072c54c83a514fa09e4015840925e6477458380f1098a1d2a015c2791f5e2cbc0e58a9907362b2c19383a514fa0e4401541cb9f5e09e41c88b2f10ea072c58388c112622c9c110835315960e7453e85d910fa21e420487c72722138c397435384f224c459381cb10ea23041a94931839621d44608879165a1f4c3ea8faf03962c1c5978cf7165621d446082790722271c43e8409104a1c0425a8af5018229f41ce8acb1d2222945948b331102474477f8ba32bba284a412c5df0bca0324a4885dc83973ebc13c8b2f03962b2c1ce8a7d01e22cb4412887d0812396ca264825a9662b8432f936f162e32743ac41cb965a072c13c914f164e274457a8391064e48fc5958e9116521b8c67e836704b20cd44e381352966449c1d38ae1081224c46bc887b0faa14ba0e5c39104f2453c5938327114a2ccc4128ae1083a114cac78b7b039606a24e8c2791f5e2cbc0608a7d073a2b2c193914f164e2cb44528b33104a) (ReplayFast.packedGroup 6 0x2ca418f807115c20ec459986fb165a20743e387bd090a1efc3d4806b002a21dc33884191ce61e544e384990a0e122c5158bed1286135c2f68743132a160462590ef087e113c52881e104ca077c108820b01fa091425e44d782662acc7898b31005604b4594831f00e22b8437d83b1165a20743de8b330f063c3428d92611532129e1088fce890b10640968b29063e04cc5598f13166200ac0388ae107622cb440e8e7316661bec4e38eff10f221f47dd87c7057210243de87bf091617b4035933b13a22b2a20cc12d16523c4c5988b2d103a1bec2aa86751fc621e459387c70ec21ef493e87548763116470f431f8fce3c4c59881331566207c59688890d8a3c4c1d881b50d2a2cc40998ab3138e0c7c59583e787c6223218fc3e7025a2ca43b086f7076207740eb81330fba0c7c40e851b0f7a51fc930868f0e610f9e1d881dd036a023434a8faf1e262cc4015813315662cbc4e38b2700e22b841f393b304222cac41f8b331fc622447e791091ce6141c4a1844f13b2102414c43e795321f9c0998ab31e262cc40388ae1164e0ec40ee81b5011a1a540968b29138e3f8c8848e73085e34f4596830d0eda15ac971829887631a5441f8b330d9616041d88b27025a2ca47898b3102662acc4e38891111a0b8403891091fc639cc5708507091626342f68e6b1596162454c93b3102d0ec641f86cb0b4e0f9c0968b2909e20ec21f3c83f0d890ec66718b2c863b1bec1268bb5259a0b461978d5885330cc4200829907fd07f639e87410dda13920c5c6e31796084425a818b007a0e8caac8cd51445062e3718bcb0416084c66084b50a1e142c2b184d510b61d4c3398a230bc504b67a981331566207c01581331566271c41f8b331ce640cc0968b271fc64424509848b0d4e39ac8f3896311222b2c21f81c5065a1b742d98df3162e467c53e81450a0200ec62e8da7153104b641f8b3320660f540c586a7025a2b2c1968c551656484c43881cd85ba285a096c83f1666062c3538faf165a04b458381cd03fa2bd48198133156639cc1ea802b165e271c0d485ed05a2223c21f831d15321de418f8b2b05a642b4245431f8df21f744f084c5066215440ba90c0863b17b411c820d07621d042458501007619d417cc7070dbd0b96394885d061a0892168c13315660c4c7d78b2f100e222c40493af16562a6437c87dd061a1de413cd2430f79062e0968b07165a20fc0e681fd15ea2ccc8198133156639cc01589c71c7622343c18f5b1656201c37c87dd1b521efc3de8acb0f520c4c2f6818b091507f65998777098627848128b2b1e1a38ea0e6c83f1666197c0fe86a50d4e04b45838b2d005604cc55989c71ce621e443e87c7082a284c59381cd15960c4c0d485ed0aa61584485848b1206291c2b1856716561be49ca8af50a1e49147928fa3027a04ec1a584bd03e2085a0e6c12d160e20fc599865f03fa1a9c0998ab31ce61a944e3887d082a284c59384091e1a1a5459683d508a60cb47b68c55165624c454c958f22a607344f241fd907e2ccc1ea8133156607f444882678f06326a0fecb331cd6271c6e0887910fa40cc3c186d7082a129c2f641f78666279c98c9046825b04cc559802b0ce22cb4399887910fa105445283e703ee04b456541f780561ccc0998ab307ce12120e7c0ff12a106a62258d2a828f0ae449a896112f610640298199032a09843eb4133965a073c5948147159604cc59588a5166639ac819827915c20ca420e81a9230227d43dc8b94835322945998f131662051c5658e6b039e2ca4819827915c20b4420e81f702662cac0d486f903fa0b9414d82e9010e2c1c460826710f90ba620e832906c60d7c1df822685cb45943e081751ccd07f63dd859f0b3a07f48b242d182662cac4208c7516f60a6614e817b14a109e60e78b291e262cc47d78b2f028e2b2c4e38d792ac2349c17c426799de0ae419489c7172a31543708b272b9222045098561033206544b082618bca12d428a41f79666073c5948f13166200ac0a38acb066a2c5c7868cff193a0b4457094b314fa15dc41241cf965a22940998b2b0df61ccc7898b31028e2b2c5998d1d03532e545704147965a06a441f8b3306ce3c4c598813316560cd47d78e91028e098416886951e1a146c6a8863d1aaa18520d4c32707560d9c7898b31066a271c59481cf162e3cac5998f0d1a763ff416886bf0f0610fc0a38b2d0cea226c59383d715c2285c20e86d3036a06a463e41cf8fce2cb41b38d5116523c4c59881cf087e114c22d8ae11a722c9c44d8252839f3c4c5988b2920660d9c6a889c7139209e45708d791cd2349c593889b028e094c583808f05ca47bc0e540a7814e0dca099c133162e1e5419a89c7039e2c9c7898b3100560fdc67d8d9d04ee0b4c46086770812080414c899f1de63ac4565831b05fa0de40f881f6839f1f9c0e78acb02660cd47878f1316620b448a78146839f3d4c0998b17138e00ac16981cf077e389c1108ae106360bf40fb85f11c1608260438bce83ef35e40ab842f0636279c36141cf9f5e2cbc01582d306ce04cc58b89c7153207dc57a80051d6208242f881cf15c20c6c17e86c28413218c7058379010a08e459441cf82660d9c7d78b2f03ee2bd40028eb114fa2a640158b17136a3af468d89b11e1a116463a82871176073c17e8f4921ea2ff427341cf89a2)) (q (ReplayFast.packedGroup 6 0xf0c01c80132b96136c4519051187a10fc2229235064e0e2407e860883c7041c51c41db80263b44ae54183915225cc45680132b9601c455d4039915225cc3ac803903b622b44518cf1030626440f18b8f04520adc8818c25045e04a4aec9101278a0eec15442b7864e4b3423d84eb06fe53f45e942a9aae61b2a114c8ad03062d0c82880132b9648d4222831b115a078c4538a851322308c55041e39322004c61041b18c460f0c60c87151b0d00e60d881db0c5a0edc50080132b96078c451803920b1076e4568afc83630adc00995cb246a228c768905082a7192c3318646817718540ed861a812b219c27e4039864e277201bc231145d00b62398cfe80271b1445680130c4622a44b9802d161d004e4548973005a2c3c05d81b10056004c04a8037066200e4afd883b0d6e4c8420f829710820ffa01cc331007200dc5ff95f502a61adc42041b1812a1eca05dc8ad072602ec587419f896e4e3205dc19f0662188c04a822929d617cc05d8063036220d205dc22929d602ec31188a91e1102ee11484b729d6188c2f983310072025401b80bb08fa054a114c19f0662188c01c8bc30c36031c2d1808701d213d4502877b115208a407a8702845340645dd869104ea10f4356419f807202f4abe84e91b8900e643788ad1152067c4b980950ff60fdc32f80390f5200aa01cc7710eb6025433e8039149a17dc83d8f730d8d00e63188038833f1ee401581830ee20f343ad8229012a22a43fd8623055213dc7b9819f28d64b1c52685ee8f73025445487b38f5225ca3b8c75b065210741e1926c8e9b228c82b43cd8eb61dc41e68c190d8b228c82880950f2222b4296c52d111913de31187e7099217d21c9c02d12cd025604a8ec700561e5401b923507aa22a44b9802d137e05c454a86c52b36146458484f70dc62abca7a8313161e229482892010726105c20a8f6710ca3f8c2e9842f1232181c0ff878305291b1604a88a912e600b4585853d8df624aa27bc8a912e600b404a81710652107474d837f193e459407180f687e722ec9b084028297219c3a6409587e602540c0814b02f620cc786802b006e460491a88a920a213dc4b943f382961ecc1f944f7963e23848fd409582961ecc04a817507e502560a587b3012a01a43f380bd07e70cc46a0892a812b1ecc14d8095104a376204ac7b3012a0cc488d40958f660254215829b00ce0fcc4228690812b0a6c04a414b8662052a21ec57d0a79052e3d9881f11820a7414d803710d2315437d87bb11ae100421e87b9029617bc2f98cb3099215cca758bff09ee228c24486c50b52077c87b414b903e230443488d70dc2052a470c1071475052e311803700561ecc91a8b7b029510f63d9881f05361a2c4b9843d11af207c43486fb0f76230414e829b02ea02f40bd806900221f9c47085790aea17d431688d691c321a437d80bd103e0a6c0ba80690fce0a740bd80110f7623042f985f70c5a15cc46bc4f70b52228c36248c1853a0a6c33e9507258e00442cf8a4a903f1ecc40f8331108b0604203481f8f66207c412c331017a101a40fc825103e20fe2be856f0f81207e3d988251f16207a412c5f30bee18b428c964e903f24ac3d9806910ce1be497586910be617dc316964e8f671ecc0c0802b02ea02f421f88a908b2207c456905108ee2c7a40fcdd90fce1a423d9c45920a21ecc21f88ad21f222423f3c6232149052e4568abb02962c7a3d9c8412336153c33f92c70cba4b8c14d8bc1080a219c8f140378eb600dc46b87b2806f228c01b89668f7318c42d047b3876e30c43d18453065a55f45eb4037915a0edc618802b20a243e4332933720a20d9c1ea8b1f0b9600da3d4c66507ed1d6e45489730eb300b46fe4751929201a23a6c7b302ea1012387c02b0d2a108c4438c970cad1b4eae58aea8a7f150429f852a8d9f1a2c65946c38916430a35ed13b09311a3e45c831912f1176612181f90016336a2d9c32d17322ec499b931b071d169e6e08f4f085d167692288e28aef0ebc19390931a52468a2a8cc43063601cc00386bc8a1f021c38e8a1489d318847cd44e78dee038cae083af16b5136642f87050bc509a624c89ff11d209a226bc29300d91216275801081b7177c2f2885f0b92036c475852f056a0ae4387400d801a238220cc9f109710c7e44384091ca504ce441813284cb221c099cc7705361a2a096c3190cb100ae3f38f13166209945958133156600ac0968b2900e22b844448b2d063e20443c189d1111e3c34565843f0b122a649d98b270dee1d845d88b6e863f3c4c598802b025a2ca40998ab304ca39cc4e38b2b05a642b402b89650a0e249c24c8bed165a122c0388ae105f60a640da80790d4e39ac8f3889115961b740e285890b662a649d98f51164e140437b87610c162dbc58b429987ce1a942f6426582662acc7898b31025a2ca418f807115c2271c3ca83b1166639cc20c826510f6102420a8507091626341728299025a2ca418f813315663c4c598802b00e22b841d88b2d138e10647398b3304ca21ec20a849917b21214338807b0f063c3435086cf0a362bd44e88acb192a16242748a9885cb1a9c3a3888c853317b44ca8581087e0a62132cf13090a23040998ab3166204b4594807115c22cb440e86fb28421f1c3de826522122c9c3b0808520ba0b92132c13315663c4c598802b025a) (q (ReplayFast.packedGroup 6 0x1a6c535ca6b0a7e190a535c1650c5910e653e84f30f8e29ac36983150a5a0eac21988870cbe10e41ab8e1294d72284455905714d638cc575c18113392b86342806895ab4594176869e9597310c2f64abd8bda25743728bb319b6126c605405d99ba1a1c34280690302228c02e80e329d62a8c3634ab392ae223a551c6bb0d6e004254cc6731fc12a1e1d793370d8d29f637f8a5f878622ac9644a5b8c4a021c7b94a518caa54340154a4d9f2a3a5ca34865694970cb451fc1812bc6319c32b45b39b5216cc3b186b70302119a237c9ed140a11bc51f4a45819a22ba237c46f262a290e1d58bcc947f229450288a1284e06e47558c61025220ca4f6c8a113d90ebe19383af2b824bdc04a49ed93da28fc37b88a5284d28fe6c68a04824f049c54449ed93da281251dcb231cea2c4a51cc6eb10162fca50ac5cb197928360868372940b229455d4a0191562afa3cdc5cb0f361f3c71547bb866a0e8c3dd8071151127fe0418d04812b1bdc04a49f78496470a178d24f05e22722137c69704dd25ae18d896a80030c5c00041c390c6070a4fac86118890fe635083f89373136c4dc430f88a60c3a46bc5c51d5d09d63bf82748247018c09148adad02235a365c86711591a4603196268c7f18fc348468d8c7e1b2a32dc63f0d19061e31f81868057196c01546578cae00aa4e2d521005506060c0802a82ef05dc015464d8c9a00aa33fc67f00551a0e341802a8d0f1a1c01546518ca200aa0b9c173005505e60bc802a82ff05fc01546818d0200aa342c68500551aee35d802a8a9f153c01546b78d6e00aa2a4c549005515362a6802a92ef3cac318426f8cc209ba4b5c86312ed005e00b89c48b07002c2c14001800225aa4f2c6f71e8d27461cb89d08d93278436444ada29a12b2187c3b5061d27763348f1c938f21d4b0443d79fc60f5a4d8d53d078526463c28c1492f318fc63d4973882233b213ac2752031259e66c8f58908f1dac4234127824e18b24b2cc090c590a0619782808f171e2c31649638ef22e2a2afc55f1ca125261d28c929207019c601475380321d4a471c32f1c6d23861d79222820b2f4408242d58f0a0b5246bcc6b26ed23063b58cb4806b1dcc01a48af803a27fa456c6f7143122a600d89f69147019cb37486f88b64952273ce5b09cd045e31781168a6f1dac29b43cf8dee0f3a435c3ab2595211637b8a0c9077209c72248358df62ed2412c77f2af5207e1df8e0e8ff719846ee41318f0a04c23c3c6fb22e10ee61dc87868fd341245f045858fd21612307c8a50c1d1f9e72385728f77396436947b9a452188a3d9d3e309e51e4e9058e128f234eb4369478d980a2f823c4d1ed0c951dee6ab877a8f0f04843c346558caa00aa16dc2db00551e1e19792f68cbb1974015477d89b6424481e8813102a328a3bdc76d049a4d9462d886705011dc630f859718ae13d23b1c86726bd1d6e090934c8eb30c1442e475595ae568443c437f86fe031a14bc4b7052d0e1e1c383ab07664162009c013206d1d360098a5e8e2b004c51f47038026290a37ac01314b50576009815c858b004c16246c780263eaa362c0130de9183e009860e8d5b004c607446b802611aa33ec013288d198e009947c8c6b004c31a464b80262a8a31cc0130c7118f60098b4c87a7004c1e9463b80262b52318c013115d18b60098b588c47004c57f4605802618ea2b9c013164114d6009863c8a5b004c55e452180262a1a27ec013168913de009878889e7004c59d448380261e4a13fc27f0796011a239ca5508b63602234c01d137e345c4e141c38c8619240e19252887b199455f4425816238aa175c4e105d652721e6c087175a529c2fa43bb847e38fc62e8591103103d607a83ad064e4cdc04380c707120d7c0ea9362872713cc3aa438f8be617dc3108f2286ff02fc434437182d6191a177cc6725f90bae11a8818856f136c1b8424f85d611a419682b705de0e3c1278d0885df4cdc15b84691a0e0bbc1c942b7865a11a415b9153065a11a417595e3017a2294a1394b527690bae234832d06fe0e3c1dd8a4505d60f346908252879b0dfc8a943c781ea2e5a1e1c01316a50eee1bf832d08d2120c1c443b78ae614842de439398ce4c0a1bfc469065a33e4234832d056e0bbc981933718cd0adeabe95e285530cc4674406b8f7e01ac3de429781c2031a114c81903c7155c4c741db85ae2c8a0d8cb23279a18120c1c5df0bc203544ff405d884a0a5c8b240398c5e14d2009c86b0e9a00e491a801303b500e602e8039115a06c401588a9196e25ca01cc1830eb600e415b87630dee36ac09c8fa6836306c445680f520a2004c29641b18306403c01c405d830627b401cc0392549004e3ad81830786004c34a87911832440445190510d3600ac3a2805c807322b401c84fb03c6096439982a90f1a1d6c0c181b1115a2c7c435874d0bf622b401c81e30f22136c11489d7119d0aa60c1875b078630643c888a30e6641440f18259115a004c44f95792a6d078e0f18229915a2eda0f1cc4f04521ccc45182a903c633c43ad88ad20a21ccc01c84fb002647aca9b41e383061d6c15b88a320a222b401c85cb09b600ac6dc83bb03c648d2114c8a30eb61ccc114905119e20aa401c84fb23d6004c3c395ca856f1df41e342a98d2a414445681830eb60f0c00987911832017487c42298306) (ReplayFast.packedGroup 6 0x804204834e976f1884274877f1c8253ac30c952909d6130c400808710ce40943d0804f09fa14b429090571e56003c0dc863f269e3be4180857d04ea18ec398849106260e545db4bbb8f421dfc72084e9010e188426188012a52409443384eb29d6186434a889f009e2d0c55d8a8516ae0e8c795800f037218fc9a78ef9060215f413a8ad30e6212441898bb7840210241a34bb5908210025d9d58d2c160e225d2c0111aae3c5a5cbcd3113512dbe37b876116dd2e5602382828de700ec1cc82628de31bc43794b93889615825b6c3950a412d6e34a86568de71bcc3a9417b82f60f0a5a2d1f32bd24be253ec28f283d05ee0bd88a520ad0ff66a390e31ed905ee1fe817b1cb614b2481cfa72c7e04a443543fd94fa13cc69083fc82f70ff453e817b12061b4a203c3310022597c2034af58d2a1aec55186d71aae16ac3ac4903944a13ca0bdc25b02f60f0a3a5c0f9035707b40d54273849a09ca21cc3310e9505ee53e84f307fa1f1c0bd8e130872240c2b985c309e61f1c3b386f70e4e129445593bd0c59240e21f83030ece1bdc64c8f8d002218ec2228bb10da509fe186827f1d5910e621c87178e06224221cc30d09e61f1c3b386f71932223c403885d1dea32b2181c7670dee20a412583030eba217487e872687fb1f1c53e84f3087205ec38b8b4515ea18f427e8e1316b62db421188870d0e1a14034821f28d6240c55183fd087e484a1fec3fd10ce2e3e0c0840087fb21a4394872f07fa1dfca3f865c96db29f4279843902f61c5c31e8e1309fa2d6c57a8e270a5a18b45b6863b0c3b0cb4229861c96db1f3c3e88be11df6122c90990331cd6112c2f64af594fa13cc0bd87171c262bd431683c30ce2226c3314b458c7a13f40518e1288cf0cb40c082ed08ce2a8c5b6865d09d628f238bc7170da618f427e817b1c2610e45a28453065a2d6c4388b8b845e4d1a5b2c8ab0c592d6e9198572968b192c31e8b6509f92cce909863c8e2f192c31e84fd16ca18f453e84f3111241641d584fd1c762cb4381417b911210e453e84f30c7a1f1c57a83c302f61b4c59984fd0e2e2d6c3bc864b20b236f46c6863a8e2f13f43168b451112192c82c871716cb36f431d471790ce139c38b8b1696b7222427e862d168a192c82c8e5b21523c0c1c89525075618ea5a2c89b16892cce369862d19922ccc1fd8b4580e214b2599c6d3111224043b086f71f4e04e482c417b95ea18b41e18a7d09e61f1c59986f7010a33243b08f9f25c62d1464c8841195a2d645ad817b16dd2d6e7d38b5b02f7022c0bd869f08052d6e6ab875926452d6619886f70e96258a5a2ccc9010a18f45f08573168a18ec5ac8e27005a14b25acc08519921d845a292e316b2115c22a8251238611fc6f64b598ec23e7c19886f7190e10040ba90a8968b4b8c7cf87610dee114c5d2869f080605ec0ba8d572b5a01a4671859702152cce31e801316662d125a9c2391f712d364208c86968b13f41988181167722349098695087e195c200867f25c52cce71e84fc91b71bdc3b388da95c31a1c5704a4b81ee2b5232dc4c316c9101e0c08406887310e432d8a4b0da60b14599862d1c2619c418a852d076a5352599c2c50da60c54389852c9497292c31d83130a5a10e4535c3c1083a02aa525c43908a60ed418892d28cb710e44318a7d09e618f45f087c70cb6292c59994b30a5a0c4c18b83190c76467c3818b3b110e18b43e8866514d52cee53e84f30872196c59994b30a5a0c4c31d919f0e06108c971824f0786415c66480130d592cce1888b329497196c53e84f308720c445258b338da60b1418a83b50a5a449c0788b929497196c21c94b30a5a0c4c31d919f08a6292a32dc4390cb619fc59994b30a5a2c1c189863a96671b4c1628ff3062a14b232dc43914fa13cc32d86d3058a0c542968b3189ce363232dc65f0872218c31e8be1296614b41898317063218ec8cf87030cb6267431687d114d5196e21c94b30a5a0c4c31d8af5034a29f4279824f0c7e0f0c82b8cc9166510e653e84f308720b1431d83130a5a196c59883c3167619fc34180690446021c76b4b3188722cc4162465b88720b1432d8b31878629f42798b3116770c444528d2120ae2cce0098e32966318f453e831109e63cac82b8d2109fa38ec34a8b2f8302195a594c69b0d7d196e21c863b058a0c4c296841d0cb62c9e3168af591560f0a32dca7d062614b418884f30c7a21d432d8f2b20ae348427e9213087e060469f443990c621841888a7d09e61f1c21c862d07862bd41d58b270cbe1c5caed8e128e2f0eac8a78f031ef22de42ba8cc9165a363427cd14f008a0eac04387170c6630a48f486050a66169427c4b278c5a0c4459383ab1b5613f444d8045162e384c5968b2925e60d5a596cdab17992ca62b987030c722ca43118777165716ec6db4b2990c632f258bc3ab162d2c9e1d586711c262c5e7818b79098a333a57ac4390c5a0f0c53e84f30c7a14b418a86d3049e415c58b8af50cca19c4709818129b2195c66486951c7613f257acb17087214b418a86d3049e415c1e1852110c629f4279863d15ea330c709818129b2195c664869500262232590c53b0ca92c5e21c852d062a1b4c127862d0a42218c31e8b171422384a58bc65f0a5a0c543698af5160f19fc57fc18129b12bd682b8319062e18b43e8886317c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22ac3168be1072a07b473385bf805a1d321cac1d5072203ec38183951a2618aa1cac1d5115618b43e395aa8593010c3c2923b05920a120ecc341112a2db429641d59c0a0f0a0d1c17901c206ca041c39517862dac38a8341072a0e5c5028ac1112a16fc3e383911576498c18687ef0ffa2afc0f680830f26068c0ea8491178206b4555815b088a224425b8f1a83ab07b44ff81d903aa07740ad81af2146195a0d1c3910e2a0d042df8395112a0e5c5028b6b15762b0493187ef157e020c3fe8189006a1fc43a68811101e0e743aa8011036a1c1c5df87930e2a0c3444a86350ce232340d14bbf806a1bdc3fe8779100e07649b28bbf04d606aa3aac3950e2a0d041cb8a0516d62b0493188072d01020e3fe81ed0fe20c345028ac1010618943aa40838ffa03bc0f6815b226e3adc315872503b2020c7564bc38fba38125b5cb6b072a0d041cb8a0515820e4444a843f088a2aac7028bc18ffa07b4210862a96d70d041ca839716d50b2e25b82ca96d728144478ac0872b16fc1a08715072214b41ca83c30fde1ff4316852116d621045ddc0710da52dae0f6830d0f8e56ac248417382e6195a236c11f059718a423641a383d6368408f82cb0346077a2dfc5bf078616fc70245e78a9e19522dfc7c70fde1ff43f887dd114a03ec3a681890e2a1de418683410b7e22541cb839d157e2dac5b085e696d707b407d834107221d565588737987a327421f8aab25c612422f3c9af156e498c169887b2c62544c73582ab0e8516fe1c8852d072a14840f683f50e2e2d8490984fc87eb10fc222849125c61b4a1a0cad307ea1c541a08ad30ef20c342df87370eaa201c42e8b6b159e1bdc2f38cac96d716fc39b871506822b4c3bc830d0eaa201c42e905d10122e243a645e78e6e1c541a08ad30ef20c343aa880710ba165c2cc85b7011a16fc82e85ab0c76427c56b889507221bdc5b0875d0fce35ec7cf8963094a09ac0f691f1245a2b1c2f38a590ca91d5631d909f0e2a0d04569889507222dac6cf875496d7223c31d889503d616fc3dc909f15ae2aa41d18b6b00220b3c0388e7318da1a9c4464b7180221de46ab83030eb233242de4b6b8e2a0d04569877916d62b3c5b08cff0fcd2dae39b85bf0f7218ec84f8ad715a62aa41d18e3300e239cc44681c918da0b74438873d0e9a1b8441086028eab0c34248875511192d8637b8c988eab102456b8aa91e3201c443e8ac30cbe568497184c51ebd1cde56983410c76427c44a87c715ae30e43aa455b82f2195a1a0c63b1c0a0d041fac8a515b10d0631d889507220fd438a830d15520e8c5b088ab15ae01c456188ff16e2124439b84572b42156c1a0817916d52dc631d8aa9074622544558ad711fe07ac0f683412302156c1fb48ff8d36199462643418f6618ec2df87b90e2a2aa45b088ab15ae0d041d18e731fc626cc884848b11fe3c948188bbb16e2344a1a0caa90f8e399c43d874d068236722adc8ab15ae19943d98fe313662aa48848e73085e24ec03888072302223c446874d1dbe07242ad844e97771ecc31d85bf0f720fd438a830d15522d844558ad700e22b0c1d18e731fc626cc884848b11fe3c94818842f12762dc436e88910f0616ac227885d038a1db45678e3b1be61d343f38c7705360a740348bab95462e462a6865496e326cc34a86a70caa284c9308ace96c31ecc31d85bf0f72225438a830d155226cc32f873703c207ac81886d90dbe1a9c2d588ab15ae442443c8e7307ee1f1c5099181191e2b3a39bc7b30c760e441fa8715061a2aa41d189b3092210fc4558ad7187a310c77f888f00e23f8c8848e7307ee1f9c3a188071586284c1678457159e4c8c3b68c8887eb1ecc569909f15ae10245548cfb0e9a01c443e887b1586197c33287c725c61534015817f07ea46043e040f9886e03e22dfc63b0b7e3812301c54f0f7916fe31d88950e2a16fc4598aa90722180c3f787c70ea9180e459882505e61e1412e830d10ba22ac2dc85bb15ae3b9c01a8069287607b424884211abe2b0a2dfc7150c76225417983910f0a010c186828515521ecc91d92c1045658ac2df42f384ba1e1418682f30c06209c01a45bfa13e0974021830d0f0a0a141008bab0b7200d4567943b15ae2f240888c7700e22b0a298c785061a023c2dc92c30c0510ee0bc802a8743172c75987831ffe477c6a58bfc8713188481292c509de354c02285310aea16642df4301866a0e843c442758e6e021413a80390efe130c1808b6107862edc55d430186022e44691808504ea00e4433843b01d253ac60f88870e6e0e242968521072a18ec23d922e87130e4444a847b07111cde1808b911a4603a460f888708121dfc2618731040210ec064808504ea0d3c5028ab715722b04ad78ab086031cdc18086308e6f1dfc2618b7116c2219c04385f71bea373a180cf2b010a09d439b83010b962c7a39bc08516850c065dd808504ea281401c873715a6093c5a583011e911cde1898f49163a2a0c08388650e6e18225ddc08504ea00e41e18a05176f0e8c54240398efe0214021803886030c54574427589d21884a7586190d2a227c5dd8bb6801f1884274877f1c8253ac30c81b92a5213ac261880110ce003c13a934f2a7d09d631084e90efe53ac30c952909d61e842618801204a03240278f2b001e06e431f8ef9060215f413a87310922) (ReplayFast.packedGroup 6 0x77e0ea803d01061c540ef84fd24c234ba0efc07f1e5600f40ea88ab0c5a047c38180fb0ae614b45f0808303b204d41a0871507221ccc0ef87790f663f8c6e091090d8a30f21bed2610f7901fe0ea803d16ca00f40ec834103aa047c45280fb026a15cc35586651cd601fa08fc1d5114a047a0aac3330bd20df44788112823f00f41c8871503b2020c0ea8a0102aa122427e88ab0c5a03ec2968be10682047c0ef87790f6640cc7f18e73035239ac2f691090915166662f8e3f09aa0294303422b8c5a2f840b2869b1fc640cc8018e6b0f060dea0efc30d0456217208fc8ab0c5a201c8c0882100e207ac08f86d3108216640ef817f0d361ab22ccc6950d5908ae186905d10a21f042cd827d171208aa244c30d0eda0e5e7c7856b1e6a33ca0aaca0103aa00f404181d90e2a0e440bd8a0b16da22ac31681550912355c4148e2b023e115c551839689130e4438a81d9010607545008a0b16da05543b6830d10ba12444208bb109111246278862e89130c345b8884100221244960824b1d5905563b6830d03d6355c42e848909020cc40aa85990d1a2e3a0aac76d1aae2174836961109e23cd40aa8b7100ce48ea5b6c1d5007a1b4c29688ab16d701c43164a0b807a14b450586d300e2075401e8b64941700f40ea8b6501f600f427e817b0e9a38ac71d869510f2197c5974a018e2a0754186803d0a5a020c0ec80350f0a0bcc12e8f8710ba166ca1d88ab0b7618b416592c1140205ec71580710da606042014a0198ee2eea165c82500d207b4165446d83d611b24d2c4bb04e9226641791610ca120be433818108091fbe2a6928c8ca30a6c44c88410ca253923f3c54f10811ee6339866f083614bc49b47938dee360a285ce3f0e7a1cec1208a0a87eb38fc5058740872f05fc0ef4369802a1bec3de854f0a9a210400892e30551036e19890c0813f039404f403d9c0a142c1a0839701b62aac01e83f508121c5404181d907220c341b488411b42355c0088b710496461c1158eac86d31c5401e876d061a0d041cb83691e360fd420480830722209c42e85ab0f263864248479386820e5c1b48f1b140a344c560436986820e5c06d8aab007a020c0ec871506d2115c42084f11c0a0c343b68d5710ba18be2cc906c8c071bec417860286d3142c1a083970e2a28145608369157e00f41fa84090106076409a83910c5e12446d0863103c2355c3b6885d24c216ac47f86df0dba197c34a86548c5f0d041cb8715140a0da418686308a6318bc3de450b83b21c5401e8083006a381206dce050a161e4c1fa8341072e0da455f84130e2a00f44d7808303b204d433880350f7214c43d984b5173a217cae480da8a6300f41a081d9072e1c545028ac106d22afc285879307ea10241c8830d010600d43b686710a621bdc65689a510b91d561fc8ab08a630f5441394ab10ba12442d58e7e806b00d404685308a170d041cb8a05158211140ec8341072e2814560875511210da64558e04807b38141a08397140a2b0455b803d0e9a499c1b49406807b1c541a08397140a2b041fa81d9026a09643ca87ef0f661de437c88ab157e23fc8198e6b03521584463803d13fe1e4c45989e10f72039425284c50a16258c26d868320361f9a4ffc557130615843388cef0572051c3eb8d790e0e49123f7c79506820e5c5028ac107ea26bc3f7879311562afc8be867119de22048198e6b0faa158421789718826051a3f7c341072e281456083f503b226bc09a88ab157e45f44408e6b0fde25c21b4c369111d25c643c8bc90cee0ad43a147ef826a21dc03f87558d2a3c6c31296108e6f1ef4a10862f8a9a01a21fac341072e26bc5028ac10eaa1cdc3d983f5156e25c455d43f59c0a1cdc3d98341072e1c540ec808307ea1d5431788071156498455f8cfb1a5e1d32317c0430c5e1fbc55d4971902622ac55f87f190f621f473587d50cee284a39bc71506820e5c39b877915751cde1a08397157607641fa80830e2a03943aa880706820e5c5028ac107220c3442e88ab0b562afc43e865f0bee406c2628ab11e36386439b47ef8a6e00d23aac3f506820e5c5028ac101062ddc5558755157e108c4438e330d011d561a08397140a2b045bb8aab135e020c0ec813510ea21ec43e888f111a39ac2b4865f087a19dc22586950d4a15843a18a470faa195c55d874d0f6605fc8c086f900d50fd61fa8e048bf31a144e645bf8a1237bc2f643f586820e5c50091dd0f250e5644689710dad020e1ca871506820e5c5028ac103b207544558abf135e020c3d98391061a0b243dc87c7026a096447f887910f63f8c677865f0cee1e4c1fa84a5095216fc733874d1b3a0ad4454899f0932001c2f88c9d11bd16fe07785f687eb1c2438886e9056a22a21cac1d5114a0754455862d0f8e0e546778792872b1c540ec81d501f616fc1c88083061a0b241a083950fc2399c0f680ef07ea224434a869b0d06195484785f8872b0e5404187b30f8e3b543a646c5889611343a145bf8e2a07640ea88ab0c5a0c341a0852d17c21f1c45280fb19de384c31285730b7e0e443f08e6703da0fd438b439583aa22941c8871503b2020c0ea83410a5a0c343d988ab0c5a1f1c07d83950eaa399c36288488eab01940f683f511210e5604183910e2a07640ea830d059211ac1ca86250d2a58421cac57301f607640ea83410a5a)) (q (ReplayFast.packedGroup 6 0x2f0c06186950cae28c436340c395fa2ce45428a4d2812288a03fc13300fe504a05fc3bf08661bec66b86871cb64eac298407f818601fc05f83bf026614d4023900f09ee11c43438685091e01a2095cae315ba330456d40c3829e01fe05f83bf0266011c1948c2b01ee2dec21f847f018604ac608807e818713dca1d8282817f04cca098133065602fc3438b81018604cc19584390a6a54dc240c6950c2a186451e8a310cb9030e37d886901861b1c551864d2a8502fe099832b087202fc240459f8bf63b445bb84450d2a2f42240c53508e3031434a9536818b195432b8a3d294502fe099832b0df6167c4348c01110e334c3f680c5017e006c01581b315461ed43d78481230d10e61c784230d0e1a145c08069053622621c7c423110e334c21d854f0f6a0cc44209198865711c40b882e3a3fa3042099c38f0d0204cc171832b0872194ea9b8f190ca6556a2adced1297e392456f44398c4217cca9b8f7316b50e3e099814e865710cc0d6c3bf0655053e34d9536826704cc1df8329029d04ce171803d02660e3c34081ad15762b4c58f8a85030a041c25e8df1113e223411784d10ee6487a1c7c3d509f60e3c7198c1115761a3c58f438f88460cc40f78be51aa628c434a90e6835b18840d685f28267108c0998681071e156c66941339c663044403843f084604cc21c8cd285c70b8c5ffcad315d2194e22281a085c70b8c29e806088c717cc8478a5085c70b8c5e18b3915a62d2c55d8a8515fa4a0c73289d1034210fc2228ae908c6197c3408fbb0d3617b46808f5d0915118e21189cd0f8e3b5425285f71ee6118a171c3bf08662b4c0d0843f088a2ba43298c7518661a7c171930697fb540c3c44bfb88663dda5f9cad316962d0c6de8aa097af2b4c55d912316852f4e7a580ff00e52efe2e28e788d5304348fd469da9d617ca0c6c18d1f821aa231bc3730c6d06ee34e81bb0db118de47785ed022618da255cf670956219226cc75309b20d2a356c6990d592e3651894eb11464792136c6eb04d929965748d19168527d654c8a44916f1984013c69b0b8a3bfc49f80270bbe190c3c190e9092a2e322c9c60d06062e1a114c593045120de37191d1225622142f48837025a084c45b401b8036195c3438068928b102417648858dc640cc89588650f9b22742f646018d2a1a9c32b901f0c01009e3378026831b17140c644678d0a221a232c32d266e06042338b2f154611949a84467910a119a19fcbbf1cca1b94895833e85e329941788aa2867f225c4328319115e178c19f93a884db21944fa91e10be209b2107c6e50f9a083a0c6c5e1031a43623dbc7830b863ffc7f58e7510ca3c842f68a1706460c8405387b7128a2e8c09b86dc8ec70c9c54388690ec62a8a107c20f0e150db64a3836c94cb493c090822f14ca187a5dfcceb177d2f467a5855101fa04d43634a87864e2a1c434401b8d0a2e4200cc01d0032006c90d89ae97871fa44d749c3985a270a5dfce65085d2e8658686e516112e265878abb19762a120e6c1c903992dc657489d715a650bc18d91bf128e2192192c6fb1e8502d645c85ed016a257419241fb83f6090a5b6cb4b28062aec57486e51e592d962578a2e94c721941f78bca94b7396c69040a78b8640fc7da882b1afa029a3b3c5c3000514c65c0853083c7078c40b42f585fa27ca139c6f70ece31ac7c682f504e529365878b4b16721b944328afd17960cfc41548d981ee236238fc6f921ca1a2c37c87e5110e102496f84c50bee032438f4a3593822c92096c3170259282e15488328f271b0c36e42659122223421f880704c91a3e170888b0b9638d43c98c350bd22f6424d91df0e661cd49ef8a63220a1a3a24dc00909362352500c179080123c62a68181005510ae0bc88ad0bee17bc0778604835b17bc25f842b1ee606b23e1c5f7211e00aa367d0950ca906b696f8331035a4474443442b8f8610ac36747c399a6018c36746898d1221443e185f290a321442f948ad80563e5432b485194a229342f7482990c619223ffc6970d362c923f5cad914522c923e1c54d14a10e4e0b7882d07251f0604383628f67153401547a1808e13dc142479383923cea3a6c79311b6131434593fe8e3f1cbc100834e8d5b1a742f64645811a2fea0d6c7ff00d21a2c2f981ad110d12ee31090190f4212ec32f817b10f218b21f0c86307c219122cfc06700ca334c5c086fb08461fba026cf6d205e01346a341a198221a040d08c0111221a5432a86570ada17bc2fb8a5b030906860d08890871f1a044438cd30fd605e421d859f108236420d0cc110d02221c34a86550cae0e3c2b886ad16ea06143a68c1f034217dca6b8a351d2e515438f88ad26122e823a6c6810cae195484785ef14b617da356c68119a642640d0908f0bed0e3e34088870cae1ab4669909903420e3caa446ada9ae354c0c2462f8dee1d942778fa6868340d430a41df822233ba0ecc7ab0f4e203c2a141d58a9a1f0a08fce5b185d03ee015865503ae36ba041c06b16f501fe20e8603002a2104008817f1a7d00f601e811f0e0601fc79580fb0e2a0754186808303b20e440ef80350f0a0bcc12e8f8710ba50ec2d5888d0026095c37c8e99258238648d941df80fe3cac07d803d03be201c08f87031119077e01e811f00fe3cac07d81d50682077c3a6852d115618b42b98be10059) (q (ReplayFast.packedGroup 6 0x2aec0148aa128e2416418082110846467c1878185163e07843c188911e9e312c50b82371ffe217c385402980ba006c59c836704b200a405381c9030a16245b683770125029e12c836707720722014c05d00360ed40fa8b390052061458f810f014e2d0c37188652806172c03081170d022bac32640a7876a2ce44eb8589064a2ba457e8093161e01664488509014e2012014c25915762ce41b38029063a467c0908b0f16862ba452a88dd0dc62a8c30c861f0c521344734903315fa28dc1058bca80372ce402e8059064e0eac0fa801b01862d2c7548125030a500c44f884510d1049600d8aa116722a1402e805907560c9c3b480c3169608049d484a5285a03244c58afd024a4f1423c95e0824b50b40648389161e3d343b18a8708b62a8a061c05d00b21da400d84330d0e049200dc05d00b250b41b382590036194c0e4401b80ba01643b4843312aa0eac0fa8201285a2ce43298b430dc62f2443287c70036221c345940280b32a1459c89d700ba21d455d83a300b22a84a389059042226741a881631ee6030c5a593b51cca4ea43e584a5046e218c18b81f9161e063c2fb8b1f0cbe31e4340418f8bee063c0f7868083f30e8c54c833e831f26740b184530bee16cc32f869b1a0214fc41440c395d6030c3ba405980ba0d9c12c80590392063c0c28891087e0b420e4cb4b16720fac5a193c503de535c44f903305ba072455e81f9188d063e02c8b4b150a2aec1d1805d11ca063c2478b0e80b301741d981f5150a2aec59c83d3163e11845a186e310ca500c2e58b4316721b8c97883a325a2017403081a109021a046008059097e0c7a240c5cf0b962bac3408ae9110e335440287c709590f4e5428abb07462ce44eb805d063a2d0c2408b0f07a62ba466a90af1cd220da240c31d09020182389d2cd14111a3e389805c8d13201c719412587560c9c3448de502491a26043942c8d0f0eac1938687259a072cac6930c8d0f1bec64f905b22c1006ea16843312aa0324193886f010e2c3c07b8f4d1546006a329d4eb263d12167198aa32aa6187a236c121239e11b452a84848c9b1a246008cd289ef0e8c541443994f20e8c55743d388460cb421c83d302e1123e02e83b3034210fc0674481827e188496684eb2a39118602e86fb2611030e196899d08a6108c975868b02ea334a02ec05d026a030c4eb8b3915a62ba42228461000a2bf4448869b0d421a9c3528bff2ada2c3c2a884b507362a840aa8b4319ae197c34386850bca032440f415586361b8c857886523c2171c0aa446195a6030c574831b00ba00f455d93d708c22d2c2408b0f031e3b441e486a7091d12060618bfe88c3030c01e93d715a62ba418d805d00522c3c76886a70b3e123a223d3cb1da10c1e2a88b7681d7194c340862510a1030e02e8b3901862d2c37280eb000a43eca598afd04022f2c58740eb9672030c5a586e515a6108c02e803d15760c4c0758b0f23ea2c7c735848f0792063e59c89d715fa0cfc8958e6519d612d4339885a81d72aec5a58b3901d61a0444387c7031e129476a418f8d023d7c2f7814b821e2c7a075cb390d360c4c37289d7026a22344078f6910ca172c2e98e6b163e18dc312820b1a89030e59c805d018600141e080eb065243ec57e8b0f1856080425a80c922922f2a061cb3900ba10e43ca80c30052063a061cabb15a62c7c71985cb17ae37bc61a873313a2078a03fcaa30185017603f8f0100ba052c5698a8515d22fcc18d844527ae46e40d0859e8297017403f8ad315422ba418d844520b24ebc8078b4280bb01fc211814b060e0ca45698b4b154236f45a18447161e504c1e9805c888f0ca40d0843f088e31d201bcea10b9a173c01b4447993e021c8ca405d8652108c02e88d920b646521e9c5c50cc24512183c14b07aa01fc780887507a6275c59c8b4b15422aec9da81f5042229720a5c14b060e111c34d829a888f01fc223830782961a6c099414b80fe052c183829b088f2ce45698aa1161e2aec2238a848537108c194838f0d0e1a14034829b25d6459423e91a68007170c7358002860f052c132c795031f22dc587414b884609945c0814b125504ce340838e817f118450b407f82660c1c240807f2a6e1a5434d81852ada0fac66b86c70d0e1a14a75881e80ff1204183807f0266063c59c8ad3161e2a140c28ae9088a0e7434d86a5017e2d0c3718b70831f1204a9b40bf817e063c4188aa289030c1c1df8133065211c461580f716f610fc6088438860f04cc5e18307090254dc35386a509ee2c3a240c30702662f0c0b884810d4e1a9427bc03d16722b4c5a58abb150a1b9418980d710ca274405c87cc89032f0c01e8b3915a62d2c55d8a850626224c06b8cbb237234dca04888d056a203c40d43078266504c0998307242e01fc24086950d4e2c3c0c7848f807a2f0c59c8ad315762d0c4e88884831f3fbc92e818e89030c1ca9b447f856a1ee2183c795026605c445b84388187179c32b817f002101fe099853500fe030c1df84712a6e1a5434d86a1163e11fc3438685103e01a4a758307043a1b1c3d0447f99ae0312238c433065232045258c2a818704cc03f803d018654dc35386a115a62c7c195d56f0b3e2ba2061c133065601fc55d8bc30a6a05c4a0984710902030a238cabb178614d4238868501861a54363861514622dd432e44719576) (ReplayFast.packedGroup 6 0x146c0c5c01b10c6218400c827303162d3a1f5c01b13860c4c431886104e62d749e68b2307a7224428487b68773006c55f8cef00362afc3388a0515823eec43e8ab50faa1f240888eff135e0fe4558851b156e2204509856112e10e3e3ea87d322561d4a164c30d07960b221c4c5c9115e1792195c01b0ae6170c27e86e304e618b216ecc0b10e2484c16e88b884e744ac43291091df609ca192c17106010c7e35a8891038a37ca187c5cd0b9e0bfe02b842f129e181c25c928481a30bfc06886e31df62f7c13a91050b86288c57940d19636273c57c85c3096a3bec5ce882b0cf20344531896d0af50bfe00d94c516023a545a386e314c50a6e895827484f7006c1d1912b0dc6035c4ef886521c2178c18c84af025a0dcc4bf891312a6332c62e823503f6457c68f82b90fb109d68848efb2b9210bc44b886504e70c6445783ef0e19099600d8a571e5a2bb2101c01b167a2c0474a912b00362a949df91391f2e2f2c7e89205222215a415c875283f327442538a8e83eb2f0c50f41f38626478443284270172171c29541ef80362c4c0888b091742457c54a918302e22b720e4c30d0eda32c20d0c01b16ba2cfc55393b316a1063e58a8ac71b7a2c2a0c6c9f10e11062eab5833e82c743241088e7a82c31a94407888c829f374c530414d8d3622344078783182219842e28f4d193643643218eff0be202a42a08a2e82972b447688ae682871a8473a84d10f0104ce2238acc821f062c44e88c8803722ac00d40f989ee2ae2075c0d7198619bc33985e32166084c45f809901fe050a061c3b30772011c65740bd82f2539200dc01b0785029e8218b0e8037228400d8b5681430f040f680ed02c1018616191610395017635d90448037006c02e806108661fcc050942d0aee03243fb84671e9a2c3a050c01b00ba018405380c3017a03aca9b8695030a2fcc1e084331a4204e4687920d0c3e02840a6888706ca088c57040eb878248243fb85f8817b0f04219814f065243ec56a80bd1855030e02e80610866006c7bb822127220f1443391cb0192307c5878887031e1cba053c05d00c20014219801b0f2a42643f9865f014e2b8465482fe814f009c587406180ba006c0618061026603ac0538b4b14ce223c446843f030a1d6c09083b9090a2d0a075c6f901d651c407c81630fca0fb437c9099021e300421a84370a9a14c4a649405234a179a099c01b00ba01840a58b0f15a62aec1898b4b007a39ac06189d1026a04cc0c6865f15c2220c7dd81a1154236f45128b428343275c10f88db10722d0c4a393c4831b2b4c7358135139a063460f8fbb03121c1c38786d8831b2aec569831313ae00f443a83d50846273460f81ed02f206cc06489b108fe0d2a0a5c03d0186017409a801b01d604ce57493d715a611142fd8ed10d4e1544ab640eb8fca0e3c5708685022d0186061805d00361a048328061076a01340c2809280c3030c00d806100ba03ac34089cd0b42307c312842a80c31a040309099180213142a688ec8187006c0618b0f0d36171433081331696052c0c6947108460cb48a2418d94ce22320a5c6610b8a1a6c55d89d715a63b441898eff0be23da40c641338186099207cc8250efe010cae0874a8187017400d8abb0d36030c18094710266052c07c809282970c04569831315a6006c0998b4b00ba02ec34d89d72b6e22344488811101e11347b485e902962c7c35485cb0be219620a5c6f729a1030e02e80bb0d36006c030827501262b4c7688ae903de1bdca6880c2817718940a5405d803602ec02e84330b2a1da41d5822303ea068457087f31b562cb484c8b4328063d245a541a1803602ec02e942d01923d343f98b0e80bb02ec0d0805d014f2baca38405d80ba2c3c0d08a8515760e8c4eb80bb00360ecc05381f51696299c5c48d37111e223415a81850d4a09cc5a184650dd62ba466a83d91f621e7202ec1a1150a2aec1d180bb003604cc575940f00ba299c60d41a1950a2aec1d180bb06ce006c34d8f85182222343c18b0f02662d2c0f78a67101e0214550905915fa488450b412587464332053caeb0df20ecc092877f1fca087c57080a6824b1f9437c8047024a42640b1cae10d0a131c7c44125980210d424381d50a9a29049fa827a821f0ecc84c847b019d017634086571ee617dc02e832f0e3221a207cc08503dd02ee00d8ad3150a0e740b18b0f282602ec73580f91576043c092832a821f10cc0a785c50cc20ca48a240f9873a2d2c7358b0f13ae006c37f91312166274407c8b770b3e0faa07cc2b501ae3e1443a87b919863f047dd85e510be171c2b085e90aae24d44bd865912be106c0f991b100a61f6c3d540bb82c62b4c5429413161e006c3ca810f157610cc07c90991542197c013829b01762ba4ab08b42821f035c89890b30812043a0c7c65f0a4d058e00d8bff0342108c21f81630d02221c60f87f702f236420b1ca8515a60e740998a2503dd04ce03087f3157651c409986890e3d04962198471065211f420080f702f2522460f8ae1139902ee69081390c5e14d405d41178df219442a78690821f4264100865f0a4e427207cce5b17f5030e00d82750e9a1fe460f87f7257a080c215910d1821029e07c909880c31be43f285fd0e9a018202ec655110e15b4600402988fa359a00dc01b0d1e017400d83b503ea2ce44eb836710ea)))) (q (q (ReplayFast.packedGroup 6 0x2afc39987c702221f2440e83691556485c17fc445237e3452179c01b157e0bcc21e887885e7006c55a8ac1135e2afc3e982b110fa41644a682c98d363702158c01b08790a6e14e807e84e32aec068801b15762afc92c832d08a609c443d8e2b08122e3a138c01b157e1f1c08886fb103a0da4035843d1ab64cea132c5cb08ee3acc7ff91c905c2078a048c7730121080e8cf8a7e8173171425540038172000c587410f80e22ba205cc01b0172000c55d897713ae03ae7a680d7143d02e600d800316a9026e00d8630802f006c5aa4003914a006c04d803d06ce000c3168e130ce214b42799057002e13f407586230172043c290919f0cc5043e00d862d0ce2080a075c017000613f482b809b007a0d9c709852d0172043c23680ea821f00f41c8852d0a420e7c325826500362daa05cc01b0c5a1c0c2b985c31ffa3fec44887830209005e00d809b007a000c31680171c25026e452801b0006384c04d86230c5a19c429684f3021e13f466f8b9d0b8e0e3c05c410f8036000c709809b0c5a19c4296810f04e20a066b4848884e3006c1fb862c8407035c6d2410f9c26415c12d86d30a7a043a0c5c3b30315026e001809b1c2503ae8cf825b0da5026e00d809b09fa13ec31686710a5a13cc101864b0f0a0c34138863b01d6148417982c9008609741e58f8710ba48eca1d92c10b5639fc8d940eb89e6035c07580b9803618b4338887d082a3bec27980b9071109c6296809b04e109ce4a0933a84e3006c31684f309fa080c32583b30ce20cac43e840f04cb586436942038dc619c483582111376218c18b83191df622bc2ef409b813614b20f7c703226a15ca01ac0d1059200d2087c01b03be18b2068c3b30501026e00d862d0ce213cc04d863b01a2146c1fb40d180360c4c316867104e215ca04dc01b0c5a005e338921907ed000e00d8017155e2c4c0388add064a005c5578b0900062bc40f78795114a2c5400d8b13155e442473989bf1fc6122c4c38923093201c456e8171152a53d48588fcf240a00ec3a1812d05ca3bfc1a388771a85005e00d8017007a026c4e58b3d156a0e8c53f8a1f059a01c4139919f15c5026e00b803d0722000c04d8301021e062c1d180d11df601c45ef867103e645bc5118adb233e29da0c5c1c90316011a087c01b002e000c01e809b07460c041c88a890316006c5a386e316020e8c54489df01a258548cf820b066e2bb40878864831709343bd845d231d026e00d8a05157e26bc5608aad0ce212d45ce8cf71dfe217c55c8d5d2b92179443e87d51f7606644cf8a1320b23a4455b40178036000c00b89cb167a4fcc55a8af71ff62b8c77d83f710fa21e43ca88a5081210545158b3f0962491477f8fbb004e17940c080d726761c1c4e88acc802f229400d80030316080c00b84b50032026c5ae8b470dc622045318863144622143398efe8407000c0c5809b0036000c0c589df16ba2c0474a87fb040644ac3b6826515ae39ac13d85fb0b3e2bb414d813505622e747e08fbb0b8e18da158c01b13be197c339833f169e1e1c03f429b80362b5c18989df1512587406b8cbb04261ee42f2427b80362d7473589df279a1d9c591426580360c343b680c31d221624a6282648317006c5028abf135e2b04556867119de12d45ce8eff02221f543e9887d10be218c2e485c7179617947dd81991426122c4618ab70bda2a348bc8e911551000e00d800303162abc589830102e209d60388adc8317000c01e818b156a0c041d18a7f05aa09cc4528b3e84e7006c58c89111679062e4528003072200f41dc830105020e8c0c5827316922a2c0f986e305aa3b8c432427380060e4401e83b906020a041d1867103e609cc2368a81134e1b8c77f8efb04ea219410585dd22122204819881a84e7000c1dc803d06020e4414081f30ce211a41398efb1dfe10343ea866a84e719c458d82718b8645ba0f9c671067236220c5c01b06ce2d745a38a890dc60b549e694c5164614244488f2d110204167ff8a168007000c58484fb114a2c5400d8b13155e39cc7f189bf2212122c491849917da232c217807115ba05c454a94f51f9e42c417d803f04be0d444b6870d05fe002c10d8313048e40cc50986a7132d000e00d83b90006272c59e93f31ff62b8c77d887d07ee21e420484150f2a22945158563167e3d842b3924514b23bfc7dd8b190bca060428d80d726762cd438381a91599000e1dc84fb0006005e4528017013744240828be701360a6a082c86110c609ca00bc01b13be2d745a386e32256220400b888510ca4b4435391e71dfe225c7a78673085d005e00d8b5d2066218c18a831303160fac5768ad70f2a17ec8cf827b1511000e452801b07720fbc5f3801700063bec038910901362194082851b11ca0fdcad08d0b0bb607ca04dc85f0dd2026a082c01b23ea21947b28adf0b8a21e41fb87c701b320741b4400380360fbc00b8be70e660ee427d8b5d0006146c1e488e514ae2a2456b961d10ca32ec4e891b90416084c44e859f0bda1ee47dd400380362d749e694c51646020451d8783220a219400185091ffe127c0828270802f2f9c1dc84fb002e03640b1c51b03bd0366884912b04ea058c04dc6e70136136200bc01b17ce2a949df912b1b2e0d1c4dd8d371cf63b0c06c86e71e4225b400b82b10ea5108e00d8aed0b122b5a1f7c3b907d6) (ReplayFast.packedGroup 6 0x2cdc195807725060bcc17d8acd068a3bf4101432b80362cf443d841510f219dc33a89cb02c20f9c1f1890724a10bce8f392831292080c566413d939614bc4758507124e10bc58c93cb0f060bec17989e70b9e081426980dd216204f46258efd132d0bce7ff8c3524a107e63e380d90221041600d803304e21ccc00185d7020a2d544eb940f154208449d991091fc639cc7e78b4b085e141c24c8985124e252c17290b10ac21a94446880706d21f1c19f8dfe820b41640198271020a0cac00182b503f221e432f887b082e10542eb80191fc6141c24c8057123e252c4af82f307121c4438584a510c22e9a1c4c211041646741c480bd81b201fc3f08e6708aa0a7405e4389ab222a7c38284a902c207642a1829110222ee2179d4ed1bfd07e63e381110faa1f4c37d80d928ba26dc4348311065e381c1a381f91586122c43b82f28657006c82c8003006609c455293bf15da0cacafc8f9710c2295c2528d9701b2032473386830bed0cae00d8aed13be1f1c06c8b4f0f9608dc1928b01240a0ace00d89df062604b456b8925233e2a2401d8efd056642c2192c76b0c42354c5f294eb18822bd2082d059006609c439980030bae0414884832510f221ec0ce832b00323f8c2178507067626144938a9704224ecc8588fcf05ca0cfe01d8742867721ec43c819d221210bc24c86a1207e04b419d870b19ce0d2a19dccff187a0b8410589e70b5e3ffc46843378676279c432432b90f621e40ce910900320cac54b8211237a2f6c6ff432b90f621e40ce910906561c44384820b0676217c3738fe3187a33fc7ff89f305c22342195c19d0aca1264350894b178a1062192d1090e66000c2eb87c702221f243e9881d06d22b7ca2e955b15222fa46e08cff0f06141c24c8917124e26344a590b105ca205c0058743189604f463741058036416401982710e664efc59193cd111a1e0c448803f2bf2217c3728fff186a078a01fc01b100e2bb44ef87c706d22d3c3e5880f046e218c18981048067006c019803f16721db459f8b3d061a054a133c62104cd00fe00d8033007e2d745ab860f0222006c7158b5c84cf006c28d8d5317ca4974a7585f30bea355c34685790b7218fc401885c807f00fc138910902ca01c4019826713ae2ba42c486650d363f8c569878309160bce9418fbb0bd90ad628d862117ca0fdca758c4084cf0c343b6815283271f1c1cb811082a738cc608888b1c5619943e383948213172c3558eb3186a3ffc3c181e2807f006c5aa803301a22b5c13889d125060c4c13389df0e661a6c6088e331da210fc8e281091646029401f8b011eba0ad40a986670db206540c98348856b006c5aa876d0e66084c7329113169e078c20487870b020636154801082a712b4297842f0bda23ec4b6858d02d61c2c1058152807f006c34d8b550eda000c27d803f12ce2e8c370818c8213304434d85cb137a042461a849b07410426084826484cf00cc138801b16aa1f1c0688ad70d360c4c186876d13be38cc403885d25063b442d5803f16023d7436b82370cce084c62489da807f006c0688ad7000600d45448a290dae2c8c32f8be50c421a72019c27100662cfc01f801b1c562cf201fc01b167a044437d87c7167220743de853b02ca1e544e587330cca1a6c71990031822191c3c18a2b038216b40f14033803609c4001803316ba38ac00d8b5d154e4ecc5a886fb16ae20743e387bd0a7646f488489e302ca122c4648507124e10bc10885d72162099c581803f0a360d44592896d0161099e8de910902ca14bc47d849900e20844902803b025a00046cb834711a621dc8dd4033806638ac00d803304e22d5455293bf2bf21c4442f886114ae1b942528d9722260bcc00d80c9154a0ad413342f3803615942ac84b30c862c04355851b16450ad600d87330006102c576869b09422b5c94188b1127d099e00d819913be141c49c8edb083502a602985670ad21574386921b10be1ba437391bb0c9223e40548658806709c439980030bae00cc00c82670faa1f4c0b281f909160ad454792830bda19947dd42b58faa05943e98507124e0bec24c894b122e122c3e482110016097c4ec9283046221dc2f688d30d5e24fa133c01b00321ccc9df8ad706264a0c82c82370d361f2c2b385691ef624fa019c36704e21ccc00c803302ca1f243ea87d300e2141c4a1898d0d3630441728c3a801708447e782fb04be091c00580010dd23bf45af403386ce00cc82c869b0337099c608403380364efc55280190f8e15a40cd905915da08dc34d8e331822218c18c8783100e0ad45a789db0df601ac00a82b30f7a536412f854b045e004401983f0856b1a6c0b0879711a9066e0cd819d069d09c6179827115820cac55d876d04b20c3400d8abb15522ad44d78abf0e660c9443c887b0cbe067433a8e6b066e0a9c15a91071b3a1c2c5558ab910c220742b5917906d201a44ca8179087610fc19cc7b529c90cae55d801b157e0cac1588878866f122c4cf89130636111465c917901a60912195c01b05e60c343b6827115522b0455a89af157e1f1c08887d319e616ac21e869b10fa3b4436d819512990bce00d82f315762ad4546827115522b044d78abf0e660c9443c887b0cbe10240ce9059155619d4735899f056a083c7e78ab9132a207421f83691cce05e48bf843a864b006c55d8aa9156a)) (q (ReplayFast.packedGroup 6 0x6c37191d11102218c8df85571306154c806893711d64b444ef87d900a627542b1841b069202b450e800d093a491436b8c5f028b04dc445878e8133006c5ae8b4f289e05f424e8cda80a3006c43192d104b2220437191d11c7a1a6c608805123ce39ac0e28ad70766467c3d18a89045e05146808f4f0dba317428080988283006c5a380d310c64b4444086e323a22bb4734855300fa23ec48f814115ae471465c8f4b242630440d8c23f09ad050600d8b470dc647444408e6900fa247c2a980d310c64b442fd82590bae0d9c0d1879500a2403451b829309a212746a385d5151202b405b80b321de05041f4840903c210fcac740518ba201420d1c01b168e47442f48bed0aae257c5a7944f1c7a176443840d380362d1c3718f2d10ca2bb4189861d15ad01de00d8b5d11021b8c8e889df164656bc61e8b4f00ee172c2e685cf01a62bb40c0810515ae37bc19981979d423172082c3671936197c3d994d881a7006c44086e323a2277c734880506e6082c5e4870d0ace034a03bc6e310ca441418c81048067006c5ae8019168e220437191d1157e277c00185d7154a4efcafc9059281a32942b3823710c60c4c18b831915ae041403b803302df0604a6c816b8cfe23c2019c01b13be159c11b831910c61a6c60888d5092a00cc666410580362d744ef8b2303623ffc45c40d981b2017e209805e81b3441c37191d122fa284c3ce835a80a3006c37189df0aae17a44c1812d10ca4b44469820b00a22f22069c01b13be155c2f48983025a4b443ec40bf817e11da05ec86306463ffc45c85570bda38d44af83730a8e128a054cb4913462b646d8831304722e6c69a81c5068e097c6c7880b0a0501de00d8b4f168e350c3e58bf113be05f424982b3199900ce00d8aed13be0acc05482368033006401988a516710066069807700662814795807122120594452801915d2199471583f70f8e1f4c00a816f085e0ec42c4853b11ea1a540dc8ad30c8e070c58f81bb0179034e03b8033140a3cac038910902ca00644528aa115d24ecc8de86651c562d2c217887d0f8e1bec41688f5081205bc00a806b076214ec62c86950372213c3238b1f036a02f6805816a80ef006c72e8032807f2b7c2c48ac8806b11144b788908067006c1388003006600d45ae8b57167e278c01f8b0300e244247398aef00ee1db430785c116a23b7456c86e505a63674254831310ca10bc100820b04fe181c11780b3097901de00d8b5d167e44244f18b57154e068410891bd0a0e249c85881972afd00fe00d803513c62cfc5ab8b5d006609c400185d709f600fc30785c1027a04445a88ad9164a21ec3728313082a105c4328dbf0cea0c3a01fc01b006a278c59f8b5716ba00cc13880030bae2a9ca378211221239cc8de8499129607e46ff4035803600cc138800300ee00d44e58b3d16721db418680d1159a00fc09e819310f6460c20a841715c621e473589d10cbe19d405e848b05322cda01fc01b167203445668b3d13961ccc58c93cb026633fc069887b1bde00b46e0841510f230f44e881e30cea1b142c8911e806b01dc0198271007e00d406c810513ae1ccc03891091fc639cc43c8ae90916197c2c48ad31cd6274414c8995169610fc03f8831053a461a082c0d913ae1f1c08887d50fa60c7456983131cc201c42178ae91cd627441b48561100e1a9444640d993ae061458f8cff00e237048848fe315d222443c1842f0b122b4c6f786c50ac216446f8403580061db41868035027a064c001813d0bf603442eb91091fc639cc06c831317ce10bc052896d10ca24a424b870881b321e432f8e731fc6442403889b316fe2b1421780bd1232256c56894ff0dca36740b084a923621e9410581d910220a4201ac0d1178601c488480d310f221ec32f84171fc610bc2458035020a39ac4e887430ac20a643528c43111a10fc2c8911f15be2c7406c87e11cce10ec0bc8338820b2b2419d8ac4806b01c4069887b082e03445e1848b085e102412c84fb006a02640828e6b13a21d0c2b082990d4a310c446843f0b22447c56f8b1d01b2399c1988a00820b3c6453988910f06411c46840d381a20c343b687c7022207e437d856b0c0633cc56f955b242e2b0c2de8cff187a00d42ad403f803609c4019807704b2000c5aa80d115ae00fc082813d1602006c4e88e6b0e66034c57681a301b202f43418e668347006c52b8b4f0e161c247328161041612a425985ed1236257414881d881a7111465c8c4301a613b209ec76d1aa613bc5f2925d13ee2a8a082c01b0f8e00cc03b827116aa00fc0688ad7020a006c4e88e6b0f8e17ec1898b550eda277c12c8733027a2bb406c8b4f0f96058411b807d0402082c48b827f048a092c25e8375154603f421f861f17624c8a09ec9d116ee111462189950aa2158473287cb19aa10ba082c325000500fe00d827101a22b5c189830d0eda000c59193cd1da22bb46f789d1111a201c01f8105006a2c0481f813d032f03643f08e6725c61a0c0f681a2827b006c4ef8a57169e1c2c43281610416173c517410580362c8c56b8a890f162dcc6f8403f803622344038c3d15da277c3e3803f01b221741ca8213169e16ac2b489570dba065c2174077800600cc138810515364164571801b167a2ce40fc89cb0bae21e432f86750cee21ec20a8507124e04f415a8af7017a) (q (ReplayFast.packedGroup 6 0x6c3dd424f8036093a0edc01b03b50c7600d89788633006c588431780361bd2187c01b08590bce00d932885d7006c37e42e580362592170c01b1c490ace00d8e948533006ca624295803641fa148c01b1dcd09c600d8ed884bf006c52b424580365932121c01b2c29090600d952c846f006c685422b803645ca109c01b2799082e00d940c8407006ca2741fb803652320e1c01b1ec9070600d9574836b006c8e24081803602020a2c01b100504b600d8b4e8227006c5a3410580362d7206ec01b0d2502c600d8b3c80f3006c82b862d0e6601e40bd863d002638ac3718dbf0cbe38ec34a86550a761e9203cc52d00a601e403b40978d3622443e987d50cca015c005895f0bda39ac0e081c3013901e600d862d0cca415c399887d081208ac31d8453065a467c99d83ff1c3a0a74ac78253268d01de06d818110821adc04b4053803614b45dd862c80171f5436840018002002c59c40338d82282c5d48c9118ed002e452800a803f060406d87e70055002e00d8001167a2cfc00c8b35156a272c001800b27962c6467f93df101201c45718891087e036c2e5879e8017006c0008b3d167e006459a8ab5139639cc0058e2b200638f4515856314b1002e00d8001167e2cf400c8b3520662ad40388ae3000617ec4e5801f02de2b34b24800b035246fc37686ef0bda02941b9401f80362cf459f915d166e044444686a70655002e00d8001167a006459a8ab50006175c5669649077a006c59e8865206606a48df8553201a17b448588e71ce6494433a88790ac6002c10b8c6f015a03742ea849d0dae49140a2873a801700c436b40018032000400588a51685002e00d800b16aa00640058bdf00023cac3d48795140a3cac0b286e307be01c43328fe31c56525c43e84990a0e02c4204891f163e007c5eb8ad310c6234c105823f1c7e0dd40ff82e10529007e1968d4f100e20cc359924080172294000c01b0c62006c00c80030066002c3718bdf07be014c038810515de39cc7f1842f00ee2c940008ed90e1621ec10583368003141c4c6842f09321b8c2eb879500f2172c18789e7030205ac00094d9003e2b6203cc86517ba0bac09640779fc639cc0388aef0dc60f7c5ef811300ee01e455381a10c3a2b620d0ce6d0482294a03cc6e30422268a03bc01b0dc621941ef8e731fc6015c4af8507131a250c48f8499129610bc03885d700ee3b645a88edd0e1638ac24b84b9041628e44c940778dc621942fd88e915de175c3ca829500ee2a9c30e8ad900f210fc42083750f1e160411f80b3103222d432c407980f211441ba823f11a6036e0c0816b01b501e63ca8bd90dc601e440c873b093a1664272411386262b64229831117be1b8c24c8507091604b44c6813f154e068410889a3022617b426f8b8b18b9044e3ca807910322e2c529410580e21b8c1ef801917be000c2eb917d23a22204739866b0932141c02b852f085e1a9c8f38e6b11d22fb448f895f112238ec14a81c5038204140898077036a070e2e886650a8a191a0dac5fb0bae40341218c5d093a0294494407790c6365c03b8a1c822700645ef86e307be01c48be91d1110239cc33586a723ce39ac44881c5020a12645f68865025a0504089825903f6317426a879282270c440018891087e2f7c08981b5030205ac86041b58222457c31341418cca0272089c499025a0c4490b919d20a648144cb8a74820b38ec4488c9b0dba19943618df3163a2b2456f8181020901de108948b17e20d4424b860680a700cc00586e307be00645ef80030bae2b048e8888100a6218c06985fb00ee35e433b8aab10fa1024164818126762aa48df85ed0aa6044c485900d04b208540da870c826f1a5432e41139552218c54689fd04720de424e80b30ba9034e37191d122fa0f7c78d8ab11b8219ac065c05723ce0c7cae740539582002c00c8bdf0dc600cc432831100a601dc6bc867715560fdc43e8409228a02660c0840105da210455180978a9e197203bcac10dc60f7c33586a71cd222345559267003645f4335899f1cd621f4554865f087a01fc0c08d0c80a71b8c1ef8f1b156237047ff866a801700cc00c8b490006175c00c8ab700a601dc4e78fe3221239cc24c894b0916261c491891300e22b942fd800b153a025c4e88098812f44244e78fe31ce614bc038848b130e10bc47a8097201a256c48c885f0522032c17287c91d6a36740ec897d1335032e88489cf1fc639cc29780710916261c21788f5012e403448989230932252c0058245127a23bc431885f05322654681844f06f202cc08985d504363eec6258709026e21dc1a440978d3638cc91e85d30cca1e0c40b858d0e8e0dc2005c85f04224ecc00590b122be27647e782e5252a025a03bc0030bae006455b80530bae273c0388fe31ce64424572842f00ee2a740658865014a25b2065c3130133187456740779fc6442473984991296122c4c38923122610bc10893b300163f3c63782e5062621944b680cb0e85014e4e793c9163637047f191090f0601444318dc122123f8c21789e704160d1c42f8507131a1e0c187833b1b3a0b9443b88c480a33ffc6ef40338036006400185d7157e2d1c5ae86e323a2220401980770bf6034c43192d102820f54028861d15ae46fc2a9855700fa40344af891f052202643ca8053248e06d624b80a50ba905f6551865c80a7) (ReplayFast.packedGroup 6 0xd265688931151d0cfe7398b41159e04f685682d3027a10ba19cc367061e066e34d866503350c3e229832d160e4cdc597818107e2366c55142f980ee0054176c69b0fba1be4608888d00d710fc403942100d6089477b83310842100215bc4c30eee18842748e412a52219c2758b4d0d910a864db8ae5152239cc498903315ce1be43ee939515b60a4c56182391cd606a410685ed0916140c2d886750de60be2149cae5015b24c43908ae6809f044c1098e3b0259002600a8779061a0024560804f156233fc40392630df21f749ca8278809f002455b905515820c3400a8779015a2aa40278aad02a640cc0d48e6b00fa155c2a9891f12be23ec0d883d500ee2ae493186eb10e2302c16984d50a86336c3d287d1223106c65548ab720aa2aac90b94b9088a32e47a5879520e206c20cfc23f0525013e5548ac1002a013c3108035155502b682a89af002a18745558d79206639a485785ed005a027e3908ab8805b055c169848a8053130c1bb862109d20dc4a9484eb2599002618680150ef200a408281130012084c71d888d025a201c37c87dd13c221749ca84a50b5641d41878504801300a40898105186e0c3400a8779005a429c189809f088a06d4226844b009e41d40d9812d04061bac0b08e330e7a2194285807d0aae0024056891f12be336c1a482ab2231027e04f84c32426223c09688070df205263ee8278813f2784909812c805b0c343bc83b30c3a3b3401684c3027e0ff4023843f259a24541418c110d6e1c941c2861f0ee237aa016c36702261de412c89e1025a1bac73490af034500a600a8339005a052404f819f098a0cc462a802903ed067e04f833902920054016830d0ef227840fb8153033e18142f7867f005107de3f48b4916a22c0c5928ad90dd6136c15b83132a2628e439f85cf0b9a08fc4f783a906e61ae46f9419f8ef22784016830d02a600a4072867f0bed027e0a48015067200b43bc81b303ee131404f80470fd20a845a48b5116062b6473983132a2628e40cf82bd9c5619940dd82bc833f0cc426292e3033e0604200806908fa3a1a150c4c5005200b20cfc179033d00a619892e3061a1de40a98181080a0bb4200859b00520a820cfc6831159027e1e58625013e067c4b1409f83da027a0fbc015067200b40a481b30ef21fa40fb8b4916a22c0c56c8e730626544c51c82d3067e219c3648201043e27641a584150cca06ec1bd433f8e4e1cb43e387fd040238ac341902918dd07de0a480150ef207dc19c802d03660c3419f88670d92080410f8153069706041a5834f8d0619fc034434b8bee2cbc0648aa3128a0d3a19fc0150e4e1cb43e3820110f2197c2fb80c91ee631bc1a58acf15a20c440a9828d90122cea0fbc625100106ce18687790df21f744f084c504ae0cc4971896302ea0a5c200804708fa0a0a0a4c015067200b43bc825909f6130c45989e1009e1fa40a48b4915162d445928ad92cae1bac0838bd506260de443282fd047e173c0fb4149802a0ce4016804f0ef2130c18681530366219c3648181043e1c6c0a48891111a10fc403840110ba16ec97141b389861de4632872d10d21ff410083110d0634cc1a5404f91661884815804f09d21ff486b95290c2618643228069108219fc527868c805b0c343bc802d00e226dc5728aef15862b6c19f89e10366129456f955b05190cfe6ed89b715ca2bbc5618ae728ea22348198e6105a61a9c108833ba15a10ba0d9c30d005a1de437c87dd13c21ca4262820112c601c4074830d15de2b0c4ec815308121a0c0bb81b304ae406c2468b94805b1de426189e106761fa40388aef15862b9c0168ade86771de4310902b009e0cec3fe840f0c262bbc03481530cfd0ce618680150ef20ecc038833908a60cb430e835106b60e2426186c9043e0524a3b833f16a22c943cd910f071f0604af1438986b60d4430e845307661de402386052c2e245434f83710e3a1314971896302ea100a1b8c7790bea3adc3fe90d7245e1c9a1adc32d08a60ecc3bc8bc12b82039491780c70e4e05d4262896286a31de437c89e1098a258c0ba94d8867f0cb41b388910f06326c0a9865f147d0cee80c865f10f90ce61b3830d0ef201c45728aef2066073457386f90fba27842628c6512c603a4471918104f107369098e3b039a21c206dd4210ea1014e2298d4c802b00041e188a50136000400a85730e06415c279800300a6036c3698b2709e63f8c29680030ae60ce4133863d1cca2f84739842f027a18ec06893b30c950ce659387c702f607e437d881d0cca172c199c7bd0a76190a06dd0571da24164068863a80a714b459384fd00a6036c133827fab5e18f2133c8791c56197c00f40db964e1f4c3ea817b17c239cc21780db0c7606a48198def0ac1036e739845300f31f241ea807901b5005600a809a8423255c7458560827b39ac1f1888d111e1a945c9409784ce04f203cc69b20661e0c04b4015800213cc001807909fa00540bd863d06660004279852d164e000c6df8e2b0cbe367410082110c961db409e827f04962a8c5974333800214b459391830da50056000800309e601e427e8b27067201dc7158b270cca207428d86fb0f8e0ccc00a806b1ab61bec99d83f30ebe20d4991884105510ce60008052866f2eec5934333861a1db40c9401b8036235a093c01b024d0cae00d863e864b))))) (q (q (q (ReplayFast.packedGroup 6 0x19c443e840905720fe460e86ff1ce607440518b1b16822a7419f919f148e2a0406b858b1421028e338887d047639cc15c8fbb1dfe1bfc13a81b1014605b213ace730ce221f415c8fbb07f230741b3828b0bbe179413a919f219224c458e428b8dfe159c0e68a2a84eb035c2898263926229ba09ec67110fa33bc15c8fbb1dfe307482c8a912a322aac4988e731456159c92285df0bca217c06b834513461c1a03dc015155e422c4df8b0b15ba2a54739893120662c3403d8ac72b3606a4941820d097a1584217850311fa19d41318879248a04ec0f3407b86ce066c0d940418012010482b8e13164e14b400a807b027a085e0bd8cee827b0c3459387790df21f7409e863b0626095c10b82738e061c5c446843f100e063212bc69b047b19c41ca42178fba1be40fb840925c60d1c47882010af21cc20fbc1150d6e2a8c12b884110462d8a09ec7dd061a2c9c33887790c3a1c0c1ca407b964e19c433140418012005437f804116922c5408289e3052a2b047fd8fc115de3bec170887d0572102411d81d116a21bac523823d1e9224ec4ad88970172171c771813d15b208fc1ba84bd038a114403d880d051507463ca8a2b0ac6159c36b85df0d2a171408a41bd84ea422a0d9c6f90fba114c0de4041801206cc020817107aa0c3400a87790dfe07dc0e8804f07f2054c0d88ab083a3270c3ca87dd116e085c089907d042602048538c3d0f060dbc0e842178ce221f41ca8409040b1a5408a41f7801201040b881b307aa00541b381e1009e19c41fc8fbb1636073458e41e188a61e5437c87dd116e06f60c68181100e5364446854d026d06ce0208009036605c20c6c7bf0f7a1cdc14e854f084206320d9c30d002a1de437f81bd186e044c81981e1025a1bac71d92130d4e10fc09f81b3214d07863ca86f90fba22dc0c081e10d2a045432b865d0ade4b8a0f0c88d072a201c32f829b0f7d06f61ea830d02a633bc3388c1d0f8e3bfc43e8fbb072a102434a8115027a06c455c8aa9156e1bac90981b386da21c20d8ccef0ce221f415c8fbb1dfe307477d823b067e05b4375880924263d24006801f142e171c4ad82d919b505b660e867114562b442b392450352179406b8706827b114c8cf8272822b060432e854f06622ed2020c0090082014408a8125955e1d5482a4115862a01c4089907d042637a4845405195ba3b341fc8ade808300240208051135e2abc82a8ab715562ae43388cef0d7e055c3e786a51af201ae3ce921280a309640288071022604b410186eb1cd242bc5bb81a280a3070476689b715ca2b9c77f800d07ce1a940e64041861a00543bc80090dfe1e5437c87dd008226bc5579055156e2aac3388cef02a63bfc6bc887d206642bc204841100fa154c515891f11f6159c92281b10bbe078443185c92b1e05b421f92cd07d20a1c8b04041802a1f7437c8795061a1de437f8051062a01c4089908b116e40cc73490af00fa154c2f4890f11f623cc4658115008209e4410882323022a8c09489ac8083096427d804100d5045685381b51e962ddc8fc806c80d70c542fd825906ce0b5483c8cbb024a34dc2058115000e085a028c0150fba1be43ca877915ba07044f08729116e129410f85e5251a035ca3f854d059629d2004c009002a14b409e90590da613f482b80510ae61c0c035827e80a31b4c27e82f90c7a05ec3698b271c5614b45f08051061e18ea035c7dd0df222340358890827b13f482b8337027a15cc28c827e827b0cdc27e8be1164e12ec30e863b036618f4028d0331cd6084400fce7305a60cea006ce73027900260048015001a007c5a4810513c62b045928aa728de39cc0288b510dd60b4c9c48425056e2c0c0fb84db1472534c11781bd0ac20cea0dec4db0d4606f46f98a8b01fa364a028c9e30df21f749ca8b03138226e40b78ad8803f00340049059002a02a4028801f009d01460049059001a0a3400a80a9003e4f6c0288ab124c633fa028c0512066045c17689310f1a39ac3a488bd1639014673989cf27922be458d8b41153a1e0c7ad90ad07ce10bc245805123ce07144f389230dba182c102850121610bb608b893113a62bec58e84db063e1a84467877c822f2a7cad78a96803f1f74176801f02d6045c3418068851b00540049059001a02a4261877713c20a3419c8aa917862adc5588a8d24c6281a19cc01509861ddc4f0800920b20034054828d0fd20adc71988ff29260cfc1a4831316a649aa15bc77709863d5c43386c9030227e4112841f08090a363bb84c3065a114c64386c88153556c4db8ae515be2a4444688910f0631cca3a86f90fba4e5456d831f1372285a006c00920b200345609055156e2aac17c8ab924c60ce4375958a801b17ec00485d7002a0a345a4810513c62a9ca3782b7160639cc1a58b510dd628e49c483711b622b64054831319ea081415e8f4909aa02cc006437193c604148cf8a8b00760c3c1a8c665175e38aa1a5c1051ce6278c37f87950df201dc71590031b5228ac6d885630ace3d6c07e8fa30a0a1a5454584d10c4a185a146c00920b20a341058113212e40cc17c82a1825a36f40e6428d802a0a8419c82f90dfe1fa419f9033069239ac0d4856112f60cc41468e2b2006296471e85630fad0a3619f9033069206a473585e9062617ec2eb88690dc221940c080a511be12741468cf5153d) (ReplayFast.packedGroup 6 0x14841cf864b164e00f4038861d0da501de1c88f6d1a8e168c03b868d03ba40ba03bcf6d15460136090919f08e61b4a014c00900ee01345fe8779061a00a40a48ac102a64152014c009072200f403b804d17fa1de40a48ac1156e00a404f80470a6a585c5519458813f002401e8bfd0c3a04f499b80ef1546187a014c00917fa0c343bc803d072200a40238283045e21c404f4149801200f40268bfd0c3a0c9400441438fba460442e413d89d64b3409f404d80ee002401e8121233e03bc0268ac120aa49643bc830d02a6042a026c009007a467c09080ef009a01dc180810b027a0414089908b1c66202445b413d801200f41b3807103362bba085c30d0ef20484551861f027e4b342d28597065e21743fe8177052d01de03b810b135e2b0482a82b11651042e0048003009a2ff401e861d064901de0018009007a0d9c08589af15822ad482a8975156e0f7c81981231556073403b8ab8824735e4734866a8217000c0268009074629fc83c8a810dc62124192807702210136004803d07220132077c03d14aa11cc1808aaa81af1ddc31084e9098640ac0d785390b760caa004c8a50011028e5a089d3163a2b4457d89b9153d022e375866505a6400c5e18165084a122c5648a97127a0c4ca8981bb08a22e6a040c03b06a101ee34b879a80df06f4557405d90f221f420990af02cd01061259606807f130457f402190f21e9432f8b20802b2a544988b0c801b01c45728adb15be51d46418ae6801300840068009002a010402e803e808300340208e130042415c593801500121d84186803f0fba095a01fc03f164d01060068021002a0024593804100ba00fa020c085164e0c34020803f82f638aa010c00d164e00847098015001200fc02e8216807f2c9c709801500de085a010c015001a415c004802120b228943694021802a021466486f7061a258c0c580410d0618ec01087031da210ac3694021802a332437b89630d061d8401f400d801200540068c37020a415403d869b0102422c7a6866101ae009c83c814d07aa096c448802103690206006810500f61a6c00a80090ec21bdc608888d100e0204045907d1c8626f2045c0850092425c83a8cc90ec21bdc64c8ce3195a13440858069044a3284252907320f218940f680ef096e0562040c43f010a33240c581b525c633245ac407b801a41540828c37002a00243b086f700f6422c05190591d9a0174045812d20fa084c14c80810a1230f43c18fff0bd2285c18985f1021a0bf432c40a3a116041461b87610dee01bc09680a308463b344e88313024641f414c808105fa16fc2f88a0c82472fac55181228147422c37b8e690146050c83e40a38b3e0fb4853407b801a0414004801500f641645128ecc80f700540428cc90ec21bdc18689630316010434190a7007e41f464e842b1d9900fe64c8beb154605cc008400d80121ccc051800d027a2c544f180eb1581003600a8009007e01ec02e80a30ec21bdc045800d162a0a545608b511dc6178443e88790f9e0cf415c86f110c900360068755155d00360bc801502922f0c0b68eff001905e658683f9163900360068f1907cd05b6ad0800d27e105260a4887d0812060499d41498ce24fc40e189bf19fe1a8461e880707c6338c0e28e4c81173264420840701161aec091407b814600fc82c801500121d84399946f24b22b740e089b719de0174028813d0f8e01ec57a8b6f065e04a46f186c6814700540048a25014504f6332869b11fe22343c18eff1f763f9c0f183e70d7d028e00a8009007e017482c80850ec251bc5489259136e2b6c739807b15ce0d9c16990ad0336122c49180a32ab62b7c4f283e711221e0c11791e7038a42d446686dc81471d8437b8b6f02521aec19786191eae27142f580c680bb18344fc8f9c807f005400487610dee017401f8b15052a2b043078d5f10fa21e477d841504762d4457787c70f9e16241818ad9027a028c7c281f4827b278c7718b25109a17c417a40a395ea048a01fc015061a1d8437b815300de028c1ea858902e22f0c3388cef07f21f1c18183950d2a048c58e803f001a2ac2091cc99108200440bf865d0cae048c2b780dc814704f45558d7907da028a09ecbe907da01ea037c81d0fba0da42c98f9c80bb0c3400a80090dee33240428963031601745608ad900e22bbc971833101d22d640ba843f00de031a02ec189002a021466487610dee054c3418041014605e421d842b0cae2dd402e40a3978601ec5558aa9157239a45bb815705a6312203dc0711586003457340418ec21bdc40e814880130054004804120b201ec82b8e13164e085c36987dd0df22c9c33884fd013a04f40518272827b171434d888d100e0cca051c1810146108497187370a9a208c0be40a3814607da04ec3670366171404e40a3822a0c14551407b8082002400a86ff00f62d2458a810513c60a545608aa728de3bec43c887d0572102411d81d116a20b4c7a49389148e122c44b87b112464e1a03dc0090082416403d80150146082c82a8113212e40cc1509033186e1e5437c87dd03c222dc8538181062608e49d7928322f212f421f85610bda155c2a9818d124225644798807216a281c84d888d0e8207f444e84ff2ab21802051c0090082416403d80150dfe19c46778c1d10fa102409e80a3156e2a3435f89310d2a1a6c08a8ab88147)) (q (ReplayFast.packedGroup 6 0x2021c001075a0c9c01e8bf5081249b201fc087000100f6019800117be0eb41938e0910de155433f8aa3172204446e9803910f62cd459f8b37082610448e8806a8073000491f8b4116a20f7c091403380020eb41938ae31c1221bc91f867f15462e44573401fa20e048a00cc0010c420c9c437813d15461852009c3350001000e20f8e0c8003000400183c28013479c0db40018006005c009803d0002002400c80031e56199451294968027007c0048a05000200cc00980390602162419240399e56006437f9477007d004e004845f140a000400982d10601004e0198009140a3cac001800100320214009403380121494000401f801228147958001006600e401e80190dfe007c5e1803f8006059457e8185163e400c7158f5d00f628aa00fc001007200cc0048a0500063cac01e8165178604d45698afd03ea19948018e2b06262c3c43e81bb0c4a007c167822c807300040048525006628147958003030a024c0094033801228147958003000200cc01e8019010a012c0094033801228147958003000202441808019010a3f740094031983a26fa009c153161d003e56483f9158d003635a844911210006001801700062aec007800d0026225400086ff00062d0c4eb8ad31542043c542831304724ebc038820d1cc210fc6298379163e040c018809b1e5619940758e2b10fa2c3c3e3840900720b4c2b3856316963e8c0198afc807328ac2839513182d00c611c837901fe040c9d7858f089625442b08503006241a42d3400f80123cac3328a05001a004c44a800100062d0c4eb8ad3150a0c4c0758e73292e28a458f800f005214645a54029aa2628e415e4013801228140068003176e00040048f2b00061994a4b8d6b049d00360018017001a004c0048a0500123cac33288890e2a000437f80031686275c5698aa1021e0c4c1068239275e0f5443c8e6106f203f40e28029030a022c36b8563145500a64eb8f2b0cca04d450f8b0f0c4a2fbc30c84d10d2a06e43a086d90dae0b3c2c38706802700340048013076a093c8cf89890c9e094a006c003002e0024795866500262814006803d000204d40018b4313ae2b4c18981f502e202ec0b28e2b200621f40dd89a515fa270458f801f059e43d40dc9060803f199446286990d5a1c1c922848a8027002479580030cca525a007cb4315fa003c587400d80123cac502800d0996004c0898ecd20fa0c5434b85cb10ca28543719075016209bc01c908a8027000c087400d88be04fa004c09b000722940098009000600f400687890a5a0e7c290801f09961b4a00fc0130012000c01e800d0a5a096c82b40138006002401e800d060228140048003007a00341808bfd20b2132c555400d87da0342001c8a50052002401e800d0a5a415c2b9800309fa415c59380710da6146431e817b002621ecb1884091341000e296800909fa00f40018b2700e21b4c13f836702de172c0a0400d805200241c8800d135e2b0455b8f1b1562007c55a804317fa29c41868779007e011c556828309b60c7c6f9822f1122040439f87830a5100fe0048029001a2adc0218ac1003e2ad45fe87791562013426189e1007d0136558905507f210e2021cab11e362b04004803d06ce04d4021804d1559010e560801f156a22cc092401fa0aa26bc069400d8052002401e8367074601e40068a7b15162a04350801f009a29da00fc009003e00fead780f8803f1a8400483a320f20c043bc830d0df21f749ca823d0871003603c800906020e8c014803d013e00fc037804306020e8c1b3800d065a114c0b8801f042641f40899075053232f200fc01f12222c6a00fc67102a656f44e1887d050e0d0c68885e10bca2c74579926b10be171c258801f0f5a40cc742406f8052002401e83a3060201e404f803f0c6a0e4404e810b00120e4401e830100f200fc01483a3013e18d404e836700de03ba04ec7dd0df21de4186845304f2460408e81eb231e057c135872880df01e4004803d00520e8c180809f028500fe004803d00520e8c1808079013e00fc0378043820a2d2458a8ee300862d42037c009007a00a403c803f009e0024180803d026201e4014803f0746027c037832d08a605c40a9838e80df00a4037807115c901be004806f00e22b9c9fc804383e63d2201fc30104ba1de402188250746027c37c87dd007e041458a815913c604145208a1f029100fe3ee86f906021de4021825d104a0e8c04f81670226422c0b683d5007e198404e416da1161e5452088b70291059e1d18301013e0c043bc814302e2056601f8153938603aa01fc03f13c105260ea80692b8206aa0a1c07100a1027e1b3835b1166027c006810b820a01c4577400d801a03ba04fc8b306b61de418686f90fba278439484c52b82039410f896314aa0a7c47191810852050a03cc00906020e8c014803d0006027c1bb8a7b151641e454089a714fe1a843718891109210fc1928dc100f2044204fc09f167e04145a48b03164a1b8c03889c110922bbc0b78270813f0e8c1b380ef013e4fb40888dd3109103be109907d0226013483a409f8f2a01c404f8ae516362be4132816e813f0d9c03b819b02dd01de56f955b15b6013618f877c805300a404f8077005214b4004803d009a2c9c8cf90130da5013682b919f009a1b4c085825a80ef00a4004803d000601dc04fc52d0012) (q (ReplayFast.packedGroup 6 0x4572903311362a444988ae7028e1be42b081a91b1a2b0a004c00b00022b94819803914ea008c56d80092426223c4488ae915ce2054353889b0df215845488d8d124200ec5618043847242d2004c03914ea0024574403980020f043128d8a80130004572903311362a44149803b1586002480882391459008e32d80008017002c01181131d9a0414058907d0dc600e4853831b0bfe219201cc0230162044c371800b20fa04147668c370072422c14c88651afa1b8c97883231ffe438485782dd16ca02f201cc00b004602c408981050dc64744006c00120fa3b34082800d022642bc19383ab1e0602c43718c370426013cad78017111a399c40380390b9638d44328d7d09c202d201cc00107560c9c06592f31c124ff49398a328047002c0118039167e04cc57140398026008c00580391692278c5928aef15b21b8c18d91f51d462c544328aa707be173c2e68197047e279c32c8909123a497c5e48d9d0fa601c4217840910fa064461340398072002c021807b1635010e0218039804600e40098e331822222ca228bf900c100e6011800b0176022c01c80b7a7920b0201cd10717f2048a011c00b00462cfc58c803907f22c2201cc00b004600e459f801316321aac4e580618cca1afa01cc00107560c9c78180230026272c0058b1915c62cfc59a93cb19fe201c409881527be2ce47338dc10d7e003432f867524a20a9c034854d05de1952011c00b007201845a48b1b004601ee1fc8b0a8047008c0008b1b07560c9c91f81088047000419383ab247e2d0458d800d220e3c0c9e48cff1af23f8c61e87831a0610fc2c88b430c16399c07e80cb071a3cf4704802280c3004c01c800b0dc62f7c1ef80b7164a01847718b151afa2194ae48c3f064610bc4578bdd04d2256c5cb8eb500f6151c27084a280c3002c05b8b2517be1b8c0008327075648fc5a88f030136399c7f1842501964bcc70493fd00d205a49398c9f00c1032e000867f0a9a29443208360816f2f7c00f8038813b10fc96688910d2a179a01cc36700162b9456f8aef0dc645f41ef888125e22b7c4db955b187a37040658a16801700e400585fb016d01ce5398073047e32e202bc01323b2133c8eb40398026002c01c8057166a2cfc57189cb159a516c58493f3215e39ac819831b19723d2c404887d13fe251c0e74057801600e404e8b49162a278c5778ad90dc633dc6bc8fe306360f7c02b842f034221944c783bb112d02760058039019a2b945678b0b220e19c46bc8e6b1fc63eec18d809c819b00e4021c6e317f20f7c091804280f7171433491d71afa03340c1400b8072002c7668113020a02c484590af206639a42f48bd911ba01ec101801701a2036600083ab022602c417886e321160c9c2fd886f061a2a8c06c80eb0c2a1f1c29a870b248e33043c28201199636ec13e40d984b202c408986e306ce134409e873f146e41d40f882428017002c068ca430001002e000832710de00e45ef80d116922c5404d8aef167e0a541868d7919ee1b8c43c83f707be1f1c005898701b203ac2e28f4d143e35f44fa85de81d700041788aa30c2a187c29a81290f0a46040e340d98dc6134409e873b046a2c0c4b4881881a3000401c804317be034459a8b0927e642bc6778d791cd240cc43e85ed08121044245856714da1792068c0010072010c5ef832710de0eb4883801f161633bc3388fe31af233dc3e38111116e3eec3ce8aa3111e201c06792cd0bce153c1159288813f153c2d4404380262b9456e81c115c62204677903310fa36fc0a38eff0ac100e62fd8043016e00e45ef80bb013e2b945618aef15222b8c874906b1cd60b2450940bb97be02ec0688b4915b20b345538ecf0dc60c6c7f18d7920d634d45cd848b01a716444c040d197be034459a8a9b2ac22b32068d107003e2b3c1608fe31af239a418d91790d4a0dea05dc00117be2b945618aef15222b8c0d4906b1fc639ac8198a130ac219dc4b0887d081206540cc8e5b27ce29d44a48514816f30dc0898ecd020a02c485381b50dc60c6c0d48c11111e310c9098e6919723d2c03e85530aa22df448f88fb043601b4869870c8073010c0458039013f027c59f8fc91599027e5ef8bf50822104c04f8b4915b21b8c18d8fe3247a068443284990a0e234c4c683ba813f036434d82c0812719fc876403980020efc12c80430bf6024c003cbdf0222374c1fb800728462cfa003c01310f6104420985d700721c2438589d50622086c454842f10ca001c49440938002004c5ef83bf04b2175c3ca809316922b6416686e306363f8c6bc83df10ca14bc24c8507085e4034486891f042a1c3410d80711252102405b8c2681271e545ef8093166a2b3485790331cd20c6c65c8f4b088a17b411f907111ee246c26b409380021e5488380930812104c93988690622007c1608acf1fc639a4352809da2f2340a049d10710fa21ec2b48d790246141c1608acf131a1a9418d9179102e2dda048c00101e24dbc341867f103d022e57289b715862bbc57186e307be47447358a130cee21f42048071835a0002021c0430226041405886e3110201c4025407b80020c9c920888f00f308bc21f838680e304147668e6906ce09640d18001020a0c9c704886f00e2304421f813e80e319fc5d540438086012a037c013167e01ae3328b28809b2384000404b8cda) (ReplayFast.packedGroup 6 0x18c04480091e5638ac5fa8409015e0ae405594770dfe2d0c5748afd15a62a146bc831b00522d2c51580a90ac6159c7d18aa0815f32ac000408980c602ac02e80091e5602bc71594770dfe3cac027c66517ea0ae45748d79009e2d0c5878ad30b8a177c18d8f4910ad013e0008f2b07563314630808901fa013a057c05d00c60024057800100123cac055805d0cb602e60c28b1f15a6358c54240af80023cac63080fd0046074a031c05d00123cac57480af021e018c57e805d00123cac33283f70f2a38ac5fa82b917be222459c8b4315a61b8c532831b0ba606ec2858e6d04522312057cae917be2d0c71581110f2a19946bc8bf5161e0ae42e291d70bbe159c217849912b6277405c832114060f7424a92f480c7002402e80ab021e3cac5748bdf0cca35e47158bf508120ae40318b1f0b960b5c34b8c79015e3afc36b83dd0ac612ac24c406380023cac3108e5b0f8221a49398bad010e0efc2fa8227097e018c195410f8002318407e80131e5638ac16b846f163d02ae055805d002d02d64eb80b4815700041e080091e5600045fa8409015504365988000809f00045fa82d70812013c58240d386a6000205aca1f161d028e000936f294e4b12040c0c1000101ee03d810880f328e49c4808080bb2294004405580262b8c016c3df133d002e51080008013026c00580091d9a0004089889b212e0414ab090a700020c9c08281130e42080c096888f00f221c2004c09b000200245778b4900161bfc44d8aa700ba01540168ad880ab0004004805d1692002c44d8aa715de1bfc02a405d80020024005889b154e01745778b4901462b6418d80b5164a172c4f18a0710ca1cd44de40b580022d2444d8aa715b208e418d8039008a035c9d784410886034c67040a380122d24005805d016a2c9403d87ff0b9632f4581405d813600040048aef1692002c37f889b154e017456c80a30059034e5818b49154e2b6411c89e3151605743b780ff00760abc28183f50b22161c286402d962a08e418d89e3052a4ebc43e88790882110c2098411005a28ac2b185670dae177c1148b68805b00b4a6980d3280d028e000889b16922a9c56c82390636278c9d78441088633840518b25021a14a475140a396922a9c56c82390072008c5458b0302ba1dbc01d82af2532140a02ec0010012002c44d8aa715de2d2437f806100ab000458a83ab064e278c14a887d10f2102420984110c660d741ab80c9040217942f085670436217c2178a2b14fa26a2004c09b0016002402a80a300b904064e189be814730447198445111604040518001113604245df9473183a01aa080c9b300d5028e0008e331822222c19383ab1e062de42aa84c500f619f432f887d08120f6c0b4864728ee16344b9407b80020c9c1d58f0316f213143fe80f9272a16ec27c407380021ff48548867010e2eb42fb871d178d01c64478b770f3a055c568405d8002015402e800b11360024ab480b7101201c451080a280e3000402a805d016e002c44d80090eee0014a3b807b0df21f74097939500e50176000800b00aa0024030805d00e210c4073863281430004050807080bb04044e1805c80e300040388b7880bb0fe4338817900ba2c6a085c00107560b7a084c77701f218e40228b2b00020eac97981e916f1040658290d519fd03e600083ab0eee0c9c2738b4481d719fc66740c5882210bc51580a592e62aca039c0010df247cc72d80bb01ce0b6a02ac05511fe3f9c035405580aa026a038c0670df2420c3f7405580aa002400580b500e2273c58582c1159e35e47348cef0d4a0c6c5bb91790ac2291c0f140718002029402a800b001202d444d85fb215e01c4075947700e601ec37c80c50fba037c263872f0402396c0738177018e03f47a588432b423bf477f8fbb0e0221e2062c0010a6a1ff406f92f300d2037411180c480f742bc6bc807a818b559455180c481d700040058009016a17ec09a83c101d61f7406f80cd00c61b32075d0af1af239a481985ed01d626cc0168ad081d7111418340df80ce1be43f740cd80024bcc0348223057e0002052c0010016002405a800528ee02941608acf1af239a4352831b16ee45e42f6802d03c5029600080550016002405a800528ee226c0228777215e02f405d8189014a01ee73490330bda23dc48d802d292a01ea052c0010eee226c37c87dd13c21ca49fa84a51cb6080412a854f014a039c0bb80c701fa49747a5884300224604ad08ac72b7e0c1417b8eff1f76177c14385ed10be218c2e3889d07ca07fa05ec777098247cc2dd89e10dc214cc2688c0b2b721cfa05dc0010ffa4bcc03480dd04461614af4873110ce0e0c456408b8116000202ac055001600e4a3b806b802601aa05ac0011136022e1d58b2c80ab002400580551cd235e403082c1159e1a9418d844516ee45e483881e305a6340a02ac00b004600e42eb85fb00121bfca3b808b01a20152054c11f0001022e00083bf0442082202ac07300e2004c8578d791cd240cc2f6856111ee239c485891b1c9e00b4490807b007642d406f8233011601542088e770daa21f2045c013043242c203dc843151e06fc18d844519720fa4838819e80e32a4cab08ac480c3000419383ab1e062de433f8b168013002c004805100022ba444d80a8809f445431940098016002456e81c119de21f477f8ae90026)))) (q (q (ReplayFast.packedGroup 6 0xc9c1b380090722066c02a8bcd266e033c437803310d60274410854f04560bcc3f092fc80130024017801680132294017801700ea00bc0588ecd001201b40139075063a422c83a82b3020a39a402c80b90b3e429a02cc0b1020a30dc83e821300b102e600083ab20ea01c407e8121025241e402385350392425c1729073019213443658ba50d6e1852013c02f00da422c0828ecd001202e42e280b10d3619840138c110dca0f8443240b9a11602c40828e690172429c2cf827a817302c40828c3706ce486412f80b920fa084c1e940b980021dac1d580f311ca01c4a7586ca80db00bc0828ecd001203fc83a80b9182201b40008013020a02c4621888f112230dc39982131cd230f4031812d04be3b544ab88110e16129425984a9121201f42ab85ed258a245c4af907903b20a241478503042a0dcc3b78bd3048d02e6000843f036a0c646ac83ab181a03f40698a1901920b92036c02f020a3b3400487331cd204fc85381b506362ddc05c8f4b188645e43cc835900d904fe00080ff0f8e00241d58103027104ce217879d156501c62398aa300e1040e3b6830d018604ca07fc001005e041400481030f8e3ce407f8c11027606d207fc001005e02c42eb8ecd00121ccc734813b214e00140da831b017232747a5907918863aa48bc8ed501fe125c2a985d4827700041d58138820700bc0828ecd0012040c34d813b1da2429a09dc00107560b9c09c4103820a040c8538ed10d2a354c109410380020eac0818139908a1fd2098c0010bee17cc3918b66825f1f3c5a5407580ea0022085c00101121d8437b810a823f10fc4489448821704e448140f380020eac1938c9910da2eca059c00107560c9c04480490ec21bdc0858713193218d2052c01310fa133c2f2408980021d8437b8738805f0024017807594b60002027c00119924bcc3b0808900d203cc1e786f70d06301c2f983c11cb605dc30280c719321844481402f805e013c795407180020eac193838b181a187c22e8fbc805f026c08f8055001200bc03a811110f610442098e21052a4fcc11b86e513aa058473480a5085d00be017804f823e1ea2017c0b3005e013c08f81111c4221ec43c805508120674208812f00e22cfc5a88b2515b221cc76e8d9d255215941038c7e80e3047c088807110f104be0008169026100be000811f022221ec204802f025d04ce00084dd0a2d02ce000811f0222013c1fb887b0cbe10240ce936f025e01540988071167e2c0c4398b5115162b6476e8d9d0dca0c6c2528565095221942fb88c3019202cc98940718822047c0888e21033a0024399813300e22b34a2d8e6b101e204433a925080e310440ce86e513aa39a40b0842f12ae01c2099c0b915a104c6000832707563bcc3198201019204c46ce8af71536262c53f413180020c9c57d8a8313162a7a02ac1111c420fdc43d819d15ce2b8c37289d500a904be000804f008e047c00483bf0eda0c340e49385050a08bc100812f167e36745a8412f823e04bc65c8ad11b3a2b32097cae71b3a2b8a092c0010fc24bcc73387c71e560c9c1d58ea510f2197c1af809d034e18aa091c001103a1bec79c837c823f018c00440b986360bfa054c0010df61db45f58f8f2646396c92e89c506fd018e8078000809f000405c8009009e02a404287650616018c0028a1b1e56047c09188790cd22c3a091cf2b177e1bdc1208b1f15a612941e38fa710ee13442ef8b82823f0004185862e81730004004804f0152018c0028f2b01723cac277811f0f523cac37d882d14d238ac45d8c68823f3cac3b993730f51018e0098062821335f419188ae820700041938ea71c12152425f85b50cfe15fa055c00107560c9c30192cd10d6563465f40a9809e026a044c0010dee57a2027c8a5009d018e79589ed1c55013e00080090ed6013c084800528ee02ac031808901521bdc185811f001e048c0818b851629048e18d8b252aa22c74ab491b912ae2922007c00f15b1047e3b5881d0c1a3e743ee89e111762e1c87585110eb102a60548103167e2b6458a82951dc6331a081d583001d02ae000804f00120424002876b09de146c05586f706163e9a055c00907ee044414a81c12b423d2c05581030b3d0426000832700ba04747758108823b000490c802900ba18e419383ab022221ec2048107008a14dc6f2886a820f0aec000405d80021dac19383ab005213bc28d88e500ba04447158de51fde1adc43540ab99de29e202ec0010dee2d84481404f800200243b58085009e001402e947700c6022405480ab020e0c6cac18b9f21ea2cfc2218d79023a0fdc0888b510cea21ec372815707b2122c3d387ab0b1a17b208ecd7919c208bc40e860f0eba210c7f184d1046218244f3885f07be10ba055c00100120214027805d000a51dc3b580630152022427d873315b22b3478c91072ad23f8c6bc8783132e122c4078c4b0b22244c491814b0c160bec4c8813b1ea22a3a054cb2516322b244f491071cd23f8c6bc844522f2122c5654089951629cc64e8a7a80c72bbc53a955b15862b7c4468d1b1be2201c26889991d41017604282b4809f0004042876b009e1024979887b0b761f1c088881d23d1013e00080290756021415d92731de620ec11382c3039500a60008327075e211a004c05d002e01740048f2b005238ac055947700c61bfc027402980ba) (ReplayFast.packedGroup 6 0x239418680c2809300041c89339001a04e2015d097074a41e2006c0011e72040a003c001000e012483a8113001200ac83c83a5212e226c05886e3073a429c0828ecd20662204734855703462564006908b063a036402c400d8002001c004802b20f20e7485383a5212e044c44d80b10dc604144408ecd1cd2068c81983270722382400680670fc2032c4378e33013e201c05640498002001c0898009005641e41d29097113602c4371839d214e04147668c37110240cc734855703462564026908b11ba0364024404d8002001c0898105001200ac83c839d214e0e9484b889b20660c9c006813d00d900ae0008007020a3b3408980090056429c0da839b212e226c0588135020a30dc8198c111122084c35086a701220554845402b800e00ac0398367026a041402680ee80e700041b38113026a041444d80ef0162272421f8c1105e100ae000800501f2000408980b10dc600141b38105186e00ac84588dd05e240cc024d07d04261edc61e402b800203041a98004803f2a9c1d28a8a80332b1c1ce8a78800f002400c80491f32027400380190092007c37f80091e023e6409a87911cd235e405b90af20661c1c2ce8391004a002c0154025800203c45e78223069e00040988c07086201ca00fc0091f323c0405b8791004a2f7c1cd801f159901260008019000e096444d8049000a00945818bdf16922bbc56c8b25167e136c6bc831b0dc61cfc43283df19fa08fc63f4049801203fc53a839d158500960008013016e40cc0048135000a2f7c0128d79215e39a42b08707125a16741d387430636111483840258012556c56f807715b622441b58df28033001c0048019004a012403d809d160628d45a4409d91fe01ac1d289aa80932f7c3ff86651c5601ac36b8b49164a2cfc2b186e3084900960008019000e226c0128b4913c62c9459f86e324721092012c0010032226c5ef806a803300040038009072200640128b49154e0e94545809d00c203e47718295162a012431a80a1069a576a04ecaef16922a9c6bc8b3f00961b8c8358ee3162a4f040848864804b00640038009004a1bfc03080510e4205e4169802b074a045c54e402b820235e4734802b0d421a94aa880c480573134446867121a9009600c800700122f7c012802b00a204ac1d28a9d003e2a6a015c0190095009600c800700962f7c02880b9004a153400087e100ce0c9c6f1918125fa023c0154025804a153c015c0012b8221aa012c0010056027432a95bb18ce094a00cc00111360d9c003800900322d2459f8aef164a1b8c6bc83df004a00c45458ee3052a2c549e08d7d148a3442012c0010026278c12c813501820e9c581892f19fa122a00cc0011136001c00c803100a202e401280670fc21534000832710de033441092fc804b00942a780cd80020c9c4378cbf10d502e6088805519de40cc585402582020094015c0130cbe03740d281370d7d0096000809d00560094606403180020c9c704867f004e1814231867c804f00041938e090cfe12fc6674019802609641b38009026a0e9c496892f126624145ef801900a239a46bc81e7189616742b0848b215e441c59a401980020c9c0b48e09081219fc43d8111013a21fa003c0090032001c78081351f3223fc000800700320024780800500be00c40138d7901721bfc09a8e69019e1a5435280cd01a221e406287cf2a162b42068d3f10ce2063c54a40c590f2031443e40cd8002002478083910fba1be406f80cd25e654c407993f481730004003801900123c040028bdf00be04d40138d790252033c34a86a500aa02e440380d0817302e4a2d40d180de034202fc0010072189490e92c50cfe1322003c0010032009c004889b01fe04d4002800717be017c50f813f05c604a209fc0011cb601d207fc1511af239a4095839d159e26cc07f8acc825739a46bc8a81134e29fc07fd0331a4d001e000889b0032001409a8007004e35e409480cf0d4a015400080270032001c09a889b000a35e407f812980262f7c5a48b3f052a2b6428f8b150dc60f7c8f085e52b921af207fc0010032001409a8007004e033c34a800101e6197432a865f0456069443e8e6708124a3443380e3289903ce51e906c81a313d483640cf989a3b44148406f811e1adc2a7865d0bce08ac0d28e6725f9001e000889b04b2006401385fb00120e440488151000e00bc03740b9911e1a941eb406f80023c0c7048e670cfe2e4406586951da22b3201ec9bf00d62c5200cc0d10002009c44d801917be00f4037806b01722c0c3fd8b14817300041938e0900ce21bc04f889b0cca0fdc9138821015b152c97e407580021894704921d0af24b1201ec0011136009c00c832710de2a8c01e80750a6a516203ac001064e21bc551809f0b02493c090861f0b4a038c0638177103e019c5208055107e2e4200cc001064e21bc04f889b061a1e1400c866507ee489c03a409f8002582c43540758b72208442e406d8002188470485bb097e092200cc001027a226c193886f00322a8c30f8129002216042dc803300ab04446bc83f710f60a5433893f10cea104473489bf026500ce410809e805f396c00040278002004c0048ae5136e2bbc01387911586226c1ce8c5115c629d43719033035223fc3f8809100aa39ac56e81c102561e542b08146804f00045728027113602b454840278002)) (q (ReplayFast.packedGroup 6 0x1ca07ac6b1089a2242079c005066205ac0604097944a0012026c67f0d06025c0268068816b02d41a787c280032e3400040f195aa0002077c7c10001020e0418000812b025400040ed8a1e0002075c2e90001004e009814681cf004c35f40e3802627ea06fcc75000103763a2800081b318cc00040d391360002068cef30001033e4358000819b304c00040c7a41a0002062c1190001030e79c80008183382400040b990a6000205bcde5000102d645180008167229c00040ad8026267a054c84b0001028e33e800081435224000409da966000204cd4b50001025e76b800081234bcc000408f80262532046ca190001021e713800080ef3204000407398fa0002038c3ab000101b65bd800080cf0d8c000405d86ca000202dc35f0001015620e8000809b088c000402d877e0002014c3c10001007e00986e510f2067400283d5229a2754016401b800229ac0024019800a0f545818a9315f224c457d40118002001420e8007030209ec99d90a680130004002841d0302001c5bd8ea5087e08144484007800210741948098800b002400c8005000e22940084005800a00640038009021a283c1cd88a5154100160008019000e3cac00480050036318407e812103b500160028135003e0152002c0010032001c069800500123cac1c886651c560fdc43e87c7114a102424180a324e60e4c02d4019801200a400c804c8053007c00b801f026a00a402ac007016a3caa014c009003200a4026c007114a3efa014c001000e229400c8135018204fc00b8ae915fa001c79589d715a62c7c0c286651af238ac5fa85cb191626d47ad82b9144d007e452800680330004003800907220c9c6308019003e4204003804d0052000463080fd03b63caa026c007114a005c0008007064e11d422f809f03724c5c024c8a51e561994ad8401f8002453c000800718c203f4795801f03b600a600388a5021d007e00080f5000d0066000800718c203f479581350242229400c80b503b500660008c61024203f479583c5021e076a008ca85074a2a82003c09b0002001c00f80290011001e0008007011200241c8830d0eda004400f804900ba0134023860506120a1402a801900cb19c414083f680ab00040448123022238ac02a867f175901560008e0900d20d5434185f2809b007c00880070112012402e830d00120e4402a863500ce04440268065100e355c447843f1b4210244e3406580da001c044804900aa00241c8801f002218d403380730afa15c40328070809b013459f407380da0c34003876d10ba15d4024926100120e4400f801100aa18d40338065011201c602e81111c56000402e811100120e4407d824507ee48fc9f9406d8002001c044801f00220124004839100aa18d4033876d00da0514071881e80db0004979830d10ba16f404794ab054a31f40f687df00d1019e000830d0eda122473380ed03da2fdc0ad87871bad015600f8011000e0224024805d0246015202ec105036a084c44840558222000472d95ab27cd012600080070112004400f80090722001402a80410c72017440e804880bb002400f805503be0062024c04900020c343b6856b25e61bec7768ce50a3a09ac42e836501ce399a024c001061a1db42b586fb01124e141848a410f7e133442a853880830004044899102220fec00084bf1c5603aa008c0010012007c00880299e02001c1c880951fed006e84b839b214d00460008009003e00a402a800701120e44186876d0092011c0c993850082016429a801900ba004492e861b26e2006a02ec4f10c2a428c551401b8a6a1b1c30d8aa32646006c0eb8f6e80b3000472d80011e720c34044876d1c1201643a7886880b30004028885d010e0f342ba83b70bed014641385b710b90126000801f0052001c044830d0eda025c72d8009003213bc02a80890722012402c925d00a10166000830d011a20ec967929d26f2492413588c0809301243634055a14e0e7483c40498a3613bc088804900a2428c35d40519aae27aa024c51b0222428c35b40298002001c044801f018200a4024860f167e09c4026cb510a3e3b52024c001096e396c00080c1026a022412c80491d9a429c0da908b20ea0acc608889101521a54353812d0c3e2ddc4ab84d1118e49ba024c00101120c34060876d032601240048391009a355c00887870496038c756835f043a11ec1519186809b000407180c71c562712024c0010eda023441384f119321244644906d10ce217425b80e3018e1adc0a281868053000406080890145007e0038009009201740268105003e00a402880b31d490146000832707221c4c413808f075e05a408c840925e62e1c43d8bf5199215243e282ea809b001c480804d000e012402e800900a23b34845802b0052016483a4051809a001c024805d00120e44033811d00a202740368c4300aa0494055406d80020c9c21f8fc480cf001c02e8001296a038c000405d80020c9c1268de7020d01360008327000e00241c88f03009a33245bc404d800e012c006c001049a3a9c967800c8093001c0048049009a017408289e315de2a9c00f8b15074a048450f807080bb001c0048391009a019c0158007001201241c8806700ba14d4036843f267e38a4448406d80024cdc606405d8012001c024805c80cf00041938f551bc6493c090843f11221a5498d404d8eda) (q (ReplayFast.packedGroup 6 0x13cc19786e300ea031405182011c4500260018be0800b2c9c001c003001e005a001c003000a0024008800f1e56006c1ea8e2b0cca2c3c542812f10fa029c2e28fad003a023a001c0091e56000c37c800508b238ac3e38083020220ca008c01b00060014043800908b2037c005824f1e02033402a833107aa21a4076803f02ea17dc03380a100d2197c34f855510f221f494d82b90d2a51dc6e080ac801f2294004c003012e0024007810500060014043851903f5003e0098003012e026c0048003020a003c008807f022600140439097214e08e402a801b06621be45f19395024e08040774011800a0154057400f800600ac0024009801e0024001801b000a021c0098f00801f002400283910662015400f40098006025c04d8003000a021c00a8011003651dc00485d70026175c00785d700322d245a88b25109a3b8c13640198bae05e41fc92e50a45004e00280550036138c06c40098036000c0028087002a00440048019011651dc37f83d50ce2008443c887d09f60ae40098b49154e2d4456c823905a6501ca69808f014a202c24981e50abe1b7a009c4fb0ce2000c002808701160f5477f8fbb00262d0456784270422023c4b081e50a29004e3388fbb1dfe000c3bb801b000a021c2eb808b008a0f541a480bd035202ec2b08189148e004a00cc01b28ee00141ea86690b8a476450f887920863eb42b3808e802b000c0028087003651dc00880150012008c015801900d61faa00cc0050006021c0088015004600ac004801b28ee01ec00c80fe805724ac076803f009a17da011c003000a021c0088009002a006ca3b80450056008c07f80d70033006401d801b28ee01ac1c08b4900f22d42011c003004600860018005010e0064004801b28ee00845a48aa716a2057456c803b04724e2416982770702329c85a4021803651dc0018005010e008454e8b41159e00ec16981611cd60e041088a47085e21ec13b8d2c80430014001808707aa0d2481981a91cd6158403e85571242247c4af80210076010a010ca9f0c4e524c375887118161a5401084d50fa22162015c005010e002400d804500aa0cc403080d100e2036407f80d7040203244c580188023000c28c80048013006c00283d515162a041318a828007000c00b88a50006004409681050012422c61b800507aa053400180b10012422c008812d19d600ac082801b20f230dc0028037214e39ac0b0821112c200f484b820f085e19cc0f280d504c100f602a8331005a01dc0c080f0806f001402a858900a500ae0018105022600440968203000602c437181050012422c61b800507aa47449208e3b24260734353836c80231e5400181050012422c05888b70021002600180170056016c001800904be04b44528051212e00f48538003020a02c400d9079186e38cc34d8c1102c2340401b403d8172001201bc20f102211342f4883d12d6081c46988648057000c00d805b001200f4028802b212e015c8538f2b025a000c83e8105003641e46f78c370426058468d8783006e37c202dc8a500b6000c004810500ff080c719405b8006002479581050406001408980b100b6425c05c92410472429a02dc00500930154198802d003f00fc02d4009800a0cc45cc80030152425c08980050172429c11c801b0056007c4528105016241e461b83d5035231742c780f5058e17a42b08bd9124242d401d869b1822160c27288d30935000e004800300c60122029c01b000a4cec029807101ee327c02e4057800a015400d8071177900f6002801b016a4ce45f2809325c60002004c0090135007e00280f30119002603f8009022221ec1fb8237003e4fca004c0bf0036015c022800300fe001401e8639030200240368537108102fe03f81030009015e03f800502e2015c00380fc80ff01fc0888e2b00fe000c028801b017e0fdc32f80050172030c21f884108aa036c30280a30d9e129434a93a681b7094496740c3800a060403640bf800601fc0888005056a38ac05ac03f030202d2028c00500aa006c198876d01820c340618051108201cc200407f800a000c37d881d284201fc73380e901d501fea108083108203ac07480da8007000c024807e800702fc03f800301f62c3a05fc8a500fd005600283d5162a0054585407f800a02fc03f80b9029e2f7c6e98111000a0f5443c887b07be27540ce80ac820f0cc402a892b01de327c41740bf8006041c084801b000a0f5402b8a79162a2c243958b0b160a4bc444082c7017d042600281810036000c083807f00aa045499d806d0d2a10fc448800f154e2d245458b2504720ab2083c0050006040e003803d80ae00f2046c33102d6060497183d1193e03ba001c07f000a0cc401f808d01d611f4001410180aa115c15440ff80d62a9a05cc05500a6327c068407f817201fc002817101f7015c795407f817200140b8807f1ba6044400283d510f62f7c1fb867b0cf203ea03fc005017201fc0b880fd00af19a402b887881fb001400d80550302045499d806d0d2a047a03fc07f022202e443c80050ce205c207dc0ad07be0aac59a8b3f166e4f7cb18407f800a02e40b880fb2146001407e8d6d00fd03f622a829d01bd03ee00280b902e203ec02bc5c50cd200141ea887d0bbe0ae400e856700ad03ee00380048173001401f80b901d502a600280a901f300fc07540739c3a) (ReplayFast.packedGroup 5 0x800307850006005800101121d840638d208003000c0028009001a229482b863b0002384c00386690b8a1a6c071400d800a000c00680011c26428c003400d8006002c90c8a5e800f000c00280011c2619c4007846b000e345c2b94007800600140078001002614d42908e131e56003431d905709e60044325839919ee18f400380350da5004e0028003005200042798e130016004404a8cf70c7a2074009875f01ba1d5a009c00b103a00a404a800d11761f143df854d1cce1f8c04880e1044e0172008c00500060004709800f00ca002a007c0030002384c006863b001e14840f780050006002c00081631c25003e0018009000a002c3b580011c2619c479590570052020404a80130c5213bc1a0400d8006001427980011c26002c67b863d01561f1c67740018006002c0008085007e332404888a520ae036431d804f001a148400782c70ae5003e00580010ec22d84085400d800618ec04e80390da633442b94001914a000c008863b001a148400085731452000c00280090016003c0fc82670c7a0f542798fe310f20c5c33b80ad054e03e2000c0050006003c02a8011001a002c29e817b1c5614f405a800117c90046008800f8006415c0078003000a18ec36984f30016018c31e8fe3000a441c6bc8009088a310c7358132801f003c09d800a801f0034002800b005a01040238059270900364528003001a18ec04e86d320ae3f24001800d0c760274369801520ad0036072800b001a0262005c8a500120014001905700d6000c005800f0056000c005800320ae003c069864b0da613f4030863b058a111411c837500060e441cc80250a41002e005817b000600146778e128017002c007c00f00060014004806b20ad003e001800520ae003c00b8e130ce2000c00c8181000e01b4642857280330fdc0024017801e041c024800e8023027402a8453267601cc05c400f800613f482b86d3001e18ec0088e13000a000c27986e32b9206a473490330ac2000c002800909e630fc883842e8023000c00782c50c761b4c82b84fd0022192c00b8521002b0054059805e802f11146114011801e004200acc9d0ae5004600190570da618ec22284fd166600bc001802d09e603043f080ca801f0014004800320ae003c70986710026000c0028011001e384c33883f700e20cbc00a811b016e033a008c003001e384c27984fd0022188c66f8a5f002e15cc3818d24802f0cbc437809f002b20840374011800600240028e130ce2415c00880138e06039a008c005065e04f44378aa3013e16e401983f6801f000c27e804b065e030433f8027001e00c44378aa3013e152432a400f8006))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  intro h32 h44 h48 h52 h56 h58 h59 h61 h81 h96 h97 h105 h112 h122 h123 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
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
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2803,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z845,Z3952,Z845,Z845⟩,(R Z1477 u125 125),Z2185⟩,⟨⟨(R u71 Z302 71),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1001,Z4026,Z1001,Z1001⟩,(R u128 (R u96 Z1623 96) 128),Z2361⟩,⟨⟨Z478,Z3471,Z478,Z478⟩,⟨(R u96 Z1194 96),Z4111,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1806,Z2547⟩,⟨⟨Z625,Z3816,Z625,Z625⟩,Z1356,Z1958,Z2690⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2835,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z886,(R Z3972 u56 56),Z886,Z886⟩,(R u96 Z1510 96),Z2251⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u128 (R u96 Z3294 96) 128),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R (R Z1053 u69 69) u81 81),(R Z4044 u56 56),(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,(R u1 Z1658 1),(R u48 Z2388 48)⟩,⟨⟨Z510,Z3545,Z510,Z510⟩,⟨(R u57 Z1234 57),Z4129,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1836,Z2580⟩,⟨⟨(R u70 Z664 70),Z3900,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1390,(R u71 Z2000 71),Z2712⟩⟩,⟨⟨⟨Z164,Z2856,Z164,Z164⟩,⟨Z916,Z3988,Z916,Z916⟩,Z1545,Z2283⟩,⟨⟨(R u65 Z405 65),Z3326,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1093 70),Z4062,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1731,Z2425⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3610,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨Z1280,Z4153,Z1280,Z1280⟩,Z1869,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z700 7),Z3918,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1413 96),(R Z2063 u112 112),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u57 Z2927 57),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R (R Z975 u52 52) u148 148),(R Z4008 u56 56),(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,(R u96 Z1569 96),(R u48 Z2330 48)⟩,⟨⟨Z448,Z3388,Z448,Z448⟩,⟨(R u7 Z1130 7),Z4081,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1760,Z2488⟩,⟨⟨Z579,Z3689,Z579,Z579⟩,(R Z1319 u122 122),(R u6 Z1920 6),Z2674⟩,⟨⟨Z739,Z3936,Z739,Z739⟩,Z1440,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2817,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z850,Z3958,Z850,Z850⟩,Z1481,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 Z310 71),Z3211,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1013,Z4030,Z1013,Z1013⟩,(R u128 (R u96 Z1629 96) 128),Z2372⟩,⟨⟨Z486,Z3488,Z486,Z486⟩,⟨Z1202,Z4116,Z1202,Z1202⟩,(R (R Z1822 u52 52) u164 164),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z633,Z3821,Z633,Z633⟩,(R Z1371 u123 123),(R u7 Z1971 7),Z2694⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2839,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z895 u81 81),Z3976,(R Z895 u81 81),(R Z895 u81 81)⟩,Z1514,Z2258⟩,⟨⟨(R u1 Z373 1),(R u128 (R u96 Z3303 96) 128),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1063 6),Z4048,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1696,Z2393⟩,⟨⟨Z519,Z3555,Z519,Z519⟩,⟨(R u121 Z1249 121),Z4134,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1841,(R Z2589 u122 122)⟩,⟨⟨(R u70 Z673 70),Z3904,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1400 u32 32),Z2005,(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨Z190,Z2888,Z190,Z190⟩,⟨Z929,Z3994,Z929,Z929⟩,Z1550,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z421,Z3352,Z421,Z421⟩,⟨(R u70 Z1102 70),Z4067,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1742 u97 97),(R Z2431 u112 112)⟩,⟨⟨Z554,Z3633,Z554,Z554⟩,⟨(R (R Z1292 u58 58) u154 154),Z4157,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,Z1880,Z2626⟩,⟨⟨(R u7 Z706 7),Z3922,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1417,(R u57 Z2074 57),Z2758⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z979,Z4012,Z979,Z979⟩,Z1573,Z2335⟩,⟨⟨Z454,Z3415,Z454,Z454⟩,⟨(R u71 Z1146 71),(R Z4086 u56 56),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1772,(R u57 Z2497 57)⟩,⟨⟨Z599,Z3699,Z599,Z599⟩,Z1327,(R u6 Z1925 6),Z2678⟩,⟨⟨(R u96 Z768 96),Z3940,(R u96 Z768 96),(R u96 Z768 96)⟩,(R (R Z1454 u61 61) u157 157),Z2156,Z2786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2821,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z860,Z3962,Z860,Z860⟩,Z1490,Z2205⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1025 u5 5),Z4034,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u96 Z1634 96),(R Z2379 u112 112)⟩,⟨⟨Z495,Z3498,Z495,Z495⟩,⟨Z1216,Z4120,Z1216,Z1216⟩,Z1826,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z642 6),Z3854,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1375,(R u7 Z1977 7),Z2698⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2845,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z900,Z3980,Z900,Z900⟩,(R u96 Z1519 96),Z2265⟩,⟨⟨(R u1 Z382 1),Z3317,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1071 6),Z4053,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1704,Z2398⟩,⟨⟨Z525,Z3585,Z525,Z525⟩,⟨(R u121 Z1261 121),Z4138,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1847,(R Z2593 u122 122)⟩,⟨⟨(R u70 Z679 70),Z3908,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1405,(R u48 Z2022 48),Z2732⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u128 Z2893 128),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z945 u81 81),Z3998,(R Z945 u81 81),(R Z945 u81 81)⟩,(R Z1558 u32 32),Z2311⟩,⟨⟨Z431,Z3375,Z431,Z431⟩,⟨(R u7 Z1116 7),Z4072,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1746,(R u48 Z2439 48)⟩,⟨⟨Z566,Z3642,Z566,Z566⟩,⟨Z1297,Z4161,Z1297,Z1297⟩,(R (R Z1900 u69 69) u97 97),Z2636⟩,⟨⟨(R u71 Z721 71),Z3928,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1421,(R u57 Z2081 57),Z2762⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u128 Z3097 128),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z986,Z4016,Z986,Z986⟩,Z1579,(R u48 Z2341 48)⟩,⟨⟨Z463,Z3425,Z463,Z463⟩,⟨(R u71 Z1153 71),Z4102,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1789,(R u57 Z2505 57)⟩,⟨⟨Z609,Z3742,Z609,Z609⟩,Z1336,(R u70 Z1941 70),Z2682⟩,⟨⟨(R u1 Z795 1),Z3944,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1459,(R Z2165 u105 105),Z2791⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2830 u56 56),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z870,Z3968,Z870,Z870⟩,(R Z1502 u32 32),(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u128 Z3247 128),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1034,Z4039,Z1034,Z1034⟩,(R u1 Z1650 1),(R u48 Z2384 48)⟩,⟨⟨Z503,Z3517,Z503,Z503⟩,⟨(R u57 Z1226 57),Z4125,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1830,Z2573⟩,⟨⟨(R u6 Z650 6),Z3896,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1383,(R u71 Z1993 71),Z2704⟩⟩,⟨⟨⟨Z141,Z2850,Z141,Z141⟩,⟨Z907,Z3984,Z907,Z907⟩,Z1525,(R Z2272 u112 112)⟩,⟨⟨(R Z391 u137 137),Z3321,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1077 6),Z4058,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1715,Z2420⟩,⟨⟨Z529,Z3603,Z529,Z529⟩,⟨Z1272,(R Z4149 u56 56),Z1272,Z1272⟩,Z1851,Z2613⟩,⟨⟨(R u7 Z691 7),Z3912,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1409,Z2043,Z2739⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u128 Z2902 128),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z951,Z4004,Z951,Z951⟩,(R u96 Z1564 96),(R Z2326 u125 125)⟩,⟨⟨Z440,Z3382,Z440,Z440⟩,⟨(R u7 Z1124 7),Z4076,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1752,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z575,Z3651,Z575,Z575⟩,⟨Z1312,Z4165,Z1312,Z1312⟩,(R u6 Z1912 6),Z2643⟩,⟨⟨(R u71 Z729 71),(R Z3932 u56 56),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1430,Z2122,(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z996,Z4021,Z996,Z996⟩,(R u96 Z1616 96),Z2346⟩,⟨⟨Z472,Z3445,Z472,Z472⟩,⟨Z1163,Z4107,Z1163,Z1163⟩,(R Z1798 u97 97),(R u121 Z2519 121)⟩,⟨⟨Z616,Z3773,Z616,Z616⟩,(R (R Z1346 u59 59) u155 155),(R u70 Z1949 70),Z2686⟩,⟨⟨(R u1 Z804 1),Z3948,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1466,(R Z2169 u122 122),Z2797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2804,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z846,Z3955,Z846,Z846⟩,(R Z1478 u125 125),Z2188⟩,⟨⟨(R u71 Z303 71),(R u128 Z3198 128),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1002,Z4027,Z1002,Z1002⟩,(R u128 (R u96 Z1626 96) 128),Z2362⟩,⟨⟨Z480,Z3472,Z480,Z480⟩,⟨Z1196,Z4112,Z1196,Z1196⟩,Z1812,Z2548⟩,⟨⟨(R Z627 u69 69),Z3817,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1359,(R u7 Z1965 7),Z2691⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2836,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z889,Z3973,Z889,Z889⟩,(R u96 Z1511 96),Z2252⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u128 (R u96 Z3297 96) 128),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R (R Z1055 u69 69) u81 81),Z4045,(R (R Z1055 u69 69) u81 81),(R (R Z1055 u69 69) u81 81)⟩,(R Z1661 u161 161),(R u48 Z2389 48)⟩,⟨⟨Z512,Z3546,Z512,Z512⟩,⟨(R u57 Z1235 57),Z4130,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1837,Z2583⟩,⟨⟨(R u70 Z667 70),Z3901,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1391,(R u71 Z2002 71),Z2713⟩⟩,⟨⟨⟨Z187,Z2857,Z187,Z187⟩,⟨Z919,Z3991,Z919,Z919⟩,Z1546,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u65 Z408 65),Z3327,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1095 70),Z4063,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1733,Z2427⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3611,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨Z1281,(R Z4154 u56 56),Z1281,Z1281⟩,(R Z1874 u5 5),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u7 Z701 7),Z3919,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1414 96),(R u57 Z2067 57),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z2928 57),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z976 u52 52) u148 148),Z4009,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,(R u96 Z1570 96),(R u48 Z2331 48)⟩,⟨⟨Z450,Z3390,Z450,Z450⟩,⟨(R u71 Z1139 71),Z4083,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1763,(R u57 Z2490 57)⟩,⟨⟨Z580,Z3690,Z580,Z580⟩,(R Z1320 u122 122),(R u6 Z1921 6),Z2675⟩,⟨⟨(R u48 Z746 48),Z3937,(R u48 Z746 48),(R u48 Z746 48)⟩,(R (R Z1450 u61 61) u157 157),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2818,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z854,Z3959,Z854,Z854⟩,Z1486,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 Z311 71),Z3231,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1017,Z4031,Z1017,Z1017⟩,(R u128 (R u96 Z1631 96) 128),Z2374⟩,⟨⟨Z487,Z3489,Z487,Z487⟩,⟨(R u96 Z1204 96),Z4117,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R (R (R Z1823 u44 44) u52 52) u164 164),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z635 6),Z3823,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1372 u123 123),(R u7 Z1973 7),Z2695⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2841,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z896 u81 81),Z3977,(R Z896 u81 81),(R Z896 u81 81)⟩,Z1516,Z2259⟩,⟨⟨(R u1 Z376 1),(R u128 (R u96 Z3305 96) 128),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1065 6),Z4049,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1698,Z2394⟩,⟨⟨Z521,Z3559,Z521,Z521⟩,⟨(R u121 Z1252 121),Z4135,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1842,Z2590⟩,⟨⟨(R u70 Z674 70),Z3905,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 Z1402 96),Z2011,(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u128 Z2890 128),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z931,Z3995,Z931,Z931⟩,Z1552,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z424,Z3353,Z424,Z424⟩,⟨(R u70 Z1103 70),Z4068,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1743 u97 97),(R Z2432 u112 112)⟩,⟨⟨Z556,Z3635,Z556,Z556⟩,⟨(R (R Z1293 u58 58) u154 154),(R Z4158 u56 56),(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,Z1881,Z2627⟩,⟨⟨(R u71 Z714 71),Z3925,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1418 96),(R u57 Z2076 57),Z2759⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3052,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z980,Z4013,Z980,Z980⟩,Z1575,Z2337⟩,⟨⟨Z457,Z3417,Z457,Z457⟩,⟨(R u71 Z1148 71),Z4087,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1777,(R u57 Z2499 57)⟩,⟨⟨(R Z601 u5 5),Z3701,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1328,(R u70 Z1935 70),Z2679⟩,⟨⟨(R u96 Z771 96),Z3941,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1455,Z2158,Z2787⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z2823,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z863,Z3965,Z863,Z863⟩,Z1491,Z2214⟩,⟨⟨Z315,(R (R (R Z3236 u59 59) u64 64) u191 191),Z315,Z315⟩,⟨(R Z1027 u5 5),Z4036,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1644 1),(R Z2381 u112 112)⟩,⟨⟨Z496,Z3500,Z496,Z496⟩,⟨(R u57 Z1220 57),Z4121,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1827,Z2568⟩,⟨⟨(R u6 Z644 6),Z3866,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1377,(R u7 Z1978 7),Z2699⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2846,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z902,Z3981,Z902,Z902⟩,(R u96 Z1520 96),Z2269⟩,⟨⟨(R u1 Z383 1),Z3318,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1073 6),Z4054,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1705,Z2399⟩,⟨⟨Z526,Z3586,Z526,Z526⟩,⟨(R Z1263 u81 81),Z4139,(R Z1263 u81 81),(R Z1263 u81 81)⟩,Z1848,Z2594⟩,⟨⟨Z682,Z3909,Z682,Z682⟩,(R u96 Z1406 96),(R Z2034 u56 56),Z2733⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u128 Z2896 128),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z947 u81 81),Z4001,(R Z947 u81 81),(R Z947 u81 81)⟩,(R u96 Z1561 96),Z2317⟩,⟨⟨Z433,Z3376,Z433,Z433⟩,⟨(R u7 Z1118 7),(R Z4073 u56 56),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1748,(R u48 Z2444 48)⟩,⟨⟨Z569,Z3644,Z569,Z569⟩,⟨Z1300,(R Z4162 u56 56),Z1300,Z1300⟩,(R (R Z1901 u69 69) u97 97),Z2639⟩,⟨⟨(R u71 Z723 71),Z3929,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1425,(R u57 Z2083 57),Z2770⟩⟩,⟨⟨⟨(R u7 Z293 7),(R (R Z3102 u122 122) u123 123),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z990,Z4017,Z990,Z990⟩,Z1586,(R u48 Z2342 48)⟩,⟨⟨Z466,Z3427,Z466,Z466⟩,⟨(R u71 Z1155 71),Z4103,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1794 u97 97),(R u57 Z2506 57)⟩,⟨⟨Z610,Z3749,Z610,Z610⟩,Z1339,(R u70 Z1944 70),Z2683⟩,⟨⟨(R u1 Z798 1),Z3945,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1460,(R (R Z2166 u105 105) u122 122),Z2792⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2831 u56 56),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z871,Z3969,Z871,Z871⟩,(R Z1505 u32 32),(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3257,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1039,Z4041,Z1039,Z1039⟩,(R u1 Z1653 1),(R u48 Z2385 48)⟩,⟨⟨Z504,Z3519,Z504,Z504⟩,⟨(R u57 Z1229 57),Z4126,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1831,Z2574⟩,⟨⟨(R u6 Z651 6),Z3897,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1384,(R u71 Z1994 71),Z2706⟩⟩,⟨⟨⟨Z161,Z2853,Z161,Z161⟩,⟨Z909,Z3985,Z909,Z909⟩,Z1526,(R Z2274 u112 112)⟩,⟨⟨(R u65 Z396 65),Z3322,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1086 70),(R Z4059 u56 56),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1716,Z2421⟩,⟨⟨Z532,Z3606,Z532,Z532⟩,⟨Z1274,Z4150,Z1274,Z1274⟩,Z1852,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z694 7),Z3915,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1410,Z2049,Z2745⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u128 Z2903 128),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z954,Z4005,Z954,Z954⟩,(R u96 Z1565 96),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z442,Z3384,Z442,Z442⟩,⟨(R u7 Z1126 7),Z4078,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1754,(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨Z576,Z3661,Z576,Z576⟩,⟨Z1316,Z4166,Z1316,Z1316⟩,(R u6 Z1914 6),(R Z2644 u123 123)⟩,⟨⟨(R u71 Z730 71),Z3933,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1431,Z2124,(R Z2779 u56 56)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z998,Z4022,Z998,Z998⟩,(R u128 (R u96 Z1617 96) 128),Z2348⟩,⟨⟨Z473,Z3446,Z473,Z473⟩,⟨(R (R Z1187 u32 32) u56 56),Z4108,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z1799,(R u121 Z2525 121)⟩,⟨⟨Z618,Z3810,Z618,Z618⟩,(R (R Z1347 u59 59) u155 155),(R u70 Z1950 70),Z2687⟩,⟨⟨(R u1 Z806 1),Z3949,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1468,Z2170,Z2800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2805,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z847,Z3956,Z847,Z847⟩,(R Z1479 u125 125),(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 Z308 71),(R u128 Z3200 128),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1003,(R Z4028 u56 56),Z1003,Z1003⟩,(R u96 Z1627 96),Z2363⟩,⟨⟨Z481,Z3473,Z481,Z481⟩,⟨(R u96 Z1198 96),Z4113,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2551⟩,⟨⟨(R Z628 u69 69),Z3818,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1365,(R u7 Z1967 7),Z2692⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2837,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z892 u81 81),Z3974,(R Z892 u81 81),(R Z892 u81 81)⟩,Z1512,Z2253⟩,⟨⟨Z368,(R u128 (R u96 Z3299 96) 128),Z368,Z368⟩,⟨(R (R Z1056 u69 69) u81 81),Z4046,(R (R Z1056 u69 69) u81 81),(R (R Z1056 u69 69) u81 81)⟩,Z1693,(R u48 Z2390 48)⟩,⟨⟨Z513,Z3547,Z513,Z513⟩,⟨Z1237,Z4131,Z1237,Z1237⟩,Z1839,Z2586⟩,⟨⟨(R u70 Z668 70),Z3902,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1395,(R u71 Z2003 71),(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨Z188,Z2858,Z188,Z188⟩,⟨Z921,Z3992,Z921,Z921⟩,Z1547,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u65 Z411 65),Z3328,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1099 70),Z4065,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1736,(R Z2429 u112 112)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3613,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨Z1286,Z4155,Z1286,Z1286⟩,(R Z1875 u5 5),Z2623⟩,⟨⟨(R u7 Z703 7),Z3920,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1415,(R u57 Z2070 57),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R Z977 u52 52) u148 148),Z4010,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,Z1571,(R u48 Z2332 48)⟩,⟨⟨Z451,Z3412,Z451,Z451⟩,⟨(R u71 Z1142 71),Z4084,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1768,(R u57 Z2493 57)⟩,⟨⟨Z590,Z3696,Z590,Z590⟩,(R Z1321 u122 122),(R u6 Z1923 6),Z2676⟩,⟨⟨(R u48 Z752 48),Z3938,(R u48 Z752 48),(R u48 Z752 48)⟩,(R (R Z1451 u61 61) u157 157),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2784⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2819,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z856,Z3960,Z856,Z856⟩,Z1487,Z2201⟩,⟨⟨(R u71 Z312 71),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1019,Z4032,Z1019,Z1019⟩,(R u128 (R u96 Z1632 96) 128),(R Z2376 u112 112)⟩,⟨⟨Z490,Z3491,Z490,Z490⟩,⟨(R u96 Z1207 96),Z4118,(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R (R (R Z1824 u44 44) u52 52) u164 164),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z638 6),Z3824,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1373 u123 123),(R u7 Z1974 7),Z2696⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2843,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z897,Z3978,Z897,Z897⟩,Z1517,Z2263⟩,⟨⟨(R u1 Z377 1),(R u128 (R u96 Z3308 96) 128),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1067 6),Z4051,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1699,Z2395⟩,⟨⟨Z522,Z3581,Z522,Z522⟩,⟨(R u121 Z1255 121),(R Z4136 u56 56),(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1845,(R Z2591 u122 122)⟩,⟨⟨(R u70 Z676 70),Z3906,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1403,(R u48 Z2013 48),(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2891,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z933,Z3996,Z933,Z933⟩,Z1553,Z2304⟩,⟨⟨Z425,Z3372,Z425,Z425⟩,⟨Z1105,Z4070,Z1105,Z1105⟩,(R Z1744 u97 97),(R Z2433 u112 112)⟩,⟨⟨Z557,Z3637,Z557,Z557⟩,⟨(R (R Z1294 u58 58) u154 154),Z4159,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,Z1886,Z2630⟩,⟨⟨(R u71 Z717 71),Z3926,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1419 96),(R u57 Z2078 57),Z2760⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u128 Z3095 128),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z981,Z4014,Z981,Z981⟩,Z1576,Z2339⟩,⟨⟨Z459,Z3422,Z459,Z459⟩,⟨(R u71 Z1150 71),Z4088,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1778,(R u57 Z2502 57)⟩,⟨⟨(R Z602 u5 5),Z3703,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1333,(R u70 Z1938 70),Z2680⟩,⟨⟨(R u96 Z777 96),Z3942,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1456,Z2161,Z2788⟩⟩⟩,⟨⟨⟨⟨Z35,Z2824,Z35,Z35⟩,⟨Z866,Z3966,Z866,Z866⟩,Z1499,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u128 Z3245 128),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1028 u5 5),Z4037,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u1 Z1647 1),Z2382⟩,⟨⟨Z500,Z3501,Z500,Z500⟩,⟨(R u57 Z1223 57),Z4122,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1828,Z2570⟩,⟨⟨(R u6 Z647 6),Z3868,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1378,(R u71 Z1988 71),Z2700⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2847,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z903,Z3982,Z903,Z903⟩,(R u96 Z1522 96),(R Z2270 u112 112)⟩,⟨⟨(R u1 Z385 1),Z3319,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1074 6),Z4056,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1707,Z2401⟩,⟨⟨Z527,Z3598,Z527,Z527⟩,⟨Z1269,Z4147,Z1269,Z1269⟩,Z1849,Z2606⟩,⟨⟨Z686,Z3910,Z686,Z686⟩,(R u96 Z1407 96),Z2038,Z2736⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u128 Z2899 128),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z948 u81 81),Z4002,(R Z948 u81 81),(R Z948 u81 81)⟩,(R u96 Z1562 96),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z434,Z3378,Z434,Z434⟩,⟨(R u7 Z1120 7),Z4074,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1749,(R u48 Z2450 48)⟩,⟨⟨Z571,Z3645,Z571,Z571⟩,⟨Z1303,(R Z4163 u56 56),Z1303,Z1303⟩,Z1905,(R Z2641 u123 123)⟩,⟨⟨(R u71 Z726 71),Z3930,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1428,Z2086,Z2771⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3158,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z991,Z4018,Z991,Z991⟩,(R u96 Z1614 96),(R u48 Z2343 48)⟩,⟨⟨Z468,Z3441,Z468,Z468⟩,⟨(R u71 Z1156 71),Z4104,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1795 u97 97),Z2511⟩,⟨⟨Z612,Z3756,Z612,Z612⟩,(R (R Z1344 u59 59) u155 155),(R u70 Z1946 70),Z2684⟩,⟨⟨(R u1 Z800 1),Z3946,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1462,(R (R Z2167 u105 105) u122 122),Z2794⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2833,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z882,Z3970,Z882,Z882⟩,(R u96 Z1508 96),(R Z2221 u123 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3263 u123 123) u125 125),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1045,Z4042,Z1045,Z1045⟩,(R u1 Z1655 1),(R u48 Z2386 48)⟩,⟨⟨Z506,Z3521,Z506,Z506⟩,⟨(R u57 Z1231 57),Z4127,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1832,Z2577⟩,⟨⟨(R u6 Z653 6),Z3898,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1385,(R u71 Z1997 71),Z2707⟩⟩,⟨⟨⟨Z162,Z2854,Z162,Z162⟩,⟨Z911,Z3986,Z911,Z911⟩,Z1532,(R Z2275 u112 112)⟩,⟨⟨(R u65 Z399 65),Z3323,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1089 70),Z4060,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1718,Z2422⟩,⟨⟨Z538,Z3608,Z538,Z538⟩,⟨Z1275,Z4151,Z1275,Z1275⟩,Z1858,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z695 7),Z3916,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1411,(R Z2059 u112 112),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2908,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z972 u148 148),Z4006,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u96 Z1566 96),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z443,Z3385,Z443,Z443⟩,⟨(R u7 Z1127 7),Z4079,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1757,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z577,Z3663,Z577,Z577⟩,⟨(R Z1317 u122 122),Z4167,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1915 6),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z732 71),Z3934,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1434,Z2126,Z2780⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z999,Z4023,Z999,Z999⟩,(R u128 (R u96 Z1620 96) 128),Z2354⟩,⟨⟨Z474,Z3469,Z474,Z474⟩,⟨Z1190,(R Z4109 u56 56),Z1190,Z1190⟩,Z1800,(R (R Z2537 u81 81) u97 97)⟩,⟨⟨Z619,Z3811,Z619,Z619⟩,(R (R Z1348 u59 59) u155 155),(R u70 Z1951 70),Z2688⟩,⟨⟨(R u1 Z811 1),Z3950,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1471,Z2181,Z2801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2806,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z849,Z3957,Z849,Z849⟩,(R Z1480 u125 125),(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 Z309 71),(R (R Z3209 u122 122) u125 125),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1004,Z4029,Z1004,Z1004⟩,(R u128 (R u96 Z1628 96) 128),Z2365⟩,⟨⟨Z484,Z3475,Z484,Z484⟩,⟨(R u96 Z1200 96),Z4114,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R (R Z1821 u44 44) u164 164),Z2560⟩,⟨⟨(R Z630 u69 69),Z3820,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1370 u123 123),(R u7 Z1968 7),Z2693⟩⟩,⟨⟨⟨Z88,Z2838,Z88,Z88⟩,⟨(R Z894 u81 81),Z3975,(R Z894 u81 81),(R Z894 u81 81)⟩,Z1513,Z2257⟩,⟨⟨(R u1 Z370 1),(R u128 Z3301 128),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1057,Z4047,Z1057,Z1057⟩,Z1695,(R u48 Z2392 48)⟩,⟨⟨Z516,Z3550,Z516,Z516⟩,⟨(R u121 Z1246 121),Z4133,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1840,(R Z2588 u122 122)⟩,⟨⟨(R u70 Z670 70),Z3903,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1396 u32 32),(R u71 Z2004 71),(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨Z189,(R u128 Z2887 128),Z189,Z189⟩,⟨Z924,Z3993,Z924,Z924⟩,Z1549,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R Z417 u105 105),Z3351,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1100 70),Z4066,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1741 u97 97),(R Z2430 u112 112)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3632,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨(R (R Z1291 u58 58) u154 154),Z4156,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,(R Z1876 u5 5),Z2624⟩,⟨⟨(R u7 Z704 7),Z3921,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1416,(R u57 Z2072 57),Z2753⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u121 Z2943 121),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z978,Z4011,Z978,Z978⟩,Z1572,(R u48 Z2333 48)⟩,⟨⟨Z453,Z3413,Z453,Z453⟩,⟨(R u71 Z1144 71),Z4085,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1769,(R u57 Z2496 57)⟩,⟨⟨Z596,Z3697,Z596,Z596⟩,Z1322,(R u6 Z1924 6),Z2677⟩,⟨⟨(R Z760 u32 32),Z3939,(R Z760 u32 32),(R Z760 u32 32)⟩,(R (R Z1453 u61 61) u157 157),Z2154,Z2785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2820,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z858,Z3961,Z858,Z858⟩,Z1488,Z2203⟩,⟨⟨(R u71 Z313 71),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1022,Z4033,Z1022,Z1022⟩,(R u128 (R u96 Z1633 96) 128),(R Z2378 u112 112)⟩,⟨⟨Z493,Z3495,Z493,Z493⟩,⟨Z1212,(R Z4119 u56 56),Z1212,Z1212⟩,(R (R (R Z1825 u44 44) u52 52) u164 164),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u6 Z641 6),Z3825,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1374 u123 123),(R u7 Z1976 7),Z2697⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2844,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z898,Z3979,Z898,Z898⟩,(R u96 Z1518 96),Z2264⟩,⟨⟨(R u1 Z379 1),(R u128 (R Z3311 u112 112) 128),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1069 6),Z4052,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1701,Z2396⟩,⟨⟨Z524,Z3582,Z524,Z524⟩,⟨(R u121 Z1258 121),Z4137,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1846,(R Z2592 u122 122)⟩,⟨⟨(R u70 Z677 70),Z3907,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1404,(R u48 Z2016 48),Z2729⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2892,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z942,Z3997,Z942,Z942⟩,(R Z1555 u32 32),Z2306⟩,⟨⟨Z428,Z3373,Z428,Z428⟩,⟨Z1110,Z4071,Z1110,Z1110⟩,Z1745,(R u48 Z2437 48)⟩,⟨⟨Z560,Z3641,Z560,Z560⟩,⟨(R (R Z1295 u58 58) u154 154),Z4160,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,Z1892,Z2633⟩,⟨⟨(R u71 Z720 71),Z3927,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1420 96),(R u57 Z2080 57),Z2761⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u128 Z3096 128),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z984,Z4015,Z984,Z984⟩,Z1578,(R u48 Z2340 48)⟩,⟨⟨Z460,Z3424,Z460,Z460⟩,⟨(R u71 Z1152 71),Z4089,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1780,(R u57 Z2503 57)⟩,⟨⟨Z607,Z3706,Z607,Z607⟩,Z1334,(R u70 Z1940 70),Z2681⟩,⟨⟨(R Z787 u112 112),Z3943,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1457,(R (R Z2164 u105 105) u122 122),Z2790⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z2829 u56 56),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z868,Z3967,Z868,Z868⟩,Z1500,(R Z2218 u105 105)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u128 Z3246 128),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1032,Z4038,Z1032,Z1032⟩,(R u1 Z1649 1),(R u48 Z2383 48)⟩,⟨⟨Z501,Z3505,Z501,Z501⟩,⟨(R u57 Z1225 57),Z4123,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1829,Z2571⟩,⟨⟨(R u6 Z648 6),Z3895,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1379,(R u71 Z1991 71),Z2703⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2849,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z905,Z3983,Z905,Z905⟩,(R u96 Z1523 96),(R Z2271 u112 112)⟩,⟨⟨(R u1 Z386 1),Z3320,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1076 6),Z4057,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1710,Z2419⟩,⟨⟨Z528,Z3602,Z528,Z528⟩,⟨Z1271,Z4148,Z1271,Z1271⟩,Z1850,Z2610⟩,⟨⟨(R u7 Z688 7),Z3911,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u96 Z1408 96),Z2040,Z2738⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u128 Z2900 128),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z950 u81 81),Z4003,(R Z950 u81 81),(R Z950 u81 81)⟩,(R u96 Z1563 96),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z437,Z3380,Z437,Z437⟩,⟨(R u7 Z1122 7),Z4075,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1751,(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z574,Z3647,Z574,Z574⟩,⟨Z1307,(R Z4164 u56 56),Z1307,Z1307⟩,(R u6 Z1909 6),(R Z2642 u123 123)⟩,⟨⟨(R u71 Z727 71),(R Z3931 u56 56),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1429,Z2117,(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3178,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z992,Z4020,Z992,Z992⟩,(R u96 Z1615 96),(R u48 Z2345 48)⟩,⟨⟨Z469,Z3443,Z469,Z469⟩,⟨Z1158,Z4106,Z1158,Z1158⟩,(R Z1796 u97 97),(R u121 Z2516 121)⟩,⟨⟨Z613,Z3769,Z613,Z613⟩,(R (R Z1345 u59 59) u155 155),(R u70 Z1947 70),Z2685⟩,⟨⟨(R u1 Z802 1),Z3947,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1465,(R (R Z2168 u105 105) u122 122),Z2796⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2834,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z884,(R Z3971 u56 56),Z884,Z884⟩,(R u96 Z1509 96),(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u128 Z3292 128),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R (R Z1051 u69 69) u81 81),Z4043,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,(R u1 Z1656 1),(R u48 Z2387 48)⟩,⟨⟨Z507,Z3524,Z507,Z507⟩,⟨(R u57 Z1232 57),(R Z4128 u56 56),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1833,Z2579⟩,⟨⟨(R u70 Z661 70),Z3899,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1389,(R u71 Z1999 71),Z2710⟩⟩,⟨⟨⟨Z163,Z2855,Z163,Z163⟩,⟨Z913,Z3987,Z913,Z913⟩,Z1534,Z2276⟩,⟨⟨(R u65 Z402 65),Z3325,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1091 70),Z4061,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1730,Z2424⟩,⟨⟨Z544,Z3609,Z544,Z544⟩,⟨Z1277,Z4152,Z1277,Z1277⟩,Z1860,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z697 7),Z3917,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1412 96),(R Z2061 u112 112),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u57 Z2926 57),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R (R Z973 u52 52) u148 148),(R Z4007 u56 56),(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,(R u96 Z1567 96),Z2329⟩,⟨⟨Z446,Z3386,Z446,Z446⟩,⟨(R u7 Z1129 7),Z4080,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1758,(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z578,Z3670,Z578,Z578⟩,(R Z1318 u122 122),(R u6 Z1918 6),(R Z2646 u123 123)⟩,⟨⟨Z735,Z3935,Z735,Z735⟩,Z1439,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2781⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R (R Z3182 u61 61) u64 64) u190 190),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1000,Z4025,Z1000,Z1000⟩,(R u128 (R u96 Z1622 96) 128),Z2360⟩,⟨⟨Z477,Z3470,Z477,Z477⟩,⟨(R u96 Z1191 96),Z4110,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1803,Z2541⟩,⟨⟨Z622,Z3813,Z622,Z622⟩,Z1354,Z1952,Z2689⟩,⟨⟨(R Z814 u145 145),Z3951,(R Z814 u145 145),(R Z814 u145 145)⟩,(R Z1476 u125 125),Z2183,Z2802⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
