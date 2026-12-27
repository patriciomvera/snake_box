import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2115161 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 15435874311) (lf 1351717) (lf 1351717)) (lf 4228341807) (lf 69825364418591)) (node (node (lf 1302663) (lf 3244331) (lf 1302663) (lf 1302663)) (node (lf 128105521225897) (lf 126455917625396) (lf 128105521225897) (lf 128105521225897)) (lf 15503777987) (lf 1612349146651181126)) (node (node (lf 5838675991) (lf 3490133) (lf 5838675991) (lf 5838675991)) (lf 11745452199) (lf 15906480325) (lf 15906726061)) (node (node (lf 14832345243) (lf 3506553) (lf 14832345243) (lf 14832345243)) (lf 170427658059798) (lf 1540282755446358086) (lf 9445818463007429755056))) (node (node (node (lf 73733) (lf 3326221) (lf 73733) (lf 73733)) (node (lf 125905692565667) (lf 12482723857) (lf 125905692565667) (lf 125905692565667)) (lf 175926021685296) (lf 23623090208)) (node (node (lf 1204243) (lf 3408183) (lf 1204243) (lf 1204243)) (node (lf 129204227498147) (lf 125358553464916) (lf 129204227498147) (lf 129204227498147)) (lf 15637995657) (lf 136904835916005)) (node (node (lf 1261025489527685140) (lf 3342687) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 797232803100295312) (lf 16040730831) (lf 69826438291503)) (node (node (lf 4228112407) (lf 1089553) (lf 4228112407) (lf 4228112407)) (lf 94902964506261946789871642) (lf 16711885015) (lf 136904835801273))) (node (node (node (lf 1630343) (lf 3211543) (lf 1630343) (lf 1630343)) (node (lf 3154436131) (lf 16643981329) (lf 3154436131) (lf 3154436131)) (lf 13624713411) (lf 15504007363)) (node (node (lf 801725406134829203) (lf 3440961) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 7315267629) (lf 131956025983066) (lf 7315267629) (lf 7315267629)) (lf 43435877294147) (lf 136905372803241)) (node (node (lf 1269787) (lf 3359079) (lf 1269787) (lf 1269787)) (lf 12148170899) (lf 1080978823360118928) (lf 140203773485263)) (node (node (lf 2214846489) (lf 15301640197) (lf 2214846489) (lf 2214846489)) (lf 855787295844221098) (lf 122610379350219) (lf 69826438225983))) (node (node (node (lf 1679505) (lf 3522851) (lf 1679505) (lf 1679505)) (node (lf 26940786663433) (lf 98967321215016) (lf 26940786663433) (lf 26940786663433)) (lf 125907840311491) (lf 128108474425541)) (node (node (lf 117108525670547) (lf 3162443) (lf 117108525670547) (lf 117108525670547)) (node (lf 1433647) (lf 139654083887216) (lf 1433647) (lf 1433647)) (lf 1053962173263995074) (lf 1071986469458493610)) (node (node (lf 120409073868947) (lf 3457393) (lf 120409073868947) (lf 120409073868947)) (lf 103915996995733) (lf 1531270608053633044) (lf 1657386792662171696)) (node (node (lf 2886000675) (lf 10200743943) (lf 2886000675) (lf 2886000675)) (lf 12685107381) (lf 995415378645057692) (lf 17249067257)))) (node (node (node (node (lf 9518817198302440767492) (lf 3547567) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357404707) (lf 16107044871) (lf 55528357404707) (lf 55528357404707)) (lf 8523341871) (lf 122610245099679)) (node (node (lf 1695903) (lf 3457327) (lf 1695903) (lf 1695903)) (node (lf 8560081976655523119240) (lf 139650057355316) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 118211393151171) (lf 128108608643271)) (node (node (lf 5838725143) (lf 3424599) (lf 5838725143) (lf 5838725143)) (lf 16040452263) (lf 5436465227) (lf 16175177933)) (node (node (lf 12684861589) (lf 3416479) (lf 12684861589) (lf 12684861589)) (lf 136901614280873) (lf 12617996332616565440534) (lf 203416228479026))) (node (node (node (lf 1122437) (lf 3260687) (lf 1122437) (lf 1122437)) (node (lf 125906229469349) (lf 14362001425) (lf 125906229469349) (lf 125906229469349)) (lf 175925887369248) (lf 1859683)) (node (node (lf 5570207763) (lf 3522871) (lf 5570207763) (lf 5570207763)) (node (lf 129205167055019) (lf 136353669906516) (lf 129205167055019) (lf 129205167055019)) (lf 15638143173) (lf 16175145191)) (node (node (lf 101715094462613) (lf 3473761) (lf 101715094462613) (lf 101715094462613)) (lf 1466419) (lf 14966972615) (lf 132507192090855)) (node (node (lf 10805829787) (lf 11274616837) (lf 10805829787) (lf 10805829787)) (lf 11584825526706189451290) (lf 14564368537) (lf 136904768684216))) (node (node (node (lf 11342651529) (lf 3408153) (lf 11342651529) (lf 11342651529)) (node (lf 88859811084653856798556166) (lf 92369177608216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 15235375299) (lf 8634112179769926238370)) (node (node (lf 29139004465171) (lf 3547567) (lf 29139004465171) (lf 29139004465171)) (node (lf 90673421238059478307651620) (lf 15705342052) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 120410416455883) (lf 131407546245347)) (node (node (lf 10404224882845128286226) (lf 3506535) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1482805) (lf 5704933395) (lf 9372026984762366017742)) (node (node (lf 2214830105) (lf 1916933) (lf 2214830105) (lf 2214830105)) (lf 855786745484361882) (lf 122060556427466) (lf 1720444884026638398))) (node (node (node (lf 1417373) (lf 3309861) (lf 1417373) (lf 1417373)) (node (lf 1333091880732508168) (lf 119858042454056) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 15369674949) (lf 128108474179749)) (node (node (lf 117110136316053) (lf 3342667) (lf 117110136316053) (lf 117110136316053)) (lf 7449485359) (lf 5436448837) (lf 62129722662989)) (node (node (lf 981886983818403986) (lf 3359091) (lf 981886983818403986) (lf 981886983818403986)) (lf 103915996881045) (lf 119311307415701) (lf 132507192107185)) (node (node (lf 6644129827) (lf 12080021511) (lf 6644129827) (lf 6644129827)) (lf 12685058205) (lf 8523604059) (lf 141304291852528)))) (node (node (node (node (lf 1204359) (lf 3227913) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 17046683655) (lf 55528894308389) (lf 55528894308389)) (lf 105015844126878) (lf 140202699579551)) (node (node (lf 139273) (lf 3309873) (lf 139273) (lf 139273)) (node (lf 1400875) (lf 125356808634426) (lf 1400875) (lf 1400875)) (lf 8486466157489704943750) (lf 131407143526599)) (node (node (lf 118208171532435) (lf 3359067) (lf 118208171532435) (lf 118208171532435)) (lf 3288719401) (lf 5302214727) (lf 8855504637150434525356)) (node (node (lf 1302559) (lf 3441023) (lf 1302559) (lf 1302559)) (lf 136351858458792) (lf 122060287959238) (lf 3080313))) (node (node (node (lf 1105927) (lf 3522835) (lf 1105927) (lf 1105927)) (node (lf 8412526037914533249156) (lf 15301640209) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 5570601027) (lf 6913024067)) (node (node (lf 5570256915) (lf 3522875) (lf 5570256915) (lf 5570256915)) (node (lf 1053944578930204834) (lf 126458199326806) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 14564335753) (lf 15638257833)) (node (node (lf 119309428007061) (lf 3195235) (lf 119309428007061) (lf 119309428007061)) (lf 3557187603) (lf 1712209) (lf 140203907735783)) (node (node (lf 10671579287) (lf 12482723845) (lf 10671579287) (lf 10671579287)) (lf 105016045559963) (lf 1794139) (lf 17248788669))) (node (node (node (lf 630801) (lf 3162395) (lf 630801) (lf 630801)) (node (lf 127005338427555) (lf 117657945423896) (lf 127005338427555) (lf 127005338427555)) (lf 55530505150531) (lf 55531981545509)) (node (node (lf 46731190542357) (lf 3178821) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906218155) (lf 15705358438) (lf 15906218155) (lf 15906218155)) (lf 129207314784459) (lf 130307900334251)) (node (node (lf 102815008792731) (lf 3309933) (lf 102815008792731) (lf 102815008792731)) (lf 1387141674136125460) (lf 6107586627) (lf 9372026984762097385646)) (node (node (lf 88521290514576) (lf 16643981317) (lf 88521290514576) (lf 88521290514576)) (lf 4094124061) (lf 122060489179290) (lf 141304358887615))) (node (node (node (lf 253969) (lf 3309863) (lf 253969) (lf 253969)) (node (lf 128104447402149) (lf 131952670539816) (lf 128104447402149) (lf 128104447402149)) (lf 47834057990211) (lf 1044961022799544484)) (node (node (lf 7822230218758660702340) (lf 3260753) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 4228243495) (lf 14027432139) (lf 132507057873125)) (node (node (lf 4093878299) (lf 3506547) (lf 4093878299) (lf 4093878299)) (lf 846776247694688404) (lf 120960776315028) (lf 141303419347153)) (node (node (lf 12013838499) (lf 14227767303) (lf 12013838499) (lf 12013838499)) (lf 4228341807) (lf 6376054815) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 3195149) (lf 1597587) (lf 1597587)) (node (lf 95119098552483) (lf 11274616849) (lf 95119098552483) (lf 95119098552483)) (lf 4228358193) (lf 1144036915530023070)) (node (node (lf 1187977) (lf 3473717) (lf 1187977) (lf 1187977)) (node (lf 96218878664867) (lf 136351925076026) (lf 96218878664867) (lf 96218878664867)) (lf 14564335815) (lf 1044962122311188646)) (node (node (lf 963857191810515078) (lf 3490139) (lf 963857191810515078) (lf 963857191810515078)) (lf 7583703081) (lf 7449862223) (lf 62129856897071)) (node (node (lf 6375612447) (lf 1105925) (lf 6375612447) (lf 6375612447)) (lf 34638710399027) (lf 122060220711062) (lf 3080313))) (node (node (node (lf 581639) (lf 3277077) (lf 581639) (lf 581639)) (node (lf 56627600613411) (lf 1916945) (lf 56627600613411) (lf 56627600613411)) (lf 6644359235) (lf 15772459235)) (node (node (lf 12013707411) (lf 3309885) (lf 12013707411) (lf 12013707411)) (node (lf 3020251173) (lf 139652339056726) (lf 3020251173) (lf 3020251173)) (lf 1044953874094915720) (lf 16712016101)) (node (node (lf 7969822190145161576596) (lf 3424613) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3959840803) (lf 12396716465226540220432) (lf 140203907735727)) (node (node (lf 14966579351) (lf 14362001413) (lf 14966579351) (lf 14966579351)) (lf 105015911276715) (lf 1558297154224275482) (lf 17181671612))) (node (node (node (lf 630829) (lf 3391773) (lf 630829) (lf 630829)) (node (lf 1035923583015338118) (lf 15704719384) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 11953940561512599404548) (lf 1603336999258325028)) (node (node (lf 83418980732527781374738436) (lf 3162439) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12684992677) (lf 16108044400) (lf 12684992677) (lf 12684992677)) (lf 129207314768067) (lf 131407411765419)) (node (node (lf 120409073885339) (lf 3342703) (lf 120409073885339) (lf 120409073885339)) (lf 103916265447603) (lf 46734814781461) (lf 62129856946225)) (node (node (lf 2617548835) (lf 139271) (lf 2617548835) (lf 2617548835)) (lf 4094074909) (lf 14832853197) (lf 140754603065534))) (node (node (node (lf 9961593105864873607174) (lf 3457321) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716705222821) (lf 116560312827956) (lf 101716705222821) (lf 101716705222821)) (lf 12027664488512300269574) (lf 61029808365639)) (node (node (lf 1677910035) (lf 3375445) (lf 1677910035) (lf 1677910035)) (lf 11879702699) (lf 14027432133) (lf 15906726117)) (node (node (lf 10478020867438799962132) (lf 3408249) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 4228177943) (lf 1761367) (lf 9445818464107210014896)) (node (node (lf 15235080355) (lf 14630469639) (lf 15235080355) (lf 15235080355)) (lf 516127) (lf 69825364451415) (lf 3285391))))) (node (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (node (lf 29139809902627) (lf 15436144742) (lf 29139809902627) (lf 29139809902627)) (lf 8523341883) (lf 105785658223678075989245982)) (node (node (lf 1433735) (lf 3260715) (lf 1433735) (lf 1433735)) (node (lf 128105521160329) (lf 15704948788) (lf 128105521160329) (lf 128105521160329)) (lf 14430101703) (lf 1612349146651181094)) (node (node (lf 2080563219) (lf 3539285) (lf 2080563219) (lf 2080563219)) (lf 12819226795) (lf 15906611405) (lf 16175177957)) (node (node (lf 10805813397) (lf 3539321) (lf 10805813397) (lf 10805813397)) (lf 170428463366166) (lf 1540282755446358038) (lf 811091))) (node (node (node (lf 172037) (lf 3162383) (lf 172037) (lf 172037)) (node (lf 125906229436579) (lf 12483436602) (lf 125906229436579) (lf 125906229436579)) (lf 175926021685280) (lf 193520355377184)) (node (node (lf 1543675923) (lf 3424567) (lf 1543675923) (lf 1543675923)) (node (lf 129205167038635) (lf 126458065109076) (lf 129205167038635) (lf 129205167038635)) (lf 14564335813) (lf 15638257893)) (node (node (lf 1261021641035644936) (lf 3375457) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1080961229026328720) (lf 13893198023) (lf 13503521126143398363182)) (node (node (lf 6375596055) (lf 1187973) (lf 6375596055) (lf 6375596055)) (lf 11584834534455804051498) (lf 14564384921) (lf 140754200363224))) (node (node (node (lf 1122313) (lf 3227927) (lf 1122313) (lf 1122313)) (node (lf 56628003266595) (lf 16644186232) (lf 56628003266595) (lf 56628003266595)) (lf 15235326147) (lf 15504007331)) (node (node (lf 1220629) (lf 3473729) (lf 1220629) (lf 1220629)) (node (lf 4094009381) (lf 136354072559706) (lf 4094009381) (lf 4094009381)) (lf 50033081294923) (lf 16175145129)) (node (node (lf 50031738724379) (lf 3408231) (lf 50031738724379) (lf 50031738724379)) (lf 12550824099) (lf 5839167571) (lf 140203773485231)) (node (node (lf 2214846489) (lf 15301910628) (lf 2214846489) (lf 2214846489)) (lf 855787295844221082) (lf 122610379350171) (lf 210015244632158))) (node (node (node (lf 1286277) (lf 3178789) (lf 1286277) (lf 1286277)) (node (lf 10920688686960707141640) (lf 102265856147496) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 125908377182403) (lf 130307497681061)) (node (node (lf 117110136283283) (lf 3195211) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719403) (lf 139654620758136) (lf 3288719403) (lf 3288719403)) (lf 1679437) (lf 1062978719843958954)) (node (node (lf 837756402579759250) (lf 3482023) (lf 837756402579759250) (lf 837756402579759250)) (lf 99517816152213) (lf 186922681532436) (lf 1657386792661942320)) (node (node (lf 3422871587) (lf 10201653272) (lf 3422871587) (lf 3422871587)) (lf 12685107373) (lf 1826911) (lf 17249067249)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 16107233392) (lf 55528894275619) (lf 55528894275619)) (lf 8523341855) (lf 140202699612367)) (node (node (lf 1695919) (lf 3178801) (lf 1695919) (lf 1695919)) (node (lf 8560118005452542083208) (lf 116560715481146) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 127007486173379) (lf 128108608643239)) (node (node (lf 84023517438318590189256710) (lf 3473751) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16040583343) (lf 5436465223) (lf 16175177901)) (node (node (lf 14832345237) (lf 3359103) (lf 14832345237) (lf 14832345237)) (lf 136901614280857) (lf 122610110881943) (lf 1859763))) (node (node (node (lf 1220741) (lf 3293455) (lf 1220741) (lf 1220741)) (node (lf 125906229502117) (lf 14362484822) (lf 125906229502117) (lf 125906229502117)) (lf 1597507) (lf 6913040483)) (node (node (lf 1812127763) (lf 3359035) (lf 1812127763) (lf 1812127763)) (node (lf 129205167022243) (lf 139652204838996) (lf 129205167022243) (lf 129205167022243)) (lf 14564237449) (lf 132506789404841)) (node (node (lf 101715094462601) (lf 3490145) (lf 101715094462601) (lf 101715094462601)) (lf 434227) (lf 16040714439) (lf 140203907735787)) (node (node (lf 10805829783) (lf 11275378728) (lf 10805829783) (lf 10805829783)) (lf 11584834533905444192282) (lf 136903762026649) (lf 1153058409375531192))) (node (node (node (lf 6198790635083801870468) (lf 3424537) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 96218610196643) (lf 98966247473176) (lf 96218610196643) (lf 96218610196643)) (lf 1017924579749298371) (lf 1876069)) (node (node (lf 46731190509587) (lf 3391811) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879686315) (lf 131956697071716) (lf 11879686315) (lf 11879686315)) (lf 129206509478091) (lf 131407546245323)) (node (node (lf 10404368998033204142098) (lf 3539303) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33538661834789) (lf 6107619411) (lf 9372026984762366017710)) (node (node (lf 270365) (lf 1917061) (lf 270365) (lf 270365)) (lf 1548349) (lf 122060556427418) (lf 1720444884026638398))) (node (node (node (lf 1679517) (lf 3211559) (lf 1679517) (lf 1679517)) (node (lf 1333091880732491784) (lf 125355600674856) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 125908377247941) (lf 130307497435301)) (node (node (lf 117110136348821) (lf 3391821) (lf 117110136348821) (lf 117110136348821)) (lf 3154468903) (lf 7315529805) (lf 62129722662957)) (node (node (lf 1286173) (lf 3391859) (lf 1286173) (lf 1286173)) (lf 846777897163571364) (lf 121510330671253) (lf 141303419363561)) (node (node (lf 87650737709102135901454371) (lf 12080701492) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 851282596235411612) (lf 6376087583) (lf 3162371)))) (node (node (node (node (lf 1335431) (lf 3293449) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 17046757502) (lf 55528894341157) (lf 55528894341157)) (lf 139650796044462) (lf 1144036915530088654)) (node (node (lf 270353) (lf 3375413) (lf 270353) (lf 270353)) (node (lf 25841543503907) (lf 126456320278586) (lf 25841543503907) (lf 25841543503907)) (lf 14564253893) (lf 1071984270166999238)) (node (node (lf 711652314142883974) (lf 3391835) (lf 711652314142883974) (lf 711652314142883974)) (lf 7583703087) (lf 7449731147) (lf 1957999)) (node (node (lf 2214846491) (lf 3473791) (lf 2214846491) (lf 2214846491)) (lf 136351858458776) (lf 122060287959190) (lf 3080313))) (node (node (node (lf 73735) (lf 3178773) (lf 73735) (lf 73735)) (node (lf 8412526040113556504708) (lf 15302008932) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 6644342851) (lf 6913024035)) (node (node (lf 82814444134824463330082835) (lf 3178813) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1053944579064422562) (lf 15705227350) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1044953874766020804) (lf 136905372803301)) (node (node (lf 119309428007049) (lf 3309923) (lf 119309428007049) (lf 119309428007049)) (lf 483379) (lf 5436465229) (lf 132507192058063)) (node (node (lf 12819095707) (lf 12483338298) (lf 12819095707) (lf 12819095707)) (lf 103916399648939) (lf 52232909905947) (lf 15906611389))) (node (node (node (lf 368645) (lf 3195163) (lf 368645) (lf 368645)) (node (lf 783718705347707014) (lf 119856968712216) (lf 783718705347707014) (lf 783718705347707014)) (lf 55531042021443) (lf 59930162274341)) (node (node (lf 46732801155093) (lf 3195205) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686309) (lf 131956831289446) (lf 11879686309) (lf 11879686309)) (lf 120410416439491) (lf 130307900137643)) (node (node (lf 120407194837147) (lf 3342701) (lf 120407194837147) (lf 120407194837147)) (lf 1387137825643986964) (lf 6107586579) (lf 9372022478413690945710)) (node (node (lf 88521290481808) (lf 16644087928) (lf 88521290481808) (lf 88521290481808)) (lf 33539064504365) (lf 121510733455565) (lf 141304358756543))) (node (node (node (lf 385041) (lf 3375401) (lf 385041) (lf 385041)) (node (lf 101716705222823) (lf 136350717116456) (lf 101716705222823) (lf 101716705222823)) (lf 56630151012419) (lf 1062975421309026468)) (node (node (lf 7822230220957683957892) (lf 3342673) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 7449468967) (lf 13758980293) (lf 16175177963)) (node (node (lf 2214830101) (lf 3539315) (lf 2214830101) (lf 2214830101)) (lf 846777897163456660) (lf 118761551593620) (lf 141303419314385)) (node (node (lf 15235063971) (lf 14228185172) (lf 15235063971) (lf 15235063971)) (lf 4228341791) (lf 8523604047) (lf 3227907)))) (node (node (node (node (lf 1597603) (lf 3244301) (lf 1597603) (lf 1597603)) (node (lf 99517145063587) (lf 11275477032) (lf 99517145063587) (lf 99517145063587)) (lf 4228358177) (lf 1144036915261587614)) (node (node (lf 1319057) (lf 3506485) (lf 1319057) (lf 1319057)) (node (lf 102816082665643) (lf 139650460008506) (lf 102816082665643) (lf 102816082665643)) (lf 15638077639) (lf 1071984270166769830)) (node (node (lf 1253401) (lf 3539291) (lf 1253401) (lf 1253401)) (lf 91882494582086001678942224) (lf 14027448523) (lf 69826572574799)) (node (node (lf 2080595991) (lf 1089543) (lf 2080595991) (lf 2080595991)) (lf 34638710399003) (lf 14564384981) (lf 141303956185305))) (node (node (node (lf 1122439) (lf 3293461) (lf 1122439) (lf 1122439)) (node (lf 3154452519) (lf 1917073) (lf 3154452519) (lf 3154452519)) (lf 6644392003) (lf 15369789635)) (node (node (lf 10403111059) (lf 3350935) (lf 10403111059) (lf 10403111059)) (node (lf 4094009387) (lf 125358956118106) (lf 4094009387) (lf 4094009387)) (lf 1044953874766020744) (lf 136904835899561)) (node (node (lf 7969822186296669536392) (lf 3457381) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3959840787) (lf 14027448525) (lf 140203773485287)) (node (node (lf 14966841503) (lf 14362386518) (lf 14966841503) (lf 14966841503)) (lf 105015911276699) (lf 1558297154224209946) (lf 15839494332))) (node (node (node (lf 9887797121271134814212) (lf 3522847) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1384489) (lf 131951596797976) (lf 1384489) (lf 1384489)) (lf 14295802051) (lf 13134568224772871192612)) (node (node (lf 99516071190675) (lf 3211591) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906218149) (lf 16644915320) (lf 15906218149) (lf 15906218149)) (lf 981897982156300482) (lf 129207851638955)) (node (node (lf 102815008776339) (lf 3375473) (lf 102815008776339) (lf 102815008776339)) (lf 101716973740197) (lf 186922681647172) (lf 62129856716849)) (node (node (lf 2885984291) (lf 1187847) (lf 2885984291) (lf 2885984291)) (lf 11658617006051033448476) (lf 14832853149) (lf 140754602934462))) (node (node (node (lf 1302673) (lf 3522857) (lf 1302673) (lf 1302673)) (node (lf 101716168319113) (lf 117659824472116) (lf 101716168319113) (lf 101716168319113)) (lf 12027736546106338197510) (lf 61029808365607)) (node (node (lf 47830433718291) (lf 3391829) (lf 47830433718291) (lf 47830433718291)) (lf 11879702695) (lf 14832771277) (lf 130307900350669)) (node (node (lf 10805813403) (lf 3424633) (lf 10805813403) (lf 10805813403)) (lf 1396149972701069334) (lf 52232641470535) (lf 8892402629997261095088)) (node (node (lf 12013887651) (lf 14630838362) (lf 12013887651) (lf 12013887651)) (lf 1040447) (lf 69825364451407) (lf 3293443))))) (node (node (node (node (node (lf 548883) (lf 3482023) (lf 548883) (lf 548883)) (node (lf 55528088969251) (lf 1916935) (lf 55528088969251) (lf 55528088969251)) (lf 69823216705583) (lf 122610245099727)) (node (node (lf 1695879) (lf 3309867) (lf 1695879) (lf 1695879)) (node (lf 6789194545579406164104) (lf 131953475846196) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 15503843527) (lf 1612345298024710182)) (node (node (lf 47830836371475) (lf 3359063) (lf 47830836371475) (lf 47830836371475)) (lf 16040452267) (lf 8707854109071898132676) (lf 132507057823949)) (node (node (lf 12684894365) (lf 3187075) (lf 12684894365) (lf 12684894365)) (lf 1396149972701069334) (lf 1540278906820018198) (lf 811059))) (node (node (node (lf 303109) (lf 3211535) (lf 303109) (lf 303109)) (node (lf 99517413531813) (lf 14227767313) (lf 99517413531813) (lf 99517413531813)) (lf 1441185969645944864) (lf 193520355377184)) (node (node (lf 1812111379) (lf 3473719) (lf 1812111379) (lf 1812111379)) (node (lf 102816082649251) (lf 15705210964) (lf 102816082649251) (lf 102816082649251)) (lf 15638077637) (lf 128108608659625)) (node (node (lf 1261025489527685128) (lf 3408225) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1080961229026295952) (lf 14966972619) (lf 13503584177088541343790)) (node (node (lf 6375858207) (lf 10200743941) (lf 6375858207) (lf 6375858207)) (lf 11584834534455804051482) (lf 136903762043033) (lf 140754200363192))) (node (node (node (lf 9739988966106397196292) (lf 3277079) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 6912532515) (lf 17046683665) (lf 6912532515) (lf 6912532515)) (lf 13624729795) (lf 15772442819)) (node (node (lf 29138736029715) (lf 3506497) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315234853) (lf 139652607492186) (lf 7315234853) (lf 7315234853)) (lf 1486230763086635074) (lf 16712016041)) (node (node (lf 50031738740763) (lf 3424615) (lf 50031738740763) (lf 50031738740763)) (lf 12550824083) (lf 6107603027) (lf 140203773452495)) (node (node (lf 270367) (lf 15435874309) (lf 270367) (lf 270367)) (lf 855787295844155546) (lf 121510733373595) (lf 210015244632126))) (node (node (node (lf 1417349) (lf 3195173) (lf 1417349) (lf 1417349)) (node (lf 1333091880732508196) (lf 116559507521576) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 14295867589) (lf 125909316706469)) (node (node (lf 99516339658901) (lf 3244363) (lf 99516339658901) (lf 99516339658901)) (lf 3288719399) (lf 5436448843) (lf 1071985919098699946)) (node (node (lf 981871590655615122) (lf 3506545) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916265447573) (lf 121510599237829) (lf 1657386792527724592)) (node (node (lf 6644097059) (lf 11274616839) (lf 6644097059) (lf 6644097059)) (lf 12685107357) (lf 6376087639) (lf 141304358969585)))) (node (node (node (node (lf 1335429) (lf 3178761) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 16643981319) (lf 29140078370853) (lf 29140078370853)) (lf 140200551866543) (lf 140202699612319)) (node (node (lf 927837191354318982) (lf 3244337) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034123400) (lf 117660227125306) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127008023044291) (lf 131407277777095)) (node (node (lf 118207768879251) (lf 3490135) (lf 118207768879251) (lf 118207768879251)) (lf 8781505959783715651750) (lf 6376005711) (lf 15906676941)) (node (node (lf 14832607389) (lf 3383707) (lf 14832607389) (lf 14832607389)) (lf 136901614182553) (lf 119311441649815) (lf 1851570))) (node (node (node (lf 1351813) (lf 3326223) (lf 1351813) (lf 1351813)) (node (lf 6641602578041397330052) (lf 14630469649) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4765294659) (lf 6778806339)) (node (node (lf 5570224147) (lf 3391803) (lf 5570224147) (lf 5570224147)) (node (lf 837765199746654370) (lf 119861129461846) (lf 837765199746654370) (lf 837765199746654370)) (lf 15637979273) (lf 16712016103)) (node (node (lf 119309428007063) (lf 3514795) (lf 119309428007063) (lf 119309428007063)) (lf 3959857203) (lf 16040845519) (lf 132507192090831)) (node (node (lf 12819112095) (lf 12080021509) (lf 12819112095) (lf 12819112095)) (lf 105016045559987) (lf 16711884953) (lf 17248919773))) (node (node (node (lf 237585) (lf 3490073) (lf 237585) (lf 237585)) (node (lf 127004935774371) (lf 102264782405656) (lf 127004935774371) (lf 127004935774371)) (lf 1613893) (lf 59930162520133)) (node (node (lf 46732801122323) (lf 3424579) (lf 46732801122323) (lf 46732801122323)) (node (lf 11611234469) (lf 136354743648356) (lf 11611234469) (lf 11611234469)) (lf 120410282221763) (lf 131407546245291)) (node (node (lf 10404369013426501156891) (lf 3178861) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 33538661834773) (lf 5839151171) (lf 8855513644349823500462)) (node (node (lf 270361) (lf 16107044869) (lf 270361) (lf 270361)) (lf 4094124085) (lf 999920078253801626) (lf 1720444884026638398))) (node (node (node (lf 1679533) (lf 3227943) (lf 1679533) (lf 1679533)) (node (lf 101716168335525) (lf 126455112319016) (lf 101716168335525) (lf 101716168335525)) (lf 8412670172895966150788) (lf 1062977070778040516)) (node (node (lf 6641530511650192507012) (lf 3178833) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4228243499) (lf 7315497029) (lf 1639371844329504812)) (node (node (lf 2214830107) (lf 3424627) (lf 2214830107) (lf 2214830107)) (lf 846777897163571348) (lf 120960776315076) (lf 141303419363505)) (node (node (lf 11208532131) (lf 12482723847) (lf 11208532131) (lf 11208532131)) (lf 1564735) (lf 6376054863) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 3326217) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 10200743953) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139650796044446) (lf 1004422578034032798)) (node (node (lf 401425) (lf 3391797) (lf 401425) (lf 401425)) (node (lf 1342097980676988962) (lf 15704997946) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 15637995717) (lf 1071984270166999206)) (node (node (lf 963853893275631750) (lf 3440987) (lf 963853893275631750) (lf 963853893275631750)) (lf 3288703017) (lf 6375989319) (lf 69826572574823)) (node (node (lf 2214846487) (lf 3506559) (lf 2214846487) (lf 2214846487)) (lf 136351858360472) (lf 118761685827734) (lf 3080313))) (node (node (node (lf 188423) (lf 3195157) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 15435874321) (lf 1368103) (lf 1368103)) (lf 5033746499) (lf 13060754226330580041762)) (node (node (lf 10134659219) (lf 3244349) (lf 10134659219) (lf 10134659219)) (node (lf 1417261) (lf 131955757547606) (lf 1417261) (lf 1417261)) (lf 972891882010476680) (lf 16175145189)) (node (node (lf 6789122479188201341064) (lf 3375461) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 417827) (lf 7583965263) (lf 132507192058031)) (node (node (lf 14966579355) (lf 14227767301) (lf 14966579355) (lf 14966579355)) (lf 103916399648923) (lf 1558297154224275530) (lf 17181802716))) (node (node (node (lf 368669) (lf 3244315) (lf 368669) (lf 368669)) (node (lf 1035920284480454790) (lf 125354526933016) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 55531042086981) (lf 1603340847750594628)) (node (node (lf 46732801187861) (lf 3293509) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685025453) (lf 136354877866086) (lf 12685025453) (lf 12685025453)) (lf 129206509461699) (lf 131407411962059)) (node (node (lf 102814874558611) (lf 3285391) (lf 102814874558611) (lf 102814874558611)) (lf 11363464594523139899412) (lf 102157552558725185994768402) (lf 1974385)) (node (node (lf 88521156264080) (lf 17046683653) (lf 88521156264080) (lf 88521156264080)) (lf 33539064504349) (lf 14832853205) (lf 140203773386943))) (node (node (node (lf 647185) (lf 3408169) (lf 647185) (lf 647185)) (node (lf 101716168335497) (lf 139649252048936) (lf 101716168335497) (lf 101716168335497)) (lf 56630687883331) (lf 1062977070777794724)) (node (node (lf 7822230220957885309060) (lf 3195219) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 7449600047) (lf 14832738507) (lf 132507057873101)) (node (node (lf 4093911069) (lf 3252619) (lf 4093911069) (lf 4093911069)) (lf 4228276247) (lf 120960574849172) (lf 141303419314353)) (node (node (lf 11476983971) (lf 14362001415) (lf 11476983971) (lf 11476983971)) (lf 8523341883) (lf 8523603999) (lf 3252619)))) (node (node (node (node (lf 873787397950718084) (lf 3260685) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905424130211) (lf 12080021521) (lf 125905424130211) (lf 125905424130211)) (lf 4228259873) (lf 6376005665)) (node (node (lf 1450129) (lf 3522869) (lf 1450129) (lf 1450129)) (node (lf 129204361732267) (lf 117661971955796) (lf 129204361732267) (lf 129204361732267)) (lf 15638143175) (lf 1071983720075411622)) (node (node (lf 18143619768341) (lf 3277151) (lf 18143619768341) (lf 18143619768341)) (lf 97318524526761) (lf 14027448519) (lf 69826572574767)) (node (node (lf 4228112411) (lf 1106053) (lf 4228112411) (lf 4228112411)) (lf 33539064487963) (lf 136903762043093) (lf 141303956185273))) (node (node (node (lf 1237127) (lf 3326229) (lf 1237127) (lf 1237127)) (node (lf 56628003282983) (lf 16107044881) (lf 56628003282983) (lf 56628003282983)) (lf 97322144410151951708749891) (lf 15369789603)) (node (node (lf 12013723795) (lf 3375425) (lf 12013723795) (lf 12013723795)) (node (lf 3288703013) (lf 126458467762266) (lf 3288703013) (lf 3288703013)) (lf 1044953874766004360) (lf 15638241449)) (node (node (lf 7969822190145161576584) (lf 3506533) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12550840499) (lf 16174948559) (lf 131407411994831)) (node (node (lf 8191210140627843104918) (lf 14630469637) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911211163) (lf 1558295504352788506) (lf 140753327849660))) (node (node (node (lf 1286289) (lf 3359011) (lf 1286289) (lf 1286289)) (node (lf 26940786663461) (lf 136349643374616) (lf 26940786663461) (lf 26940786663461)) (lf 15369543875) (lf 1603340847750348836)) (node (node (lf 117108257235091) (lf 3227975) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906349229) (lf 17047568510) (lf 15906349229) (lf 15906349229)) (lf 1053955576194228418) (lf 1071986469458690250)) (node (node (lf 120407194820755) (lf 3408241) (lf 120407194820755) (lf 120407194820755)) (lf 101716973740181) (lf 186922681647124) (lf 62129722499121)) (node (node (lf 3422855203) (lf 1105937) (lf 3422855203) (lf 3422855203)) (lf 103916399665325) (lf 14832804045) (lf 1153061708313116862))) (node (node (node (lf 1433745) (lf 3162411) (lf 1433745) (lf 1433745)) (node (lf 128105521160357) (lf 119858847760436) (lf 128105521160357) (lf 128105521160357)) (lf 13893165251) (lf 56631493189671)) (node (node (lf 2080579607) (lf 3424597) (lf 2080579607) (lf 2080579607)) (lf 12819243183) (lf 15906513101) (lf 130307900350637)) (node (node (lf 10537361557) (lf 3449251) (lf 10537361557) (lf 10537361557)) (lf 170428463464486) (lf 52232641470487) (lf 9445818464107209818288)) (node (node (lf 15235113123) (lf 15301640199) (lf 15235113123) (lf 15235113123)) (lf 8523341871) (lf 69825364451359) (lf 3326211))))) (node (node (node (node (node (lf 548899) (lf 3514795) (lf 548899) (lf 548899)) (node (lf 29140078338083) (lf 1917063) (lf 29140078338083) (lf 29140078338083)) (lf 69823216705567) (lf 140202699612375)) (node (node (lf 1433759) (lf 3391789) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123428) (lf 136351522422836) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 15503909063) (lf 1612349146650951718)) (node (node (lf 5838659603) (lf 3408215) (lf 5838659603) (lf 5838659603)) (lf 12819226791) (lf 1695823) (lf 132507057823917)) (node (node (lf 14832378013) (lf 3219847) (lf 14832378013) (lf 14832378013)) (lf 101716973658265) (lf 1540282755446259734) (lf 679987))) (node (node (node (lf 565253) (lf 3244303) (lf 565253) (lf 565253)) (node (lf 125905692598437) (lf 14228267092) (lf 125905692598437) (lf 125905692598437)) (lf 175926021586976) (lf 23622975520)) (node (node (lf 3422724115) (lf 3506487) (lf 3422724115) (lf 3422724115)) (node (lf 129204361715875) (lf 131955623329876) (lf 129204361715875) (lf 129204361715875)) (lf 14027366537) (lf 136905372803303)) (node (node (lf 1261025489527668744) (lf 3440993) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1080961228892078224) (lf 16040714443) (lf 13503584176538181550126)) (node (node (lf 86441664369572614550798358) (lf 10201636888) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11584834534455803985946) (lf 16711885013) (lf 140754200232120))) (node (node (node (lf 9740061023700435124228) (lf 3375385) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 6912598055) (lf 17046839422) (lf 6912598055) (lf 6912598055)) (lf 15235342531) (lf 15772442787)) (node (node (lf 46730922074131) (lf 3522881) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315365933) (lf 126459138850916) (lf 7315365933) (lf 7315365933)) (lf 1486237360290627659) (lf 9150666052579048063144)) (node (node (lf 50031738707987) (lf 3457383) (lf 50031738707987) (lf 50031738707987)) (lf 837768498751226002) (lf 5704933443) (lf 140203773452463)) (node (node (lf 2214830105) (lf 15436128358) (lf 2214830105) (lf 2214830105)) (lf 846779546229620890) (lf 122610245001371) (lf 210015244501054))) (node (node (node (lf 1679493) (lf 3227941) (lf 1679493) (lf 1679493)) (node (lf 1333088032240467976) (lf 117659019165736) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 15369609413) (lf 130307766132933)) (node (node (lf 117108525703317) (lf 3260747) (lf 117108525703317) (lf 117108525703317)) (lf 4228259887) (lf 5167996997) (lf 1941613)) (node (node (lf 981886983952629915) (lf 3539313) (lf 981886983952629915) (lf 981886983952629915)) (lf 101716973625493) (lf 121510599237781) (lf 141303419363565)) (node (node (lf 3422904355) (lf 11275395112) (lf 3422904355) (lf 3422904355)) (lf 12685058221) (lf 6376087631) (lf 17249018097)))) (node (node (node (node (lf 1597573) (lf 3211529) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 16644104312) (lf 55528357437477) (lf 55528357437477)) (lf 140200551866527) (lf 140202699579599)) (node (node (lf 1187857) (lf 3260721) (lf 1187857) (lf 1187857)) (node (lf 8560118009301034107016) (lf 119859250413626) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127008023109831) (lf 131407277777063)) (node (node (lf 118208171548823) (lf 3539287) (lf 118208171548823) (lf 118208171548823)) (lf 1450033) (lf 7449747535) (lf 15906676909)) (node (node (lf 8117414157133615939732) (lf 3408255) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101716906541208) (lf 122609976533143) (lf 2039929))) (node (node (node (lf 1613957) (lf 3391763) (lf 1613957) (lf 1613957)) (node (lf 8412490009117514285188) (lf 14630920282) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 5033730115) (lf 6778806307)) (node (node (lf 3422773267) (lf 3440955) (lf 3422773267) (lf 3422773267)) (node (lf 1053937981860438178) (lf 125358687682646) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15638143185) (lf 136904835915945)) (node (node (lf 101715094446217) (lf 3539297) (lf 101715094446217) (lf 101715094446217)) (lf 3557187619) (lf 8781650092566125297862) (lf 132507192090799)) (node (node (lf 14966595743) (lf 12080685108) (lf 14966595743) (lf 14966595743)) (lf 105016045559979) (lf 1117012018962530456) (lf 17248919741))) (node (node (node (lf 368657) (lf 3522841) (lf 368657) (lf 368657)) (node (lf 127005338443943) (lf 116558433779736) (lf 127005338443943) (lf 127005338443943)) (lf 46734412128323) (lf 59930162520101)) (node (node (lf 29139004497941) (lf 3490115) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992683) (lf 139653278580836) (lf 12684992683) (lf 12684992683)) (lf 129206375243971) (lf 130307900334283)) (node (node (lf 87421711769747) (lf 3195245) (lf 87421711769747) (lf 87421711769747)) (lf 1387141674136125476) (lf 5839151123) (lf 9372026984762365821102)) (node (node (lf 725166411895472272) (lf 16107217008) (lf 725166411895472272) (lf 725166411895472272)) (lf 4094124077) (lf 120960977551514) (lf 141304358887647))) (node (node (node (lf 918828892453732484) (lf 3260711) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 92919941079177) (lf 15704850472) (lf 92919941079177) (lf 92919941079177)) (lf 1630279) (lf 1062977070778040484)) (node (node (lf 7822122132367603810436) (lf 3211601) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 7449468971) (lf 12249124497688531386436) (lf 1639370194458083372)) (node (node (lf 1946378261) (lf 3473779) (lf 1946378261) (lf 1946378261)) (lf 828761849185206420) (lf 990910679573102740) (lf 141303419347177)) (node (node (lf 11476967587) (lf 12483354682) (lf 11476967587) (lf 11476967587)) (lf 516155) (lf 8523604055) (lf 3195139)))) (node (node (node (node (lf 1335443) (lf 3178765) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 10201735192) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139650795946142) (lf 1144036915530088606)) (node (node (lf 663569) (lf 3424565) (lf 663569) (lf 663569)) (node (lf 1342104577880981547) (lf 131953878499386) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 13356277897) (lf 8781695141208057757862)) (node (node (lf 963857191877664902) (lf 3473755) (lf 963857191877664902) (lf 963857191877664902)) (lf 7583703085) (lf 7449731143) (lf 62129856897103)) (node (node (lf 4228128799) (lf 3539327) (lf 4228128799) (lf 4228128799)) (lf 1531963) (lf 999917878962077846) (lf 3080313))) (node (node (node (lf 319495) (lf 3227925) (lf 319495) (lf 319495)) (node (lf 2751782947) (lf 15436226662) (lf 2751782947) (lf 2751782947)) (lf 5570617411) (lf 15504023779)) (node (node (lf 10403094675) (lf 3277117) (lf 10403094675) (lf 10403094675)) (node (lf 3288703019) (lf 136353804124246) (lf 3288703019) (lf 3288703019)) (lf 1044949476048404616) (lf 132506789388457)) (node (node (lf 7969714099905612644488) (lf 3391845) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 417811) (lf 7583965261) (lf 140203907735759)) (node (node (lf 12819095703) (lf 14228168788) (lf 12819095703) (lf 12819095703)) (lf 103916399583387) (lf 12765570287405265141786) (lf 17181802684))) (node (node (node (lf 630813) (lf 3277083) (lf 630813) (lf 630813)) (node (lf 1035923583082487942) (lf 126454038577176) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 11953868503918561476612) (lf 1603340847750594596)) (node (node (lf 83417800140907063963435012) (lf 3342661) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906250925) (lf 139653412798566) (lf 15906250925) (lf 15906250925)) (lf 129207314800843) (lf 131407411962027)) (node (node (lf 120407060603027) (lf 3309935) (lf 120407060603027) (lf 120407060603027)) (lf 1387141674136010772) (lf 1744981) (lf 62129856946257)) (node (node (lf 1335331) (lf 17046741118) (lf 1335331) (lf 1335331)) (lf 4094074925) (lf 121510733455517) (lf 140754603065566))) (node (node (node (lf 647215) (lf 3424553) (lf 647215) (lf 647215)) (node (lf 128105521160359) (lf 102266661453876) (lf 128105521160359) (lf 128105521160359)) (lf 56630687948871) (lf 1892455)) (node (node (lf 1237015) (lf 3342675) (lf 1237015) (lf 1237015)) (lf 91277957943850287122169894) (lf 15906480331) (lf 132507057873069)) (node (node (lf 4093878293) (lf 3375481) (lf 4093878293) (lf 4093878293)) (lf 3422871575) (lf 990910679573102740) (lf 9445818464107210014928)) (node (node (lf 12013854883) (lf 14362402902) (lf 12013854883) (lf 12013854883)) (lf 516143) (lf 52232909938767) (lf 3260675)))) (node (node (node (node (lf 1089541) (lf 3293453) (lf 1089541) (lf 1089541)) (node (lf 99517413499043) (lf 12080783412) (lf 99517413499043) (lf 99517413499043)) (lf 4094042145) (lf 23623090256)) (node (node (lf 1712273) (lf 3359031) (lf 1712273) (lf 1712273)) (node (lf 102815948431523) (lf 119860995244116) (lf 102815948431523) (lf 102815948431523)) (lf 14564253833) (lf 132506789404901)) (node (node (lf 13745439023113) (lf 3318163) (lf 13745439023113) (lf 13745439023113)) (lf 132503030833321) (lf 14966989007) (lf 69826438291535)) (node (node (lf 6375596059) (lf 1187845) (lf 6375596059) (lf 6375596059)) (lf 34638576115739) (lf 119311441764505) (lf 141303956054201))) (node (node (node (lf 1368199) (lf 3162391) (lf 1368199) (lf 1368199)) (node (lf 6912548903) (lf 16107315312) (lf 6912548903) (lf 6912548903)) (lf 13356277955) (lf 15772475619)) (node (node (lf 12013756563) (lf 3408193) (lf 12013756563) (lf 12013756563)) (node (lf 4094042157) (lf 15705260122) (lf 4094042157) (lf 4094042157)) (lf 1663051) (lf 16712081641)) (node (node (lf 7969822190145161560200) (lf 3539301) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12148170915) (lf 16174948557) (lf 131407411994799)) (node (node (lf 1318945) (lf 14630821978) (lf 1318945) (lf 1318945)) (lf 102816351084699) (lf 12765570287405265141786) (lf 2089087))) (node (node (node (lf 1417361) (lf 3391779) (lf 1417361) (lf 1417361)) (node (lf 22542605918217) (lf 139648178307096) (lf 22542605918217) (lf 22542605918217)) (lf 117111747289283) (lf 130307766132963)) (node (node (lf 99516339626131) (lf 3342663) (lf 99516339626131) (lf 99516339626131)) (node (lf 8707709976289488486564) (lf 136355548954736) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1053962173398221003) (lf 1071986469458690218)) (node (node (lf 120409073901723) (lf 3441009) (lf 120409073901723) (lf 120409073901723)) (lf 103915996995749) (lf 1531270608053633044) (lf 1657386792662171728)) (node (node (lf 6644080675) (lf 1187975) (lf 6644080675) (lf 6644080675)) (lf 103916399665309) (lf 14832803997) (lf 140203706269886))) (node (node (node (lf 1695889) (lf 3195179) (lf 1695889) (lf 1695889)) (node (lf 101716705222793) (lf 125356405981236) (lf 101716705222793) (lf 101716705222793)) (lf 14430036163) (lf 61029808136231)) (node (node (lf 47830836387863) (lf 3473749) (lf 47830836387863) (lf 47830836387863)) (lf 16040468655) (lf 14832738501) (lf 15906726093)) (node (node (lf 12684861595) (lf 3473785) (lf 12684861595) (lf 12684861595)) (lf 170428463464470) (lf 52232641372183) (lf 9445818464106941382832)) (node (node (lf 8338730055520019054755) (lf 15301927012) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8523341855) (lf 69825364418639) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p2115161 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xe344d4832b06a6225440088750f4630c60128021186133364e88ccf183226b4012802306560d4c449880b131633446664cd3931221d2668c5ef1995333e4e889b9105a26942d28c19135a03dc012802306560d4c449880b1316164c2f18ccb199b1f844ea4ccb87f61f1a664cba30b01331e4be8908998b17bc59a8580998726344824c19905a26941c58c19187f16b43d34c1999861e6c61e89a90d5a30fc60c4cc3905a2694660c38b197f16b43d44c319862099a65ec2d906dd32565c4893498331ae43568c19138a32544e04cbb8c721e3265cc161018132de0128023196b0cac5f64cb384521adc31c86f10cdd316e2868c5a993f08fc600482d993e20b2426c6370d2920b64e8802300421e544c08807109a32623ffc0790ffe20b264fc101193d32c63e58caf884e1d6c3124cad8a9617942dc4cab8f161b7a654c1610ba1329e4e28ca599162702634cc690ac5328e47d8989124932863c3855e993f26e407b8027004600840e681271092212c400880311f6249c64e8b830ac626d264ec5e30c41326e40088fb0ac532660e68126992f0f843dd4c9598f6322a649c16107913246382806e90f7202443d4c8f8e3e1f0a43bc97d10ed32365e889349917009c0128bc0991311a43364c538e12314a643c715190b18ac3404c838c561a12640c879136931fe31587150d0531f62f787c698f7315443a4c798c1e31de3a287d698eb121c3494c738c4231c63e18c6f97a2248a636cc59109131ae183808c98d323f43138c679006249a594cb291315319635387a298c711bc3404c6198b222fa62fc84d18bb201c4c0879498b7143c3e14c19804a00843628c1898b3262444a4c5797de1f0a62ac989126d314e385806e98a32c1c4394c4f925a2132626cc410f25312e35f87a2989311942b64c47913e31164c688bc9887200c4bd4851930a2142620c97b12fa230261fc23f138930f63628bda987706ec20b4c398f8e14643e24c3787961ee261ac33d078530ce03c814b104a214e4c3885298630094010823f04d6271418c86a7139930be6158892985b13642e74bd38f2a2f4c3e34c2b901630a64c587c6984f0f841e14c2586d219ca43cc027004621e2611c97f16a61a0a610c46b00dd21e62a1855e900b201443c4c1f8c0a135c2e84c1d88be15b260dc70f00dd306613389a8982f202c4c587c2982b1cc43ec4c138b3a1ea2608c59d0f4d2e5e0138023172d303e35087a8981b178c3e34c0b8b421e8a604cb071125301e4008942980b17a43e34c038bc6164a600c02500422ea41334bff8c1216625fec37d17f72eec44f4bf98e261a525fbcb59069d2276404889c97e72fcc47d4bf59016262c3e24bf390022fc64bc879497df2f4c3ca4bed8f2e25e45f5c989112a0d4a5f4c80712012f9e2af8be59276258c47f4be386a62f864808bdf925a226a5eec98911f52f6e1c487a897b32cfc44c4bd78e2a2f563cc87c517a725dc5e8c98d13152f3e3408bcd971225da5e5c65917932d6c3cb4bc792f625f44af4bc58c0e16625e1c7f902952f063158658977f1fb443e829490db25d44364bbd901622aa5ddc80b177325dc3cb4bb7865a2ed6012802306a52ece2438b94976309ac5d4cba910f12ebe23484bc975b1a843d14bab8e361f125d4c80512fe1e5a5ccc6f90f6d2e4e013802500462e642438979172a20044da88fb126e157c3c1865917252e9e2d387a2974b11dc2c085190d012e8e4848ba192fa26425cfc4870d312e764138b9b92ea23725cccb8f173117de2a585f708ee16025ccc79713a12e5e2a2855e972b166c2ca4b93938218dc351869897231cc43bf4b598f2e220e5ac88948ff3215c3fc888305292e3e24385a10b292e36195823f06a61a145c5c893171326344a04b8789fe01ba5c2c62b0cad2da627a8b68970716742c94b818656262c4c8880b1006224c45e88a306a2108c08e837e96ff19c433785010e0e01ba5bbc52b16ed2df63a3852b01192dee15586e496f30934357869896ef0c2c0464b758fca1f5a5b9c64300392dc627b82d100dd2dbe341826516db25045b5c98d10e52da627b87b496cf0ed42e54b6585360f125b1c55b08de11342254b618c7a1e325afc73716bb1f8c3eb4b5b926e2d664c4897896af04240838af696ab22945a9c963128d2d464118078969f030c2ae4b4d869e08043394b4b817a1e325a4c40f0c221f7a5a3c0c306a52d161e18b438376172a5a0c1610b952cfe402893a967b04041bf4b3b847e0df259cc10101a62cde2c1855d166b2ca44824b338d9a1f3c3db4b31900222541a84b2f8c7e1e32596c7ef00112cae066855c9653202c47c4b278ce619b435d822c964b224c40589050b012c2e004821316152c8e2ec806e96430f945814b1f86860d1400e4b1d8dbe1b9416e84f700dd2c6e3f087da9633209458bc05b0fe2206258ac7ed019a2c4e3f580089623191426c86e2961f1914323801c961b0024585c05b0fd6261440b4b0986fa25dc583c98d113d2c16411898511d92c0e38086ff00dd2c0626b8aff8c16172257ec4030f892bee243859095f311f4269844a95ef09141238af5801201e43f7898710492bce412807895e31e243c98969131a25da577c44308821b72576c7ad0ae92bae111834106c60074231857295d303a42b94ae7845219c2572c02b016e05f40b1807b00dd) (ReplayFast.packedGroup 6 0x4b6098812d0181370600b80190c912316483898912d5201e3c68dc11486201c5978a3a900f289c515854300fe277c403863b092223126dac23f1435231604f80990b5a1ae450b84b7039a113467a855a900f289c51585ad1baa285c3d086c50d7e073450d8a3f06321884492892b1002201c47d88c51b1210a41e58db49bab027c04c8dd3088e110c25b4dd3813e026403f89df00c2268c248846d096d37466d18a3a9b83289c51587950a86277c4d1897712f2202c400890511f6160c6c480f7018603045878a3a96e7277c4d1864116e536b66d98a16966f289c5158dc114862cdc2a185e31ba2285c6d687949ba3026c04c8137018636da6e7c1cd0f2a1884633cc6712f5370603f807b1b821f8430d4dc19b821e9a6e6c21106ad372e237809f01321ae425a8a33089a08445e04dc9863209a26e0cb37144e28ac2a185e300fe01ec30d87e11b82287c1c58dc7942e371608081cd1b87160c482880b124618826e0c7a3144e026c04c805d13460d2459c8a17026e0e3406180f30172286c6c4878d06562404403889b06a60d4410883cb1466197c3db4b398a862ce26dfc1cd0c412cde51385e300fe01ec4ef861b1b7e290c3f08b37022e287c07b8a271456150c04d809900f6277c08c832b002e02d405d80bd027e0e3450d8dc1114e201c48685829b8301f402f838106fe08fc1f683fb07de28dc5238a230fb20f2439d82ae966f026c04c807b13be2cdc6df8a43022e0e2c09f4dbf81ee28ac2a18c5d0b052cde07b8a2b0186150c59b4dbd998625da6d6cdad12ed36ee10086e70df2195c5194db98a8636ca6dbcbf31b1136d606180d306da287a6d9c1010b0536c6195835098bb31744864dab901603dc6d54daf91f236b6080880b1b5724142c14d959b2a0d426d4c1fd0f19369e03e807b1b4b0f842084da3813e027439586f30ef936866948a1f1b3f0e2450d8d9d86321d826cdc5430ab536660f9878c9b2f30241bf4d959986224a6c9c46f096d323664686569b231c4c3eb4d8f87961eea6c6c3890f49362e2f78a469b13150c2ae4d879792195a6c2c4dd0ba1360e1fa8c049b031f8c3db4d7f8fc61ed26bec6490f19202640488c69af70f2c061836506ae287a6bcc5ef0f8535de0e681209aeb0ccc1bf4d7386fa09742104d718a9a2c4a6b7c5e30b9135b61948d6b820235a61f7837e9acf1b9c3dd4d65847e1a126b1c5470a922c326b0c33f068200726afc05d13460dac1b9834101dd357635387e70f49356e1bf81251ab3227c4c688469aaf276c4cf808f018e03445864d5587960daa6a9c7e10f6935463d783c09a9f071c06781209a9b00244358d4b930e1fba596c1cd08511fc63f88453165935260e58b19963201e26a3c46f0b09351608085849a870b0c15e84289a8304041c04d33889a19dc04f809d013201fc03e89df0b421b141448d33096d34fe195837e9a7b07141fc84269a77033c1a84d39839a189269bc3cd084534d64ed899f011e03e407e8af69a67096400d84909a630cb41e6834e9723027c04e87e3172134be35886929a5b205c02d4d238bc617a46914d2b8512286a694c5a10b5a28ac50b8d278a863496069855c9a4717245174d2186622c4a5f3cbe70ca92c4e3f68b129a3f1e440698d1d93022fa42ae4d1b81a60d4268cc0790e4620ac48f89568f930fd43e44d17930a238268ac44109e611b2689c7b90f6e177c6294d118c562b543948ada9a1f202c4c58afc9a1b02f40894d0b84a21a62684c2510d29341e5b484da9a0b13fc2364d038e6a1dfa680c6370ce133fe2e885c90b3202ec2ed81629647176c5914cfd890a1a4a669ccd3112933ee2cf859499f3178c6654cf788ba19c267ac8fb100224943104cf384960a2a674cbf30abd32766218790972730645c98cb713592e4e60c882d134a2e4c3cc8979100223ec6748c9c99d708d434e4c9d99d62e4e60c8cf3136a2e4c5d8cbf310f12e4e5c98c190f3225e440088fb176225ec401892712ee202c4c58c9c99e72e4c41689a501ee03a45d8813b095a15ca64fc5e50c412ec660c882d134a0e1c4d48bb1193e273435489c499e311bc34e4b939726306441689a519d61e544bc880111f633a2677c23506f933b62018c7c99d720b44d289b90b3e26d460c8027004633963ca8c9b12f130065ee897897272e4c41689a501ee30643ca8979100223ec4bb880b131625ec4018927193a21e44da80e9027624dc02489a9193e27146008bb119ca273264ec0f7137232744da8b97137a164c30385e31996275264ec82d134a03dc07481390b2606fc64e4ce785b201ba5c9cc19105a26941c389a919ce327c3ca89c512f2200447d8b93137233a643c85a91369339e60c882d134a0e1c4d48bb1139a327c3ca89c512ee25e44058801131623ec49b8b93137221e44da80e918023396389873113aa338e1fd87c49803009c0128cdf138219646008ce18c5208d434a4cdf88d215ca5c9cc1901ee300411a8b92976300940108319176133763dc87b70bb62c0a66dc807127933661c587a699af0e2c3d24ccf8c7e1a4a666c7af0cdd32062d287a898631ae43568ca698332744666882d134a30644d68ccf137230fc0128023071a26a41958353112a226c400880710ea240461887a30b56320266ac72b16e9333e41689a50b4a1e9c41689a50b4a30644d680250046)) (q (ReplayFast.packedGroup 6 0x2d8e5b1877c9cef38143948a3a9ceb249c4be89091b65371e2ce8dc7145539ce3818d809ce3285c737c7951cd6166c5154e6d839a189a735c977131a2414734c54b0bca36ca733c5e91b9d399663786209cc71c0c3be4e619bbe0dfa72fc73b1475397672687da92572fec1bf480b925a24aa400c3ed0fea1e544bb89791016200444f8905126e3974515859301ee0dfc194878506561e3450f8e5f0ae60dc422682010cca19645194e5f80f6277c07480e30225397604f809b0132152c2f28dcf0b06160450b8e2981ee11bc7144e5b8bca373a72cc01902c23612726c7e10fea393451d872b0fbd200e40180c3112e0d4272bc68516ae161272ac229072939363d887f500fa01ec02f805d0fbe39541e083c316e6059400b8e4d0f192dce0b08b730f193956521833d068a0d0c4ef89a3163e1e2c3fa87df0e261ec403e807b00c2017c02e87ad1caa17840b283c5055e1b6439d879312ee202c4a08e5708c619cc33686bd0459395e51b8a330c561a04237845b089539564ef89a3163e1fd47288a3a9ca703dc1bf4e5189b22c441df85d09c9f136451d4b7380fe01f44ef89a316e62c3c3a64e4d8dae0aba719c09b0132169c1c58e329c97152c6d94e498d721e8a6e3c5ab1b8d391e1d986e29c5338a409b4e4581ee160a721c33d1975390619e878c9c7f1b0c50d4b6b8e5628ea3facb6b0fea01fc03d85d50c2938f638a87c29c7737743434d658c56359270ec7850d052dae5b58e1c9c731d7c71bc98b1c6b26344ad4e3381d204fa718c71518ad38be51d8e2d965e28da715c87b04d538763fa807f00f6175430c4b6b9c261fd42f18b6b148638745a887f50b36027c04d8099027a04fc2c78e298ad612d270ece1d1c2628fc3fa8b6b1486178c04f80990b3612f425d844d08d211bc2438a33146e1e4c315897712f225ec40588011006250449b89270d021954713c7570c3d38763fa859b0bc6384c3fa8b6b148638745a8cdcf142d1fb63f6824716a1387670987f516d6290c3c989771016227c04f809913be268c70e8b95096a03dc086845b003a28ec323878d0652389658f837f1c470fbc5114e1d94861e4c4bc8801112a25dc40589410c0e026c04c807f13be01844d1846f0b1e11fc243813709b6030c07480dd143e007419583511c3a1af47074e1d946e28cc31586810e260f3451d8a2316f7191c5bd4b6b8fc216743d18b6b1b3f1b1450d4b6b8fc216743d18df916d61ae45194b6b946e1f8451f862b1b3e287c1088b6a9b770cac1a74b6b863208fc195826516d638726cfc62b0c961f843d38a3f19b2285c0e6823f063236ec3ec87130d06250440588bd12b610a46cf8e2187961b9c3db4dbb8fc201f403d89df00c2017c4d183ed1b4e104421387b7067a22fc388878d10022c3c49b8dbb1c2d37be0618dee9c3f0fb470d87609c3b227c4a0837d0d060fb470dc7130fb1386643b89269c2f038c1b84e15872a0dba709c7e31ba1383e1c880e90729382e0e68a169bdf11342b94c299b821e3260bc21117091fd6030805d0fea305c30385e0982f178c030805d148e17842e085c31bde28fc51d8c29013a027c379877d0e26382c60b8e0e9c231b5c1e44e0f92ee1e4435f8a429c1b169466c4c299c161bcc03e805f0f621dac3f386e10dba290c0fe878b0f220ab44bb83c310160fb46144e0b8de6027c04e8e070e261e043f38c57148538261fd87ca9c0f027c04e877f0f5a1dea702c09f013a1f9c701c6a70efd37be3fa8a47144e178c6f74e01813e026403089a3096a12ec2268deb0d722504519846d10162bbc49a8dff8dce19525cecb9d00f137be6f78b37148537be6f78dfd9bf228da6fdc807124537e604f80991bef121c35685a1097537be38a87c313162644405880312ee25146f78791148637ac6fac5a10f5137be38a87c31316202c49189771bde287c6f88df38f26290a6f8c38b1b7e285a6f7c7150f86264440189451316202c4bb8893013a02641958793148637ac6f18235047e286c1c68289142e08046f6c0d306a537ae35c86c51466286c6f4c62b1bcf08fc3414de5901625a41958788980f08fc3c48683180e25aa6f1c3fb199637861be8ddf9322228e4be88a29bbb26446edc97d128937664ca8be90ab5375e37c86dc8ea71bcc3a94d1d9a3a1e5a6d7c63f0db92d8e3798a3a8feb01fc03d87f50c352cde3ca88ab92ee201e405898b19951fd603d807f0c2a17042d88a2714562cdc2f189df1346201c3c58d6d148616bc45587f5068200745b187948feb290c3c583290bc6026c04c89df13461e545b18b1f003a1fd405e80b902692d8e2a1897712f2202c400890511f62d8c2c047f59486178c03e805f14460ab43ca89770fea202c4a08a3b0dc61be451986e50e261cec51b862b048a1a0a455cb370b5e289c521832900f601fc30a85b11456178c04d809913be01744d1801703ae0d0c19f80f31446046409a87950feb287c2a189db133e027c04c897712f225ec40588011006227c455890511f623042c185810ab63624051810908de10b422680d5001212dc3f987f510aa22040a58a1f07220fbc1e686c30d620df421083a1147e28dc1238317052935b62d68a271456150c50b8daf143e0cf45118db31baa35b26d7c5431b5e34a26eac90d125a229a403c07b00fe18542e18b370bc6201a098c6391475) (ReplayFast.packedGroup 6 0x28ec38983331d2e288c587810d16d53b3e5238b6317a9381e46488a88d2338941ad8a3f0d22291c70387131b8d38fe4be89910f89381e51b846f1002381c3c8897f12c6251c71f87ad0e062d8c6428a329c7f28dc237807d00be268c4ef8a3b1d2e18a4342823f1c7d3a5e3c686dd0dbe13640fd8e968d2320043fa807d00be268c4ef807f00c21234348878d163e3b042e884dd0de61ca436f81fb05591a4634486911c0d2f3e3158bce9d9b2d4c3404e2586b6384c51f4cb988de03dc2cc4827803202ec6c2435b86b6166c413435b94763894413835b0f2225fc4b1894700fa01ec20b864713be01f431f8259146e268c587878b0c521e3c40087f5013a026403d8ecd0b3211bc34285a3093a08fc50d828d05120e4c1b38cb908213b364d189df161e1e2c40087f500fa01ec05d85d108221b5436d87d70f620f1a712c80106b61e444bd897d132225fc4b189471c4a18a43fa807b1d96291c3ef8e4f0e2628ec31f86d5146e318c67f4ecb9d8e1f12764c6db07913b1e38a8ec5946e3b0e31f8a3a9c4b39741f68e4f1c450d6e1ad878d0fea20042cc80f706521e444bb898d113e38941bf83ed1c9e39761fd8a469c9f1fd472e4e258b3203dc03d8e251c9e33fa712c3291346277c712435b890e0d6a760c07b00ba38be05f816286b7289c413879112fe258c4a3878d08fe28dc237878f0b46127450b835b0f06347c717435b813a02643428235047e286c146828906b60e4a75fc75b084d3af639d87d69cd71c4c36f4e2f943e38a64d189df1ac21e326e3c7911b6b25ec4be899119c5209e3fa88270b252f5e1f687c4904f209c523879112ee263444f80f707f60dfc1948bd71c5d2dae03d89df0226343446ec0bb0785209e3fa88010baa289c3c8897b12fa249c4bb898d113e23044bf8963128e25e44c488fb0b22164c07b8827021a23741bf83ed07de1f6c575ce4d144523764d189df06521e1c19583330aba287c51180c307c21e341b8844703e60072413c07b13be01fc0308a170226343400c80bb0ba2137423781cd0c4e121c51b878d0c521b5434087df0eb60fb4213480180ba01842f08dc7145e027c04d809916d6290c4008a2b0a9617943c88e6b12ee285c4c689050b0238a42c148018fea371c4008afb146d20063fa8dc7145e2bac5198b6b148636d451f8827148e1644237862b0f2625fc4b189470d021c4c3ef87d70f622002413c5e9104e38c451b48278cee2bec515854b0bd2276c0478c570f221c7438d897912f625dc4c4897d131a244c4938991120a18843e3819700f2209c4ba88dd0b0216d421a847a9d771f8c39887d69d6716043408ea596a6242a5ddcbbb128136d66da8b6b14863a945174db596d6290c5178db51ba2291a6fec3470f1936d62f48b6318ad2dae6e387f51bfa36d452387d716d61f5c3ed87a70f46397c51b8a3f0e260fb475c86e70f6e0f2c75a88c112fa3aca75cca37147e1e8c3628eb794363acc4be895f1b393ace4a28dea9b6b28bc2f487bf1bfa2bac5198dc71d6628fc5b18c65146e18ac3e1899112fa25146da8753813e027403e807f1c0e1d4c3c04db58d8236d25b1c09f013a2d8a5d0c62b0e2a1e243e18ba112d93ace51785e91d660f2c1fd8ccb1316263445e87a71d6b108c21081cd0632285c1c68a1a918f231c464892f0c413ace51785e914661edc37383fb013e02647058a370e2a3abc3e3846f1326258c4b0876106323ac650d86c50975382e35687a29bfb2bac5198dc7145e1fd43f087e7148e28fc2f48e0b14560fec2c8846f1bfa3abe6438ddd0f8d382e51787e1148e17a43f38a3f1b8e152c6688991131625f44c68909117a0fec750809f0136026425a84bb0ad61b1450d8319084e1e7409f8e0a9d5b1ab43d44eab81ee3aa609b8a169d4f25f448485809baf1ae45d74b278e2a28fa575ca2f164e290c6eb8aeb147e3a963f18a471d4717a459b4e6398ba1602575cb271486375c3d88aeb1b8e28bc3fa805d00c2398c2f088010fbd398e59387550fd2375e5758dc7145e1fd402e80610bc2398c51f8dd7175f027c04c8bae9cc7027c04e8e629baf375c3518a369baf1f5c52387151bad3a8623785809baf027c04c85e90f8626444c7897d131225144898469096a11bc34086290f0616d451d84bf1bad2c9e5758b2714753a7e4c987631d33258c4b04db59b6a1a0a593c07d00be268c03f80610df218e436f86dd09b6006c22082ad1c822c9a74bcb1f05592bae74b8e991b8e027c04c807d00ba01fc0308aeb0df21d342f084690d4612f274cc07d00fe18e431b874c98031e44600855a95d72bac51b8e991d3b1a8c3364e9980c2017423485e095d7017403085e100fe3a5c03e86770e9a371c02f89a313be11a433686730d7a3a641168aeb0f193a6e1a0878c9d3301fc030801b03de136c3714e978e2628bc51d872b148e3a4c7488a429d2b1ad46444e938e06027c04e87e70d661e02748c5e918ad3a3e31b82290d4a19c25efc90117be0d42746c44d0ab53a2e66487c29d1304046d983fb1baa0dfa743c37f160e23e2710ce2108413a161e587b69d071a943364e818f0a0df273fc37f16ae0df273ec82700f139ee5e787909cf3030c07b813491c3261447084c49b8f28bc02e80610bc216a46e34b638e262d8a738c71318ad371e7388a430b3a28ac2a585e51b8d))) (q (q (ReplayFast.packedGroup 6 0x23c4cf85810b06187c310846f0146142c0b984b708f61ac446d8a1b130e206441a87ef00b6035c0048817841a0f5c197834e8fdb20043fa807d00be268c4ef8a3b0c7e1cec3eb87ad1d2d0a4e1ad88010baa289c2a18753148628cc4ed808f133e18ac1498791180225fc4bb845312c6263442542938ea6290c62e835b08de20042ea87530af2290c47e85af1466289c2a1809f01321e446008979089a11544c484b711f615741498a471c260d6c3a988010baa15e45138543148623f42d7846f1466300422a8099013e113425b879112f2262447d855d0526291c4bb898d113e25ec4be892712fe258c4a3893708ea11dc3158677147e1b1c49d85830be22094341898b0fda276c047899f070e287c0668af68fdb08d431589db013a0264047899f050a080432b86eb00b61fb440b498b93b6023c4cf80cb15ed20963c8897b12fa249c460897f12c625844bc8989126e276c047899f0e3201e441289871032262c31387570eb62e146a1805b02ee10a24c5c08f133e18740e5805b0dd60c5c3b2493b81860d6c23a84770fea276c04d8099011e267c07b857f014604d43108387038a287c1958af70d060df438983ed07de2bac3ee4293948628cc3c8897b12fa249c4bf8963128e25e44c4885f08ea11dc08d862b13b6023c4cf85ef0b06187c31080a3038a072c1498a3f0e2a2d5c34142938c56276c047899f0eaa1b0c29c8a1b11da23bc4c289870fd6208c40c8835001201e402d80d70472082c197829303d524e6196834e9203156c5f2865891fb28cc513862b0a86276c047899f0f2230044bf8977089a114c4b1898d1bae212e4a38905174a395a3a9c753147e2dac51b88fd146618ac425835b1002175451385430fea01f403f8901143e24e452387510bde1c54759846f1c0228ea49cca3f146e1f843ed8d6d1b4e1edc3738eb8920328cc3158a270a86026c04c807b00ba268c0308901148e1f843ed8d6d1272375c3408943128e26244b188fb121615742c280c301a63aaa49cc46d1a2a006422185d10f1a0eec0b149018c56150c04f80990bde1c54759846f1bae12ec22686c50ab6286c4808cdb1b952426752858091fb212c1ad8b6b0af2027c04c89df00fe3582425c98b0fc220043fa87db07da2dac51b8753147e35b42ea8a271476212c4a18941128a26244c6897d126e23ec4ad88bd127228cc31585ad1a52285c50f8df107961edc3738da10cae08046af484b8ea628fc4c587e10fea1f6c1f68b6b146e35b451d884b11f623f447f898912fa258c45f895d127224ec519862b0b5a285c6f883cb0f6e1b9c32b86550ec2080418c8d331435212e3a98a3f1002262c3f087f50fb60fb45b58a371ada0d6c2ea8a271476150c6ab897d1212212c2d68dac9aaf150c04f8099127228cc31586810ab611bc2268deb096d24e646087e10df21edc1e58eb50d721e92425c80106b6175451385430ab6113440087f506b62dac51b85d5144e1d4c51f898b0fc235b42d68a17039a24244258939013e026476e846f08ea15fc25b86b90d8a28cc50d862b08aa35dc34181250472097c6ab86eb0cad3b76400835b0baa289c2a18d449be30734211498b90021754513898b143e37c44c8897d11fa34a26f8c35b16d628dc3a98a470bde38f451f498b86b62dac51b88010baa289c52387530bde28fc38a8e090a86026c04c8991131625f44c688fd1212248c2ae85830c4237c4061811d01ee04d450b4dd18fc21f5a3a9c7e71ba21f9c5b586bf0ea53b6e2f78ed9839a37ec3104ed58fca1e8a766c98d13163342765c6e71c9f0c643b24dd7813e026423784b49b1708fc3434d6d8e261c543eb8a469ac31ae425e84bb08ba12425b5c8010baa2dac3568a3b0c7e0d6c2bc87f50f1a358426c85d11d8239441dd87ad1c9e1e8c6c58d6c9ac3289c4d1806108da2dcc50f8543013e026425e84b70b5a34a42378a1711f204044c689050b092dce4d189df1ac12dae51d86ad0c7e20041ad807d00be268c4ef85d50df2289c3368543089a156c47c898d13162dac389873b1af2291a5b5c63f1d2d2c7e2d38dd6915325f447e469192fa24e21adca2b06b6290c2d0835b1486200451587f500fa01ec4d189df0b221a443f087db08222dac3c683bb11522c7a5b5c07d06b6290c34887e1100228ac3fa87db00f601fc3eb84110b221e8c346878b0d7e2dcc3a686d50ba12c9e4be884a8d23291c3fa880114560d6c521859108de164c2ea809b013201f403d805f00ba268c4ef8061082e0fec59387b10f5a1f9c51f86910f522dac3c686290d123b2c7638a371d9a264a5b5c0bd1a1a04fc079833d067e2b9400e88a9888a1742348ca3f148e03dc03e805f1346277c03f8b6b06fe22a446489971d9637e43a8869096d70cac1998a1f14460e2c5b54b278fea2004515835b1486164c2c883fb0f4e1e8c6fc846f01ee01ec4ef8a371daa044c1c5838d143e286c195823f06fe22944b189470d0e2d8c5934ed5946e11bc07b807f00c202f405d8ed514461ae435f8333146628fc1bf8b55190d3b5e2118c4706fd3b5672c83c90f1a3b4e36d85d09da31e1c2ae4ecf8b362bea712c3ed1ca52c3e0ba86208d233a5c51d435b94560d6c51f8e25148e20043fa86910b3203dc1fd807d00f6017c4d189df1d9e1ec43d684170f2a25ec4bb897d131a264444f87c506fe) (ReplayFast.packedGroup 6 0x10400e403f807e007201dc03b003900c6018801c9177266400e4085810a007201ec03d0039016e45d805a801322ec00448159176205241ec8bb107901e648f80788ff7247c3fd4813923e204a41dc91f107520764aa881c8ffb25543fe47f792aa1fda478c95511e1239e4aa88e6911f2554447486f92aa21ba3f9c9750fe5219e4ba8866908725d4421483792ea20da408c975102118d64c386348aab261c2aa48eb930e253a471c98711c521fe4c3887e90cb261c4324835930e20d243ec98510f920fe4c2883e90c325f4430483192fa20c2467c98912d513be4c484ee887b262421e42c993120b220f5c98903d505e64c481788167262405948cd9312244a456c9891159217e4c6885e9053263441448c9931a2442415c8c91055069e46481a69043232441048b1919222c2427c8c9109d20be496882e919724b448c4889925a243217bc96305ed1e264b98788910f25c43c4486192da1e2242fc9690f1121764b787888c6b24c431a485b926618d22aac8f50aa9216647b855489df23ac277443d919610f2418c8cd087920be467843c85ef222417b42c9910e0b220f5c85f03d520ae43081ea905321740f541a790b6069a0bcc85902f102ce41780b2904320c40594079905601e240ec82900f1016e410805a9037206c02d47fd903a016a004c7fd00111fee3fd80088fef1fdc00447f38fe60022412c62b10492d5e01a8b5695ef00dc57b4c29817e30a23f5c0250fd52f363158bcc9e9318e47a447ab871a1eaa784c38d1e11309e19e8c269a17190c6854b7d80822df2085c03502150c6e04a831a81b3008c06c4215804a085210bc025042d092601b824888f300e423c447b807211ea22cc02708b1115e013845696f3190c5bc40458042011229cc0970a71011e010804681af008c06b4df58d7237d2789c2cd1e253d8604e8f609b471f8c6d14d05805e3412686c03d1a19124602084908a83027c2a040ed805603b2078c02b01e103be01580ee81e700ac0794321813a0c82192c09d06490c9e04e832683a7026c0e9404b8076012a0eac09b03a92dde0208b76822700f40894117807a045a08ac03d0229095e01f825684a700fc1294119807a046207ac02b01e90c8e04e832283a3026c0e84255807e095212cc03f04b111b6017846c846700b4119422f805a08ba118c02d046108b6016822c82f7026c0bd4f1580563c5244ac4f3112934560178d149a8f0e0c1bf82350f0e351c34d4f658436089415747eb8c5618c43198009042e1fac4c288629ec71e1419a82150cad3d8616583229ebf17a45e94f5d89ae17224bdc97b12fa264463e4f5b9c6e1f127acc6f30f6d1dfe296851f0efd3d5e3bc85210f01337666e8aa49eab135c31f873d0db93d4e20487c49ea3012409f4f4f8da6173a44bc97d112d3d36113866e9e97119c33a4f498df61b74279866c9e8f06d41e14f45818a04827a1c6f50dee01ba7a0cb030f6d3cfe15183c09047208c03c4f3d85a20aba79dc2f505e60df279cc40b1e6f17d43e34f358c7e1a72799cd670ec9207e02d891f103d3cc62fc854b0b0125863c18654925325844b189289e5f08d407b83809e5b1aec3d44f2b8c562a826a5cd4b0011235648f88d49e5303dc2378596995732ac1e04f278e261c545518aa5090e333a792c2e705ca0df2791c2a907813c861e583c09e3f0f2c78ec0c306a13c6e3c38db29e3323bc469c98711a53c5e36287a48f571b142d687aa9e2b02dc0be80f29e2707bc1194f11809204d2787c53108de12ea786c1f703ea0f02785c2af07813c2602485ad02793c1e0808a4e9e0b2e8c6d94f03859a0f02780c73b0fbd3bfe12286330d053bf636285a10f553bee29c8b05960a01e277cc2a307893bde15583c09deb11fc2ca4ef3867a0f0246ec34511b93bc623f85909ddf181c3ef41cf88de3bba0bdc1a902f6073a777c531096938d635d87a4928338d44a04eed8d8a37d2775c6c50f513ba626a844a9dcf152c54f4ee588ce19b2771c3c9078205fc58e4ee180f2208c4064c918e0e324246cc98511b13b7e5518edd8e762a9275cc6570cba18b422b494592fa25143414eb58666100c1d24eab80d601a43884e978baa1ee472bc5cb0b920b740bf8b6900dd38fe2ea86210bca29f2622c4850d3110560db81bb1705104e20a8087082524160e68db3084631144824e019c7e25126f5c5df0bba01ba13ec27d04f612f26e5c5ed0c4a142c2c04dad80d601b41f54bcd8f262f343424da786de0dac0c480ee9b430ccc6b6c3ef06f935863608d8c92d725ac3c44d5f843a19ba6abc7e518f531ae01f8c6a9a8b1ce420687d89a6700fc183825299b700ac017857298f716846254c5d8d6619d25b5c0d317be156a575c7b50f02063416a83ea931716742b8494789f61ed244fc211113e305a49dca0f011924de0db859891fb006c6fe48fb8c562b42462cc7b04cd208e4c28822913f2f641a7489588821372425c5a7158520963408c950ca92066015818918a51fbe3c488c50b011fb6015802f0ae90a4e51982930ea6290c400835b0baa289c2a18579013e02643c88c010fda25dc2268a170b5e263425a890508de35123f6ca3706b620042ea8a270a861d4c5218791180225e44bd8977089a1154229898912fa263447d8895124e24142ae87ef0bde1fb452347ef823628dc4ed809f0132)) (q (ReplayFast.packedGroup 6 0x16d42ad80a3086a139c7f74fff8f2a2ada7fec79515993fbe01c8fee9ff70cb44674ff98f2a2b0a7f8cfa115162a6c4d889ed152229dc5478a8d0f8e3fc42a2899117ba23346638d9b1b1216e42da845301aa03347fb4fe99f423fa45558aa114ca30bc53c4fe99f423fa45578ab914ce2ab453d87c7042215147e8898e9fd3150c7f48ac5157626f44fc8a2d14d229f43e382111f92263a7f4c5431ff227044fe8a7f159e0cb43e38991131e22a46638861119a156c6c48581087216d427380cd1fd13fe62a18ff9151226b44f487c71322263c4548cc7119a156c6c485810b0616d422a845301463fba7fcc78f1ff21f1c7d98a749ff30cb42a18fcd9322263c4548cc710c223345cb85810b6a14447ea4fb19f621f6c7d08fcd15162a6c4d889ed14422a4453b8a8f151a15147f88bdd119a156c6c485b90b6a114c06a80cd1fee2224661899512461f1c3e18621032e144c17a8faf02913fde2c085831fd6066c4678149065e3fd63f988549fe32a2c5478545144227b44838925131e16042c1861f0c421f1c3e1850b032a0bd43ff881d11be23cc42b8ff30b722454454855b1fe2115438a85389fe70654055816d02913fc65458a8f0a8a156c229847a9f9b3e847e68a8914f229fc4d689e9143a29f453d85451f962f74466855b0b7216d422a8453028a051c7f78581111226543e387c3080a0e7c2898af3119e18bc6a54fef8a223fac4678fed86723f027f5c62b0c5e3f5a7e6cfa11f9a2aac5508c2f14c93f361968fa11f9a27044fe8acf155e2aec2a58fcb17ba2334467855b1b1216d421980cd09ce3f942c08fe98a223f9e22c88d111b22c4c319847a9fcb22244ca8f769fc7187c4918bd11eed3f4e4218e7c9f9b0cb47d08fcd0a8a3f4c53a8a19135227947e58bdd119e156c3288fc89fc33ddc7efc8cf131d3f4e7d0878f1f663f4a7eccb690896140427f87b49f8f0cb41a98fc712713ece2a28fd9120e24942c085830c3e306404b850b007208442a28fdf0c5a18bc7ea88f91206232444e85b90b6a24e40a1814709ca3eca7eac62f0c5a18ac01c8d89019a3f527efc5451fbb0cb47edc789113a277a7eccc5913bd3f5e01c85111fab11ec00488de9fa708442a28ab91f963f464fa8a2913723f227e7c6ad0f493f367d08ac514d22ab42a18211145a27e44de8fc91f97263c7bb4fc9865a2f7462c88cf06a624e4316862f1f8f035406683d3162634b47e2c4550ab53f0e3158c069f8313143f988e49f7f0cb41088795176230044bc8977130211542298bdd18b2233c661880b1b120d3c31785810c3e035406683d30072025c5864fb18fb63ec27deca7d0bca29ea7ddca9f0bca2a727dcc62b0bca3ede559873b15613ec67d08fb51f6229cc5668a99185e2a1a7d8cfb51f423edc54589ed144229dc5478a8d0a8a1e44748897912ee26045ee88cd19862f444058d890b7216d42c187c70c3e03540668fb09f6f3ed47d08fa49f6b3e845718acf13aa28445228a7515362ae45558ac5151208442a58791065a25e46008bdd18b22334467845508a615741a785b90c5e02940b78fb387a62c32617c3f5185e277a7d8c19b0292142417a8faf90a62bca7d6c97913022f7446688cf101615742dc85b50c5a18bc30f80a50a122bd27d5caf31f53238c2624fa78a96160a7d2cbef1eed277e1e689de9f433e847d1c5e90bde2ab27d0cab90bca2b127cfc33306f93e7614e86e09f37183c30880149f33147c29484ba9f2f3dfc22385949dc70aac7714f958a6e14d458c4f938b063e460808a589f1f04042c34f8d836a0592648cc9100de11ac3394f8b860a0c240ff4f8984a21a727c3c2ab1e861b7a7c2cf430db93e0e04585251f031b944c482ac9eff010401e85949efb06e408b4f7b9eee2a527bcc1b502c53dde20187c69eeb100c1d14d65959e29d46b28ad69ee714b43a88f71810e186a7b7c6470c2f0cfc3c646138c2e02243094f6d810a020430d4f6b8ed61dbc36e4f698c8a1e327b3c45b09693d8e0dc81189ec319043494f13867e1e340f9836a94270db41b9833f045d283e005800d068d282e0808a52940f006c0fd84db0dc9280e2b9818b0ad927fe16586de93d7005c1a089ea93f701ac0b149f7805a00ac1b949f3808200fc34e498783de261a4f7c6390dbe19bc0fd898693d7038c4f3c36f06da0b6411749e38b4e3ab24efc32d04220d3a4eec3ef0841267626c844a9333169c4c6c6b90f51262636e82d10dc9261e166822c930b0ccc1f7823f06fa25f6623842092eb08fc1348db3008925ce1078b8492e3188c494876492df0cac7b1401d939e00724b4c9bb12d1258e4db896292ab274c4aa494f93ae253a499c9cb126524c64d78930925b269c496491f938e247a48cc9c31231244e4d58912922326cc488490d937e2432046c9a3011923de4d188f691eb268447a403b805200ea018c99b006122ee00f88ba92db00b4789496b85f23d82025c029009501160488044808f0244023404580660112023c033008d02364ce808c802b0054046401380260232008c01101190076505801c92d327dc00e496393e600724aaca0f0039253e509801c9267281c00e493193d60072496c9e30039247e501801c923327fc00e491393ce0072488c9ef003924364fd801c91ef277c00e48f593ba0072041c08300390206040801c8083) (ReplayFast.packedGroup 6 0xc243e1899110c210e48158252a05b1fdc422502b861200e431b81d703da041c3378d4b0df21c0c46d874f0a0e11ea7e5c54b138a3ddc6648039065a2a8c7e58f76a0532e8c3e14fcb93222654454886110163efa71fc8e11c7e3f2a813cb8118f940964048996a0473ddc201823f204938fe71f8a4713ae1ae456e86390df219bc3da87b705b237aa71fcfa11c7e408c53d50259bbe3e7a811c3f518fa265440586b90f4616ac810cdbf1495407e359866e9fb70c642104e3f865a3e847ed8e3f14cd3f6e19685571fb60fd41e68c7d203b26444c78997112e22b4404901b86a20e946f8842302da02940c9814b01b2406641b8854a02b100c1bf4fdb865a155c2a59015135227941fa83cd18fa26444c78997112e331c43088ad101216041d183a51be210e40f48fdaa02f263c3e150158a960cb42ab83f5079a31f44c8898f132e225c6638861115a202449c83510b02160c1d28df1004a080c05180390872050c803501390660362806c6f90cd9402631b86a10d253f2e4708fcb15122a1c8058a7a9f970cb47e58ae315722b142a5879512f2316446786291a62080456e86f908d219ca7e5cfa11f963e945394fcb9f423ddc4c88c431ff2265c4048fcb115a3164196855707ea0f346f88351074a0e8c49c84210286051c0ed820d06222efe06c8bbf106523867d088e114d629fc5678fbb865a38fe7bb8991132e225c451880907ea0f346b9893891c3184c1cb88e11f763e848048fa1201a2a2453089ad13d228745438a7d0a9638fc3c88e9112f225dc46688cf19862f4419c833b0b02160c3e38517034210141cf8e7d0b7e10d43f9500d9f424034571901194ea403e5ac89dea01b30bc539900b8f2a0fd44bd4fbb9f423eec804cab914ce30bc53d4fbb9f762b145348c2f14f9401e06c87f71071401635387a49f77152c7dd8a8914c238fc1fa8c7d1fff26447f0c33310c138fe50e89e9143e26b44d7854b0f0a18b43178a8307ea31f44c8898f1326265466388ad119a3a6440585811fc238fc6f585b50c3e16e40e582b509ca3fde0a38b0c9fc328744f489ad0f721ed41e586e70de60e941d18a85028a051c6ce87f30a2e0bbc73e4fbb8a960cb47dd8a751fc227944d4832d0aae18b431783f5079a31f44c8898f132e225c4568809074a37c47edc143028e2c4c41980d906a13eee1f7832d0a963f6c2a5878f0c523eec2ef87531fee1f1c4eb8add1bd6277c58188930f6e232416785b5097e1b8a7fbc62f0c5a18ac2a58991131e331c46685810b0616e42da8c19028e3f5a7ddcfbb15ba277c1e68c590f6a22fc379842106322b827ddc21118fa264444b87b9079624e27dac83710353ec604b80930c4923867d883ed1f6a238454589b113da2a4453b8a8f151a15142f28fbb15321e54600897912ee114c5ee8cc30aba03540668ff1919a16e47fb85b49f7737447dc8a8b151e15147dd8fd18656233a7ddcdd11f722a3c54685e51516151448389250b02160c30f86210656142c5458a8f0a8a217c44388f91196156c2dc85b508aa114c7f988e790ae239c2624fb98c562a4c39d8a9491c323847dd8fc71f723ef47e88aad0a8640027e8c5450bca2adc53389b9145227d47f84fc7955e179455d4fb99f7a0cb41f68fc714ce2ab46e882110a8a3ee47e8885f114223e47ff4fc7865a0fb42a185e5137a27e45168a6904223f1a7d9ca2f002a0044009890c91c323847d98aa1159a27044fe8a7f155e3fbe19685430f2a25e44bb898117ba233c6618fe7901616047dfcfe70c3d3ece7d98a9f153a29e4554854b065a1e544bc88cf1dbe1f5a7d9cfb3156e299c4dc8a2913ea2ab453d82110a8a3efa7d9c5431f662a1c53e879112f225dc5ee8cc30b023fbc2c14fb38a863ecc800c9bd13f228b45348ac31fe308447dfc7951f9225e27d9c32d0a863ecc5398af11f663fc43eb4fb38a863efc7d94fe9879a3ede18c898491c33edc55089c113fa29fc5578abb1ba20cb42a188e117ba2334467855d0ab616d421d80cd09ce40042c08cc31246187c2848fe8a007116400488d6a003156c273855d019a10ec4fe89c10a223fa2470c543065a241c49285810c3e142c800885f110e23e4465855b0b6a10b4274845911c22342800c61f0a1627f44e084391fce23e446485b90b6a051c2728fe99fd218cc7e04fe9958e1cec5644fe78872142c2ae855b019a13a47f34fb79f6e299454f8a9d14f2152c1968dd11fb63b7e3158ede9f6f0fb47f48a67155a29ec6e882110a8a0cb47e888a11ffe23e442f862b1f6d3ffe2ae80d314a216b43d186ad16762ac27f4c3ed0a863fa44de89f9145a29a453e8211065a3f1e6e88fed10be1e2447c88930ab6114c7e382371c0e0df27f6c62b157a1cec55f4fe98a860fb47f48dd10e263ffc7f68ffd8666233a7f6c9e9135a150c4838925128616042c1861f0c42142c7fe88f917d223242dc85b5028e10d42728fed110d3ffe3158a810e762a0a7fec9e9135a15742ad80a3023a05cc22980d7106623645898eff08f53fa62a1878f065a3ecc6e88ff1119e221c3f788a1124a2fa430f850b1fd13fc63158a6d0e7629ba7f4c9e5135228642a1855d0ab6034c2298a490b5a1e8c3568e7f14d93ed67d08ff11fd23ed43e38991131e22a46638c431ff23ff47ff854b0b02160c7f7879515513fbe4668b970aba)))) (q (q (q (ReplayFast.packedGroup 6 0x2940a582e31f5d26fe1cf89bf1d2d41ce00a8011007d41c6429887f052a0ea4052814aa06f18e437e8672a03b18dc34f866e9d2f0e5c74b89d7148e29d45558ae30baa1ee43da8e5707960b748368acf0df240dc1f54e979d2e4074554506f8dd214dc3af501d94ca27c4512901d0bea17cc3ca906592f2260c62c88ad10120cb41fa83cd20c9419e41a80d89d2f419c2ea87b90f6a0b741e587ed072e41a47bb85e31d2e172c2e4806100fe290c572906d0aea28cc37c8894a0db08445ac8938a0d7084432e50698b623372833ca7317de17543f68a1b1cae406e2f18f76937f26fc1cf4cdd932e20244c788ad1322225c19683f5079a406a4dfc397137e291c4708aaa937f0cb42d889bf144e26dc5328a2513e240742f185f50be617bc54e8e5716463374550870f07ea0f3483490670f8a230445f8897115a0d441d283a3014a05bc619c2ef186541a61e6832d1322263c4cb8897115a2024832c351074a10846f88423014a05b418880d9106e39f266eca27136e40742f185ef153a395c2ed8cdd11824194833c7b707960fd4210831918f62a9a72bc7b91cae1ed266ec211136e289c44b893907963372832cb031549407619685b107ea0f3480e87c6937f0e5c4df88e0a06f05fc0c485cf0aea3eb62928894937f17543dc87b505ba0e5c02e83ea91c317543dc87b505ba1fb474b88e1031201bc5b485cf016e3de2470c5d51077169c2b8439f91c226fc41d8a8914f226b44f48a1d14fa4194543839f206e29fa1cfc5450bd21e444bc8977119a2f442dc87c7028a10141cf8faca0cb29e453e906520c629fa832c3330bd227a44d68f77206715144c8898f132a22a443088cd1016156c316862f0b7216d430f8455028e14247e04fc98e521a4a458c8b1132d20ee19689bf11c220ec4ea8a11148a29d45558ac50a8a40cc571879512f22f7462c88cf0ab618a47e48acf20ca24e41e58b9915b9419622682010ce6418637c8adc9f9308447e450339556151453a832d20662b3c82e8a5f01a63494481889d209941762d287a30d421acc56b8fe915c140ce196821117c6297c2d287a307de277c1e6889318b2217c45f862b0842400656b83190d4e2b8241dc32d137e238482e883b1f4a17a42fa85f3153e26f44fc8a2d20022aec3ca897912ee2f7462c8bd1206639f483088cf0ab6157421980cd0fe6077c6985043865a410a830ca9f13f226f42a385490fe6080c69850018f2a25e462c8c550f1e0cb410890011b2f0d4c2acc7830ab2196241dc83b1eee17a454f8ac31b2e2aec2d087a30d421acc55e8ac1206b1c5457e5033880a40d43e24d978bd2178c196903314a616946cb8592981330244ef50338422034c1a9889916a616847058c7b0b222af4560846f190d2f8e0698be31a4920ee4c788cd13220cb41cb883b15522b0c2a285e910c216d431484bf185e2b3456d90330df21edc3da86e3031a0b3c18285e1055a13fc0f78672907720ec2f490611576418e35c8c0aa0c3264444b89de907720ec6178abb157e1ae4815505f8a8e1524589483b985e265c404898f119a22b44c88897065a0fd41e68df1074a24e41a883a308422ed40a181470406083418c8311052a2214440883b01b215142da886108761fcc4fe8a0514121acc815505d94d229942a285e913ca26a4196857907ea0f343e38991131e265c4518861115a233440483a5074616d46f88147028a07a421d8d4b1082416e085837ea0b3178c517c0f7170526fe4708a2f137e298453e85e907ea1f1c4c888a320b23e9454350598b3a414e7cf823f1c162a027ddc5530fe526fe51789bf11c2414c7dd900f1576415e2f48fa4a0ab1bb402d89529f77415455d85e91f754156617832d0bc617a45618b831b2f03dc1fa8d9713bd414e1968a2f137e155c5358a690bd20fd41e687c71322263c4cb8897114622b440483a5074637c40a18147079a0cb4210893906a20af4792820b177d40ee2ce87a2a07328d45008b18a02308446f74a2f937e28bc4704fef839a0492517ca8914ea2b3c5178ae313be0f3462c88bf13ba0c6463d8ae09bdf315462c86591bde0d4a517d011159d26fe7f7903b0bd226fc5179038a0a31544467504f847a08e457a4fef9fde40ee4eb8a47207541361e68350a09714c43be5049904623427f7cfef1eee2644621879513a6290c71f8adaa08f080433a50458ce219b416d822ca0870f4c820c20d069d40fe46c88d09fdf3fbc470503d86322cb281dce3f15b940e655f8e3f8df238fc6f587b49fdf16747244fe78aa615440a28af49f7f0c643b14e3f8e1e18e43db82d9059e19cc36f86e308c6149c68348e191c238fc7df4fcb8a8626444ca88a9198e3f9c4304fbf8c963e847e58fbf15c627545088ab915563fbc5444fbf9f963e847df8fa5156d3efe7d08fcb1f7e2a1c81bca7d1d222a0c38990329f7f3efc561879112ee2f443e190358e2640cc55f4fbf865a192c7bb854b132226544548cc71886218440585810b061e4401c8c191f7e2aa2819c6390df21b74818c7b50f6e2da47f24fcb9f961ae48158adc9f973f2c35c902b15653f2e35c902b1f962a0a817c45901ae20f446b4fcba0562afc8158fa11f96408c537502b8c721be43da87b70cda13fc7f2c18d0bc13f2e7d08fe50c963f2c31b854b065a1e3c2c0858308de306480486990e26) (ReplayFast.packedGroup 6 0x3982800ca1f135e400454150e38a62187a426c2350d72213284ac7b90f6e1c3c59147f1943a27a44d68a6107ea42543c8897912fe25dc4c18bdd100a2c1c5e888090f8a1f1c63e85190bc617d453d87f1040a083c86f82f31f3d43860e68a4aa1bf208c57990cd1a3a156c22a84531a5a032c6a547f1960e2f7462a8a1d13d226b48558af321b6292c0e6842307a20f3c84c80c70ab21fc286ec6a918e9436e2d1859301ee35d286cc0a306fd425650f89af14c229fc3ca897713062f4440487c50f8e1c4c2f190950f6e1ed41e58b2308420b5418c8a850d6a1de286bc20f21ab208c57990d5219a347286ac0d1018e34b474b8d4a8fe3434c42f865906721fc2869c62f0c5a352a868c5ef20f5433e69290cd8a8e15246a550cb81ee43262d08592a18f18e433750c5846e430e4118e7d0fe63a5c69650c183ea0ab285fc8a1131e0dfc3e380f7180542965838bbd17a20df43e387c51e7208dc2f990a4a17b041c58950b390ea0992854c79512f231641fa89bfa15234c203bc9bf00ee0e7a858c81104720114133500197321be431c86b90f6a19bc16c8b2280ef01dc19683ef2002297c82ec3cd210d40061f78a7521662b8c5228a1113aa0cb42d883cd20022ae42a190b120ee410c49c83510402080c066905d217a277c56750bd8c5242ec830866ea1771acc3508ae11f6e2b5a724c5ad1c9141761e6832d10c2217c45788c111f20e947ba905ca1630f341968893113631645838bbd17d222fc1bf837d074a3dd42118421020e08dc0b6831520bb42c40a55001879a0cb482e85a50f462b3c4ef889318b22c1c45f837d13ba08fc80050b98a862ae285bcbdf1b1142d642f89350cad42ce5228a1113aa0cb42d8879512f2260c5ee8c59115a202483b9043079a34c41a88203019a42c41f78f7502960e92858c85510ae1fcc74b87fca15f168c2438594a15b024404a826aa1570ba41798264a12f1e544bc8bdd212d42a63ca897717a21f1c2f985f50f8a25e462c9077115a2f741018025065a3ebc85285470ab6429e21988cea14b1fdc3f988571cfa052c17783aaa1431e544bc8bdd1a3a158c82f84551a59427e1e58141074942664118d2d08aa158a84bc8231cfa34b474b87f31f5f15240668d1c9d2f151c227855a87a7310c4574077865a0fd41e690870b6201dc1e98e970f8a3ebc2f785f30bea426449c889d1306425a84cc5b100ee0f4c7d785f50be617bc1fa8e970f8a0cb41e690871ae6425e3ca9093865a2834520909311262c1c5de837f1fa602ac1d25093865a41dc1a880cd212535ce4bb8983160e20246b95093941a29047e9909311413f4e1bf8f3b1fa6042a849c8ad074a30cc1d1508f8ab618a422686729f5f16c474b8f7698b7316c30f4e979322225c8219077065a265c404898f115a0fd41e68f7508420e941d1893906a20c447d743d3865a16c450c89e514e60fd41e683d30f2a1f143e389790bea17cc62c88ad20ee0d441d283a3019a30ca6d5cdab026901de03b8e9721260cb41cb9097213e178c2f787c12142423c45788c121321ee41e583a50282172a84cd0950dce1c4c19683970bb2176c1e68df10842227c18c90a5139e426459150a598a626ec4d389c70b4a3192850c397212e1c4c3db87b5079636b42ed893907d6316416a88bf21421c4c84c50a38c7e1b7a84ccdf108420c6484c50a18d7e1de284fc0772126423c4c88f76a13b1684705509b900e224a849d08904220e5c7bb85e3212e17d484a9092a12f017402f875307d61ee284ad091212a1c3c5918e56a12b424472b85db2129424e1cb87b70f6a36b42ed83eb0f6e0b543da85db0ea60f2c3e085ef0bc6084438983972136316445f8df10842424c18c90972131426e3db82d50f6a176c3a983cb041a080c1088713065a16c41cb907706a203340699093212e426418c871d084222fc45683a517860e8a84cc06514b6420c55a50978d661de2849c065155e420c52a5089a112101c84950898b62422274bce9715fa2644847c8971a613a5e57e8077211e17bc2f985f507ea264444b9077042216c484b899710120f34211842101260c6474b89fd0e06282284bc991112e41dc4c788ad11460cb42d887b707960d441d280cd01a6052c42a905b9086416a847c7c3132e202484784071ee942565818ac8a127265c4048f74a123270c37c89caa11f16c403b87c3211326444c788ad132e2024844508d8b5a382a845c5a10979422644b9077065a0fd41e6842112720d441d283a306220c5410180cd178501de50d89ab20fa178c2f78a671cae2c8c2ed85d9065a0e5c03b87130f820f348418a49210f034c6f8908598c20d42841c5a50b261644087810d02c61744291844509ba3dfc840cb0320ff191c15086de80ef26ac50d85b1143226a44f2907d0bea178c72b8b23056a0fd403b87c4a0fb0fd43e383d3932e20244c788ad1322225c1e683f513ca26a450c85b112723dd41e98076a0f7150c2c14f75879a223e0e2842287a70f4c19682b91ee913060808a4880ef264444b9077132e20244c788ad065a0fd41e68e9708420e941d1893906a201dc05281db0296215442b88670fe6223c3fe821708a60c6c26086e90a6e13ba83cc54310c141de19683d520eb03541a84faf819a076c5e14e97932e20244c788ad1322225c19683f5079a0e941d183510842)) (q (ReplayFast.packedGroup 6 0xf341fa88ad074a051c0a183a31bc624e41a882eb03c20ae45df482d8aae41a2101c63500ee20b41014ae58a8616023fcc6ad18e9080e19687e70ff22b941fa83cd0632108446088bf117a225c4568bd106a224e482183a50f8e1f1461c816f0406067c2f4871d13f228b48004ae5865a2a9c560910b0bd215141fa83cd131e30bc46788ad119a2b2c31483a30b6a0a4456c84bf0df21b8a3fcc5b115ca394c4c8898f132e22b440491310ff13ab62d68eac8ff3225c1968aa707ea0f347ba842112720e941d1904306221fe2729c5b1065a394c7bb85f507ea0f3418c87c508421c7446088bf112e22b4821835112720e941d180a502de080c5e14e538b620cb45538a09147a296c1fa83cd0f8e31f43e28c39156a169485f8c59115a41dc6194ae595ca420472951218dba3c9e3d685c89ca7100c63e87c50e2a417454e8aa30d5a3c9a57dc5a115f52b964df8aa6905b20b42ab8ae51ca626444c78997112e2024890513187ea44be1e68fda9d4321843148ea10d314486456832d07ea0f34211842106a224e41d283a32086072c18880a52241394e03b86350fce0cb488583f5079a0c643e384210bc63e844608b831146394a895c5e91995442e6c18ac095cb01dc31a8ae52103265c404911a99bb14742a04ae58fce100c19687c70f8a30e42f485f513f228b456083cd2236442c38e88c1103a225c42b8d3b06a203140a5482d880616c42ab882d19ba1f12416c6350b62155c1cb8713225633742ea87ed0f8e31f42f1882d0b92172c2b8856d09e6110483280e701ba2b940b1805f011202048408894a25b3de42e7512b8baa16c42ab8cdd22161f1c0a091298bc6172a893c5a718b544964c590650b9543f687e85c8a22f1bc433650f9906e0362849cd4b21f1422633989870dc53a3606a8d888c6b445c31a8bef155229cc4c788cd132222a4196908921262b0c2a288cf0b6a18a425f8c2f15b62b3437c86e3130e3a3433950898c6a445c5f79088a24714dc30f508994e64224554511d832a0dfa88bc6350aae445c2f48cdca22f18d488b8a73223a408c56a512184062efa88eca731322225c88e83cd185e24e45668201223f1a7c31b87030cdd44763f48076a2370fd488cc3cd1be1445e5f78634a22b100c59e51138c8e1e32888c1430b7118d631a8f7699e308d4678510f836a0302886d0650b9d43f60da85cea0cb05f405b80ec8c6b18d419683970bc617a48328ac30baa172c0a0840321fa442e19683cd1be20e9445688bea1fb17a456185ef156e178c52e859f21fa316485f50658f2a25e445685e90bc618d4196906514d217542e5814107ea4422832c79512f217cc2fa85e90c6a155c201910b13f228b4832510b915a178c19685d50b960504884c3cd0749441e7678abca1fb17543f6856d0ae2172c2e480c302fa02dc0b1844109e60d44044807b0796137458187ba98cf025c0498c66a1531a8c63a4c33865a0d441d283a3019a067c61946358c6a3ddc849c5e913f228b45348a9f21522b0a595c6f90f7518d67bb832d0bea17cc2f78635143226a44f28a7314ca1e542018afd1f5e25e44bb8bdd18b22c1c7e98f9f1e76034c6928af306a6076486646358be617d42d8832d0c6a26fc51289f115521e54595840315fa25e44bb8c59115a2c1c69d837f1f3e3cec07c823715e6214c43f814b21f926fe201905c8c6b17bc2f985f5065a26fc51289f11552100c57e879512f225dc62c8b071fa60dfc7cf8f3b0006001405180ad047e2bcc1a988cf042218d24dfd0ff0bde17cc2fa85b1137e100c57e83cd212526fe196879512ee2c1c20189bf006a00dc1c249bf8f2a25e462c89bea20b080c1a951038df219ca69dc32d07aa34ea880c47f0b314176196905ca1ff025c0498a4118cf189c6338794a1fb0a541d550fba1de3ad287cc407080a2bca80ac33320290e9e1d183a70676052a5fec23f17f943de50f8011002a004c49849ef93de1e3287ac637191143ce0c3813ea1e32a8c38a8aa693b31314474805b13b20022877c19b0156052a876c1a50bda2bca176c2ed052943ae5ac8350a1d3004c48950e780262552841c79514193ed67da80d8a0e3076c15c8294a0a7028c2a78582905b16742d58a508247008c010882d0245412e2348674a00341c45794e219136313c0914c5b88d215b25fac54f0156160a595cb5920850d5606a83548ff32cac10187f896570cb483b8351019a052a575c54916551fc628b85808bff17fc6648c8e873f17cc62d4077872e0e7c03b8a89135e287c3f88a790baa238472b8a870bc63e923f8ca610fe22a1c1fa900114fe2fd43e38991132a228c4058aeb14f6414c8104aeb8a862fd43e3899113263a644cb8809132a202c6638877143a27a44d683970b0211bc710871315d6083c8258a8506321c74210842707a207147ca861ea097287c4d790830f6e1ed4591861f05aa412a575c71315d62a1418c871504ca2a0c54082351e6938861cb8e2115d62a12710c3191c423672575caeb0f6a420e3798a8295d7287c4d785db0c3e314c29887b70d7e2baa829c5a520a52fd650f89af0bc617bc53d8e570bb6420c52581cd21d222f48738bf4a1d3287c4d7842708460c641e58a8518a61eda873cc7b0b42382c872ca850e2a2a02841ca1f135e395c59185db0bb20e5c2d290830b261c4c1998afd01ee) (ReplayFast.packedGroup 6 0x1d3436585d0a3f7169c66d4cd58fca33528fcc00f00ce178c2f789d70fae1f6c39d87450e8e47e266ac00f00ce2dd466a87db0e721cdc8fcc4dd011a06cc2e851f78b5a1e8a8f9caeb0426082c06a91ed88aa114c5864fcd8632244a3f6d1ed13ae26ec007800d00161fb47e689308fdb1fb44db85430bde0ca474489a7005600a41c58ccb13222654663880b20f603dc8fa81349f9b47b44eb89bb0fda26dc2a185ef06523a244d38063001e00340058fcd121a47dc8f98f63023206c42e551f783a206a48ee85ca9fab17bc2a1899b003e33444c889951f9622a466388611016160430f850b1fa93f362f785431336007c6688fcd1f9547d60df8620a3e314942e751ed8fc21ee44dd87ed136e150c031800f001a002c8f886fd075a1f6c7b191dd23e624b408081cd1b6647b448751f3805600a476bc5ad026d1bf6031800f001a002c50783590dfa3b5c49651f18fc21ee4007800d0016178c2f28dd10fb624341d6830b0b9647be0d98410a3db0ca4007800d0016213c703812106fe034c1f791eb935e0cf448851e98bc61f8403180670c0e355c308860f011a479c2f087b90f6a0f2c007800d00160074032802900ce00b40e68621125e2024211842907da0c3c18c87d913560c243a182890d761c428f3c59d19b547964d1800f001a002c080837f114e22246d9907b0a96258c470890c9daf283c4fb89b307de0f2c3f087a70652003c006800b1dae478e2d089689daf07340808ed6a3c306b43ed46fd8fc21e9c015802900161bf42d28f6323bf04d48eec1af03a130fe1c58c3e8dfb37443ed830b082206dc0d681348df71bf437d806ea3b70e2c8ecc0e906d9475e1e583709d4b16147528684a3ab1afc25e51d388ea11dc57a51d187ce0fa40374b878f6e1ed41f383e9170d339e3db87b50cde063467351cf87de47041bf51cd8a021ed28e5c8e10baa1ee43da83e307ca140403751c98a8a34928e3c1590b9d47162f1858096d7150c5b551c3887e12428e0c8cf114146fe23784b8a37b06041e351bb86fe2cc659888a0a3730fbc54d51b787860b3c1e451b58ebe2f1c3c951b3986a0f1c1818f3ca36308a4337517f8c5245fc32a51af8f1a02e41a18040a35b367462a895ca3570dfc8c683f9104546a63488897234f195c8d2c785069d468e3e48e371b3946862738456a33f458c32a519d8c5e0cbc4304b0b84162c2a7e4c63f1f91466e317832f119d466601c8b172321465e583885f06fe0df431880f901fa2bda5f0c35117c215728cac1b10225464e32086431265464628a918f834a2bca8c6c37f05e20e028c5c0c506620d42610c5710ae6063461051898d7a012425c4f818f163e028c3c4652269461600980150079460e3948694a30300ac0178576a2ff11342b6517d8de62b6a8bdc5450b7145e605a80eca2ef41c41d1517581a643aa441c88306a1388606687f28043008c0108c19176a38844d25173909e243a8b8c85121dd45be0a3814301b145b65f48886a2d70c4c21051698a8629928b3c2dd07d545963e1871515a10f4e1d183d30f25458e59f885ca2c3025c04a8762a2bf101438e87c498371c3460d515da15a0844518515b990e2a8a8acc039006a16128abc80d0089455602d88f286ab0cb41ea8354962b2c5469650a988aa1ba48354e678c6e42a26c5c6810f0616026b9c44d1b3527be4ac872280ef35cc5448a6100ee399c3f38a8507ea27bc2f185ef14f616842c8846f090e2a0438a87c51322376c6c549ef87ea1f1c4cb880914c20c6421381c508420f3c1e8914913263a644c88877143a27a44d689ef0ec614dc7ca8b1722a7203c022823b04d127be50e89e9135a1c7438d89ef15e60ae453f8b1722a31ba43b25149839a109a86dc54901463472733cd73150e2a243ca8977160e2f447338a4b08061f1c63e85e321b629ea852c23f1f3d399e6b98a87229229e43ca8983101225dc5e8897917ba2a2450e89e9135a29841fa8e67039a43d43e38c39084e0f441e785f5062243540018007067242928a7c6eb0ec1453631982390d0527be389871515062a0431f86f90d4627ba8a4cd73150e35cc54483f51f4a1e4c2f185e90bde25dc53e8a7b160e17542e5859b20fa436c83251418b9641942ba50f587ea37c285dc6a321e935ce1018a7500ee35cc3f38ae1079a0c648a48a750fce2b8418c83cd228229d41e6893904022b7437c8639217619ba8a5c0f71ad145265679147a282277a8a2c8111035450e0e680d8a283316445f89dca27f2024497513d8c3e0664313513b8a6e13b43af4d73840629d4571832d079a1e544bc8c591a620fbc6b951398396188289bc469226b166c2b651338146042a5a3c201168d44c62cf8570a2170b9c134507d8baa15c2834c5d518b5410e2cd8570a067434c32b50018b5a2632729c06f177f13cc2e7482d8d7219ba31ac54d0b010ae604b8f94840718d41968203143227941fa83cd0572299441685e30bd217cc2f78a6720ba29242d2859301ee42fc1bf8c59115a381c83b8c33132e1f12416c3cd07ea27944d4832d0f8e26444c788ad119a0e8c148907d14d2151443085b50c5212fc53786e30df240cc53542b98c6a080c1cb82b90bc617a42f78a6914ce17542ce8b830b9615c40d880bb20ca039c0b142b98aae080c1fa87c71322263c4cb88971012446c4168a69065a))) (q (q (ReplayFast.packedGroup 6 0x1f1461c8f3b15e548be3c5802f005a48ba912c21307ae0d3a6d5c00f001a002c37e89550f2a25dc5e887231b56275a6dac4091e761f12507c2a90dbd1c8e3f1858b925625dc2c58db50e46275c3ec87d70376178c007800d00161bf44aa806300ce4894303860f011a351450783590f7217846e78cdb0b3e269a912cdb50e46275c3ec83ed06522c1c1be823506fe330c3eb85e3001e0034005878b1342266c00f89bb020e04248cb858108de1a7448f8247048a474a8cbc02f0056003c006800b0a96150c48689631eb317542ba47238b16003c006800b125625dc5838bd1065226844cd8f5907f60dfc918833d1366332c57e8c3903463cec57987ff12b21c8c91289628e472c1c79d837d0eaa003c006800b232e1c8c48951979342266c007800d003e002c3558387123e24b412290cd232d48c62c586fd0d860e427acc00f001600346da878b125625dc58392310d2a247c4c18809065200a401683fb06fa24cc11f89ab05120c3c21083cb1eb148ce0e6892ca4630ca411a91ff87f60df26dac92b23fe275c3898db4a45f1c0c3394723847e1c8a913c72921b9481e5ee88cf0c9a156a8f4c1c90c4d24ae007800d00161bf4909458b801e0034005858b12c624ac4eb800f001a002c37e89550f2a25dc5e88daba44a332a495c92b23d2481c913802b0016003c00686fd12aa018c01487370fae178c307860b23ba26ec486854b0f2a373c4bb8dab134d48b637889caa4271e444aa458b8b160f2c909522b8422361a914c1bb036a0f12913c08d1a8a283a903c40f141d162e006800b001e24ac49886fd12aa0ca42c591751259162e006800b001e24ac498920713ae018c0158029244e48a44b4858b026a47868ee91e103a1162e2c5810f242a1f5a914c00f001a002c37e89550652018c01580290f2a25dc4c18b0719862024914813501ee41ec2f187db07da0dfa914c1bf08460fb48ee87daa44f018c01580292121481e007800d00161bf44aa832922ea269c007800d00161bf44aa8329005600a41fd879512ee260c583880906fe108c4fbc0f7037e04d2495c33d13ee26cc1e592071256275c8ef9225136e003c006800b0dfa255419489a11336007c3ca897912ee260c5ee88ad17a22c1c4048eb507461f1461c8f9f06fe108c210819f05de0784055816d056e430a912c02f0056003c006800b0aea17542f4890ca3bf003c006800b0dfa2cdc4aa492ba40e27dc1e58063005600a449591df23ba488c4d381350b16486a911c00f001a002c37e89552443073490fcc4d084524ae49591dfa3fe1f5a495c9bb240e018c015802900163d8c49591df134d485639c8737011924ae007800d00161bf44aa8329020224aa903c33d13660fb420189d723d347fc3ec46fda3d21f9c8f48c7b0df947a68f4800f001a002c00e920713561b1490a521da0be485e4318214a40f481c4d791e913ee0cf44d983ef07961bf419483190842261446089c711460dfc07b8b8ea3d31bf42d091e8a41b1a4c902c6990e6a094a8f4c6fd240a1e748f48c7b139d47a690291e90d5a271a8f4d207135e003c006800b0712244c902879d067a26cc1f7838b125a1bf4194823f06fa22945a986b9138618ac63f868313ae1c4c8f487d6a40b1e8c3f39204a40f1bf490687e7242e269c2d292072437018c0158029027e04ec08781d0a43318b43178b12a42f1bf42d0920d0fce481437e91e7136e034c005800d001e48343f3801d06521ae436286ad1386244c48f821106320d4c44c8805241148560328029005a0a2c14782fb0645483637e920d1815484e3db86f3139548462d2838d0f4d4836005800d001e0ca435c86c50d5a1afc4e18913123e0074108920d127e305c37387b707960d3c44c823f100a483e18c8264a41b21ec905c319241308fc13251fb8c5e2c328fcc31913b936562a180d31b2a36ca7eac211063246a4460842096d717e466547ed879a2daa37ec9bb00c600bc0158029001e003400587ed23f23f5437e87a70ae61ec44db89f712622ce44d39091827e04ec0d581d08dfb3f544dd87ed0dfa26dc84889c723f2003c006800b1d5a1ab449687a50f6227dc59c8930a123003c006800b136e47e43c585ad125a42444e1862b23f51bf62d586fca3fb1bcc36e46fd9376002c007800d0fda1754486854b0dfa275c49691f923f93f564dd86fd13ae002c006800f23f21fb47ea85d519b616ac486892d0a9647f27eacfd50fce1e7c903c79d240b00bc014806719bb12e466e84bc9fab26dc2a191f9001e00340058fd5125a47f61948e88a3f7150c19488cf120e36ca848c02d0c9642444164fd5936e0ca4007800d001630fc7ea89308dfb26ec005800d001e47e43f68063005600a437e91fd067a24c47b191fb136e2ce44d391dd1dad480639d87d8a3fb1fb437e806300ce47f43069200a40708fc48951fd8fda1bf43f091fd0fb214b40468743139547f64dd800b001a003c3f091f906520fb45078c3f23ca24b266ac6ad0d291bf63f0878b00ca00bc033802d1ba247f466a873b0e621bf43db87110d4219c266ad1fd00c6019c66a9201a3f617828ffc72b139547f63f087db1ba20c2c207808d0e82272a8fcc00f001a002c2f185ef0bca275c48687e11ba21f6c8fc830b19aa103c1dd808d0a4e174266ac7e10fb637441858cd508221bf404481b30f6e) (ReplayFast.packedGroup 6 0x6ae0158029001604ec09f81ab0231370e315891e84c31abc3d44067801e0034005806712aa0d2408d8393065600a401681cd0f2a25dc4c08983160e313c4048dc306fa109c11a830f050a244c18c8261047e273c09389c701a6258c91f890d1b9e178c2f48ebb13ad370e005800d001e019c4aa8dcf1b86258c91f890d0bca25a42cd8cda9b870fdc4d0899b07f2003c006800b00ce25546e781cd0f2a260440586270a1a207448e83fb12f22f749268d250a8a180a033c00b001e00346e189690b42002c007800d1b8625a48f389b7249e0cac928908707b20f5c3f089d70fce007406981cd00ce03dc07e80f924a6300c3105253865626844cd801f124e248c49788a9112e228c5e8880906a60df45d5842703b20c4c861525182360d243d387a30d8a0e3a927c35900c6003c006800b07da0fbc1fd891113ae1f843ec87db0c0e183c3088f8d011a0c141e440678016003c0068dc312d2479c4db80d3039a0cac1ac806300ce0484424884718b22c1c1a8837f07960f341f683fb1222275c1e187e10f721f6c2e185e09b870734007800d001604049268963247e24342a585e51b85493608081cd01a60484925c84917ba349a5efc0d317be349a924d0cd15e5491e129869ca48b102c1bf81a30f8d490e0528148a483102c07e837e9b7b1e546de8584a45b48b4017802d0d6e19d291fc02f00563d6245bc7fd116d479631587ee936726cc20183330bde479291ec9c3175a271a91cd1d30c66233a91bc1090b0548c65838380a3bf18a43c64f7590be25da79bc00f001a002c2a285432461308e11f8c230f2536ae371893292570fcc7ba4407880e3cda0bac42702ea1082391c4e91b351bf62c5842302e636222c5c1771b110d668ef8329001e0034005892b12ee2c1c391837f01ee0df41ac858b003a266c00f86fd0eda36ac15c810901fa25a44d391eb8b46164a6d5c723001e0034005892b130620240e5842307a20f648f5476d846a0194014802d05c208ec12383231356271c35882888dfb003c006800b0dfa2554495898110161db44db91df065225dc583872306fe03dc1be897918b22f746d5858b003a1e2c4d0899b005e00ac014801f005a189c30f81bf033207340e589a7026a48e47928319083e26ac1c38931069e076486185190bda46d408586e7246e210291cc00f001a002c4958977160e25fc74c858b003a0ca43c589a1133600bc00f802d0ec61d9479d85190dce2bcc91bc673162e1ba44e151df8e46003c006800b1256260c404858b003a0c5c91c84208edb00bc015800f001a002c66d85750baa2434313861f039a17943b64723801a002c00783fb13ae0d641f683ef12220cf449883f907ee1f7c389892b12fe3a644bc8c5918aa25dc2c5801d0f1600bc0168723136e48dc29a91df138619c433986bd0dce3674489523787f6275c1ac83ed0fbe1c4c007800d001624ac2c591970039477e4d0899b15e6208c8ef51979302202c4bf8e990ec61074313472387f6275c1ac83ed0fb61f7c007800d001624ac4bb832919b61c8c4e1923710be465c2cd8968a46f003c006800b0c5624cc39d89c6a3bf003c006800b1b56162c00e83291342266c00f91df21a61bac374885f1a5a433406a820b06a5488e38d85f30f85477e6d583291336007c869885f0cae082c866435986b2275c2f191de86b3003c006800b0f16019491b86e7126648f41ac87b524461b74371874324770ecc1565223801e019c91d4359a47a0f2c007800d00161e2c031802b0052019c3e791dd0dbe1b741d9852509b626cc1a3860d0c0e0fbc1ac8119244604d44d3523d8f16003c03387b70f761f3c36e923b8a4a170426d52379256260440585e322720ca4007800d0016162c00e892b12fe3a644bb8b07245e018c8ee89831012330c4bc88cd18b22f742f18dab1342266c00f9237062e1d9429a9239084210a41f78911067a48ec1fc81cd126224345798e7d06a20d3c429883501b2081c0a485450fe616dc217855aa477002c02c85e31b560ca44d0899b005600a400f860d0c0e26ec08c91971b66160c2c089a7021204dc5798e7d0b5220d446989b70aba156c06b842d069e1fcc1048458a473003c006800b079e0f5c8f552378652003c006800b0b160074495897f1d3225dc583922f1302202c2f1861f001e0034005892b1302202c2f1858b003a266c00f82b9246b0714310523192d2181c486522f86263cec3b04f458e8e02326d5c00f001a002c6d5810701f225a44d38f4521b7258c2cf8cda9e8b003c006800b0dfa255486d8dab9b5626dc194800f001a002c37e8955125625dc583837f1f5e26bc19e83ef136536ae194800f001a002c37e8955125625dc583837f1302313c661802f0056336c2ba85d5121a0fbc2a98911067a24c46d585e512d2167c49681cd1e8936ae007800d0016373c2c1876d934e167c4b44723805e00ac2ba878b005a1eb4339458b801e003400586fd12aa0ca439189d70f2a25dc5838dab136e0fec1bf922f0b16436c918458b8e46275c2c5800b001a003c1fd86fd12aa1e544bb8b0706520df411a878b005200b411b82451356271c35582890eda1a52917d22f138636ac4db800f001a002c37e89550f2a25dc19485470c5a217a918c72313ae002c006800f07f61bf44aa879512ee2c1c5e883291342266c00f8d4b1e72)) (q (ReplayFast.packedGroup 6 0xf841b8406780c626bc1ac802b001e0034005802d00ce228c70388c113061e542ac4067801e003400580671182310c909837d06fe03dc03189af06b200ac007800d001600b41b783890716244c496823f0202271c5c789688edb1f9c632455993a60dbc1b8838b079637c4496406786fe03dc03189af06b200ac014800f001a002c01683710796019c211408d8a8a1572033c1bf026e48ca031c06313ae0fec033876d011a265c4048558811b02344dd806319a2275a3b6c08d1376018c3b689d680cf02344dd806313ae003c006800b00ce2554410c7951d9a25da033c0670b5a269a3b6c8a30357264466840638356018c03389a7005600a476b81ab0016023408c8f63036e2c6a031c0630fc247820d5c00b001e003404689bb00ce269c015802912aa1e544c0880b0eda06ac4b18821026e06fc4e5862090431db4005800f001a06ac4b1918112aa02344dd879512ee2c1c4c188090ab20fb47b1924d0f621f6a0d5c00b001e00340d589550f2a25dc583898310121db42ac89f7104202344dd800b001e00340d5891112aa1e544bb8b07130620243b6855913ee26044058067134e00ac01480f7020e0de409b8f3723e9156603389a70656018c015802906fe03dc2ac813693ef019c4d3832b005600a41fb8f25231a109c07b92528edb02344dd800f001a002c4aa87951302202c4bb8cc3160e019c4d3832b0692336c4db876d04b60e444fb8fcd07ee08ec1be4fcd865602344dd879512f231647c6907512ee2c1c92a898110162f74005800f001a06ac48889a11336007c5799097162e000c11b872306fa0e0479b861e93ef150c01580290bda372c4fb907a9f1b0f5c820476d811a336c4db89bb001e003400589550f2a2604405897719862c1c19589ab1f9a0fdc1be82470eda271c7c685e31d753f364d5832b011a26ec007800d001625543ca897918b2336c4db907512ee2c1c92a8983101226044058cc3035624441ac8065005200b47e6837f06fa041c11a90e323ce0764122834f138e0f2c35882891f1a178c75d896b064610341e04f8d8a8616042378f8ca3cf150c3ca8977198626844cd801f212e17b42c091d31a9b11c46a68248a1c70f5c1a790db857a10827e6c08d19b60cac4dd800f001a002c4aa879512f226dc2a18977160e49544c0880b198606ac48889a11336007c410810706f23cdc2c0846f1f1a48e448f482b90560f5c14b4f8d805e00a435890e3096d3d16127869a9e6f0fb43ca897f16a625e45ee83591342266c032800f001a002c2f185e50afe43b44868d9b1e6e271c3ef8f450e8e1cec0af82af07913cde4cd801f0d0a18cc2198d4a90430cac04689bb0f2a25e462c90750a8625dc58392551306330c5ee89a11336007c1c0907b0b0a179487685ed10a639f40a68b9b1042366c2168af708f52086066882099b7019c2d489a69397179491f890c8ab306fc0e881ad035215620d5c067134e003c006800b0356258c2d4800b001e00340d58cdb12c506ae007800d0016019c4d3808d139606ac79b89d3071a244c1a4806500c60e5c1f583cd07de1f843db87a30dce1afc00e8319130a3f5491e4f3786920194031839707d60f341f7808d1376019c4d3802b00521e5490f8977037e2c1c92681369397019c4d389cb0f2a16b44e949cb80ce269c2d683cd12f2316449c808d13760fbc4bb8b071f3e076411a9255065641d44c188091986150c4d0899b0052003c006801f001600b44aa8421061e0af4792825d212e26ac2f682890b021ac423b891e811b019c4d385a300ce269c046810f00c600ac01489a3826e47742c9455986b2003c006800b084634dc1e591e6883b167c2b9408d80ce269c007800d0016436c04689d707f6019c20e800b001a003c04689d707f6018c0e88067134e0cac0158029026e03dc1bf88a11146381c4c889830f8e178c9098c5500ce269c90d832b06b2003c006800b071a1e342c889130c5211bc4678933197618fc4e1891f042215645c6441d8af2269c19589a11336003c006800b0b4a25543ca8faf12ee2f445838f390f8a30e47e9408d80ce269c20e800b001e003419583590f1a18a404685a50b3e25544db87951e6e3dd2046c35900ce269c03181d10f1a00bc0158029026e15cc07b89b70016003c006841d0c0e3cdc314860f011a018c7c683591346244492b89ca93470cac8e7441d80ce269c03181d1134610741e592511f9a274c2d287e11ba21f6c5bb85909f9b019c4d3832b005600a43ca8977160e496c1bf441d80c6074403389a706560d244cd800f001a007c0058fcd07da0fdc1fc924f24a21f6c3ef89550f621f8c3898f45003a247c3c9897912fe316474c8b53069e0d4477f85a3243646041c889b704b641d4066841d0ec21d8c16282b8883b1e4c4c0880b12fe2d4c4d0899b003e107418b8f95212e1fac31285150d013f3603389a706563f3492e837e9f9b003c006800b1146381c46089830842484c007800d001616946ab921b003a0e347e6525d80ce269c015802924b703dc2d181369e8b1d147a2525186b20194007800d00160fb41f78911078249443ef52598616105a92bc2a9081a0f2292ac32b07f204241bf507587b241d2929c1bf026d34de1f78d36a4a30c140468741055d49362bc832b06b2003c006800b01ee04640d8837f036e0fbc8f3c3c31221) (q (ReplayFast.packedGroup 6 0x97c4aa88f7160605ac373803111ea22ec7c091b50ec23674837853506260c5c696881f23ea21a44b791aa9f03002c7c0825f12aa1bcc00e86f9123223dc58186e700161e4c4c188091302313c4bc8bdd18aa1c4c1f4816b007e010401888f511763cd448f8b850e2e08041b880c301ca03ac4968963039a350c38c812101fa42627c0c00b04be255447b8b030de6007437c89190dfe1b9c3c5833d12223e044a784030f2625dc5e887c524071c4c38a89f3123d3e06005833d12220ca43c580810106021401888f5117610441f7879312f225fc4bb8c551d322c1c661922f06fa0dfc8fa87131f0227cc3ef84db123e178c303862b0e2e19fc4b486550b0210c473f51f580161e4c4bf8e9902d600f401d8031117646d43b08d9d062e244c15c80fd021224b44b4838701ca168c09d425f801623dc58183e90de61be448c86ff0e020104041803b010a097c3f087b90bbe2c8c0c5896308da15044868d070a8a40cc194833d1f021c4c39d891f0c56233c4a184b70d061b14901503386da0dc41c4822e84bf002c01f88f716060fa437986ff0e021be4041803b0646097c819836b23ea08ba819c00b07d2010401d8085071208bc1b880eb031611b43dc879f06c7150425a425f80161b9c379801d0e0223dc581894f07d2020c0428329067a097c488835d07160e24496891306c61ee4591890d1a0e17a47c0871323450d8e00587ad0f3e3dfc2b8896912c617bc2a18e8884bf002c4a78329007e0fec379801d0e02020c19188f716060fa437c89190dce00ec01888f51176484c06180e506c624b414281cd12260c648a488c1118622f43488b2711463a645e88121024e48bc920837d187203e4579825f2065484e005803f0076284c8fac6c50519479e37c8932a3c72c0c49951e18c020ffc3e551818bde187a585c45508a62c2a78fc5d50f763c7c2ba50c58c563f347b190412189440e2c285150b053d8e5c289731ec543168278af304ca0b0458b5041847a42ac3414fcd841e3d8e1028b0c8b17150c2af82111e6e114c1a983570f0a0cc42c586570fe60b1c40d4f3784160cbc1a94ecd8202048270ac63f0e7e283a66dc7e30fb130de1eb821306ad27de2a585e50b01069e0a283f3034d275e18a820f04c9274e1e6832d113d273e39587d89357152c4d549c3986e0d424ddc5e520a526de29884b6935f0c3c21049ab8bf2160a4d3c7871a4926862fc87c693371f8c3ed46978a9617942c142f18a86233a033c5430b0901962e480638a5a1b72017c7410c161f7a016c19703321f1a015c7df0ed61f6a014c331119d003e178800e803f078c0ec834e801f0b94210400d8c72440a005ccdb139e007c4e1800b245a26aa005c00f00160034014891f047e27da014c01f1386336c4e7802f005a1a7c680401f801e0034005806512aa336c4e789d700c626bc014802d0f2a25dc4c18b0710123b342108423061e019c4dd801f0d863cdc1478235070e274a00fc9d7001e0034005806512aa1e544c188091d9a108c03389bb08421a5c1608981101626844cd801f12260c440e581c5005639f440d85ed09d6187a015c00f001a002c03289550f2a25e45ee8977160e330c4eb898310123b34211869708420b044d380671376244c188802b136e072c70a854312fe2014031899b003e204441b804501ae157c329845304ce08dc3f94e158a86275c4d0899b003e04040e08db30706161428a90c480cf019c007800d0016168c91949a793ae003c006800b00ce0cdc1bf80f9020e269c2d18968938f0cdc2a488ce8d2f003c005800d13ae01944aa80670f2a260c4048ecd08420c3c4bc8c5519b6273c4fb82351e6e244c12e823f0cae271c31486a912661ca434b849906b31bcc3bd402b80ca019c03189af06b200ac01685a91c293cde014802d1daf1b0c14449f7801e0034005806512aa1e544bb8b0713ae018c4d78f9f13ed3b3603189af06b200ac01691d69a8f189c286853899b7003c006800b00ca25544eb8063135e00ac014802d0f2a25dc4c18b071012336c1e5842108460c3c18c81bf039a26ac4d38387026a0a1407b82350705275e007800b001a018c4d783ef13ed26ce31387a18eba10a2032c06700c626bc1ac802b001e0034005802d06de0dc41c4838b0f3e0f2c489892d00ca007418c87a107da0fec4eb81cd0fb610a42f188c68f43003c006800b00ce478c007800d0016018c4d78359005600b41b783891226019400e8319071624b41b883cb0202351c4be837e80cb003c005800d00c626bc1ac802b005a0dbc1c5892d00ce1e7c1b8806513ae0f843d089b313751e862d0806680cb019c1ac802b005a018c4d7836f0f3e0194007800d00161e841f683ef12221f646a287db242a1cac15781b507911e86007800b001a1e846ab89688f43003c005800d0f42247c03189af06b200ac016836f0712244c11f838b125a04041c188a31e6d351e007800b001a018c76689ae8f43019c1ac802b005a018c4d7836f0f421cc46ab89bb001e002c006838b125a04043cf8ed71a8e3cde4608371079637c26a3c8a3198e351a76bc3ed1829019e005800d001e018c4d780671d9b0ccc4fbc9f71221336e03189af06b200ac016837093ef0d64015802d0ab1274e49681010705272e229855a80cf018c4d783590056003c006800b005a019c1f789110ab3) (ReplayFast.packedGroup 6 0x4aae15586e2a5470dbc1b5818925454aa619e836b254f0f741ef806ea54b0cfc31e836f06d619bc33881890a024a8e16e806ea5431ffc4ac529f8bde1f0c2c0851708f54a763a187dea5370aa41e0830b0dbd362e5c48cc31b154a661c4838b00954a5e0ac818ea52b012c25b529391962652948c3190f262f1c3b0528f8c7a19ca946c59d0ad94a2e281818d00dd3eee2a88fbaa5130cf48ec4513919a16d48bd87c70a260674052816f05ea207473e8af310ae1fcc8698149250f0ce44674efb8bd21e444bc897713023a4460088cd17a2202c22a917b0f8e0e7c30f819d05ea3bea942c3e30f6d4a0e3dc87b507ca314a940cb0307d21ee293fc6ab24fb093c34a527b9d9e2ecc0dc8112a4f31f1461c802d05d22bca93bc027004a197293ac9c7066a1fca939c64f234949c63ef8599036e044a937c40315fa0df43898ceaa4db038c0758164a3e347c42e5526b81aa44e46518d88925b285c0098015002224b28f2c32b23c949a6195837ca4cf14dc8c05265831203b2931cab5225e2a32930d25d06fa0dfc11f810114ad497e5308a81150a3edc53b525d95624294546525b8c960a4c0e68793130620246c78422a4a70c5c58c51e3889a15d40e687951302313c8f14635885a18d2928c44d24a2030c2ba4e5b9cb63eca928c7991302313c0e681210afe373a909c44d226947ce373875923cf1eec1e58428a38b1e644c08c4f12f231645ee825b20d6285c2d191e714552e1e3258349013a026402f8b87238a28dc3158791179a25e44bf823518aa2d4c1448681040208cc4b68713170a07cc37386df147547163c783490f2625dc5838cc3147618fc39d8c750d2a28ac11a839306560df42d483ed144e1f7c2a191c4970f11bc5c38a37147618fc39d8692970f026404f846f096e11343258293013a0184315879112f225fc4c18c5516a6202432a86590dce080451d82891b4608d451f86830e261d64577846d0f7616a41e58b2d142d002e0058b86a397002c8e551d1801647428c2c00b2309306e0058c1a8df7002c37d4f4180163d02673c00b19cd30860058c20a35f002c8d74e578016395a84ac00b212941ce00590729923002c6484e3f801638fa7c3c00b1f0d3b8e0058ee28107002c0414f6d80163db27c2c00b1f0902060058080807b002c01e40858016021201fc00b007d3dfe0058f7e8083002c02049f3801627ca7cbc00b1f2d37ae0058dea9e87002c7a14da78016369a689c00b1a25314e0058c529647002c5914b7180162dc25bfc00b16fd01be005806e963b002c58e4b0380162c0a590c00b1641479e3ca89770656150c3588a370c56217a835c9db133e394e06981cd1e6e049c867880f008d370e3588a369b5706340c083c48ee347cc6c443618016010401d88f71b561b9c90991e7123241ac72985a712aa0d8400e879112f231546e18575096e20643b887b886c3002c8f389190082394c83585a712aa36ac373803b06c21e444bc8c551b8612dc27e92509ca741ac2d3800b007a0104729906b12aa1e444c08c4f242616a4254892d0aea07348f1c0c31d9941ae0058dab11ee478c0058dab242615b428091e7089a15c448c86e7008200ec07380eb031224b449887b924a212ec3b7801d20d624fc59f880912fe1e444aa87e10d8a253c489831907f64522835c65520d618ac48986b1123d49460058dab010a1dc42a051e7a3ce36aa91fc5f90f8548b627b84dca43716a40764dc380161e2c01f8041089a12a432a86991b850d86005864b0eaa484c6d5803f010600ec47b87b907960b741b0825f16062c844988233249a0624488923f0aea41b4254828912250d8616e87111d5611942b685750b520d840765213801636ac47b87ad0f66177c9094dab801600f40208dab1ca72e544b44dab8016394c4aa922d1b561e444c0880b12ee330c04285dd0a821754486803d008200ec2a585e50c4206fc90d923d1b6624b291ec5a9026d394e9198e5312d148ce00592329ca7002c6d585df010217740e88085245a15042ea890d003a00f4020803b0bca486c2d384bb0d8a244c18c8137125a0734310892f101210a48a483cb07f61edc3f0894e9b571ed43dd8dab0fc2002c4a78081007a23dc2d385710ada06241b0846500de074449880ed07c63c2410189109b57002c04187bb2476394c3c5808512aa48f42ba8dab249f13cc26d523b859e48ea926c2d5064548fe2b8923d96b24932729c00b01021eec91e87b5245a23dc91f87e112aa1e444bc8c59249a15d4729834723a20fa4279912c9ca7002c1f183b507ca394a926c3cb0652030c1b08351126148fe0058081010a1fa430d92338b3a3dfa916c00b010200f40208085245a1ed43dd8d7f0fce0f2c4a7895507f648cc91e861b19f64884496523d8b962d9c91cc17f02c548ce4a783fb1ebe2432916c00b11ee020401e8041010a00c447a88bb1bd6175415a890d245a344c6c087e7129e18644aa85e90b3225a42a5879512f225dc4c088cd17a2202c2dc85b50f8e0e7c30f8621033a13941fe816d163148b600580850bba175426d88f71bd61e2c1678daaa437062c2f0856b0ace12d290ac2cd0559480e0059202a4273d04499518f830205925fbc32b17ed3e06286918e84bf097c7c08954a3eb18fc39d869c9f031e640058977160e25fc74c897918aa1be448c86f3003a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28cc4ed809d0132023c4cf820103b20a2486b8a1a8ee301fc33b8da3026234a40308eb7013e026425b87710969368e22384908ee3197c5218d29144e28ac3c8897917ba39bc3b88da3143e366c3b8813105261b9c3dd83cb1466197c5218d29144e28ac3c8898310120f8451183ef08420b044bc8bdd0dfa18a44bf8b530a8625dc6618ba5160e276c047899f08a64a1c19d8e7ea50f34a451381311466114c22a82930dce1eec1f08a230cbe290c515879112f2150c31489db011e267c40d92870fe5368e09882930dce1eec1e5865f1486368c5fb4f1f858210826d1c1311466197c5218d29144e1e444bc8bdd0ca6366a3b8c1311466197c5218d29144e28ac3c8897917ba315431489db011e01f403d899f00fe19545c2845508a6368c3b890f69b4704c45198a3b0c8e191447b80a10402197c5218d29144e28ac3c88983101225e45ee867713b6023c4cf8f1f14361b1c7e68da31cba1bf278fc09d01320a14694865f070e16ba737c67700fa07e412c4dd78dce1d643dd83cb084134a632f8a43026228cc149862900fa01ec03f8e6f089a110c6948571018628ec32388f701c643dc3c9897918aa316432a86e70f760f2c6d84d2b846a0a22694ca3b0cbe290c0988e6f0b3628ac2d48a170952113451982930c52027c04e807d00f601fc31f8a370f2225e44bb8c5517a2195432c86e71a56291c30d85ef1bae4ad451f8fb31a521dea695c131052628cc32f8a430c7e28dc737844d0c521e444bc8c550caa1b9c3dd83cb0cb208044c1880912fe2d4c2d48a170952027404c8da3147e07348f984290d060c6411a8d2a9cdf01ec03e807f1e3e3ecc09882930aea15b451d86470c8a23dc06e8a170cbe39bc5214f1f82620a4c2ba8a3b0c8e191447b80dd142e197c521807f00fa01ec07190f70f22260c404897918b202dc3c585cf0d9e1b6c78f87bb065a0f2c51183c9258f0fb46f848018baa2002962c44d08d2366c51352c382c20f1a046cbf301194ace12c8284a55f05cc8aad1550a7123be47785389d8f15146004ec391ee367e3238a3a8cbf197c6cf46c98bc61794959465f8cbe169c3644dd3998627da364cec30d9228fc325865f013e02640308eb70b421afc6e94c73839a31ca6e9cdd3088e12da694c6d50b911b266948a1f0eaa192c3a9807d00f6017c03092af0f6a1ee438886c907c23b1c52384110fb13b1e6948a1f0ea64abc3dc83e114461ed43738ec3146e027404c8ec715fa26444c98ddb1d3231fc6ce823514361b141c4828ca55f4abc5158ec3146e192c32f809f013201843cd87e1148e17bc6eb89911bb6321c23785a71d6e12da957c5a10cbd34a632f8a3b0c7e16846948645146e192c32f87530b4e374c362879b1436305c37387b49a53197c49e8be90b4e34a45134eb187960d5a6e6c5ad0b4e03d232fcec30ea63734513856d088604c451992c3147e15c4061844d0cbe027c04c807d00f601fc51b8a3b0c8e23dc07190f70fc2291c6918dd713221a4444b8ddb255e321c108846f1d614b0e3f3865ea3ab18642c94dcd813e0264030855702623adc6e691d5147d45fe0e68e649d6f110c2364dd79d8e1f0a691c07d00f601fc03085e30bde28ac2c885930bd2348c2238fb309ba172c32380bb11ed37360988a330aae197c3a9807d00f601fc0308a3b0fc218fc3238645148e28dc47b846d1d8e375c6438b5313262bf451187c30bc617a45a08fb2992b05842e74c4b84b20a2232fc1310cbe291c3d387a30ea601f403d805f00fe01845198c4b147e3b1c3dc87b507961b9c388863f1d6e43dc64a8a270ae245fc061893f0d8a22746e68a1a992b28cc03f807d00f61e8c3d38c4b147e1d4c3da86e70cbe291c763805f00c21c4431f8eb721ee28dc322809f0132155c23686c5096a286c2378c17192a321a32fc7a30cbe1afc51f4eb7946e0e2475b4d9f947618e4519465f8eaa1e8c3a9807d00f6017c03087b90f6a197c38886c90fb236943a987b90f6a017c3aa80610f46197c38886c90fb20fb451986e7079601f403d807f21ee3f546cf4e4d919e228459e4db78a963f7c4d04b919e1a094a3fac78f0af24b043fa83910f3225dc6618db714460cf45c88e4d2562289a726c5790136026403e807b00fe150c68e80c3026e03dc08c85830d2e02ec2f185cb1f6536de2bc92c10f1e1fd43cc8977160e026c04c833307de0dfc07b81370186383c6db8a2697230a4c410c6370f191fd64108a4700fe01f403d857925820e1c87b8f2f172228fc1e68a2307b20f5c1e5879312ee2c1c92a897f1d320cac02f80610fea393496286e70e2218fc96152c585261eea726cb91147e0f2c31b92c30dce19bc3dd826d1c9a1f4434a52c38f2625dc583897f1d32276c4cf922f057246d43b28713083233bc34a47f5972228fc19589db133e1ee43db87f50dce1f5c917871305721d7a797c79312ee2c1c4bc8c590656027404d809917ee0d4410080c305123cbc09b52c18136026403d92b6a57f28ec2378fc8a20b0cbc88252bd88121c743e552bb876e1eea95cc44d0cd93aa604d80990a86157c06180d31d514ade09e813f016a046295ac79112ee330c5e889790c56276c047899f0a9626844d58e91119e160417a80ff01f607748e952b38b923eca958c0e90ae14abe32c878506a54ab62488447088a1b72779c3e11de5) (ReplayFast.packedGroup 6 0x1c746eb914902ea109c2108e4f142e071429b861d0572208c16183d71bf216b44688eb9143e39145154d7b8c960a4c03e807b026201fc8958fb3199628ec2f185c90b9613646bd878c9eb73d6c6ce52d18c564afe11f8944a4a704c47144a2f813a026414781ed05190d669298a3f145e1c4c51d86c306b138ce03d805d1c66005c15581629c6701f402f88f702c20ab21acc09f013a0d62517ca2f1b3f371c5214a2f87f628bc3e24b478de61ed2517d253147e1b041fd809d013201f44c888a3198e28bc5a38a1f07120a3c146821b04b237e45158e33257e289a5a3c8a3112e1d4c04e8099065649a496892d3046a289c5158289168e262a517c8a30d820fec03e807b00fe178c2f785e914563ecc6cf90f706564b441bf8a2f144d367e3a98d9ea5a7027404c832b24d22cf411a8a17071a0a32719ce33142e3c6c59e52bf998e1b042a192bf0b014b464518897013a02641959269046a0a241468201071a37b450b5253a4a6290c3c9897717a20fec3e28cd1145604c43898715146e4b063588c74a4a74b449609253142e0e342d28c3d250d494e96092d1144e0fec4ed808f133e073492985f525aa23044938423084e0afc18986271f2a0f6496952d5912e2c9c454825b20d64b4e36285a117b6287a929c1cd04b60fec047899f199626444ca89970d22228c40588092272189421184270a6e14d415f875d24a6206c920886712dd32c61fd890f198e2024493899119614b069688a27145617bc2a192c1142e36cc0d5ccc703554b061c685ad25814ace35792b2a5a31d4c1fd8131013e026403e807b00ba01fc2d38c3d0d8a43dc25d87a9065611bc1c68a1725a228ac4c580ed01721e32968c5ef167a37547c752cf81860d440748a1ea59b1d4436f52cb8f8e4b260d08582a56b150c60052878136026402e813f027a02d40794e458a86026c04c838b1c8a04f2929c9db011e267c8f4c31324a5435e72f869c9c07027c04e87311c053d4e35087a49d8b1c747a94ec1a4f2108a737c0ff0c02160a3f8c5190fe1387e1fe87210f89367e09885cb0f1a0cf47604d7b817e3b041a188f69acf143428c875e9a6b0fec59e4d2989b21722691c047024d328670f842096a30c6421449dd81a6285a3b8c3e11acd04c60988ec48cbf1e8431241318cbe290c0988d230ee2168c5a84365a2ea034c65041318cbe290c694813114661e444c188091302202c4bf8b5312f231645ee8d351a461dc40308eb7052618a404f809d013212f425a846f0b1e1a0434282351b3e1eec1e583651af608fc50d82850d86080451f8d8717ee1d6450f83cb07c227745114d7b942e0f2c32f81cd08460fbc51183e107250d961e58d29144e04c451989db01360264047807d00f601744cf807f027a04dc0618d7b06ca43dc079913906a202843c38b0b0abd367e31481311466197c5218d29144e1e444bf8b5300c23adc04f8099096a11bc34286811a6a1dc42c78447097a25e462c8c550cee276c04d808f00fa01ec4cf807f0dce19545c2845303b2367c50b813d026e39bc32488f70de6028406d86c7162643dc12d886304262c2c4b790749cdf34a4098829300be017403080170c8e03cc38883650ede1ee26cfcd9f026228cc32f8a431a52289c3c8897918aa1b9c5c281d90c52195422982f31302313c33b89db011e267c32488f70de6028451f86c71a961c5c12d880f15e6011c07e81c3024934d67378d349d87070c3104e6f8ee216442238593021a3b0a69aca170cbe290c6e78d239a6a04c4519865f148634a4513879112ee2c1c4bc8c550c5247a4691865508a639bc0ec81dd070139be4bf8b531cde14644c188090bc61dc42bc8131052618a44ed808f00fa01ec4cf807f1476191c32288f70142352c3f988db08f21a141798e7d0bd6435c7d986cf0b9139be3b885790c52276c4cf86810d06145423c81d911b628ec6a586470c8a028447b4d23a3d2197c5218d29144e1e444c1880912fe2d4c4bc8bdd0bc61dc431489db011e267c37382c51a461a04341846f0a2a07642c885a3142e435c12390d49a4704c414986e723d20b1451986530cbe290c6948a270f2225e45ee89db013e0274047899f0e26146469180570dd228fc2ad877b1afe1b0c2a48a47143617d439082052185348e28c91e9026228cc329865f148634a45138791130620244c0880b12fe2d4c4bc8bdd0bc61dc42bc86291a461a1423785911cde236c23c84370ab547a60988a330cbe290c6948a270f22260c4048981101625fc5a985e30ee215e43148bcb1b0e115422991e90d0a1a0c237851508f2164473788daa3d304c4314865f148628cc6c386e71a52289c5e5845308aa1e444c188091302202c4bf8b530ee215e44ed808f1a461a0428a84791736435c1238e7ca1af04c414987bb079606940cc84229a470bcc69181a50332435c2fa8a46a1af04c414986e70f760f2c6bf8a3f084b1d642124d238a321c4c09882930dce1eec1e585e313b6023c5798e6f1a46291c6bf87df147e0fb43ac84209cdf04c414986e70f760f2c2d18a171cde28fc6bf8a470f8237c2737c1311466023c4cf87570dd647a458b4d35826228cc32f8a431a52289c3c8897f16a625e45ee85e30ee218a407b81a30b261664237849d0d021a142d1851905e6285c7378bcb08a634d2737c2351a52289c32f8a430262)) (q (ReplayFast.packedGroup 6 0x1e4c4bb8b071c520da41428e33846a3682714c09b0d1a285c1c38f111c4703dc6bac3ef1ae937ce1c385a901d23d42347c791130620248fc468d8c960a4c6f9868f127e20243dc83cb039a108c34683e11c451a366f98359148e1a3c59f897f0f22290c49f8809039a192c14987b90796108c1f687db0bc610a4173889d00fa01ec03f90f71b761a3c49f889d231624d4661868d146e276c047899f04160cac1fc83510186034c513898b1456474c7c74df38d1e2cfc4bf8359148e1f846f94e13884610a4173831a8d1f1a3c51f8d4f86b2384c5234d238d8a12f25b9c3891e2d1a3e1ac8a470c960a4c3478a430fc21ed45b986e70d1a28dc315807d00f601fc87b8c17170a195450d82011e2e348c04e80990d8a0a22691c44d0d1a027c04c807d00fe096413b801b0f46168424884b696e707341ac8a470c960a4c3f087b50f720f2c373807d00f60f845118da506660fbc3ec84230e26230446188a31d322cf46ce8a2b14360e2477e468f8d1a28dc3c88983101225fc5a9864b052618ac3478b73039a348c3408d4f0dce1eec1e583e11c46108a6a7c68d146e18ac71486549a471a3c3468a370f22260c404864b052618ac0e691f30caa11346914b738f22260c404864b052601f403d807f21ee2dcc6a781cd23e5353e347868d146e18ac6a786549c5349449098a2a9a9f113432582931a4744d48f18a2a96e71a3c2ab868d146e1e444c08c4f12fe2d4c74c862b13b6023c4cf8d9f0d0241bc5b98b850caa1d7c3b092eb042610b429a82e508ae234446b8b131046016c0818d4e96e71a3451b879112fe3a648378b530c561a046cf8983101226044058c4f0c960a4c047899f0dce1bac3dd83cb039a197c0078df123320de46a7468f80fa01ec03f8a270d1e1c4c5b990f71a461b9c7144d238d1a28dc3c8897f16a6367c74c875f0ec214d41728d229c531e444bc8c5917ba192c1498d8f01a60d94329835696e71e443478713130620244c0880b0c960a4c1a48b730dce1eec1e581cd136535be3ae862696e71a3451b879112fe2d4c315868108de367c5138e990f1e046c04f8099170a19543af876125d611342298535057a097410a84b510c616bc46c857908f11a3e3468a370f1e0d64523862b023604c404f80990d1e2dcc50f8d6f0caa113425a85af0f1a0d049388da78bc6373a6b7c64b05261b9c3dd83e114460fbc92d4b738d1a28dc3c8897918b2289c3478981189e2f745b98c1720d52dce513868d0f222604627897918b22f743c7864b0eaa04c404f80990dce28ec36e8d15096e1b1c12d906a8d1f289c3468a370f2225dc661897f16a60d64523864b052618ac098807d00f601fc030846f0d0a1a04179871714761a3c23f8b7321ee348c37386df0dba136c3038e329a471a3451b879112f231640698f371302313c5ee89db011e267c60b8b850426433c86a880f0386348a347ca2b0a861a3a5b9c1310d9311fc714468f88de01f403d807f145612442c084450d911a3608d92e525f2287c5b98a431cbe1ac43c9897719861a3434784871ade28ac3c3810125d935be5b98a430f2625dc5838d6f090e3504515468f82621a7403e839504a6005c0fb81ed1b4d1a36347868d21ad397e5b992e506b2291c08d864b1cbe4bda5b9c359148e397c97286ad25f2287c6b78359148e192c098809f01320184349848108da12f497d86ad02621a4c2408b730d2a289c6fc8a2b0a86046c03e82530202005c0f692ed1b4e243c3cf8e070fb20fb41c152fb86b2291c97c8a1f0d5a0e243f087a4a5f34b945138d6f06b2291c0988a3b0e764be45218df90d5a28ac349854302020cac1c08dd525d94be61ac8a4714761cec9728a2701a6046c325878f25ee1ac450d82110f2625e45ee8c591da237b297bc131013e0264030869318ea12042d7846d09794b5696a84bca5cb4b9451d52f586560e02979c8cd0b694b969798a431ade2cbc19492e517f60e02979c359148e4bc635685a725df1f843d14e038fca380a719ce330b954bae31781d90cad4ba64ed808f25cf4a8439350d782620d6486b8a469adf04c41ac8a47046a192c149807d00f601fc03092e925ce229c703888913061e4c5218df90d5a28ac34a86990d2e1cec23784811f663e3c26e8d6ea5d30d645238131046a040497552e786b2291c098823525ce1e1c9748a430f2625dc66190d725db11bc243858514554b9e11a92e6a5d728ac24390d6a5cf0dfc1f692e6a5d304c41ac92e9148d4b9e0988359148e4b9c52192e98d5a397c34a52e782620d64523879312ee330c51d873b0fbe1a742f1846f090e3e3c51552e581ee04045d98a2aa5c714d438d91b4a5c325e496fc62b25bb315432a52db86562cf296cc01901d94b5e6ee87ca92c325842ad52d5897610fc23652d388aa30027adc2c1058e10a275cc4eb0c4d39de15f831a9c8b203c0224d9f8c561a0a6bdc5e90f852d8e0f6822e86b30d6450d8b631c0228dc6bd8d9e9c0b1bac6964e0187f618ac11f8e010d0535ee73b8a3f16c60fec6bd88bd17a21f2c2f78df9145535ee1ac8a1b06322d8c325829307f610841e587bb0dce3d6a5b1cd7b1322310c3c98a4316c6381451b4b638e2a28fc3f38b629c0b0d6450d8d7b1322310c3c98a43132e20244c98e99198e1a44389864b05260fec4ed808f133e381451f83190e36) (ReplayFast.packedGroup 6 0xd6c36486bd0d6a1e6450d8a3f1306202451d8a228d9320045158131013e02646d286c9096d369602f8f211465317e0e6810118be0482400ccb11b4a20045134da59b4a017c51981311c0632c45218f2f8f2a25e45ee8d729b4b32c4521805f146604c435e86b50d461e6450d8a3f146e25e44bf8319047e2f74402826514763692511c7bb07960f848fc8a229b4b080496286729963017c5198f2f145636948008cb09b4b28ac1c58cb1942e017c5198b1f144e150c3a9807d00f63a4c51f8cb1148e1f843dc83cb07c2369451187db07de178c4824cb1820207342f78cb121a13cbe02f8a330d72027c04c85a1097a3c8622e92529003017c5198469148604c44008a3b0cda1af435a8d4f0f32286c51f8a1713060c640e6880923cd3c5e95c8d9a9dfb0d0c3c64d49838a35226a9c7531aa531be63791809cf328ec3374e5f97ba366a716c0c506a538a602f8a330262380e3368a3b9476017c37c8a32945f0a3451782589b87017c519809d013208740fb828892db1aec4b64bf987f62e046654b878be6323a50fc0e9070e0dba4edc5e50b69267e4c580b5170525b62d5889f871a1ea2346c3450f19193e1fd92688b1b0b0c15f826486b3094c13bc1f70f1904fe0f68252811f08d45fc4061871a3baa02fc05f02621e3202fc05f06b2291c047868d142e01843f08cd880c31a3450b85ad011d017e047875306b2291c3f087b907961ed4373807f00fa01ec87b83290c96017c02e806107d60d0c1d68233027e286c44f8a371c064804388413f811e1a3450b809d013201f41c692b3051d023e13b864b00be25b404783ed07de288c09f8a1f07c23bcc19e836b052707bc117413f86b2291c327808f07de288c1f687e3147e25b450d8319148609dc3c8897f100a25e462c868d142e04c404d809900f60cac108826517ee0d4c51d8235047e0f2c0618a37026a04fc39d869d11ba163408c408f92da286c52182770f2225dc583897918b21a3450b809b013201f403d807f011e43dc195821106fe39e41a9408f86b2291c3278a430f22260c40487e3147e25b450d831908420f2c69e827712ee2c1c4bf8e9912f22f7432582930d1a285c4ed808f00be284c3dd80c301d21b9c5138e4f1b3a143c2ae8d890f0e15247e9496d948609dc3c88977160e25e462a8dc3144625b411a899f06fa49a41948e29143e08041f0836a933f370c511827707da267c50f83e1067a38b41b5499f86b2291c32783f907ee25b411a8a4304ee1e444bb8b0712fe3a644bc8c590fc628fc32582930d1a285c4ed809b0132023c4cf832b070203dc09a80c3186e0d441e583d908323e54799496d9b86288c13b8a430f2225e462a864b013a026403e807b00be01fc14282011c522e1c1f68e2d21ee08cc4b68bf706863c82716c20114861e444bc8c550c960a4c03e805f07c20cf410d8ef30f760abc3738b851c5938a632582930f0a0cac32b8771143d2e1e04c809d04ee0a14100828d1b86288c521879112ee2c1c4bc8c5918aa192c149868d142e026c1bf80f7026a030c1a98a1f07c22e1a6e1ca4304ee1e444bb8b0712f2316462a864b05261a3450b809d013602641f7833306fa0dfc11a80f7051a0a1409a82011a62287c1b48b878f761b9c5c28dc284ef290c1ac8a470c9e1e444bb8b0712f231643f18a3f0c960a4c3468a170136026403e807b00fe09dc511833307de0df41bf80f71c52286c1c390f7079a0d440618137170e1a3450b85a9144d38a64c1880912fe3a644ed808f133e47e418c823b07960f3c1e88d3d0f763e547654277872e290c1ac8a470c9e1e444c1880912fe201474c87e3147e192c149868d142e276c0478277143e0e1c1f08a1b0f760c6437387650ec2143c29b8d3d1c524ba4411823f101a01141344e2986b2291c32787e3147e0c644c1880912fe2014047899f07ee08ec210817513ae22de45b83da84ef290c3c8897918b2192c1a4832b072209dc51390751cbe3c5c3588a371c523bf2631cc63096938a6315832b06b2291c3278a430f2225e462c907512ee2c1c4bf8b530fc628fc3468a1713b6026c04c808f133e1ba43758e29103634b406180cd026e03dc1c091ab048a1c5c3f9847388e61a0278bc09f0132018496a4e5f86920e445c3c359148e290c8e28b8684ef0cac521879112f2316432582930d1a285c13b83cb259e1ef213bc359148e193c1a483910656290c3c88977160e25fc74c897918aa1f8c51f864b05261a3450b89db133e1eec373922f1e2e397c11a827724d23cbc1fc83d707b2106415c87649e2f1a342d48a169cbf192c14987bb00be193c1ac8a470fc6018432587110dce0a4c098856d0ae2113432a862b146e1cec34e8481235d353e074857493870aac36f468f81d20dc2327ca4300fe01f403d868f21ee192c149868d142e0cac3c9897918b2270c3278a270f7b16a42b8464f80fe01f403d90f71a9e28fc3c9897918b20cac325829313b6023c4cf90751e2e1ef41e58bf706a2084c1058e5f0dd2193c696905f119d3c5e195879312f2316483a86e71dfb38a472fc9db011e267c066896108aa114c5858bf71b0e0f5c8fd496197ba31544b04e29a0ea276c047899f1e6e30dc85049c380fe01f403d90f70c960a4c06189c28d1f353c51f864b05261ee41e583e114461a3c50d868d142e0e1c511809d0132))) (q (q (ReplayFast.packedGroup 6 0x4a2e06e87bc80bb0174945529980ba4a62951c05d25454aa602e92a8a52b017494a528380ba4a0a952c05d2549002e02e800aa39701748e551d180ba474260dc05d18351bee02e86fa9e8301747a04ce780ba339a610c05d1841395e02e8e56a12b017484a48e180ba2382648c05d192138fe02e8e3e9f0f01747c34ee380ba3b8a7c2c05d1f09004e02e801280230174008401580ba00527cdc05d1f353d0e02e8f429033017440c4d1380ba344a629c05d18a52c8e02e8b2296fb01745be4b7180ba2dc25bfc05d16fd012e02e804a96ef01745bb406f80ba01ba58ec05d16392c0e02e8b0296430174590531d878e0f048c7c1b3231d4c6e2a18af0a633151c2a48af6a62f084c5c282c7069d4c56242869aa627017402f8011002a004c020869aa6231bcc370530f80ba175c2e9806ea61b061c2b8530b865a2bc2984c2d904654c1e02e91d10f6e4c1616d8370a1cf017400a90e692770174305860d12754c0e2f187da902f352c40b8b169bd701746f553018a02140c2ba52ff80ba08a48d886710a024a8a97ec3fb15c14bee1fd837ea54f017495352f985ba0b6c1b951558c3e44e48aa52f780ba1ab425b84b30b5a012a976c05d16061b7a974c5910b32168c08952e580ba01bc59184cd0b914b5e02e83e507c60ec40378b2309a21732874c05d002a43a296ac527259f17445e285c9258b060474952b98b264ace05a8112a55710341e083050fbd3d1e0dd8f46a50f23145e05281847e18ac1088659126a24fc583887b113a0df41328419069d49fe3c586991ec249d618482529bbb37746cf52718e2a4b5c63f4e898bde3a22937c05d0022005412f525b8dc61b7418282aca29f0c5c8a7525380ba004c0088015122148ee36e923b0dc149461f78e7ea48720d4420523b8c8e485618182aca42701742ec85db23a23d028fdc05d25021ed28f9c05d08d2316c33686711406140c16d806ea21f1e2c0dc910ea3cf19b433a84bd0c7a012411651e58a46111426d51e3803613541574b9f8d622e7a8e9c345068624c28e2c7470fbd3bee74885450e2a3bea749c1b11d2546860dd9184a32b1a7c34a51938d461a528c8c159078d462e2418590873b0e742dc51858366172a86bcba51cfd433e29a875ea19708fc1228214a1830c5c210496f9a5a206c411886712de48ba850c0490b5d41ce2de85b5033e490a835c7370fad413e14882de9eeb150c1998f74a0730444040427f80ba09fc0254ff18202292a7f5c40306660e127ebc1c505713f362018f95919e263c3e64f8f85b20f027c4c33314ed3e0e27a84dc9f03179430f4f33952208445314f21836e1042754c5d10b9206040b14e938176058a64dc05d0fb6326c3eb4e7980ba00448c24e5d8c561952714c51b09e21502701c1bf1e1137e60e68cf51a49370e0698d769b4b07440e98183009204ea415c32b0a8618ac8f28789119e365423b8475113a241c1f783f707f241ec73e8079020e2d5c3f98885041620ac1a74d958a861fbc3c4847708ea381c73f4d738c1e1d043eb4d5386161d3267ec32b0202034c0e68b3d1ab20482598cb311679331625c84bb09f211b2658c2fd0519326e0db8b7698d70c2402fc05d00bd312e199926e84070d241014baf865636523a5c05d02fa01ba3a4c74901161d2a5d6c54b1fe12c7e3c29274961700947e64a43804a2c2a51fc03923a5080e3df8202947700dc8274a078f16281a51bc9c5207128ce21a8fd6945f10ec7f54a2b8a5a3e0a513c73524fd288e04b8f80943700e48c84a178c863e224eec647255523de21791a08feb0c04860475383f648ea1adc1ef242904c605d9194813f18fc8c9409d8972147425e409b80ba004c0088015123d026667e807f80ba004400a801313e501f602e8c6a80bf004c839405d80be28cc098805d0d721af435a86a31486286c51f8a3706321e4c4bf8805147608fc13282010ce6113423484a913b901ee116867280bb1d4c521805d0f2a25e45ee8a23144e01ec2d18a2b1ae638a203dc35b0ea6285c03f807d00f643dc521879512f23164195805f146604c40698ded040219c42268c9a80bb1d4c521807f00fa01ec1ad90f700be28cc04f8099097a12ec5d7844d144e1e544bc8bdd00ba121c51587f5022e3aa202ec75300be28cc5d7809f013212f422689dd00fe01f403d835b21ee290c3ca897918b2117425d832b013a026c02e91c3145e0e4c47b8137018603cc1a980170402312a47bc131021a23dc6e1878c93bb01fc03e807b06b643dc5218a270f2a25e41c88c9b250e27723a9c05f146604c43a982011cf1291e09089a7909e240a3a9c9a700fe01f403d835b21ee017c5198b1f144e1d4c195809b0132225c4518dbb06a637b41e580c3142e16b409b87b901ee1f8472e837e934f017c519807f00fa01ec1ad90f7163e289c1958927148e285c06981cd134e2f8c31088490a86178c09090cb1455291e1ad805f14662c7c513809f013216b494384bd09760e34226846f143632c451b8df9175a28ac3f085431b3633145234cb180be28cc7498a3f063201fc03e807b06b643dc195823f147609946a98873148e2c1c8ff4a239476288a517c05f14661af404e809900fa28ba4d3cc5917ba01fc03e807b06b643dc4d38dec9447017c51981311911200623485748d93100c7cf435b80be28cc6588a431002) (ReplayFast.packedGroup 6 0x1184a2f54758022149464a5473992a24caa27d457089a1034a27860b28e3181c49d801500224e0ca37d2b512c5513e206945716825134a27546d95a21c5456c4e178682385aa35c5990b221694098543395360ccca1954698e9e01faa33ca9915c6080c543546586562a0a92ed25d14cd518e8b68d9aa88b5114209546195322a1c19683a4a8bf0b7c037545d951a080c53d545b82462692a22d44527be1984a2b860b112a13243c685cf017e104422e8082a8b3503c5468db31499515e0448895286144261969108a85b50b4541545580ee2a6aa29c3cd22e951465db89b0a88b172c2e481b3112a022c20853dfa7be13249e28161289a0eec8d09451288a105aa28c40d289f2bfc9c8544d912a11040425447895241f2799cf3314ed50ae1c3836ca7bf4f7c9e281b3284b4f74a1253df9a2a50c4a15944727be1ed43e98416a48f1abc923544b80220072a24c3bb0f19511ea158d150992173c0b083bb288b020c221878c93f7005400889fb08d9510e00a942f802224caa15cd150b92104ca05c7d30f694f7605b942aa25b2b6c3c9897918aa502a264c4c92342004ca17912d27ba4f129f0d3e112ed44b626491a1002644b4a17c647286d44b6043912d002e4f14a159424a25b1324896942f0c7a19a4a2094430026057c0dd85cd112a0aac36f86a30d6a1d42a21c343060e0a940ff5441881a103c009542fa25a34543dd83b10b9d44b600d8017285e19842368d1500d644b42e4542f899250bc44a9437002606eca1b9185002550fe03b8795153150f63e387c527ea1c549fb543b86561e541a8898310125064a1d80d317fa2992a1dcbfd149150e654c8a8b22ea2932a1bc30b06061b7aa17d42f286b173c0bf87baa86729d456b8bfd15c5500e9f88201280550bea179431837606cc2e6542f802e058c2e7542d84062a52a15c17d02c550a610d81fea84f2f2c5645425895215c2a11c2770d391326264942181160224208541f94da2a4c8978a80a83b04ec09e818301e5506e82e8a86a8332a4c540911914ad505e54b8a8520ba296aa0acaa70a862ad2a09c077152950462a18ab2a81f2a342a18a8aa81b12a424a8590a8172b24a04d3f10cb2501e5419405842229baa01cac917962b6aa00cae318022aaa9ffca8915c629d456793fd84222f2a9a7c389269d4fee1c4836aa5030cac94053f98bde2aba9fbc5ef15614fd657085ef15694fce19282dea7e323ec564425784ae07fa9f7c1ff0d7a095a264c4c927d14fb62f78ab2a7d717bc55b53e98116022420b53e78c861e329f2c7e90f694f8e6cd8ab2a7c32f443e38adc8993182c9ef84c926714f7e2e693dd87621eea9edc32b17f94f6645089790f22297496d8ab6a7af0f940375203a4061c5404f891ea7ab0cf483253d395ee0df29e8c33d0dbe1bd47a19191a54e46429e7c307082d4f360d880bb02314f2e108826697772eec6cf53c9868a0f229c5c01327154f1e1f3870b0f6d156619e8558a78b47c444a85cea7874db41b853c18aea030c87553bf8baa42543da86f9183605fc0c493bda3e2173c44a8574a777366c2ad854515594ee619d885ea76f1e3419f834100814ed63c5836ea76718dc349869d0d4a094a9d8c63f0e7631d29d7c59f275203a42b884ff1bd647449d6c22506e54eae2cf92b0a75303a420e4fd79fae109a7fbc1431fed4dce2439372a74f345425b53a59d9e2ecc308860f1cf14e8e3f1935aa7432f742ad533b8c6e4cea377c05b12a61bba9cfc0e70f5e063a9cec15f01354e6e1f6912f1525336e39c8cdaa317166c8c553998ae6280c0764f3d8d624c520fec1fd1e794e5e00a84891f354e5682e8a56a62b1d1498a5393891a01029c8c01512654e3e246869c99eb33d42ae538d897e16d29c5c011002a253a18ad0db062a09aa9c4c73f0e7a39e29c3c86710354e1626c925aa7070054008801312d14e061e882b8a6ff208c4068046a6fb31349a8537b831603ba9bcc28d05160b4c19153778e821f7a9bac6430c8200f29b9c6b10d354dc63a287471cf13e6e7cd859898e331c4311536f83ee07c4144536d86820cfc4a7536b8202370a9b4c5431b794d9e3d9836d01ca314a3bac7750ede0b7a9b2c98b251a0624280806ea6c7172c2e4815909a201ba9b0c8a310c218c473f535f884231841a7535d8b3a164279fc3e31e7d4d6e689934b26ad4d662d386bf1da94d5e3db87b50bba47429aacd3d05714d4e10e8670a6a30c648a4534f84360daa9a6c7b90f6a4d2e38491d0a6931d0c5595347854e004a9a2c6b10d294d0e5ac8d30a6831d1c3ec43d387ea0f4a99fc3c70366059299ec3cb1b754cee3518098a6731eec99bc3e5266b0f8c03753338f721ed41f28c1aa6631f8c9968d13265f0f8c6f5532d8fc64a0a995c36b1c1e0dc268cc7c5187234626f9ca81154629b46f98a569e3f0b1c78f50db8586436a994c335046e47fa993c5a90ada11942b8874b056a4a2c22d893118b629fc073844d028229dc0b481631ef2395c04485c9112a191c58182a10f761b7c1e5871326522a1c3f0932715114ca638981d7143a26b49938a890e561cec5428a810c561e445e58fb707de25fc10a921f1d3221a40e5906f103d4c9e57e898f115a3ad2992c16500de06cc991c3e326430a7c1e05215877a485298fd31f0c8a191c489531f8dba1b8c182872d21d1)) (q (ReplayFast.packedGroup 6 0x27ee5d78a5c85630ac4a4693ff27c90ac6a4690a527fe0ec430588950b9e535ca23849508da27ec035806d0d621d1c7178327142e0ac2a7fc6dd060a1b8aa7ed4fd0e2a3ddc54b54fd9eee2a4a156cd0508da3454035806d0b9e43f47498f79002e16547b9861b0dc2022c15654fb8e863e72a7cc1d1247953de0438750a9eb1d0c14e86dea9e7057404054f19e0218fc7aa92010c1a1f3c8fa86df060201faa77c63f1eaa16445d986091cf24e2436f869d053a1fd2a76c63f1eaa34142368d1500da1b8c87e934724b553ae3a3824f0d3953a622694c2a9cf52dc3e254e5844a0daaa6dc33f27cd52162938894a7ff1b0ca4286a9092a12a4a468d7f089a2d1c3dd876b29b6119483e91d103120fac83f82cf25da18a4a7093ff12f70fec4bd54dba91a11b468a806b00da17242e790fd29b5538e45883a2a9c3165405a8f7ea9bf100c5fe54dd8c8e4d1c36f54db8dba1b847bc80bb0c8e0ab42ca808b0c35536632382a10dc5534e0a9815d29a601ba5adcb5b1781535e2e494cb0b9d53562e594250e9602dca69d07f010153461f78bfc9f130cac7c454cf956652dc63e54cda78a41f4a65c1b527b9530623a8580a90b5304a4294c98bc62b7456d879112ee2f447bd50a58b92429468a54c787ea2a42a60d4850d521b0ca068add15b61e544bb8bd1160e2a542018c7d24b952de1fa8a94a90b52346bf54498c1a5222a19c01102c542962e494251ebb022444a468b8b9e01aca4242b185620c34345878c87630ec485294b70882110ca1994831eba19a4a248b23082e0f8ca6253e3a7c62a927aed0a5296e50cca41844308823d741d886c528922c8c1f18417298a500c3c65449a9825122654cca9010952de7ae94b70cc219a441654b78762523627f948ca8070cf4a5b4f5d9eba1174a0154c586060bf416f5403a14a3d74a19845b280550ce22184410dc650dc57783bd0ba206eca195403876212a4a018f5d087e429422694c516460f8c3f487b6a98b52c4a61caa515664ad456d54c1881a182c00a5449a8921742a01cf5d0886110485283b11646500ca5ec2a30dc5500e85283b116461aa42528f5d087e1104226948307c652f420b830305fa500c16f54bf8a5e0052a5ec40d081e005430587370a5d52ee20b94838376520aa5cc78d068a0d0c7bf54b7868608c2a47c78b0c8e523a7aec3b10baa3d729edc01121ee026c87493db12a94b764bc92dd159152c6303859089930cf42644f5d8762429468286b51eba52c2a5ac29f126552cea1b82a30dbe1b8c26b8750a96352b468254af836e39e2a56cb2307c652ae3f49094a9531fa400554a796460f8c84a4f5d8762341435a86bd0cd21984852840d064a2c8c1f18f5d05bd5296303940ca9332ff453753df8b821b742968750a14b429420951dd9af22a32852d1dd27be19841d893e10d724292a40cc4726a14f862e087d50db942961d891dd28164f7c234940d23ba4f7c33084a9095a1a8c35e86b5290250dc1f6844d0722104479081ad027a429446093e115162994553912f14f14f8685288c1282e4f843ca8a99293229caa40c3ed0f1a3dbc1948341123e25545fe8912a817006426c940aa87f2aac5448df914bd47769ef845d23b94f864bc897717ba2c1c6cd925ca3bb477423493dea3bb52041d893df0cd21984254882d095a1a8c35e86b523ba178c1f694a527c250faa52c78d067e0d04499543b867e0d047bf51dd83760fb430387d30f1a176c84a800b23ba0f2ca5280bd01720e4492f8135287552961f681190722497ca0e943ba7b23164a1d8adaa8e3020ca38545da8ce2b74a4d945d04064ad453c54319152310ca1854a3831606341b854a1951a0404526549f86161f5aa40c3b10baa4f7c3348661076212a425684950d461af435a9480a93b519c03b949b9516503c6005499a25e2a1aa4bca8b1556080c53c548189fe20b42c88b230bb6525ca41841127ba022ca405497a9060fb40e8841101160c0c17e889505be17441e591d102823a4c92f8137065650e4a4ac3a5292722b49ec54338a5a00524bdc077286650fc4bd8a8ca9233a6c7b78080a91f0304040548d8baa11b2852c8a318861e4c54c8a73214a2b52a45c5971d2617429efc3b10baa4f7aa44c015285f004ca1754878c521a749f854859852058aa41c0890366520644a85d0a7bf0ec427f8d151a0a3adc00c93df0ba2104c00d80190fa61edca3fd1d11bf951f655092b5159951e649e8b3f17d225fca18c7911552366c55b540b8ba24f7e0c081b302c53d761dc878c977f1b7c1dc8cba89934a9c1b843b189921eec1f183e507622efc03744c9899211a4a0544c9a7be502c3309437099211347ae8a2b0d7206ec00880150bc60fb4a3894789ebb4f7ca058661286e13242268d290952125435c91851eba00f42cb94309ebb3d74008543192c6255495a8968a8174684a058410a84b50942e5540b89924f7ca1891a101160c2c5778083095212542b893dd016a172c5ca940b0c3551ee54d8a8911071e4c1968882a8633454a189445289e1724515852d1d6e01b491d544f9a2a27ec2e7544586163e7491d53df89924f7ca22944f08c6517e9e281611265513e9ef86b909924f7c334944528be513aa3cc95517a6253aa3bcb4128af51342e4544fa89e515c20b545f81160c0c17e8895192a173c04183b102b2) (q (ReplayFast.packedGroup 6 0x3b2464a85cf010602141db86e10ea21f3c3da49318d862d6c1d882ad06ca44b49018f8b1e0624c2901c9dd0b8e4fca498c3cb1dee3b2464a8955126254cc4894ec98f16171c7644ef7a40613cc99b4b5b86ca0ab41d88e710d862d6a738c3431ded2d6e7c5912d06ca0ab478183b1089a2d6c314878b07820f0c7a386db02c24c7c4aa893127fa24625adcf551f161254254912d06ca0ab478183b1089a39c49918b5a9ce3178c73885c71a2a0f0c2b8834529c23db2718c955123e0074718894ea59b0d141d9808325993e2e35a8f8a9ce3325436e89551ce2253a901c5cf076e1b8a7c5c6690cc244b41b28f55055a0ec4226846900ca3e2ca5a85c724064fce1a193f29f171834991947106863e2a991c60d068a058492b9474a25b551c1b24f8b9dc63e2c0094b5b92aa24c448c891f12261e541088b5a9e2b092c186436586ca3d54a788f03089a1b0c896436586ca4f924fdd46d0f850d961568f1502b2057ca2f8343002e3c0c1d8844d095212b424a94b12646178c3058013054a0f041e583e300de074423280f3279a2a0c09b8365155227ec55b43658f2625e45ee8364a6470d0c991954a86cb2a941b28a58aa9717242e584f302b201baaa0d46d19c553c615686611dfa517ea2f82ac9eab0ab41d895411eaa385435494f106860aac009954982be0f22a78d54129e218fc15692032a8f0ab49b1954587c61eea901c5e30d1a480aa78c3b1092a53c2901c955003a253c9018c56aa870f2ca025541855a4f140b0953d126554fe294852d0d3954f63218efcaa770a7c0ff5539868651a2a04cacf14ea4a04544540595b62a0c564940517ed09c6138830ca7c751f4a04893d17d24f8aa99c91904222fdaa34c083010a0204a344a478202291a5a8cad916a229ba9f9c2ab07913c0e15683b1067a4fcca9984ff0ad64c3c9538f03099154de7bf8f6caa6b2b7459b8adaa7e70ab41d8953309fe34149538c3502c24fcaa99cc97055951f6a3e8aaeaa63277404294b58dba53fc3a853f38cd20cf423392a709920f0461a874b054652d2156c44d055a5474a4b948d0f6a1eec3f383cb27e61b14356925f00ee54be5488a6325022a4a9f9d497291a0ab43dd83e923a213cc3a987b50f3a1b143c694d727e64ed27b8c08b1ee154b638a8e00aa57377c934552995362b5c5708fb714e9549e6f38a60aa4b535c9e288952a4702249ee552195025464530551f95a23edc5375411a8222a92a8ec2ad0fc223843da87b71a0a2c8c16c8661105952165638a6d13be2a029f9c1f313cd498e9318a668db317043ef94850e861b649f9551787de2a52a68cb072a3152962a18900a92f1ae41564c2386e20dac1c580ee8ea7173c87e8e2e855b0ab43a986a30d7a1ad4a528c232952519a611c5d5089a52a4a2a9511292e01dc5318a930e2a30043c18c22a94b0ab43a985d50d7a1a8c334844d294a534454c8ad514e62aa455b95191cbe2282a68cb230baa526c3c88977160e545c7c49503256a2a8ca688a64aa2f0f9ca8b80c312f225dc5ee8b070ac62a8ca8c8a64aa2f545c1b8551b901244baa8cc23f1b41545e19f834128de25a2918d23111f15456a88879313062024a8b951514c5545e1018a6107ea3f6aa8ac3fb1fb51d4e15687530f6a1ad43f454df95a22a54a6f8a6eaa273a4c2e55511952e080c542550f817600f2a00d0b9280154361fa8a92aa0f51b43c8897717a2539a9f5d3eb15c542e685c8aaaa9fb53f43e154ef81ce15c2032c4d700c9537e19994de80c7135c03154958bde2a32a1cca9914e62b547db8ade8ea70ab433083b10f7635fc3a995071e2a05fca774f158b96173c30588948ea70ab43dd83cb0f6a35fc33083b116023c5430686070f9e12543c694dd0dba1b7ca78832909e60a44167875323a201bc0418189030a02f4a1c549392562bcaa1cc4a9095a11a435e813724be53b41f7949307453c5658082ad0f760f2c6bf86610762172c78085c902fe13cc749806f23a253d4a1981a90f1a0ca40a084a9095a11a435e940d1e2a497c09b943907de5252a85ca731f6e2b52a84cab11b66295a7c9cf9315650bb61d482ed0749541e306808701121f7c351874caa0b00440ab94f500dd2ed65da89acaa072a341f7925ca8e3182ca3855018cc21e32a77ce2f0f1953b6a1c8a76a9ab2f2c32a86eb270f4e1c10a5447863229aa9ffc07f142e27ca156d48d27fe1ed43f4948d055a43f468a84a920fa030c044889509a21eec1e591d1092a06441d8860d29e252c42e594d502ba419438986d501024c9c3c681d7065243ac4e88a4115322b3456a8ab70c560d4444c889316a62c1c34186811ad23fc612382b1820e28fa156c2b1291a4ffc1d89447095212b424a82ad0f76119483e87b5284a0f2c8e880c327ba06243f483eb23e2181c3e782d5059e53747c48ff115322a1c4aa928b07de0d4462c93d89fe353b49458011061a1e6411a897912ee3164583835107023fc453d54eda1d624c2a27c0b500790ab6a46846d1a2a01ac2e485cf29ae3a4c2f182ad0282182c303944f0e861b843dd82910796074409b94ed15322adc5548a5d0a860fbc48254ed8f2225dc6618979115a53b4a2c465f839a197aa76c3330751511e158948d07623d54a76942509521254a7794f10c351a2e1ca89e68563523485282b1095253342368d150d15) (ReplayFast.packedGroup 6 0x182c83543a983f20ea431c86731d6e2f5c9618e87259a2c8c59583e500de134464a9530a59b18e416c94b3259a2caa961c6390d6e1dac7c7c9870dbd2f5ea5387b487532b7456d8f8f0d6a51b49f28b2307c61e444bb8bd117ae1e2c1e1816107513e3e0fc86730d6a3e3c90dc22724353e3e0fc86730d6a3e3c110921b96464f92873cfdb14dd3e3e3398eb7045a0b64a554f6b868a4b0a75bcc9704562c8a743c4d908961b7429594b496b74c3c2ba4b1b88fe112a57cc5cb0b920564266806e941f4c3c3f6c575243615b23bacaf901091b660fc86728cc3004487345658e5e283a269cf8f045912b626b872d0db90b2e19e801702c22d0407182cb0ba608ac26444a5a36e4c3a1d8c4d300290ea631d863d12650b2e2e884f5254e0ace61a83c706060aba138c63b0c7a00f20fcc0f30d5a03cc2b281f9076211341388f010baa5034a6142ad802a057c2e8427181e607e42ea86b10d5209c4156843f0bb6159422085d11d2600640b18bff286109c60fc85d51646159427f844d295a125468a8eb7297a12a42c894c283534fe466540f38aca0ec40798b1b01e61594a3981f909fe1984236940d0d8a1afc68a85d10bb62c8c00d80191d6e11340d481630112021ca5a94f083531594a3981f909fe1984079940d0d8a34545918eb7089a52f49f8878d067a5342079d4730cc234540fc84ff08da15942e8814116460ad42ed801b003212b42548eb7092a113413894b10db23a4c0b1808703520acc36394c315de2c4414882cb059a1e34194871304b654dc079834904b20a141c383a915522adc52e8a9907de366c0808e86875351f4a9b94790e26526c3ca84a512f225fc3158c8b1cba2eec4568e990cb21ba40ec916129aa0f441d440f3a8fa51e407981370eea2aa45438ab714ba1fb454c4775a9361e444bc897f1306316474c8b531012458483784a50c56322c3408d9f0eea4ad453c8a4f079a373c6f88d3b001e46623baca9d14f6514c52844a595464ad455842b388da1134a4e87e30d86002c9f14271a8e6198468a81f909fe11b42b285d10bb600642548eb7092a1134138948b02c6022415994b529850acea3986611a2a07e427f846d0aca174400c85db04e2058c04384950952522c5918eb705662c441678f6a85671b0c236801b089a4fc4159947928ba002c8e8877504021964a3e4271a8e6198468a81f909fe11b42b285d11646129475b849507620f8ca5e815f16b61b1c3a4852f002a0c741384b5ba8e6198468a81f909fe11b42b285d102be2c8c1f184a5092a0ec43618b5b0f6d480e56a8a7325022b325adc76b289a2d6a36cd4bd29851986330845d292d19a620191b88cc354cc35a86690cc207e41d88b2307c61af490186d92979480e1d881f91646159490185c52a66117435a8565076217440b0950106861f7c04280830e9954de56f8aa7282a3002a99c6b929595476a368adca9d34a9c19e8c22a95b1ad4a5681f8a97f08fc5324ef789920cf41668ef6a93b1cac57754738baa07e2966d4bd0546171426b946f236e4b341e2544d853652faa03c041007a165a901c5d128de46dc1a2944c9c630b3c371456580c607e42e085e309fe38c490186070c0a159435c86c50d5a3adca5a8add28da2b245688ccb1322376c6cf823f14dd1596901860703f2170c1d88565261e116c15691b728de0d14a9b520380c607e41d8844d24062c8c2ea87e100161edc1f182cf2a3a2c44a4e86b90d8a2acc9f88aa50a86501c56452039c62018c0fc85c309fe0ec42268b230baa480c7b8801b088651cc36286ad27be53a4a78c2b3064a504c8e882df04024fc45648aa5294a2acaa74d3f1184e53465648aa51566150ca03d40712015326a2f9246a40707e42e183b1240551ce35c8062a4070ab4a3791b7068a3db2718c6bf00c7018c9018607076207e42e18b231c6251cc5b294c8a9530c14180869ca93b182c3069341002951c60e28af2a80353444bb4b6587c62d92901d20329d2018e718844303f217042268aef00c653fc3899473002a480ca005431889a52a4a4e4f6b9ed61edaa00c60d0bc650043e194311321480e22d8e3183f20ec4156920309fe178c22694f108da540435a86a3068a0d0c718808128e153c62e1930f28de46dc1a28932a8df0d0c14f83c8a40707e41d882ad09521704226920329e21e2c1a286e312aa3dfc1518969261e51baa78c5c307925404151930f1a0907e60fc80190882110c1dac7bb0b9e43f43c683b5247151ce30286090029517e296874ea8072a9c55a8baf14b535066a08a4ea7fb0fbc548533594f2084453253218f76117c99a512d9302313c7c5ca83154a370c52c4f0382024bd25adcb5b0ee93bde95383c096b7500c1e04271853609c416f477d84a654fa1b2c51f0a5a1df2032d0fd00ca53fc00a41f9855a3bdc0fc83e32a9507e677b8b5b06ca0ab478183b10bc63eb464a85cf21fa05641da83b707c61ed43f0879b0f3a1f9c3c6953727ce07e43a48f8b0c0a004c18686c5064d3e2e1f1806f0796046423280f3095a04ec7c58a829a8b1f946a24f8b954a3d565598baf14b13bde5ad82ad07623bdca3b954b06864c8277bcfad28e60d0c6d483c096b7551c3dd8365055a0ec490183e507c61ed403787e10f3613cc64a953692630efc371436586ca3d5415683b1225a480c49887bb1dee))))) (q (q (q (ReplayFast.packedGroup 6 0x1dce37981f9220a47ec3b98dfeaabb2c8c2e085c32ab70f8c15194bd0f160f1aaacc1cd01ad555e1e68420aaab2a341968a7aaaa7050488455519eee29da016c02d0c41551e1238d9eaa63158c2ad80d51ac5455637b9154a5a70f74112833d06d512b632384ad25a6004a9c2c01b0c8a4e12969c72f29b92f3e5e78794a323086415082de80531b0c01449dd89a227722b2c64509b212b42b282aca2fb0cf48c8806ea2ab0f7418f82a3185f089416f4029805245f40148adb03f200a453983a9159a2b54969955122aa17543dd91050aea2a1c0c48c2f00de0f8c54c515580520ea456a955114e64554aa3520385462c8a8aac029075207e49699531150e2b54aa8875514e62b345548ad514822744a269203047e0cac700926908aa1c7c45088a718b2202c7c69154aa63474488287b716461dac151907f162254c2aa8c1f927d655442ea9134aaa32b3455485e327d607e416085f50be617bc5398a41141a554454c862b047e546470083331142229439088cf16a639f42a38c83173611e2aa8cf2907c60a8c7b589551ce20d0c83f83c702be4962aa7c32b10c13b8e32383431dc5553638f84770d01551e8118a98aa633dac4aa4b1b914254624bdd30f26c50b0632284d9163500a601482c12a62175437981f90f76441489a8575031201bc1f1897aaa6f011413555339b9e2932a98c6f509a214fc23285d30a0952b60498095084d0b061608b36a7af01dc54850e9802243a29cec50b0d014abe591855d0c42187c15a92aea5a71bcc268853f0bb2141294dc8eb1e7e4f5a882d1d10f753ac63b984b492274a9c19e88eb87860f040ac9506858300a43aa85e3295a0b045368aa30f2225fc4bb8983100a2f444048913152617d44e28a01146a0fec57e88eb1a32083c85549138de63ca415183e316223dac48f8647068612b494d939d078d23ae2fa8d190f8a0c4485582f302ea45241028269008a2034407905f25a62c5a160c5e30eaa0b044d489e5143229943c8897717a2244c531820307f62bf43908791130620244bc8c550c5623ac86d8f1f0cad23ae2fa85f315e620d44c1880912ee2f444bc8bdd11d6315c02b80031476035c84c49138de63ca415183e316223dac4898647068612b494d83c702be43a2475c7c50e422bcc4118b1711160c6c0ba42c18f260b04512875507f6441447585ef153a18ac2f18a3b149e168c7584a3b9302202c4bc8c55039a3ae431384e91cb923ae2fa897f16a608f431595010be62bcc47588d312f23154645898310121bb458b8e5d170a072c22b842d0d021a143e0825d084d0b064c0880b2a3625fc5a9823d0c5654044bc8c55191620145ee8a3b00aa01644b9820f05822f0413584530be617d486288230a92203402280c70ab92676322899c947725fc5a9823d0c5654044bc8c5519162f742f785f30bea315c51d8e7caa37025c0498626847b08f43908d9ea20b260c404897918aa4412a8ac23f04d1541e151806eaa0300e401b8684a95b178c1d48029158e29ac3c88977160e52b4a8c8a90a95b1bcc79482a307c62c447b589190c8e0d0c73884ad0aca0f1c0d980129e532c8c9b14dff89a2141251dcb9b147500a60148b3681e711346ff80f2911f2c5c45b888f15e50a4e1668292805329bc56883a9159227245028a3900524fc43c8897f12ee26044c1880516a62f4459f8be9101217bc55994ad1e522a92a56c5d526b644d43b780f29e5317d42f985ef1e521f143908e7d173628ec86f91059e3e25ca794c5f50be61f041fe914d18ae39f44b9820f05820b1c408826b165a0112758c977160e25fc5a9823f0d0a3ca41c14c578bea437a51dc007047211e434249518396189a2bdc5150af610dc23c402987524fc43aa8a39140a27245648ad1150629bc91582110dce1e4c0fc897918b23ac40148aa489db1bb44a68951103e03548828d2106a500a6108879312f2315432c8453245613b44bf8b53100a41044c1880912ee2f4462c80290e3e315c1ff8a3a98af208c4a686ed00aa4c5c19890c494773c7c376894d12a2208c40f802d07b2108a014c2110f2625e462a865908a625fc5a9880520821e4c4bf8b53229a1a04341897717a225e462b87c50a2a069450d8a3b219a00a2758c5d50aea1eec0618eb0a95703541ec8356a25315d42d49064875344a45719473295618e437c83a90ce62a6c100921b26862a22a55d12915b94b0e0718574a4375404a8a5129a8e64b0c89494ad0c721be4339950715aa2b7c38a921b14e62a6456f94ab15fa0fd4a8089972a362a1aa83d473295a1be431c86732586486ca3994ad0df218e433992c32252541aa8ac22b16462caaa83d4ab07965454a80c2d90df218e411191d109a2496aa78cb230f75537e57e8a8aa95b52b456d54d1866644246b4819b01562bdaa56d2c32a0e44a61d48c1b0bb6056496186f915b62fbc89489faa58751cc38183a9258652b431c86730456088c591925b165613448e854ad95b61c0c1d486b729bd4b0e38183a90d6e51cca0987030c7219cc96187b5212a0b6459154a78b522ba2a4ec0e506e5526e3188680a92f166424e8592a9173a6c48f4b5b81d62d6aa3ec1570b9539ae457899107461f141488e6aa8eb214c877510b847a442aa39c66701e551762f18c56a8a751b43e2544d87f62b8aa18d30f0b954f8ea3a8b409d0f) (ReplayFast.packedGroup 6 0x31544e28a011b0e03cc10991350aea4fdc83285cb23e2186c0c88d3b8572187a2bdc70115a627145008a3501a63cdc69d8a9326c6178c19592bd248245d46f682c321a902ce1d480290d8e514c1e987b30dce096c8498a8315b215ec2ab80b30f21033e2b8915f0ad902ce2d8897912fe26040598c5516a6313c02b8a591cba321c0e480cf085a049c22b8047102a235a2bdc62b0af545968328570a2bf41949e25093875200a436394530f661b9c12d85b1160605ac8af90930f2202ce38a862b12f225fc62a8e9916a6322c5c28e5d22c21d843af913b2a02321c63f820b04260b9429a805b103610b415c88d711be1fcc2fa845708f20334059509380520ea4363825b28a60f4c3d986e7160605ac8af862b1a3e28f44e68a090f2a25e44bf89771b0e31545a98bd11986082c0798e5d22ca15d489a906503124fd455a85cb23e2173c31a954d0c361b4c9148a971ff650f42a79092a2cb49245909576a2bf18ac54290e5143a26b43c88d8712f225fc62a8e9916a61d848378c7f057a4bac9c34d1f84b61754591870127e215ec540879512f226045ee8c59189e53b22bdca8315b21e444bc8c55191631644bf897716a62f44a808c8714b22a940698d1f1e6e43348b288db0af51ece1d480290d8e096c1e987b328a62a043c9897917ba31644c08c4f29da4f9269dc32d080e457c69d922322ea37b41619096a9db295c4e28a01146a17545918aa3056a034c68f8f370ac6433482f8455101e34b402381c9024d492651e8a09150a296c5538a970f2a034c196897915e2365c8758bdd0a920f5452185628f6700a43d993e4a02f172ca4b80bb24713b0671485410a421b72687c2a31ed51ece01494530baa1fa40ce8ec10e2a0f4c3db87951f120f2c4bb8d0f29d906762ec93370f6d05365ab8c7e81671154195862b0a861ecc62a8b850426290c3fe81070166215c868814d198e06744c887ca8f673fec80b44af88ea2d5a21bc16101090f4e1e98adb07a62b4401487e9086e0f2c1d486c728a60f4c56c946d009212bc37387b305ba3aac1f5806f16d2140464a8a832ae2283c012820b04261e544bc897f12ee260c9248bbb236a2f745a98bd11012168c01b800f012e321c559850b154a478486f44af80521fa421b83d328da1e544bb8bd115fa1ed42ec84aea3bb16a42b644afa66e2a5221bc3d315a20ea401486c707a64fc456c87e90f6e1b9ca3680490f722c8c15a879512ee26049248bbb1b0e2f4440585a3006e009455985ef2302478489c87cb07fa0ae21e9d45300520f4c56a80b195be12bc1e587e901622c848ee40b18e2a18ac5438a0d13a22a641fa832d15fa26444c788971bb621844568c7f190e10dca3083a30162078417587fb110a41c46dd51dda66e318e2ec87b4895f00a43f487b71606176c3dc43d3a8a616c41e99579079655f48ee86e716062c840c487bd2afe0ea401486c70f22012492484af18c5477601487e907a61ed2631c71500921e4c4bc897f12ee31545a98bd118c62bf42d191dcaaff28d45008a8115465434549832d0f2643ac4bc897701aa31644568bd115fa1f1c61c8c32aafb55e41e9945300522b4c315879312f2315407987e90f6a2c0c59081890aea3b02abdc4d1266d55e61e980292aef1fa43dc55718c56361a760ca851d820f3454b52498e2a25e44bf8c551d322d4c3af853118c718ac38a80f318c5315e58187ba87a7514c01485d51646176c15a957707960f8c76087931f1225e44bf897717ba316474c8b5317a22ed462b8ec10e2a1c7438d90e52ae228d450089c515462a4c3148793065a0f4c20389791b2e233c0ed92489d8328f44e68a0915a62a145538a970c561e441fa832d12f225dc4c18d97119e2f44404820b219a3b04aab557780521fa42ed8f4098af458457e89ed15262a2c6cf83fb1dfe38241238c56aaeb1c044b5831d25da1b8c2938750aae31c4c38a90e525da2a4c14883cd065a0f4a735c3f5079a0cb47354c579756315aa29c02928a62b6c3f492129e9f05647a7917ca9cf1eeca1580e51605514e01487e928a551760619306a8a7484ca36945328ba395aa29d21328da176459191d10f6e0b443ca897717a2514ca7383ed1de5484e90991faaadf26244bd543ba5f24c3a778c9c715ed15960c1818506d912b6778943a80531b0c01483a915c612b42f18acf15ae18ac3c989791302315440580f30aca17542b685a90ed736fc52f4565aade00a41d48ae30f262aac2b2957115111596256876b164617042e185650e16556aab9c0a901b155c65678a7504222b5c31589790656365aa31c5a925614b969728d2ca7732aac55c90b928c54b9682f93b916251dce37a89dc895b00a49729571095a00a497295730ee62b72ab9c5d923a255c2972c4ad00524cdc38483e507c64b945918b41129e277456e44ad895a55ba3b7c7b90ede1eeaab8c6c328a912b601484ad15b91dae64b876f250515960148adc895b1bcc2568b230aca1dac3db553b868654eaab7c02915362b5c57186c314ea5006a008798895b2d04694894f05560d0c73883c7036605647a184acaadb0d0c1e345658546159483f8f6b129d55ae32c8bd91b7555a66cb8942aacf0c0c1e1556581863622ab1c29b07814ef62ea8d13168e1ed4629881902fe4ef26cbcc5518b2365c4675561802e03baaafcdc10d19)) (q (ReplayFast.packedGroup 6 0x1d0401585d516460ad438081f905c63dbc5e18e870f2225e445683332b7a437c26c8b110ba2452e14895a2a1bf3dbc7dc801101364e0c48c92ad12c53ee6a4886d52b593a1ea4b95c1022239e25e1c713152226c44f68a93152e28845458fb924a61e440c8897912fe26045dd8bdd16a6202c12282470d02437c29a85150c3d0b8e59182b50bb6175401486d30b623a1cace8f410f220f2c4bc898318b222b44048f89285256f41d283a32b7e0d3c87581db014a05bc0c9c42108460b8c0c98bc29d0f2c8c38082b50baa00a4369802b0f623e243c9897912ee260c5ee8c59115a2024a98914b2b7a3a1a8a5c79312ee2c1c8a59496aa633e243c9897918b22ed44bf8b531d322f743898a9113da2a4c54b8a2115163ee453b8d9720de2bac83a8eff148654c2ae0c2c1007a525aaddd10509a21b72712ca7f0c562a02369c0292b6600ac36980290f22260c4048977160e25e44568c5917ba56cc7c48e25285256f4add85cb02824424adfca7f150229e49568a7aab772c8c38095baab7b0fbca1455bb8fae1f7c3d883ed1d0d50a65488a9315162a34956c62b263538967c48e249d0f0ad4a56904f14fe2a044f48a79135a29ec31585431b361bf498d8fc508a63a1a827c32d1a620f34aab820107460c3c82746d3ab6e48542e58d2916021724268910516061b3c369815302ae097c009824b285148569098029164617643d687b1044a07e483f95bb01121504956899d01020d041b8836b01b60a0c90a55bb844a1f7cadcd4c5082156de909940d0582525c7778f6f1e4200f41a080bb0f1a172c2e886cf16461ec411294c4ab6b395c59185db1e820b3c9764e25a92e389477755b38baa172ca128d290b92054c2688b0329a556c656c8fbf14dd56be04480870e9956b62e894d929e54b5629592d4ab5711fc97455a98176209c2e884f50b95100620090ecab4f482453155a5844e40da876c6310c66352c51f90ed0b01568e0a083aaa9db18e4a765505a9ba541404155a189ae2622aced59d0fb5567e23b847524a156761859583292e2ddc96a8e78a4a30ccc92852b7a56e06b40db813cab37172c0d89496a8530cfca144ffda82a3ff2accc74d0fbd3616a4b94b11d2611fc6c25597aa322b52015c6b50055565627a85d0ab272a2ca5f8f9ea723004c9c84d41954652fc6a055918b9615d40d993dcaadf18e4a1b94ed8dbe0d6c33953db96461c2c942531f89ae55ba015c02b00524f6c98f8cdb12754f6e01580290fc64f6c49d87d515b64f9618193110b822d1a9edc029263f2b6c972c7e327b548ae39c87d89eeb4fc45528ab30f223dd454a4e8786724b92015c02927ca00ac743932d278e2c8a276c013002a2462015ce8727ca1b0ca768029263e1e544bc8c5917ba315401593f10eaa2b245688a83147228144e48aa514de2acc108854324564cb45e08fc51646114c15a84ecab1f4cb4591870b07c63602015c6070055563619593c0894b170c252558b8d0a0ddc42f558981865602ac3caaf2afe2952ac0d58115653a1e01493e5263e1b0c3c8897918b25624ac38e86ab131e444bc8c5916464f1c743ca9515922a0c4ef8a6e8057514ca4b8e8700561ce4a5755879afe4d2c3b747dd8112022c39b84110fb937f600c801b089237f2a19d433002a3612ac2c3b109b9560e30381b7292d560652c957f839a3b32abec3cd065a4f02abcc40d1dc6020a98fc6f3263d5096a1295778b964f742ba54eda77a4f963f18028a63f1b0c98f53db8e561f5a032c64509b20192769c1611da63daa98fd3e500521e544bc8c59263e2c8c6bf531f80521cac83f93db0fc63a1c3eb87d90c1a4c7c2e08d7ea63f511487b80150022494c98f89df12314f6e014872b20fe0a8c58886df0dc2135ca7683ed081a103c9ed54ed9d9200aa5adc06916b551ee4bb8b070705514e30387d6a7cb00a43f19212a6c7103ca2080150022258a971c5e3257b373c4965249821a00f290ac5af096945d63e992150ba1457e30385a3280e0434a4b513d81ce1ef2849cb531d321c646cf82e50ec10ea638c8757227a2bca058c2a31a1e2c444a7402981620ea40148ae30d8e1fa456e8acf15ae18ac5088a4524262a243ca897918aa03cc84986e716061ecc6c38e5d02d6176c54d83cd28f6030c86a8575155543560668a42a127484c54487951302313c4bc8c5917ba2b3c50889d504b6424c52f8e53155617543da5093a1262aac2ea91dca1272b3c3da8ae115ae484c544879512f231645ee8c55142227545228b23033a3ebc15a8a9b20ee34c452183d3041639be3749530816717543dc87b507c2474428084f729ae15d2058c3a901622b241d4802901622b1c5658715159a1fa43ca897717a22bf454887b3033a4f92058c0b301622b6a68fcc5517ba31644b08b851a4a2bac5218b9d8f0e41d2058c0b315aa00a4a2980b087a718ac1e947b39606176c2bdcb210f710f4e5c28a430ca902ce0598ad128a602cc54083d314ae1e4c4bb8b0717a225e462c8bdd00522b4c1d486c70f66347c37392e30af62a8c5ce87c30bc64fdc2e5859b22c92e7605980290f660ea4363945307a6347c5408a570f2625e45ee8c5912ee2f445838ad30dce4b8c2bd8aa3160605ac6618a01146a1c7484987830c5a2e74558859b0ae20624abb4b9da53e39bc5ce509395021e4c4c0880b12f2) (ReplayFast.packedGroup 6 0x2c6e17195b704aa2c6c618cc311536573e548952d14c530c68118d65186254b49aac31913aa2844a949519079e0f4445288a31d32424c46093551c9d573638a85ef2345408e53a8a6b1f721c5457e862b1ffd30c66188d65959e4fe48114c318c561bac374823f2a323edc1f788a1114a229c45183d118aa2d4c40588c1186231fca808d651bce52b458b851707512c6e54b8acb0c562c6aadbc7e7278e2c8c9a6534ba6961ee2adac31926bd56ce05c80ee92fb25f493454d187de5342acdc20b0325560e0088918a9ef544457054f3890611fc26e896ea9a70c1c12c547995961c54567544b811253daa06caab15722f7c52f46178c7a185a962c7db0fae50846a94e87808202141b143278026512a08bc1170181095617185a10b2211fc24184ad292e50347b7878d12de3a1c12a944f0daa1b6c209830d064e0b4c16a8370928336744a08de6a377228cadc44ed802213b27f0c5431fc12c6e5388ffd163545c635f82e2a2d3311ca8c51299112221a7dcd16914cd3a4e2018a8a98c7175472b48258e1a318a171c2e3104a2b6a4b7c5c9258a1742412c82528e60b8c54c802b15be2b5431c86f90ce6486c54383cd22523edc539482585c62b6c1718e9300521d0c3a0866115aa2b343158a99104a484c7b792150baa2c8c3d68aa91f7207e426c82c116220ccc1f785d12b960a440a088af075520968dd82e31d2600a43a187410cc2064456a8acd0c5600ac363825b15322b7c5208a0d13a22a1c1969171156e20942ea8b2315520ad42a195cb110e1e24467885f233e257c444889d1c0e250c49a845520ee2e944b74825950e0f3419687430e8219840c887130c56290450689d10b96172490a815309a21b2c0eb806f03f20ad45e183ef230a2aa480b8a3f104a1a04229845512861fcc62c9077103546ee1718e9300521d0c3a086610e262b54566862b15321b9c0fc91bb1ede3a1c55b92150baa2c8c5548fb90a86267419988cf08de250c34052159a5253cc2e551bb8dce07e41718e9300521d0c3a0866115aa2b343158a99150e0cb48b891bb0b9605045e18aa92b960fbc4579108a3770b8c74980290e861d043308a8722e22b540158adf156e2a641e6832d159a1bac389862b0b62175455495cb0a86481c1f790b7115e23044a191090746405c06a8eff0325461618982470842367c5c488bca2e30b8c54c959b292e043c2ea8a5d1552457e1f7905c9d270b8c7498adaa1af035486a5017820e03348dd4e938052435c2e484d10b962c04694802b0d8e0b8c72b901722be2c0c3d7815712aa3a4c0be833f04360dc2749c2e30052435c58085cb15320fbc19981411a5256cc5548ad5159a18ac5208a0d150e0f3482e8a5d1d2645c28afd4d32a0a1982749c62b2b06525c8af94dd01ee3a4c373837f02d6228462a8c590caa2e1486a8350a02f0b8c54c802907de0ccc0a095b315522b54566862b0d9e1f7c8c287bb0796405c8b8d5cb22c722bc1d25121a8f20f4a86bcb230e0241fc15a85db05c600a4ad98aa915aa2b343158a9900562b7c5208a0d13a216c48b195b52242568497694f509b20a4433089552b06028490a8ab706660fbc5438543079a42dc06a91711486435a8b8c3cd07de0ccca3c8d9b0caa23e43748b07177a34b46b491710741458e591870120fe0b8c01495b315522b54566862b00562a645208a0d0c8a1f7c4aa83ed014248541998a87079a417452e915f156e150cadb90b701aa458c1e955b79552191483f83ed15322a1c82e8a5d22be2adc2a183330c56290450689d11056481c42f85ed114223e473f94a588a6366a90ac0292b661b1cadb9214a1af36eca5288991126114c5a98b071986435aae5d079156d572638782210ce5571e54b8d9d14c557166988a82ab872a2c53b8dc31499209e29384dc85c70b8c41395c2984b30943dd55c38f3225dc58395b91529570656995bdaa3229c2adccad12a3229baac4c06b09b9209e35e8826a14b2c1c7bacab3167a29626c2c1cd14b1209e01582e31b0a56bc41385cb0b92149c85294251ee9209e01582e31b0a56bc01485d50bb2176c7ba92d5104d4296a4b8e93017601ac974847f09b9361601582e300523614adc95bd0f2226046278f75214a15d4a319588ab7f2a34abf8a4cab73361401586c716460f9c11285d505c600a47ba8b230fae3bbcac187ad2b71361601582e30052361485285cb17863dd4adec5cb292e560c74990172b4f3aac3dd55a5954627c45128e7f153936162ed85d90baa0b8c01495a70116021c41395a52985209ea4b8d850b46209c08955a78bb617642ea82e30052569ca19958329861754ad2d5a51505560eac18eeeab4f175417180290112141c2088eef29861e4c54a802712ee2c1cad28a7f150228744f48a7914f6114c92855a58f2625e454a8983101231647c483cd21d656f469883cd295a108c0b98ac9140a435455255a39656172c16c952182fe01ba171c02b05c61b1c31c86f928e619cc100921b0f2a25fc402953112ee2c1c4bc8c591a625482a98ca93152e4ab653183192b4d0b8e171947322531be431c95a50ce62c8c1148b2b07d605fc2e550df89a21722369c0a503250b8e36982e30b9617240a086d509a21b2c3c681f90f76441419480bf079648e4acd879312f222b45e194292b7a0e925e1d1290ad90b8e01486d30e86))) (q (q (ReplayFast.packedGroup 6 0x26de23789b69fc32a542e68fe1181612c43348add287a26444cb8cc71012585cb0f8a512b6a58449a883cb14ce08a41c49622ac3f1734258866915ba50f44c88cc711465834b0f8a589e971ebc7a591d0ac470dccaf185caac43292cb0fc10121a1585ea0a8ab514b64fd46d94fe1981657ac2e693f1096245fca368a9515fa2644451960d15fa26447f08ab2ac2343d4528560d953a35ac527517f95722a6c52f90b9066647046b54e579cae1eec0bf83ea9caf13dc3884c0b85c6395c6608e5718161eb43d88b2309620b8c8bf822b0cde19d43c593fb06d60dc4025879f2bc6174471488950a4612ea8bfce5709621734171917f152a2b74a36866915b22b4457e8997101226446ed8a5926a2583453585a117b55836643846f2c1716842c8517f8f1e2b7454a946d22fe2a945598afd132a202c4c88ddb198e150c2f790d123023ec42c08c190a6a36cc257ca5714aa12bc6cf517f94b64fd48bf8afcabab2aaca088a9aa0f30fd457e90792b6951761fa95d8a8232ae452f8bdf1511395e25885cd05c6395ca0895f728255046a09838d19022b748b889b114422a4c54589ed15222a3453b85ef105545c6a3693f11f122bf4a0889909caf173460587ad164612c41718e5722e251741138a9528aa51b4ab4cafd29e746ec4c8545d8cde18ec2d085930b22120cb0851719f122cc403b82270cde18a48b84e578bb2173425893f122e2395c2c994f30b21395e2e684b127e216848b84c0b9cae173425882e30bb2176c60595d11836339c31487a30b4216b48b84c0b8b9a0b8c6058cd72c0e504a605cb230bb212c42e682e32ad2302ca2e8a949acb3594535545d954a4fc4a8e8ab30a862b7457e8991115221842ae832928b955a69f885cd09620b8c60591719f122cc4b0286692b6a150c467885f131e23e4a1e855d14be034c54444b185c645c413bc7e723ee1f9c5a386f30f6e2c8cadb82d50ef21cbc3c082d90f4a1e8c1c784b1051209643238276a81b1f9c84a87030f6a2c8c16c82d518ba4b162518780a2e31f9c17191f722e146169f88f89230a26c45108a93151627b45468a9b0bde0fec6ca51858f5601da8b8c7e718f656dc7c485cd166219a4adb960c9d1358149f885db1646314c18f87b70ef20f2c3898e8914f6292c54485430bde2412744d40d0f8a264444b886106a2150c0698a5096632a34a078a9b1d1229322e6c7e12c2e575417187e10f46585c2d08dd10fb60c2c1f687130f1e4b143a08411032206cc2e685d90bb62c8ca0585411e822c0c15a83cb2b5a1b5467385ad1f1257648b895b515162cc453b51719f125764ada961d1662582c5254b318a8600845989017216e295c50a89e114aa0354315918522e2082cab48efeab6b56d453d561d953a29e4527961ba232311c96d52c58fc24b14b0bd5b725ca355c17187e10f461f6c1f68f890b5a585cb06caa515060f34b068ab2ac3320943818ce6ac2f2a2c5468a7719fa2932b0ac85102953c1e7838a9cac2358444b75613863225f2b08d5a9112a137413884f70cd935c62a78d70a54b088c952560f89fe19b2b06ca591663034c5984e81847e3a046f3560b8a8607340808d6b1142229c5ee8c4f1112366c0928585089a010c6c94bdf879a0cb45ef5609a4aa2bcaa7fd4ff06b61b8ab03c38d0f49227e2d6889eac0b2a745558a792c07293c1fa911b204a31f2b00c38b200157fe15c8626abfb50843ef55fb8c7619b2afcc1f10cdd57de1c69000abeb311c6b5c3331ad557ce2378531096545a68b49350a28b011c1e79144abe3424c45255ef8b5a295aaf6c33323825462a08d41110c141e683c8990abd7172caf4c5a10262164aaf3c333119e228469a4ffb9eee3fec4c755e585b201ba7ffcfff1eed578e05b817d01dd57862d2889eabaf28fc2c05037a372297c82e8a889717140c27d878085c70b8c12a88e10baa1e6c2b885cb0ada05f40fc8b032a490956171825517161f8472b4b8b85c62e2c35982550fc24254a398b2305b240dc96255b5951a2a7482e8a5097170b8c3628b8aab3b417452a5171947e57843404b8b85c609548b887e1258a1f6c6e8830b082206cc5c585cd8fc237443da86cb0b992e2e17182550fc2575c8b88dd12b3a57743ed830b082206449628f8907da1c4c2ed8b231e820ad41e5925f1716298c79995b49717497caee8f891716507ea0f8fb998c252125c5cfb71352279450c8a6514d63ee45339017230a42dc06a95e304163bfc5c58dbaabc718ac51f8c852bc33acc4a185ed17ba430aaefc21126bd57765388a9715a62b2c5428c092b79576e6ce8a60abb3505c55355d785c609543f095b72bab484c96255d38bb22c8c8e882db0f6d095617186b904a9574684a882523a1095617186c504a956ce1e68b80a92f2a9c97e941684ab0b8c12a86bf27ae51547eec07714c63f74a9694f6937f2a4453f8acf154226fc52a4fdd80ee2a4a6ffd16d0ab52c6e3158fdc84ab0b8c3628dff05c656dc58d8a9315462b5c5638a6d0666100ca4b825515a1525e56b8a351402271455893f7287a150c4c88995115221dc663886110163f148688db30c5a18bc0838d4b101e0c6489c8045161609aa6ffc2e32b6e2b4c3628b1a986337fc8824b1b85c656dc58d8ad91862525c2d0896f0b221114291951389ba01ac2ec9512a5f30b6c97c95b306d5) (ReplayFast.packedGroup 6 0x11d43f755a5a5ea19f42c255799a5a2c4c0668350aab73f14a928b172a7303542ae55258dd6084c5c2410584fa2a641a481048a27151428950ed8f0643b2a7cc04929f150f63df943ca64b005c992540b868a502a9fbc5d527ed5476380955aa91f1914a4753bf8de635fa9d7c387275d478e3aa91e2a24301748904e3fa77e38faa29c73b28a618fc9008c790fae184403f83030dca50dc27b807d23ca1a729e9c37f0212041c9e9488fa95a223a289c0230a25162e43c858a9887024c6214f63a4ee3d8aa66c9b52b4951fe99b947e9e9f3d3c0375279812a49e2a11cb112b593a1e01d8e86a64b4c940b45327a8c64c9a2ffc4770bfd2f0e2ea8bc2a43b009490e540b8f1654e2159c33d05654fdea669036a6cb190ca11530780da4c1a8d9c33d2365090e31982428fbb1f8c3ee534f8bb64a0a77bc06d1ded4c8e2b59524a4ff006c93f526f802649ba967c607259d493e1958d68a05738fc815513d8bae44f290fc7432af1478e33b951ca3a74c8c5a05193a81634a28c8c33f269d448616e9364a1ab18dc8c94f878c8e3e1a863c63d2b9140de2ea856ca017022c8f14fe1867a474a78bc441249d017616e805c9e0b2c5c6968af304862c4a735d13b08b1372e15e82c51a8618743b24d1787e6071490f4b4b8f2225e462c8d310402260c404892b12fe2d4c62a832d079a43ac06a80cd13ea28a44dc883108e62abc2008ab288e74c5c1e9820b0dd2425c696871708e62c4a2afc093012a10a2258c6750ce2306c31d863d0bb651f449944018df2431a082c10504fa0b8c2d889d1141a290456a8aa9156e2a1c2a1832d079a12c46608b4b0c5218ac3188633159a1be4337866d040211341a78893113631645de8cc317d222fc2af892b019a1fdc42b814b08025182660c0d5216d310e0e2861d2bad30ce2f8923484871c64121868296970f341968aa9156e16c441786390df219bc3368201089a0d3c44d8be91b3520be56f83cd065a2aa455b854315aa290450689d1159a20bc06683511132224c44d8c59167e2d4c6618be9117e2e942af892b16962e14375883121312d2e109865321264262417c3cd0a8620bc44c88931136316459f8b5319862fa445f83d3174a3f1449586eb1a5a208c418c719001e1a0a417c3cd065a150c1a889390426082c86a833b0dd2448219dc3cd1a5a2c5c68b8b1308ea0cec460892b098e25243428681001e173638b8af2898f222441785810bda131a19dc475198e376c4188ba5098d041613e82e30eaa173497286f3169626c45108a9315322a2c546940f14ee2a6c3ca85ef12f225dc4c08c5517ba31645e88cc3101643442c0913908ee2edc082832f066231f41ff8a3e820b27b451089b1020a2a4431c8f16820b0cec98b8003020a425a5dbc3fd0e421f2a5a5c27d0b9a4b94379875505c616c45988bb71695302e3158af0976f2edc53d900b15112ede2d8832d079a1e544bc89771306310c62a8bdd18b222b45e888091a622edc1a890770402033460590c71866330456b4c33a0ee0f3419683f51eee2bf498d8c39295a27d46194cc19422291485c833b159d302e3148e6b15ae18ac3378ace96972a748058aaa966327445068ad515522adc5438ae327d6150c19683cd07ea3ddc4c8898f132a331c43088ad10164344318863328c244e48778bf51fe9173654a8aa5150612c43ca897717a2533c1718ab3065a4c6c56e862927e21f8cb0c44b184fa2b6a19dcfc5262e41541e9427d85c612c4605833b04fa57ac2d085930f5225bc94c8e291a2a12f213ec2e30962302c13e833a84ff2aac81b8a9a84fb16842c985910f521e8c4b7847f1c52173468a908b02560e3c098827f04fa172c59187b10f5a464416f94070db62d2a2e6c6390df220b43c680bd03e20d1a19dc2e3166233041718c0b166257ac7f085cd09621e3c19d866915262a34a078a4d0e2a17bc7828e088cd319a46b1943d15462ac49fb89910a86331ca844d638e2a2bf44c88993132e228c6ed8e99101258346e589b9145227d4557961106663bfc837862b079e0f446b188609b971c5457e89951016264466385431bb6228c38a85ef21a23ec42c08c1908ee35ac257433b952e27345048ad3154e505455a8a5b27ea2b2c31581cd1eee26444ca88a9198e21844058fc50b020ce419d86251b9611d46a588ee96633f842e68c0b09620b8c59886390df219b4337846704023b049ca889f0b5a53dc4c386df0dc61c4c29391c30976010c03b8a8d14c617bc18c8e0917a221cc1355395abaa588cb0f960521ca1c541fa9394ac472a2c546940f149a29dc2f78df8ac3f1be431c866f0402581457e8669132256d444b8cc71a625882598cfe10b9a12c41718b31113e3f767ee93d696633f842e684b1166226fa83cc32d20f12cc67c48b310cd25814a1e95b51322265c2a18861101218aca0c55d5a8ba2a5a7f0c2e318163f84af58cc12ba957ae31c86f9243619baaeac5cd14be12c457090b915562ae48b8cacf228b073452289d5153646e46b581011142229c4518bdd189e23047e281250dfa108c9a891449fc317341719455113e5752605c5cd05c6302c7f08c81071a0e2ca0948b187ea2bf445891089fc30b8c6058cc1152a302c2e684b115ba45c4a368afd1322228cafb95b89c07228c7c48a792b2635a469b80f71c05302e60595eb1fc1)) (q (ReplayFast.packedGroup 6 0x1f849098a9486773714b008a4c84ef1f845b9410580c6041413b833b04fa178c65f8a7b15722ad466589911146546453382d7035e19a265fd17100c609f4082833b197e178c6b186b92bd62b74a798cca9ac745c4031827d020a09dc19d8cbf1ee63dc42f18d651fbe408c8bf8d630716461437391450f16191c32289e701b63db28c2d5cd26a945169ef95ba9ac7150c6b1914514bd45fe56e91e31c0145c6031827d020a09dc19d8cbf22e20b5e1c4827d1ee21ae411492a504b20a1c926832306d60b5c3c591b0a2e3018c13e810504ee0cec2f18fdf1ffb150c0d78d6322e2297a7efcae119963ff44c74cbf8a86178c5448f891fbe554219dc27704fa178c305860d0fc20cec53d921315650cee65f921316e630fc19d4ee19662295219dc54315b22cc450a89e1149224b4170833a997f150c50e89e9150a43dc170833b14c22cc43d58a4a966336cc6ea8d6a86770c64a8c88a5114e228c4028b53111223045d289751a7a3b8213bc27d0bc609dcadb8a8914f655442a1833a905f1afc65f427784fa182c30687e52b6e43dc4e9873927ca2a0a082c27d0bc6018c53c810515563ddc4c895b704ee2a8445196012c1909de55583f5154e178c938864b0cd206bca5f41058fc2484c552406384ee2b540318adb0c562b343148a99065a2aa455b8543141a29044e881050bc60d242d88b31079a182c306893b0e860b8437c94dd29ea2c8c9c293bf12aa2b7c05083ef1f6e45fc45e889321c61fac6dd406384ee2aa455b854315322b5452089d1020a178c1a485b116620f34305860d12760b844178adb0e8618e437c94dd29ea4e144aa80a107de45fc4498dbb040210040318672a2ff2c1c661925524d216041228a3e905f09dc5548ab7153204142d88349166245fc2f1926b105d45fe49d87390fc62b6c66dd3e519b541e68308ace9feb055c0c74f55aa9e264219dc9911f12218213bc1050bc616c419d87830f0a09dc5008aa3138a2ac454983cd1eaa2b5ca868f7724d626444c78cc7115a43442c083a5074610e45fa90ef03d23fd27aacaa30c52182c30687e1230a026c5698f55158e4f845684f5595262f7c52b83490c9623ec3a187d907da45fa71acdd525b509de71a862b0f06178c13b8a8d15362a44a068f55152d09de71a8f710c5618a41a482771ee601dc83c8aaf15661aec915c6f908020d6c36f50799c6a0d2413b807720f218ac0d7834900ee50444df86bb272a507a13bce350c560d24a0693f127ae1b0413b5079951601dc0d796049c6b1834305862b0c5241e48c287e1245638d45488a9527c2494a915caaf15664f849c14e35a55e1f84315862924560f349a48e3527c2547c56c53498fc218ac5658fb70f5629aa957c7e1255e18ac314934927c2507e5ef8a58a7c31be43a194370fb14d265ef8a54a55f2f7c496522b802200540098e49123146163f28629281a4fc43958b470de64f843ec50798c1a182c3158629154a2a845d787430fc21be4915433b820a0cec5588aa30a862a4c2f190791ff62b5a83ccab10c1a182c04d8aa320f21f84569918515a21d0c37c863924571f649f087b4a30b2a4c5ef8a570fc20d241f7917f8f56507a83ccaa313a60fb467e961f14ad401e6938a5e9c0736cc52f4baf8022005480349d38fca48aa19dc1050bc6274c19d8a8d281e2a5c5d78e0315363d5638a8a2113620cac1fd8e091322228c663925506fa0dfc2c08247048a0ac2701c5e30fc22a3454595d5144226c44f6882a975f2a2c2f1918514990cee08289d31c060d2419d8077175e06be2d680490d8a3e6430d81b9035e3c225d7c3492822517438a9078867704144e98e030bc6182c3068baf06762ad41e687e11f6e1eac533433b8b622c9419d4e898df255ba592c7e11c910cee3f08f550f5649ac1e68543065a0fbc7db9017143226a44f290e914d60b847448b250a8645fc1e6832d06a20d3c86b820b04260cea8bfc6e91f8a2f941e94f5586921eacaee4baf820a183430589d31c06178c3f08baf212a20941e58baf0fc21ae47aa86f90c72339a5d7c7e106922ebcada938307da4d243ec4baf879a500c1968021175e45fc52a4baf879a2eba8bfc543142a278449683ef05c23a2475985810e2e241c4878c5517ba381caad96089d13150c196847708ea4f4c45088a318aa2f74460955b2925380e2f18349154e3a2455583f51eee58144c889971012380a71ac38d1c693a26b0e87e11d11401e00989629fd336ec1a8820b200d3a263d58fe914c9274e08285e30692274c5468a8b0fce45fc9578e8914994abe545918596722a328bfc60b0c1a494c66d83ed19fa587c5264e89a81a1afc13b918493a70414b1185e30692274c03b9607065a0d24a0680770fce0fbc36082771d1245fc3dc8ccb079626444cb88611012150cb0849d3a81a0414b11961f0c1a182c2f1832d079a274c9c18a5119b60fb484349d3865a1f9435f80212c4a274c59c8a5493a7150c3aa96271126226c6618be9101616047d8847713a63f1495749d38f6a2d1c37389d314dd589e1e6832d1a36277c52456258fca0f347aa8b470de61cac591831f0ef1588eb119624a81b1f9c359940d0f4558961a480770d8209dc5525623ac3e5872b03c7e70d82581ab0fc6bf0b5a3b52b0ec34907de5872b0ccaeb07a5575e27e8540abab392454855c98a9a) (q (ReplayFast.packedGroup 6 0x1c544fa8a2913721a4443b88971bb654942578a6704220c64854914d178209ac22994ab162e34b44078b13008a0cc46f644af84b61b1444f89f51372487c52840b1a696478496380b1095e29b456b85ef24d628d450089c50b1626446658ad68b170c6410885430d2222a443b8897198e42a42c5826b0b0203340698045101a203c90c8817085a1962257cad70bde018407fcb3914ad02c6963862b2696150c8f0878f00c63a942578929016217bc38a926b01fe249c7d88bb6925321e45f28c8a81ff1a4443b8c8b01fe21268ae8a1881ff228c31585430bde1c549a48eb2816318ac2a18ea513aa291453a831910922304493895f125203fc2f685f101621c64579893d0dd21bac3ab895192a22c5a49ec3190c56150c60b8e4f126a24f430e885f17d210a41a68d8881630c648d687630dce1874214842707960fb43dd8e7101622c8a07fc3191092249c108862b0a863a9493580ff0e321c5c4d98c17215254943ab8b1728e218924d9c935127e330c43d85810cfe099207fd26b063221244af82110c56150c75291ad20de1d8c75986eb0a6a11d458b8d2d101e26cc43a890712864104135907b15e603fc02249b3919e466c6904849842218ac2a18ea50d2222a443b88972152162caad826b01a63912257c62b2696150c9638ea523c21e3c25788c1124e257c03088490bde1c549358fb1176e30648b989a49093096c31585431d4a27545228a5f01a607349b185ed0be226cc38c8af3104620340238127109231545ee955a936717b40e6862b0a863a948378d1f0dd6492c1ec89b2a49707340698b17101e011c92581269a3f1d841898d1ea6c72ce452f51739b8645cc83d492992be18ac2a18ea523c6458456e85ef24d627245db44af84b618ac2a18ea50d22331c645806126c617bc86887150a86331c3158ddb174a096c7528681095e3ec44949160895f376c90f84aea6c7487c52f52c7a69647848a2936314e22b8456992c713224bf4a1e52c7842218ac51e89cd0d22228c6ed86592a9a114c9635363a28a47849a593f515a62b849b18927228a47849fa80611b7e296a9b1ca3d139a150c9b0c8a3198e4d562c0934988ee4d229a5d14523c22a745518aa126962aaa8d6d1ad182d4d2e55387150bde18ac51289b51c1226444518ddb190e55349a4c475258f0cac1fd93d2a3c31e3c03187e1033a1ecc564878f00c61f840ce87b323c22a0a523c1cd18660ae40688a471b1147863c780630fc206743d986e7228a47845594d1f839a034c68f86211092370c09381a326fd487e4548b27112e394a8f0caa527e2487c460892712be2b648f08ad0a55f0fb498151e18fc2478496385431d4a30cc95783d707b24d2415c832b2be248ba9a4c027250226a2963ce4f14dd4abe650831914dd47863f091e0a4af0c4c3b04ea5807200d401b8ea4a3c31eac92b88f911fe2e2459f90932a02322ca928a59039a478431352579a4e296290fd3f10d2222a46638ad10a8654e43f08c170caa456432b8d2715d6290c50c87ab142947860e68c330c420ae42f183d9258e1f6a0cec19d0f6945fe8bf834502c2495a8ddc40d2882103c00a958280c316b4030518589b20ab28bfc7430552487c32284d90dc945c61de86e0a29f10349b14bb78c56150c7598477124e257c4c89267176e4784411914f1a5945163c78063222f1f9c9ed92829fe3228c663925524d20dfc7f88580a1af435c1a750fba882103ca21410582120ac2031c1051532018c55b8ae327d62b5455485430bfe3ddc4c888a3198e160423a83f515aa29044e8902386664f4a12ac229254a0a2a031c10500c62a1c56a82550c5218ac5668adb169f1be490d95eb28e619ca12ac10500c62a1c5a795d104aa24ec3e78adb0c721be47ef95ba84ab04140318a87169e095481150df9646172a811d5eb15b50a2e147828b05f609627fec1cd1ad635647664fdf8b822c8c3d694fa969f04140318a8715522adc7ef85e30a862a6419988870f122fa470395971ad629cc52e838715b62d3c9098ffd06820cfc4aa8d2916461ec49d64ffda4260db43d88ffc9fbf04140318a8715522a647bd8acd15be2b545068a4113a23f7c55b4ffd86da437c8e84fdf8a860ccc443885d2b921fbc5f4888910162cfc5a984771f8a41ec89c8109020e2d5c7828d9f0dd61c645c28209147d3dee3f193c716464d2c6bf4f738c72445a6b1c5310c4d0cee454855c85af16b452a410584fa178c03185b1020a1e0c19d8a011546271451a8ab115262a04adb8ad31ac62b5c7bb8991131e26544cb88a3198e22b4405880921a2160493391390872041c6b28ac705ae29b499491f90fe60f3c40d4d658c5e48643f98d2d10aa0f3c87d4d639fbe2a0219dc1050f06018c3158d63151a29dc548827d0bc60cea6b1c1050c5609f42f180631ac63dcc8118d650d7257ac56e8f7b13220b5c8dd4d6595422abc5658ffd1ac9408e13e8a8900ee389454186b9035e4e527b9c27d0c1618347b98fdf8fc2484cae893f09ee718a47128a8321ee1f849f04d63ab6e358a7b6d3611321358ea068e248cd32cc452c410584fa178c031810515462ac454985430cd23ffc56b466995021f849098ad0820b018c0828a77151a2a2c51089b1281e09f42f195b7152e19a454d871507f61f2c4c88cc71bb643442c0847708ea32fe5ab86828cd3) (ReplayFast.packedGroup 6 0x16448be843f088a41142e485d928fe42543ce9000a30302c40a685a1230146b62ed8b2318363d328c0c6bb0f1a0d141a18f2d0f463dfc1c680f122fa18240e981130b2a10fc3368c1b0f5e1eb494b517d8b22164c22281310ba145d617f828ca2db16848a2c6c50f451ece8a2819d8f6606728a2c0b1228a1e2c32286470b423dfc0b0915d1ed63b4c1e182a90c12105a8aec7b1266e134464a51458f1a168482050bd871a1694775504186860d147bf84d920822c0c3d691c6a0830194aae8e509ecb0fec6f04e458b1652f271ec4610cd937866f087c49c4345b469241af9eca0a4a058c0b1035e388471e8ab29c4306bc7108ab29c3b08a49fd4bd78402196a5a8ce1d06f906be05895b7035d2d0e6c28b50835f1e3c03180b11c8a2f5c5a181ae9e9f2d0457c8932991b0cdc3f94b43867a0f843f087b70f723aac59195d305a23dac61141af835e2f5c72293f10f1e018c058833d07c246446468c9716861b9c75bcad715c229d48f18940991b005c2ed8b23043e308a5a1cbd7035e02c43c7806307c23914564801727e20cf464b86e71d56308c10081ef1de60fb46468f4e835f39145eb878f00c602c419e83e1168637043248447035e3adc0af815918460a4c1178ef300da0b6c1f687b7154a105c04585412082279c0618d8911f22f4456e8f4f8bde3d3a820d2990f3e1e7425d41af9c8a2f5c5a186490f1e018c05883e1067a0e249fd836d044a2c8c1598af9035e578a7a7d46d0f953ade19e82b3078e01b4034829329d11dce19e864705563adc9e8872d0026057c1e38773254d3ade39782a927a13a960e68a5e9c8b02c47108e3d8fc2484a710c78f00c602c45a186450c8e35e619e83e11af2343c79f80830102105a6bccb23192e1bfc7a74d3b8e0a3b925ebc78f00c605340584b438f1e018c72080b0927b258c3d0c5431b89053619e95d107c21e8407d814d0f5a17642ed8b231d6e308c95481611ed61e74613829b297619d20a6c3e1192e306c386870f02b245f461391b3054a2d0c20b40fb8c721be475b867303f219ba058c78f00c602c43d080fb01621e3c031940d156618e437c814d17ae1ec459182a3297a52cc2c5c5c50789053637c8b2b00ca162c99b40fb81621e3c031814d01f62a043d0878f00c62b5c69d8713281a51b431c86f90dba1b7c26882a3127934ee56b940d15a617bc9358a35140227142a18d7907f60cac4c88995132e22a444b88a3198e202c404925524d20dfc2c0926721c6041c40d8d3b04821fcc2168d9a9a7727145008d3a9367150c195925510be0d4473e86310c66388207dc78f00c602c44d980fa9a433ec430f850f25421c9268fc3d7057126cea0687a11a3e2b844d9946c9a3f1e84a0689b323c5291e8ba86e493671be431c87a10d721004336845d08ce4b3449ed33729e108368db82ae81f71e3c03180b10f4203ea091c38f0f4903ee49e8991136603ec49e8991029a02c43c78063024626446bc8a75063228444ea895f124e23046ce8763041a297c0e689dd1eb6291a106c95f06321d8c2988d9d0dce230469e86b9023616b4645844d08ce4cdc3dd8b23041a0ad430e89dd085223fe1ec82b8841b257c18c87630a6e458411f926b1b3623e447f8b89160e20146398eff25ea42f41064c8ba3ce19b433a84bd05b20b34863863b1ed600ea07dc0b10f1e018c3d080fa93bb0fdc189842681f703ec49e8991136735e45444123a81a2b849fa92fd0f9503ee3c780630162053449e89912bee096c2a187a11366034c0e689dd11f2240c5c48cc3109e227463991590246370c09380fb008e20345898633065e1a0c0ec8dec93bb349c4d9cd7914bd24f60a680b1136624f44ee8a890eaa376c4518c8b14c2549c11f878523fd322e2a18cc70bde1ae42c0846f21a203dcb10838d009216b478491890976369423380890a8127760a689b3127a02c468f89dc98e711d4a4d420d901a34b4022820d04d527762a18cc722b222a443c8ddb0ab62bac6398c8b00a214dc89d89dd12ca29d440591809a3f02c40a6893d2bee2c9c9b588a910f2331c451854314be28542f793549917192c77f900298e711d42198680936702c44d9940d15092ede3598f7293bb376c8a688a3047e4954343926907ee28fa4d9c93d0162053466388a31152150c43c940d147a2b849fa935492d3331cb0b493d81621e3c3d08062913f183440bc40f0fb50536058878f00c62a8c0a68817132224f46bc889e902f02c40a688170f1e018c551893d8e2a227e3d08aaa902f02c43c7806315461e8455588a314f2205c412d4bf0c9d205e058878f00c61e8455580610bde31cc52747a18fc212be84a8825266d0536a068aa6816345148f080b1143a27a44d68a8114f629e453f8e25150a2a242a190e50bde3acc0a6892722722eda0a6c47508ee26b450e814c816345148f0934b01622b3c56393f928f212bc4c88e08895f2abc2a18a3113824d8456341c9839218820a6ccc71bb6053486840b1a28a02c455a8ab123c22ae438a934b095e3804533458b89a227742c544af957212bc4c888170be6096c4af892711822ad4558871513ea28a444f81cb07b2189c0308a510f42347a44fcab90be617d455a8ab10e2a41bc4fa8a29137247a43b187610c3a1bac15c83fd084d205e55a8ab11c7a2ae22c5cc9512d112be55a8ab11572))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x54f42c54e5186161d3a2c5c68d0d5a2de43c6858b0776176c2e88e51088a0c22156d117055933f66688a9c972307540de4b79807e010434c458b8b92172c0af93db088a01021d8c01500264252156c0b1055a0ec42c5848f2c15162e2ec8b790c7e39642c54b798bb239143c68e5906864e4c356830887632d042e583b10b171904321909487631e341a1939328d50ab605882ad07621e2c3208643010a05845a091b716450ec61d880b1055a022c04486ad01321cf4622823527ae12142ed8b9103a22de43c685d1279a0ca41a2833d1e121dd4226858b15562ae452f8d9b020248c22c5caa515660fec5418cfd14b10ec615680b10116022435680990a421cf46228235090a162c5a083b1010a3c345bc83cb25ee11b42808c9715ba2a0c56c83fb2c2629ba1d8c08b01120ec42e453e5865629fa184c6990d260c243a742ad81620ab49efc63f27be176472c809ea7bf02c45a0809e855b0ab405893df1c8a1e34a0586ad24ff120493f53df81622d9c35693dea7c31a5412881f52a924c4a156c58b01621abc15686410c8618fc9f085d9291a150472c8041007612da9f0cb410b9251dc020803b1c5212da156c0b10d5e4f943c68e45281612049f08699049e0ab2722c5d9266e2c8c2ed8b03054639129f2c0b10d5e2d9c9ef4e8b8bde3a2a9efc78d0b92172c9ef940a96cf1e347948b670e021eea9f0cb23088a17143498b650e9d39465818e50a7bf11140af93db8d3231ac34953d78a4e148c3494b918bb24cdc5c8458b81621a8431b93df27ae03ec2c553d78d4218dc9ed8b2326aa1174a05878c8b17067437c840127ae1ec44c3858b0dc54f7e31b91ad27b74f5c2e58159183619b477e9476a7af1be4595866d08ce4cda9e8c5d102c20eec9df878ca787324c04153bf8c7618f40424c93868a324a9cac3fb06564dae11f87151bc14d8e4498dbaa6c30cac68d53558ce20b6c336534b97a255028c2c08701124612796c38d1e5902c6058814d0c0e1684a5885930fc2326a9a4d5e306e14b3665d802f0776307a925c9c9140a28e458c5113938227f45188b18a12b010401e8598829b02c40a68c7b8fce31ea77ec63d1df93f76ab383c684e3164c2c8810d08fe09c477e8f7e9f071e043bb82ff06413bd6665899510164a5a6e0c10d0b2931b67bf81131de926761e5956a85830d0c889427d81a6049a0a6c14d1f060b0413e8a9b23722b5c5708a7522d2297a13ecf83133a0b0402580b1029a09f430486050bc653f47ee8991132e228c40492c718da1c54700840325423abc23785a10b2a13e408992b31a1a005c3c689e71b821e74909499d9f0605344ce945524962b724cecf83058202c40a6827d0c1218142f194fd1322264c4ca899711463a644058809133a4b1c63686b92bd656e484a44f9897612e427c8540a12b1c5492982e1212931b6a868a6d26a2295a4cec38f1be90b067c1814d016216944ce8a9b28aa2b5c5708a752a522b741c596012a320c6411f83cb1ede1ea456788a1114a18ac62a880516a603cc3428265058211bc10094e12785267605885a51f06053413e85e329fa26444518c6d1fba0e2c3d4899d258f570454b499da9fa265c40489911bb6228c34892c70e2a3804adc8f6f13393a4e7498aa1297e49c2963d50d14da2a4c18c9015084e03dc0df8595094204f24cec7151c024a84643862b13394a86a8c8a6a9c03298c7008a9098db053413e8f8301621ae4b00942d0c0a18e437c84010f1a52d40f8822d0b8231b2925c639169d32061c58c809f07053413e85e30162168461e90bd292e09fca7e8991132e228c6ed880924963e0c4df524b829a02c42d08c3d217a09fc362827d0bc6492a7c1cf8925423e0c643846f0b2a03dc97d524ba9fa2654405924b252d4a867498a4f14f2446454552979b7e2962925c639080246b41008b2b07963e244c88997112e20241a78a7721ea292a618c62b170a1964373844d186148b635d838904a9479e7328f76a30334fc53c517d83f230c24cec46f0b2a043401e80f3133942564d889ed14c6293418c8d9d26a207340e487631eb6422e1ff82b8a0f3017c9bc4f83aa1a295c540905d152531b616c8b2a8f6717447c185ca829b1ecc058814d2abe16843d9814d016231b483c85e30c12044c2ca846f2115322ea3689fb1322376c645508b95ba27ec4c88ddb28da4fc43408ad0a0f3164c8be8131022617442e580891f05370e25c8443198931b63d9814d18da2b74564946d15a238045374c8b990a2b42636d0bd016126363dd8505266d05363d9898d029a2a924c6c5a101610ed61138674829b0ed40a687b3016231b44c6863b0c7a3dfc0b08c8b0c0a1824008878b021a03046fa86b91c9204bc6e18c95112a38a48454c6d81621ecc1da863b0c7a3dfc0b08c8b0c0a182400885e30f16053435d8f2d0f460e346e18c95245a31b26e1cb230f620a6c7b54c6d82c232543dd889507960f9433a80f50402030407b90791512297c6dd8c6d1b8541e64fd899128ca228c97d4c8b8b22164cad485230ba10ed605885a1230205341da898d871e26321dac0b10f6646040a6878d06860d1484a85e30c0a0ed42ed8c1b0bb215047bf86b908ba322a1dac78d068a0d0c7bf83290c960ed460d81590b9e11142ca80f720f251b470491e187f639821dac3b50f76133499b50959efe) (ReplayFast.packedGroup 6 0x23842ab85d50b96325c2e4946328ee552c0bd86e705b6137429385231a164cac8c593650186096c3cc8979130231546278df31cba561a9f7c40d2ac54efe3ba9239a94e175489a95811eb11fb6339820117d91dd6186923908d217543f64221811611a49df877526aa088414f834327dd2be623486a315f148e6470923915b51fb62e58b4102b21fb296ec40f02be46da91cc5d5061a2d042e581590fda51dc1a191df089a582499b87bb0f261b9c96e430d91c22b6c2ea830d0c0e38be62d85a908d2581262fd38318be24b20f6c6a31a0243540f686a30c6e4354a46933a861b23841868ada9787441475587111c5e342a186c30d0f9e175405987b50f722f0c16e8710861b17541864d0996ca3422507cb6511f90c36306860b285e0c3450783412586038c23293c502ae01bc685d10523a24c12507ca0f0c1a4fdcb08845b278a12a424980831a1648e2b08c30d0c0e15d4a319580ac1713a430f4f038d62093ca3f86430d2923f6240844a861b283c47e928b2c1611342329323278a15c405f8157095212ac037860711c21e541c98a8312f225dc54a8c55160e2acca0f830d23be1952186c6e70f761ed41e582d505b20b3c3e9906d061a0a3c11a8f031491507e9fe941eac170064305857529ae1374a74c4f71ef336b43dd48fd941e183447e8f79278923f63059609141e15b42ba85a929ae53a447e52958d8e4a52b04c06b08ca1fb2507c60d0c16283ca175605ab0215d2afcc78d16cb190432180828adf16a42b74a0f96ca181c64b87bb266e0f8c1f28465141e3d649459580abeb1ac41434b65881a181c7558b6528c63bcc14d806f2b024c026f9cdf32afe2ac25b2c40d0c1a182c5b28bc309ba4cdc64a95a701052f0e23284f71786173a5b2c01908b6283c5e18b6482bb05742e855c990ce432aaa2c63926a910de3a084d716f610da9f1c5d50e02551295dc6312b914a6e3c383a49d931f3c3e985d50c1a45fc9f182c1263e0d843c6929b1d921bfc37092bb0b9d57c61fc8af6ab03030c3ca8981189e5602584c79507de2c225b8cc1b00de1eec16c866e876f0edc5b887baabab10343ef52e1a5c21e42ad3c34300260a94a2083c0a5ff0e1c97f51679d56459a91ccc291ef348e4ad38f78a85f4c7ca1755d382ba1ecaae8c6410c860202333c66703f157362e4808b010e2254abb48fd91fa13729dec7e327795706305860d00fd56a6071955cab2b0d0c1b043598c820d6257cc6371dfa4d543c68deb15f20d145bc48e18b4e238435692eeaa27544c4b7558981720d1aac1c1cb0845559e071809eaabb0cf426483dd059a0f1aaa7c1cd14a93d862228f60aa9b0fbcafa9350aa931d14afe55418c821e32a24d1c309f14c7e305860d002923863f088e0886f182c3a084d7263e17443228436a61b07440c1930ca877004400a801ca86318e48f946d383b61b4a969c3ef24a54596a18930f22c94ac631c815302ba1becafc8346a2eb43a47db9252a0f3006400d83471ed131ae83c8c6b22e932c6a10841100fa32c26fec29d063a0c32574c5ab256203a41c5943b0b560e2c57481f90f51318e2d38c3c91c3318c0ce88e098c737f43058c62a3970e249694dfda3964d643a694490fad1f5620887d5036617446fe87b2aa7f29545488ffd155d53ce52b8ab11ffa2a4aa74c57529ae03b42249588a397472c3ec840d11c1472ea7485ab239640daa74c305061653a4a78c5d501661ee48e592650ae953a664988e0a28b169c8a24ba78d722e9a93ec73f24f952ee9eb844527b552ce26c8ea8a9631cfc37254ab808200fc0418b790d3618fc3a74dc39f3e2a5a44fc2ad1b861f8444f4dc381621ab46e14e5180be0104499d1f51265370e1568e510c1602c49f08dc300221034a4dc7e12681524e1c58eaca7c3190c1a1801328821d1c9f04dc3855a394430580b11b8618dc5bc93db1c8200545be843f0d2a523612790449b870ab4728860b0c0e178c0588dc328ff1d1c04184811ec1370e9c18015175e1e845bc8041007624b42d68dc29ca30ab4058911728fe1ab472845658aca0742a3fc0b1055a445c00887451ba1445e20691c49ca302c47288643055a004c3a280989ca30ab4058809f09172de41ac8b77238a00521acc74509161a4a156c0b1055a0d6432086430c7e39440af81bb28f1394688b8e50a8bf18dc24385a11b8616543d4812b009539467868e50a787228c69f4e5181620ab47288529090e186a728c0b106b218fc32186410f160ab4728808b010a058420b820c9ca34f0c03e8e510d354f0e9e193130d36020c1808c92a787517c18293c2a8f3021c04083450419519614983c686b3445c1ac4c2d8a5214b43494359816254f4058868d06b20ab4a32815f0376020461686ad28f130b67228c2ca8f30d64a3280b10d1a02042408308a8e72ad4a0a8580a8cb02c4156868d1e1a5192a38c6ad16ed519630d939327b5083610683c8a8bb0bfc17d8694a8870c04182869486b30ab4058808b2a7e14a429686930d5e0d62a16ca7f283f2abc96d8a54a8232ae454492db14bd50365708d9d14e9401e55590071571502e15186f70dbd0ab688b82ac9cb3058472c8b40a7f311c4589458b89ae1cf45bd42ad855a4fa42c553df853e0f1a72cd5951cb148c67ed8a749e1b1ab40584b77a7b601f45bb86948b1702c49ef82ad0162)) (q (ReplayFast.packedGroup 6 0x25dc6618db30212041c579883511a6035c674960b08b123862a1879112ee330c2c18107021236cc8ac8ae515e639f441a8b9b01ae11ec31a8ce88723153c3c395f127a50bc63038ab3007e178c0f687911302202c7d88977198625fc5a9897917ba4fc41708aa50a8621e4572907b22b22b645688ac922722e947e2820988ea04240838f05147e1bac1048d8683db2b6c09d81ed0e8e00fc303860d0bc61e444bb8983160e330c4048aa515b22acc54a854315ca41ec23780f7142e0ccc1f78f9306fa08d434e878b16ca18dc06d80c10b862f0c036891f14de08bc8eb91f884a308d4a43424f86660fbc083837d25d600220f6c40d067a309c0b095f882772b6c541803f0bc6181c3c8898110163ec44bb8cc3160e25e409d82e1154a27245028ab315a22b9483d81ed0f0a19f41be9255020e43b20f6c607156600fc552832b05e104ee56d88e10e8e00fc303860d0c16178c4f986a321aa18dc11a824f04a24f6c7c483910f2a51fc4bb8b07198607b43c68497092602e405e837d02760fbca2c49f38bc61e444c0880b1f622a945418791130620244bb8cc312f231645ee82e1139228145598ac9152a57142a18e8d15ca0f34196820b04263f146968b17125643ac57980cd27f123864f988e115b527ce306860b0d464f84a3f83451041247e3588f4491c300fc2f186070f2225dc661840d0e8e183430588e127c251fc64983010d3611bc5528ae5156523863a3840d0c0e00fca61844d11c21ac4afc81612a863f72470c78b068a0d0c0418481141e1a742e384cd06024cdc1e248498f72459c3da465f836e1f7a255c08701163c0431f8b76861b00641864437809248f2186d5d328650a9e0d9828b8596174212bc40f0fbd05fe206946e807f4ef401f417b9092287201fc17b04ae119401f82a702fe005c2ea921505150a9e01f825708ca05ec303860b0c1a05fc1a080e300221d0c153928b1efa03042e3815700de3e7416e82db1c2d0a9e98785c116b63e72145c0e30baa44148e8928b03a63fd4581417f807e095c232845b02f617548828f6f04bd00fe0bf803f002e095c234844d02f623842ea85cb242a474c9459425017e02dc597907d0b3612ac145417f82f6182c01f860d00221d0c8bf86070bc6005c12b88e10baa4a2c0bf82a71f1211a42ea844d0f2a247c4bc86e718b21eec0fc83cb05160c342558351018641f2186c983101226044058a850cbe292a145c39305160a9e5438a99156e29741f7961a8517247c37387bb07964c24145925f061a54ba0bfc63f165e02e483e849309521a4a01fc17b007e05fc21b8af882ff238412b8469007e0a9c232845b089a05ec2ea85cb02fe057c0a9808103620b8c0378b030c8e1eec7c483cb05aa0b643c681f713e641941c98571050e166caee925f2a5e542c186c79112f225dc62c8b0712720c34a8182111ad629224f9c2e30baa172c2d487bd264e164c061944921d60124a1c417f807e17542e58257054e1194234844d02f623840b1806902b244f40bf91650f761b9c2cd891f150e2a645668ad507de33ca48fc79112f225dc62a8b07061a39745588a5715022a4c080924e861b507c53f416380de4f8c0b142a788b605ec2ea8f010c7e1cec58091a116ee12549ff403f91c2181c0bd825708b627cc234860d0c1611342ea830d18be395c1c98d090ae212ac01f87cf0e8631ac3dc809b2bba0f2c8ba403f8baa11342348d090ae212ac1c9846508b60a9c0378b030f7653741e582d505b2247c01f801d01060a148ba4d0981864994a9f94f30f761b9c68442a788b611a4226856909560e4c1538a8715322b3456a895529ba0fbc3738cf3a5be4f62153cf890f2225dc58382a7270624b49698b3c854f1e444bb8b0712f2316462a8f8903a6020c153864729ba1b9437385c7031e0f2c7ac820119e6497ca97941f25c252127acc65d069e29fa72bc8e10c0e095c62f817b061a11a422d89f3089a07e425486e720fa030ca9f94f31a134b8472b4c5f8baa05ec22d89f30c1a182c30385a9227a2c0c3da81f90f9e5124a6e803a93e71834305863f0e764ffcae089f3092a342212bc5d504ad2d6e02e930495f3022426b8ea884af2be40bd8b011a5217242e584d11c523d64a318b5b258644d42ba806f01863d7462f95772b2202047808647067e087c15082e30922095c0ff84b704ea4a8c8824c5f91c2057c62f86609ebb021c8bf81629eb32be41104ec98d7a4d4a57cc60702f623842ea90371eb216a418694d709a22be45ad8b0322092be60618af91caf2a6455b8ffd14b92be63c88981189e56fcabe8a4b2afe29ea186cec9033905ee4708adb1cae11a4186817b15f2119499185d50b9617247ae8bc29e9f3a6c5bc4e57a4722be64708adb15f211a40bd9323061a23842ea85cb20fa1724ae687bd095612a444a8e57011201a40b180171e9e1e444bb839304b22c1c54a93792b713d3e57c830d0baa172444a817b2a912be618685d504411dd6351863726a90b2e29184450f6508868ee914082f70c343ba817b05962be47a78469067a4c3c2e9822b07ba4b749f782210992569c00a85671d0d3d3e186817b0eea11a457c82cb067a17242e5857502be3d3c03683dd27de0884ac24f4f8e9613dc7a78223251d37ce2ea8c1b192d05ee4708adb0eea4efc23292a708b6113419e8349061a) (ReplayFast.packedGroup 6 0x445c33b803f05c21efc5548a2513e22a2c55390d515421e542e3819512f225dc2f885ed18aa2c1c73e80791f3e21b44ab92eb04921c9c948419593e226d43c985c7032a11bc8fa8aa48b8f1b9c8518aa48277204418c9536805700fc305860d02764c7c02f801100260104015893301610826350863727b500ae306860b02764c7c30393830bc624ec2e3803f175e026c0098011008223d445d80310a8600ec3ca8d1d12f225fc4bb898117ba2d4c661880b1b3641ec57290532272187c619844d0c6a582c23b8531096e00ac00e82092006116412190488413041c23b847502122bdc3c8897f16a625e45ee85430c563f1410487191b3d171e09d85c69787017c8fa94888b8f4c7c306860b049f00440098e50827700fc12780b10276171c3f09200961b18fc357927c8b8f00fc058863f0c1a182ca3841058a8625e44bb88cf198618cc572810520f5126e54e8bdf154d093e09d849b0276093c62f8cf10c521e2c31c86450c8e020c01f85e30c0e0b8409d917f00c61e444bb8cc31302202c7d88c6513062024583897f16a63a644bc88ad18b22f7462a80a1178600e42e38ab113722ad4557913907de0ccca8c837f1ada540c122867f20de11cca6a8cdb085a1bac58645c7807200fc2f1860705c204ec8bf80631f62319405087430a8621e483d80f72272340c9098fdf2b3e178ca8483ef0666036c06081410b8e055c58187bb0dc20f2c14883a09a0741ec01c8f892b3e2b4c54083ef021233cc6b64bc3807e178c30382e1027645fc031879112ee330c4c0880b1f6231944c18809160e25fc5a9897918b23154a398ae5156226e44fa8aaf07de0ccca8c837f1ada1a0489c9503048a11cc66d8a7b1786375a678cc5f049e33c236cc6f90db21002678ccf1007e178c30382e1027645fc031879112ee330c4c0880b1f6231945838d03139a2ad456983ef08ee11d48114d03807200fc2f1860705c204ec8bf80630f2225dc661898110163ec4632898310122c1c4bf8b5312f2316462a87431a062ac44dc913907de0ccca8c8f9f06fe540c122867d08e629ec9098b4f1fbe2abcadd86e719b511ce19989b9079a36ec1a8892b1696028c23986bd155d340e01c803f0bc6181c170813b22fe018c3c88977198626044058fb118ca2c1c4bc8bdd10f2567c3c889811016178c89c8977198641ec4bc8bdd10f2260c4048b0718b21d0c17083ef06663e7c083810919e62a049098fdf2b761b9c47085350a2e46d2679c039079a438c897801f1a9a425a678c03f0bc6181c170813b22fe018c3c88977198626044058fb118ca260c4048b0712fe2d4c4bc8c5918aa51cc5728ab1137227d41f783332a323e7c1bf9139048a31ac53d9213169e2abc315868119b63f7c6eb4cdb970a397486d960b270d31ae19983ef079a36ec1a8892b21c6028c84b87eb0e2e1a02632d40f13622a4c54685810b06041c0848a3f0c660cd498d4c5f827645fc303803f049e018c17085e3153a2a9c5518bdf951627c451289b507de0ccc3cc8977160e330c7cf837f048a041c0848a3f1b16160438b854d24a1093e09d824f09371d0c3f18cda849f093c56f813b007e2aa43038ab70a8645fc54c863f0bc6126c491895b117a44e45ef8a1714e52f7e8bf8a9907de1d0c170912f13a62a1c5e1cfdf2425285e31f86b124f9274e1f78a0d13a20c6489791f91a7a2a1c1e795bb05723b2a24dccc3160e2adc2c083ef08de47d411a8f9e849f1e44127813b007e181c8bf85e312ee2c1c661849b152e51cc23791f5046a0fbc6e1449b92ee330c09d863f007e181c3a1917f05c2178c4e98307060647d4976846f02d6176c572849b142d274e4c0880b0276181c3a1917f05c2178c9008fdf13a62a3489c849b8c0e27d44dc8983101225dc583897f1d3218fc1f78f9f046a47d434a90d5155e1ac424d8af914ce45f418c8fdb0dce1d94582cd3d16030f3c15c49d3827625dc661863f0e8645fc306860b0bc62b9423791f529d608d418086df0dca1be426c878d27fe0ca41a08977160e25fc4028d6d14c63ccc907424f807e04ec8bf8a8b0c7e1d0c306860b0f2225dc5838b0108de274c1818b7725da176c1274b019c6647d24e9c03f027645fc5458607153a27c44da863f0e86178c4e994430dbe1b9c37c81951541274e09d92011fbe1d0c8bf824f92ee2c1c01f8a8b0c0e2a744f889b50c7e178c1f78f9f046a435455081950dce56ec3588a0e832b25dc66185810a9a1e0c2c3898110162c1c4bc8c550caa093cb0588d708ad04ee01f813b0e72065405889d30fca1a9c18382fd18ca1a6c24c8d02832b2b6c3038ab30f2a00fc2f1813b0eaa2a942a182e112f225dc4c08bdd1986202c572907b22b23ec46cd861f0c42582c2858539032a2c1257ccab714f6403c5334a179532503c7318a8c941f2aa45458aa114f2403c53249f396622922334c3330fdd04ee09d89f30cd22b624f9c03f0162183430586a10c6e2ddca4d466983da00fc09d889f0162181c2f18ab315922a542a189f3292619a24f9cab3152a2a0c4f98a6f17be018452c49f386320cb41e6821126be0fb4a4d42f18a86228c663886106fa2b943148cf083db00fc552413b95b6181c559813b05e2192c0f68349007e0b842f18aa50f22281451c8ad10a8625dc4c08cc31016160c572913908ee11d43c889811016))) (q (q (ReplayFast.packedGroup 6 0x34547148957214212ca367c6cf1e4d181e3a187df0fae0c0c3039436942f021ca59808288e70fbc1998bfd14ce18ac4fa8a2913720b84043808b0c8e4d1ca6e92ed0dce05ac72e8d8708aa436c23995c91035171e043808b0b8e1242255c02b062a04f43a189b30232471431f84ab060e0c0c34e92ed0dbe05ac373848705c226e44fa8ab5151a1e44358897f1306299c74c880923f20c645828e4e827b26cc50b802b027a0b8c043808b007e2a9454a8ad106661e441f78bfd12ee260c5378b0710120df41bf823501ee2f142c985c70f66168c24f8a591b0a41742138a83061e0a24114821b1852020a2e3c0190b8d04f650b89b3010e022c01591c50e8e0c1c09e8c65aa262dfe2438bc4942f046455949b3936600ac8bf808701161e544bf8b53142e39645bf8efd2b56020a5bfc40d1dde1c4c045802b22fe396488b808727e21a0423792e8942f04648bf8ab2936700ac88b917f15a119e68bf8ada860b17b431886331a96041c9b48679142d0ac65bf822700dd08ce2f89236823300ac18a811900560ac41718305046612c6043808b0e8618e437c8f4929ea4e14a8290de846700fc2bc81190562018c182802b05c61e444bc897718b22c1c54a82330402571411495b8846708cc0158f2f09610c1611981190af200fc15880630a860b842d8879112f225dc5ee8b07198621e48ac8305147a2b4c54b83331ada00140ca8580860b00fc2bc81190562018c3c889811016546c2d882e1007e15e408c8233056200ac1718063060a2f7c2a1879112ee330c8ac897917ba21e45838981136617c42f687ff1cfa23a462f80058bda0fbc928800511c1317e5ee88790a8615e4548862b1f8a50a44e384c7866a2c7c51f8453098d26ce170803f0af2046411980630a861e444bb8cc322b225e45ee8879160e26ca5efc5430f2225dc661915913062024583897f1d3225e45ee8a3515262b1c7e283ef066635ac6b6837f14ae08d4084810711c2160449985350a2e3efc3b18a6d061e01241c3828c926721e44998af2860b1e444bc8bdd10f2260c4048981101625dc6618b0718b224ec5ef83050126287469b8a20860b17b42f88f890a861e444bb8cc322b225e45ee88790af22bcca148c5f060a29fa62fc791130620244bb8b0712fe3a644bc8c5920ee34c46e59097048a35b25efc54322b215e47d889b38b02567c632493b9f12150c51a8a9315020fbc6b69255079a41dc80b88e119e61602182c3ef12750ac68bf8adb005657541828713046645fc08c82b115a22b642a1879112ee330c8ac897917ba21e44bf8b531d3231642068ef322fe0b848b08a830be217b47468a8313663bfc1eb9096942f17c43ff88d71cd64ad2158c1190466150c3c88977198625e45ee88791302202c583897f16a6103401595d5060a3bcc389917f05c2160c2c08fb115a22a0c92a8eff0561274e01587de93672c1c4d98a82846700ac11983158e722d72119c03f062a046401582e3155208cc552803f151657ac2008a7904024d0a305c79912fe25dc5a98b0718e64942119c03f1552046418a8a8b00560b8c30585ed144a27c455189b50af2021c0458791154a25dc3a18b072c1a0fbc92883331ada564c2158235092201244ab87df05fa0c0c658944505121b941c3870103e608ca4abce29274d182e18a8119007e2a8c554857905c2126c015803f25ca2a9218ac03f22fe2a920cac47508ee0e445ab858282331d1c01591c5060e021c88b813d032a0c0c3eb8ebb02320c5454c8adf12ae182c56d49578bda17c41708a0d148239f44088af30e8e0c1c86a8acd13a20c0c1f68b6501063c0c539831912ae22fc4ae842702ea18748a8872692af0c6450689d10a862f7462c8fc513be24cc54388c1067e21dc45181ff1ad60804a9b493b8a8625e44c18bdd10123f1449943158bda17c43a3830721aa0fb417085b1062a028447049338dfa1c9a470c5ed0be2150c3ca897912ee260c5ee88ad160e330c404887922b21bf4a56881d15e6208c42b814b0c1a0ccc7cf83a11ad621b469643a1879e108415b83a090db207441c879512f231645ee80591a3a430c06b81d91a611c9ea5691e9162e0f3c210460d8f2a260c404897f1d3225e45ee8a9715223f148698b171b961bac6c343158e8e0c1c86a83ed0cee0b845b280830d3a075c2378f0326d22e4c18a4367879e2c5a18ac791130620244bb8b0712fe20144bc8bdd006a150c08381010dfa52b403c8af31cfa21c4408804506ce3e7c124831521850d9ea568a9114c63f1418a8b16827b006432085c70d3904660ca802b238a0c1c1f68ebb222e0464050813d06ce11bc8fa8ada86cf471488b8a990e8e3aec56f854306061f5c17085811216243c6638e991012249c89c8adb0c7e1b7c50b87ad13a629ca09ec7470f2a25e44bb898117ba330c405887915ca3ec423791f515b21e544bb8cc315ca11bc83d81091302202c89c898310122c1c4bf8e9912f2316433b82e1152a0ccc7cf8cf311c2247c29a85172b6104662a18579238a0c0c18383ed0e8e445c043808b02322d9434e8b7708de171c2c0808321aa241c48788891e0612742508c59101226043c88a9915be2b345398b310632277c52e8427150e06fc19f813d026e0d9c0ff460b8c7e1b7c303d2ed0f5a51f22e3c4451d51065601591c506060c1c1f68ebb0e8e) (ReplayFast.packedGroup 6 0x25e45688a39140a27245798e7d11c6352c58f84c7138e041432583048c0f00fc55285430f2a25dc661823312f22b4451c8a05139200ac389871915e620d433c87df07da181c33f867b0b0a0ddc46744c797ba150c5688a39140a27249f88ac9119e271c7e284c68cf31e544bf8e9912f22f7462a85430656556c98d83050209181e3cc897917ba260c40486fd0a8625dc583837d07060cdc08080d71a3912c620f86268917458443c87610ebe1c8c8f4431182ea1c9a033c039006a019c4fa413380563aec56c813315b507b64118b13020e440a099c933066604cc188802b02323aecaa4848b03da24cc1f78795130620244bb8b0712fe3a640c88d6d06fe08d401b8b9321aa1c4c44786790962181c53344b18f2a25dc5838d6d130620244bf8e9912f22f740c884b0911f1e544c188090322223c4b7926314f525be3ca8977160e35b44c1880912fe3a644bc8bdd09631bf4258448b8c6e004400986a3091524ce0998a948cf318dc35291ad236219e42e5488f8c6e1a948d685cb02a6306c7bc8b708cf3054c60d460786323f6c11d8fbf02ea2c02188c02b1d762b641888ada8b8f17b45724311807e04cc01595491d7604641888aa5291206445028a3915662a54564854307de0ccc3ca897912fe25dc4c18bdd1d322c1c66188091f8a0df47ba86fd046a11cc25880490d620e1c9bc44b187de28144e48a6f2b623f6c11d8b0088e70ccc1f785431e761fc4499431195062a541e694050d623e243ca897918b2260c4048977160e545c54a8f752b8a555c7cf804904020c3c6954251807200d49b489f482670464099840f04a212bc3e8933a84a304cc207811908e600ac75d8ad904a200ac75d8133081e12c401f8119154a171c5648adb06920fb41cb879112f225fc4c18bdd1d3220248b090fb0a0e27245028ab314de41bc37e92910dd60c422e3cadb04a200ac75d8133081e12c401f83ed154a2acc2a18791176225e44bf897717ba3a645838cc3150608cc8ac8e8d0656501453795b106fa0f5c11d82b884a300ac75d825115b10c4644788b7062210822c6c40f288250ea128cadb1592171c1a4802b1d7604cc20784b1007e04641f68aa50f22260c404897f100a25e45ee8c55072e43ec24289c914722acc53785430dfa3f6c7e288b70dd6436c2c682510cad171e0158ebb0266103c258803f02322a945648791130620244bb8b0712f22f7462a83ed21f6141c559940514de2a0c37e925507ae0cac8548f3b249512c608c802b007e1ac49898359090a0c545828ca888e71d14a4443158c860934622413380561f7c3a28e590e263aec01f81190266057c2e58c270f662c8c21582b515b2530c5598aa515b6150c01387911a3a25e44bf897717ba3a646619161227645645418aeb01aa016c69688d71626466c22c41338e8a4e4208cc03f023202c43a3802b1ba1046608c8133156e12c43a18eef062a18e437c9436862b04640998ab709621d0c777830305fa00ac3eb847315320fbc18a803f1552021c2e3867919fe16449748e2909a234542d1860714ba4a54367905d185e2a1a33cc02b062a04cc08c8ab708e62a6419983ef0962171c1718acd007e11bc33c859301ee25bc7148d15097a010c4d98a73009229740e68d5a93672b54acb823f114a2d4c641467988e600ac0998119156e0c5456f8a9907de12c42e382e30e863bbc8c9830305fa0c1c3eb803f1552168c52e905d150e3dbc4aa86070d9e1b84268828d14e65204acb45c78e863bbc183848723e912c60998ada89570064ad54473826619e209ec637232904ce4d9802b062a04f43a184ab05c612c42398eef07da0c1c17e8c29186204cc5698acb0f220ccc5fe897912ee29c462a8b0706fe03dc5e28593093e12642d182890b8e505a099cc31005626cc09e874309560b8c25884731dde0fb418382fd18521f5c0998a170c0e18a43c586cf288a134401582e30f2225dc5838c6b0f22260c4048977160e25fc5a9897918b22f74a568cb0985f47448828c2f164532c619995191f3e0dfc07b8b93178a164c2378681051a168c38b8a6b2c4e0e545248a6113ce03f406193190ab931ae199837f01ee2f142c9828d0b4629b49be8a56826700ac3a18eef06060bf418383ed05c612c40eb864725da05ac3c68f6f065207c43c9897912ee260c62c8b07101204cc3c9897918b22ed44c1880912ee2c1c4bf8b53295a0b84a8c8f9f06fe00dc07b8bc50b2611bc635849f05122982099c1f106525214a0c837f26de0a1c07b81330b2530c601589b3062a04f43a184ab05c612c42398eef060e0bf48c987d7007e2a4c54887910c5625fc4c08b53189e30c450b86070f161b3ca228e2909a234546588bc501ee02eca27810d0b964a54ae187b1164608941b84cb195260b8c2378685047e298c1468593097a03dc08680431fde2932146c5a3093e0a341448393044a2c8c8824c319522021c045864729ba1b9c6c3878d1ede0804799936f050e01241c94c29807e0b8c5518a8b15420ccc3ca8bfd12f225dc5328c55160e0dfc07b8bc50b26168c24c849f051a0a241c985c7840208945918c3088e700ac4d98315027a04643a1803f09560b8c2588a9d156a2a345578ab10f2225e462a8c5912fe2d4c4c1880907de0ccc4bb8b0706fe0df42398a170b8e2ff4533929d0c0e1f5c3679445160b)) (q (ReplayFast.packedGroup 6 0x2f3c549449d8d963c9a1d8caa3190a2a82165c02b02320014031813305173c040db8b7e80c7001401581190266018c0db81b305162f12031c119000a3bbc015899b0e9a018c6328119000a3bbc015899b0e9a018c099848d0c822ffc07b879512ee1e3458383291ad22a52099c011076101fe794870105460f8c7b58b1100fe39c484a4063800a04640158e5900c601fe2079441002a4252031c02b02320014777899b0e9a018c0af85d105962ffc08780f7007e309c896879480c739e45be8bc4800b00ac099807f06ba04cc03f802b007e001403181190c7e3c04330919307da1cec54c803f15524b9456f849d29222a1c199863f156e150c306860a893b1274566460d879a31641a88a41141a162a305c333114222fc6b6912f046a4d14539458b97ba316486b855a895f1c64aa3449b8666302a239c1f504a50016015813300fe00141aec7412bf9094653c9119149d0016002807f151a04cc015833304a218e43ca897912ee31645838d6d046a0d741718b4f080229ec21ec2011a610d7639d90d484a30014557802b026601fc08c9383007e4b9455a879112ee2c1c1ae8ab10c560b8c4bc88ad151a0ccc54e83ef24ba10f42488b4b160a29ec90994910d9e094487e443d9a52136459185d10e02452ca11435d951a0ccc780873b0c7e464c6b682350d2a1ac4a488af884a356b45914005826600ac972807f007e04641ae87130e760b8c00286390df21004336835b089a470c22e87950dc611cc4bc897f03222f745a98d9b15463bfc2574005826600ac972835d0e7600fc03f843d04a20b8c38985b10f2225e45ee887909360ccc2a18977198608cc4c18809160e31641f78d6d295a001430582410b15182e5698bdf1275126e2a1879112ee330c1198b0712fe2d4c4c0897914422a4c54884c718e6367c3918af7066e39fa21ec03f0f2225fc5a9873b0e2626d451289f115162a8c5508edf0d0211dc305435d80fe04cc08c802b13a6464c1ae843d05c6124424d86392455126e2d8803f00fe04cc01592e5023210448f78f210f2225e45ee866710f2260c404897719862c1c4bf880504a20b8c2e8819123260fb437e94ad09363e7c002860c8ccf5594a47460d823210440c88ad317ba21e462c85b10b16075c120948b1275126e2a18a93152e2a442638fc523d22c144ab8a630086545221ec07f0266046431f843d0df248ac33394ec887b04cc1ae802b13a6046403f841123260fb431f879512ee2c1c21e8695046a49a47cf849a887b1e544c1880912ee330c583897f1d3218fc01592e50b6210f41998d6d06fe08d4083869d08de2b9435888e11e4a08ec79d842714e218743b1443d8f2a25dc583863f032216c421e91f5046a49a424dd49114ed10f62a1879512f22f745488fc5152e260c40494ad12ee330c03386fd10f225fc402846f15ca161435885ed0202041c53191e911c218348a9435d805604cc4e9811900fe10448f785d1097e06448c983ed25ca00fc4da8a2513e22a2c199835d05c61244551879912f225dc5838d6d06fe564c1238245020e126c51f85ed0afa182c5ab867b087a11347448b0486bb10440d68f210c7e0d7424ec6f92ade199c915435d8c7e00fc54583330f2a25dc583960d1ada08d434e8695093a12843588137256e283c1ae8b2e800b1e444bb8cc3098e25e45ee8879160e26043918f9f0c16091c33f800515c921b679995308e470fbc1fb8af31cfa238c62f458b97ba21e451a8a9307de2b1c5ee86fd115a150c7e294a506660dfc08387f703da215c0a583a0895f12fc4da8a2515462a2c1f783330f3225e44bb8b071f3e564c1bf8247020e126c51f85ed0afa5334318843d089a40345824473a5a6494c5d780110026026c1998543003a22ec01888f50f2225e44bb898317ba2c1c66188090dfa35ac6b6837f098e08cc12381070c1621b4239407f82660464015807f04af16343309185081e12bc12b407f82660464015858d00fe4e0c207858a8b1b1d0439187d68b1700bc3ef9383230a12be0af93f30b16020436b8c9280ff00ac099858d00fe12bc31c87d10b1739145b3407f826616343a087130b1600ac08c807f0f2225e44bf897716a6330c447840f12de026a447c02b023201fc3ed8933111e25be6398bdd10f2150c0088015002613b4263823311ea18ac7788d9e9267026c447d18502be4fcc0408f2922ba343a2c6c02b026616343ef86390df24b5c36f92031655163601582570266162c08c879112f22f744c1880912ee09443ef87d7111e1c8c01592d707da21e4661854325ca0e5c08c91bb0b1a510400880150c563f14263823311ea217c37e832b23d243dc210926f116e1eec15a8b22911f095c03f809b0e47135c57f8f290f5a0a8c370458b823200ac01f858b0e82453c5d7918502be4fcc0ce8081168245747698e448b1700ac08c803f04ae1f7c3eb8baf09ae2bfc2e887ad22e101fe780873b0c7e103c3eb807f09ae162cad08a4683db206c69687f303da041c8c64679845219d2303c1751fad171e16682ae826704cc56d430584520e1c1b54133823200ac0998ad92b1e1f747bd87e313361f543eb4133826600fc5528ab315a21e544bb8cc3060a131e23b85c6860b00fc552879512ee2c1c4bf8b5315a216c43038eff18e60c1412383f716a10c162a18977198608cc4bf8e991302) (q (ReplayFast.packedGroup 6 0x1abc3d24affa3b603a43d891d108ca15da57cd3d709b9291e240845d096d28d60378c1b1dc9186e3c5844a8c2b1854002861a942f1edc507c5030bc100a60028028940f15142a18aac93ff1a5c55b49b38bca26ca4e9c3311c5926de31b8e9c936725e44bb898117ba330c4058d9b13ee187c22689b692df2b147d089578a963712391cac50a961c8a4aac32105f20bf41e042ff927619b417f84a30eed24ee962866c926708fc5b748e18a8a2b12435c10d26ea4e4c34e47d5871a09823d9c7d507120e343d947d587120e345628aab0a8a1d9c3d147b3855a09fa3b3ca890656297c5558a1113aa07348e4943f17c6240c5ee87e70bd62274404892515c241d44ee8d432bfd0ede9098adc835f2a6c5448579079a0fbc37d40b394be07340808579148a2844adb8ae1035e02cc54d8d6b1662229c45185ed0be2313c460812513ba4d449bf40b3ab6e2b8452f81cd07c20ab42ea80b30f760edc3a383890f3e29d483e93510186230459381208e8f0cf41b692a901d60b6c03743b7855a0f842ea87bb0dfe2b720d7d5b707da46e419e8ef3184e0f84156815902c217546f994f1076e1eec2e48b0305a23dc438881af0a020dac3cf856c8e4715e47d08dc48e0f344c3b387ba88e3092443588711a9601e42a685ed08e2160237dd41114be228c4608df08def001454746d58f9e1f440de403d8b2216543078611017a00f473c8743140d199e31c86fb0ce608ac111925b09ea01ba305c5d50bd22a3a263c005098d16360cb911c898f18142438308893b178c0029534891f1bdc4ff8778876308ac3374327802a0c9a1aec6a523610a9e526936114ed0a364678ce106f90a2e3a387d684af18dc9db41198a861e544bc897718aa2f7462c8cc3262e3a347e284c704662c6201fc6af1b1900aea518c22800b00ac00287e10fb60a2c0d98257007e02c46e8873b18ee3aec44f811929061f542e88e2916e64bda145c03f000a02c40158dd10e761f8463b81192911095e01f800500561f843ed80b11ba21cec1538b7c82bb22242c2402fa032035a002c25700560ec41ae83b104ae00bc00281190056198454c803f15520a2c5e292cf021e06dc26c8a5d1dde05748af8a8685172a6414582e30cc200fc55483ef051a57ac54386cf20ba2972146ca9907de198401f8aa9051a1b3c23f8a5d02ba506a146ca9925ca0a2c2378acd136629cc56a862b007e0fbc171866103222b7c5548a4113a23bbc3eb81b72342464c2c98b230bb21eb43d885a320fe127c52e895504b24de40e6828d07260c3c1698341084e0dc446080c31152228c6ed855d1f3e2384340428b851619821d8c02f15b5095e01781190056095c56d431182be1eca165c7070ef5018e31b869f0d2500be0178063000a00ac18892cd05950c4696a94211ddd0b2e0178063000a00ac044803f1dfa0b2c5e2859101ee12ac2d192e9289e04c418842cb8a56148c9e88eee805f018c002802b02320b2c60f802f0b1a47ba165c063000a00ac044811905964b542088eee85970b2c0318089000a00ac241955f25d10b2e002802b00c6123c5e280f7007e0224aa482cb022604c495983118f2a2d044c08b230bb2313caae8f8a8597123c03fc5a30b21018e031802b02320014099807f05960b8c24e81b723422f142c98b23092655140158005023204cc031807f093a464c16581b7178a1b3c237803f0f2a25fc4c18b5310120c44389815d0da90c46002802b023204cc24e81b70b26018c03f919305962f14367803f0f2a25fc5a992e5093e46845918701056a11bc1f682e3032215e43df85b120fe096418883b1292218a4333860b0d021c8a333c02b02320014099849d0596018c8d08b230e0241fc12c831100fe464c0db8bc50d9e164c0d985b10f7e00fc2bc819125ca0b8c1f6846f056a127c1d89491291e030c68e85470c52425405087951302313ca2d880b12ee2c1c4bf8b530cce1c8c342950105e6546c4998d210a322bda499c00500560464099849d036e164c031807f23260b2c5e286cf007e1e544c0880b234206449728c4f28b62c8c380907f04b20c440d985b10f7e15e417183ed08de0ad424f83b12922523c0618d1d12ee2c1c33387230c5225fc5a986852a36238638b93188e47260c4048977160e00ac08c800502661274031807f05961b3c8d08b230e0217641f682e325ca2b4c52b8c6b039a0c3c21346678f0e288454b8a930e2e4c641be43b18f2a2604627945b130620244058977160e25fc5a9880507265764a0c866726f21c5c38c951b10da4a8431595010ffe2484301861f0eb6181a188c00500560464099849d036e018c03f82cb178a1b3c01f87951302313ca2d8983101225dc583897f16a64b9423783ed032228944f88a8b15462a9c55083b11852293c1998f3b0e2e28ec187831115e512760158119000a018c03f82cb05c604cc77787db093a1c8c31c8401169e19b43c686cf08ba119c0f895a3212a4ac42ed811117211c8e031802b007e0014777811900fe04cc39192cf17fe136407b810f02ba1e547c4897713022c1c6278d692b85223e1f782508e470b2c031802b007e00147778713023201fc099846f08fe1b3c0ae879512fe260c5a988090dab199c1d8415da9223dbc36a815d21291b3e08791ea8ccf182c3068e7b0c5638949fe959c8c1b0fbca0c460b9522) (ReplayFast.packedGroup 6 0x48cc68a416380260054008804100761afc9c186150412169c9ac84b927161194637890d261a33140b19456998b00540098011007639e42b5923d1db624b20b1c0110b9615c40be816298df0054009801104121afc01d80410b4e4d649c584bb0a6231bc9c14209a706004c00a801112c6150c10485ad125a343c9c580051a123eca104c013002a0044020803b0d7e331425d82090a6202c476a8fb3271631be637912a9a2b1afc00980150022010473c8b8f0b4202c42cb8ed50c31343e08081ab21a134262f28dc49a0715146ec912a993b2d1ca44498d8e0635fa0e1c4690082020404280830076070c35a8703097212dc2d3859b0b5214fc3309383125a32744c68574993b175472d41c3810a020c04081c313a718e4a44498d8f76441493241c3810a0204041846903862634035806d0e1a28d485d86730d7a1ae404d90e9045a198464b9401122126360e180850102020c23480410076150474384b70b4e1a8c01484db29121be4339898d29fd070e0428081010611a46819383003a23d445d80310baa37ac2ee8fb3056a4d5438787751d0e179435c8673013616a43308201045624b487b8c9d0f32249c4bc897f12ee18840e4861f18b22d4c66181c30a6e274c4fb82b91a5a11d41218b129a0744d42cd85dd1d0d33fe03482a325d933ce69e89dd1a3e10a2678c3891ab933862b984ff1315148627c85210975163e2c781b927b5336e61693db0372165258ac31904220fec665832b1bc626449af82370d22225c43083d707b242a41a9862d1629283e7558a0e996303442ae45138a261f0a3fcc4871bee1fe42908308995318dc8048c93a4ea1a620fec78b254e13243a583c71fba1b440fe4c6b89fe0dc4a51856b0bc10f561ea8ab898cb01740c6864509fe1104718806e98bf118c2ba805d0ce531165168005148930c655f85e91de90d9e1e88366985f17a455f4c29a3ca1b7260fce5f120d302e0a083ed18691c8e55c872314bd2ffe32195d116ca02149894be39db62a325efccd11bbe35aa5e7c641179d2f6e78d8d34979f10fc906406380c616843b64bc592462ec65e8912a975f18fc7204b7d839a2d9e2f48e6522551a9ea498a5080c7018c353833d0fce4a0c1f087b718a6528c0c094648d4f1a9c5b394932b6e2dc65b88fa1169e2df46e28a8c96fb3e845988ab90666332c5598991131e1ca4451828c96e33e845a78a5f149a293c528833319a22644178872914b12d9eadb880296a342e40028802940f0f1c1e081b324b1200e4018a0715392d3e1fd91b8934f3e7ca508382933f282c55648dd957242e41eaca5f16622a6a031c0630446447a031c6a700c60f52401ca071dcd018e22e84811d1e018a37dcdbf14a1018e31b920500c519260e68a4e8413018c399820887ab1a9c31b8f4e876b0fec1c14323934e049a08fcccb07f64f0c4c840ed8b3a45143f086c50f5257841ea80ec8223264445191fe81db03b423486c5228a4a346f587ad076903b62ce86c517b657848a287e10df603b49468573206e4e642ee8deb0186419400b8019016a02e4a708b830f1a11bc8f285e30c9254747c4832314be2a2454d81cd079a421469b40ed8d8a57842ce8bdb228a1f8437d845b08ca03b45ca8b8308de120c2f181110c3210540da811f27e223ac56e8ccb28da26444cb8ddb10122374340860c823f2e5424187e1170611bc0888619010e1d440da841508ca479422d859d1006030c08f88eba66e2d3c1e1411f9706178c5ca846f0646047a401c571291e1eb436e411f9f122e0c0da8ae115122a6c8dc811f079a2d44a478803118104462f184650fc2167483e8b670c12030c8328fad02223e241918ae115122a6c8dc83cd210a2d42191d4fd1322265c6ed880911ba0fbc306832314fe3abc54248dd952e2a446438a92864753f44c888971f124132088d041266e23ac7ee841681db16743628bdb2bc203b483e85d5224a06e495940ed8d8a57842ce8bdb08b6451437d88dd26ba125c07680690bbe262c4cf9265289e4acc043832326de177c3dd878d0c8e3aaa076c46511ba4d748f2918b0262116c3f0806f01da267c08880bd00222df43d88fdd082503b609880f70fc216747bf80ed0ae21ec43d694d916fe2e44a368baf114626445b889fa96fb462c07b87e1002e267c08880bd00221eb48db878d172219247ce8713175e228c4c88b7c975f3e2497d48dd81ee1f842ce85e303724acc08986190ae2022c3d8841711ba3e245c891e129f92e465708a89153646e49278c4716a12dfe1a193de96fb1f0c5b8cafd0c152dbe223878c96cf41f42ea910c8df71b043f3903a87ab49ec5d98ecf016a044483e86191f3214b413a937284e71ba4702411f88b61e349b68a8906522a6c2348acf089a155c2d382730d8a1ab453a8ad7042208fc3158bc1250e047c6f7893f008a228444e880f25ea0d3c1a9883501460f5406c42738b4e116c3c6936d15120ca454d8469159e1e8c3d487e723722b841e68b51118222fc44b88ad069e277c1a8820114ea030c03085710df637ac3d885df0f5a0e8c14882df04e62e7caba8adc96a30f3488c923100c2297a5a7c3452b290af6100835684cf12e425e851d0a8213ec893411f865624d449f8b0710f6227497a8267023e0d4a12ecb850ec24bac15e825d270d2d2e96d8d592afd2c1602e93569603))))) (q (q (q (ReplayFast.packedGroup 6 0x45344028101020e28fc5899157221504ce00a80110026070a02fcbdd211e233a00ec013002a0044020805f003a13b4104809b01e619843ca819912ee2c1c09a813324d209141238d3f198622ac9c58015002600440028fb311ea22ec92a8107147e27da104c6a50c6e1a6200ec0f30cc2004c00a8011026622ac9c580051f66096c47a88bb0062082400e879112f225fc4bb8c551d322c1c661820d026a0cac12f87bb0dce06642f2869713ee49a49179255020e4bac0ca84708333004c00a80110332258c0208e79172a4e0a12fc0150026004409a832b01e619841a482090f22260c404897918b2192c099803b00be0f2c984924d06a2108c14280c3072606fc00a8013002206644b18e79086d04d607986610026004400a8791130620240cc896306c200ec73c90f704be0f2c1ef892d070e03a42b2813487bf04cc6f8425fa1ee08343dd824fa4de5222106c0f30cc2004c008801511564e2c3c88977198606644b18361000a3ecc6f5820d21ee08941f38a1f06e224b42b38e691efe4e0a106c013002a00440cc89631bd603cc3308791130620244bc88ad18b204cc106824f0f5a097c827891084bf22ac9c5801500260044002819912c6177426d85df02ca37aca8e9488849f083400a8013002206644b185df1e825222106c8ab271600540098011065603cc330819912c6177c0e88deb0f22260c404897918b204cc01d8e7907961ec41f183511be2030c49681370822167c30a87da8413004c00a80110332258c455938b0c9600ec02f87e326b6344c98482091bd60b5476b420991564e2c3f18c9c8333005400880130412244419988ab271600147d980f30cc206642a2813311ea22ec018879512f225dc5ee88cd119e2c1c2ad85b90b6a18a412784331f3e12fc273809b03ca18ac7fb84ed29120ad437c925a841303cc330819911564e2c0028fb30a8a096c00a8013002222ec018839704120cac19b83351a3a1e544bc898117ba2334627855b0b7216d40b7842f163e1fdc5898855107220340a480d7008e07040cd8124841300541048fe121ee03cc330819911564e2c0028fb30a8a347406183e128564af2104c8ab27160824455938b072e03cc3308199000a3ecc2a28133002a004c00888f5117600c41ef90750f2a25e44c18c01119a233c40485b5086618cc87184e7041a55e20ccc013002a0044455938b000a3ecc2a280f30cc204cc47a88bb1a3a1e544bc897717ba2c1c2ad8199122235d41998f9f0346028c467824f0866026c2f38af6833303cc3308795130620244bb8b0712f23164455938b000a3ecc2a28d1d018600540998397128e108c21081730332097c86d8dbb21ee3f841f0893c84bf22ac9c580051f6615145ee855b119a04cc00a8013002223d445d803113a6097c696881b10a2208c8398f25085e2c7a4e9c8ab271600142f38fb2928f0e5c07986610f2a260c40488ab271600147d985451a3a030c4a389d298df145428c8e7a93a722ac9c580051f66151407986611a3a05dc3ca897912ee2c1c09980150026004447a88bb006208342f3825e928f0f2c099801507ae0afc87b8fe1084e24f6a1581cd1259097e2a28bdd0ab6233474b84e70b7a41cc052819f10aa214c3f98af3163e09041be420d9a3a05dc3ca897917ba156c4bb8b0711ea22ec01888b71a5a0cac9348faf119e07942198b128267097c9c180f30cc2004c00a8011008239e4106896319f64b8c099420d81e61984455938b25a60fb4002820d0f2a260c4048981101625e462c80150026004419588bb006241d449e841b0832188431385e319e6266c193493d91564e2c0028fb30a8a03cc33092d307da08343ca897917ba156c226855d18b200540098011065623d4018834f0b160804276893d128e274c339494798361c3c37c83e51e1524f63c586bd0ce1097e1f688ab2716001449e92d3041b43dc00a801300220834613825f02ca060464b493d87ee0fe4455938b041222ac9c580150026004419580f30cc200147d9854b11ea22ec018879512f225dc4678b07198618c431985f715e6352c08395a487bf03cc5ac8660841b0054009801121ee3f84106816500d20f7c78548ab81e619843c888ab0bc617bc099938285770eac75a82bb0529243611f87c51bc226443c292be921324243434163935617e481440f381e6058c104c24f0135058e0b18013002a0044020803b0412243427c4209921a08223a6c5e512ad082600a801300221ae448c862b0d8a43a433b80f3000a082430a8163003a1f846e88d070fb61d341f6893d128e34142b585df231e0d846f58f412a3a4c1c1e583190842244487b88bf065a40424a3c013002200540b1801d0f6a1ee48fd86e707963f5487b493d808200ec74384b50dfe251a486c0f3000a0054009801104124e0c7d985e50b5a169c49e892c81e7004c008801502c600749c5890d01361c540088013002a058c48680f30135243635694aa81e708249c1938b0bde19dc3e189910d2203cc6ed8c6e81e708249c1816300260054008804100761e0c2a1854b12c624342d384f90d722464079903698df08249c18c730bde004c008801511ea22ec3e185ff1322331c2c18cbf04124e0c0b18013002a0044020803b0c5613b435c84f90b5a36cc496424f802a093a104c5a1002a00440098f7e82c70054009801102c6) (ReplayFast.packedGroup 6 0xb420ccc36104c21f9c3f0824f067a0f843c6819904ae18dc65d8a5715ae2a8c55e946d039a17a43108925124623345e8917b18161f2a0ccc199067a00ac3c68361002e09843f0824f07c2083427680c32bc6037c1e382d1056618fc52b8ad715462af40e685450bd233d227ecca30ab90b4603682d10bc2325a276c3610056005c19e83e1206601b403485e11a150836208802b06c209843f0833d07c2385c2ce80ed082a0a4c20b83c7011602ec8ea419986c209843f0824f03322ac4106841107da106655c8fa10df630ac491420d805618dc74d4199841a066412bc02b04c20cf41f080e31c2e0db4115879f1bd615c20ccc3e1067a093c13087e100560d847d0841901420e5c12b836d2bc630d41f6819884af0f8419e824f04c21f84015820d1c3a006400b879d053e095c654420d84c21f841b08fa10056093c1f0841107da083420ccac512ae297a1b0c02b0032005c13087e1055a0d845a08c95258635e47d644118056005c19e83e1184e02dc77b9032841b3e840508397041a0666401819914a6343c54f420d8032005c19e80e31c2e40cc03682db059a5574503815b082e022c26d86e103fb29644ab8abe833326844c8898f132a331c466880b01df160489c8f81186616e42da850b029210d442a8b9b08f500ae13087e7049e0cf41f0802b192e066410681fd06da03bcaf18eab078e1b443c64363853e3e8440183631b8a297a1b1c363153e2a9c783871502c50d8e6878a5514a6296c938862b1b6e1c541bb8162853f295c1b18ad683fb09841068199113e00ac64b87e70fc20cf41f08389053e308c035806903fa1e321b1cab11a1e2a8a14fc33d07c20b6c149822f1de60f1c50381c3003607cc0d9806b1d56105c372808b09b50836106802b192e1c3c37c83e1067a066412795e316c20aca106c33d0056325c2ac86630f1906660158c9704c20f840cc8c1b0e1a03ac3a385590f3e19ac2bb4199853e00ac64b82610fce0cf41f083630b4e0664037871101d60aac819419984c2093c28084fd206e0664025820d0f3a12f21b1c261053e00ac64b87e1067a0f8477983c703660d8c1b6874724da13dc28085c9251a3dc420b4363867a0f1c3cf83278ada15c4280874a853f00ac64b86e704c21f9c3f0824f067a0f8403680690e020b4438791cb0e8e3bcc1e381c300961e743cf815f026240dc20b878d011618a45b2944909f22b245c1846f0bc6322c75b402b84c21f9c3f0824f067a0f843d68361263a00ac6f585df23961774166829f00960dac63583df0f3e10443c68089088e0d8a015c02b03de0b341ef8327055e18ec3c6432787be03bc037836d206613fc3ce95fa84c30f843dc832704c200141b0c5d505590c9e1f087b70f72140c00a833d002e0abc7a0806f236602dc98342af80d2062c819426187c21edc3dc8503002a0cf498e82d11bd601bc015818b03de40ca127c33d07c20e2c944836b06da227c07280db03860b34037824f0f6e140c3dc424f867a0f841c5836d01b60dac944889f01ca070c0f783df059a01bc3f0832706c23e842088087055e2c0c26786450dba1c4c3e1899111520cf41f0838b06da0394944889f01b6070c1b581ef059a1f842088087055e2c0c1ef864500de325c27f80890fce133c36e875104c21e6c336836110063e84061824e84c30984607829288230cf40b28fdd082e30d21efc085010602040794361867a0e2c1b680db01ca4a2444f85a506c202140408619280d0d8619e878d1f2e191408781650565070e19e83e103850c9e03087e1067a0f841c5836d01b60394944889f06d62b745818c97263a178427f81ef0526253c31d86b90cd9093e127825f953e3624556424f931e233419e83e107160db4072836b0b7205041e38fdd052607bc16682af29ce01bc27f84fb0b5a0124691420d867a0f841b5836d13d60a4c07581c3a67e3bca0ccc33d07c20e248c894e506da1d1c07180eb0dfe46cc0b2808703660abc779409b8b3a121c3568ecf00773e6427c4015867a0f843db87b91732306c38781812946088c159401387ce1eda008c8ab2716004c00a8011008200745e1809a8063582c2ad401d81e6198400e90e900764e2c3cc8977160e2f444bf8b5312f22f7400980150022010447a88bb006239e411f83fb26520e0c8ff87850f0e0cdc66581990f8a1a142f1857f03461c849c18af30b2e352c216859b0ab6258a0cccc8f0e3e145434341338f0e1e0c6f387c117f900ee73c80051f6603cc3308015002600443cb89790076152c9c1854512c601045ca403b98b200540098011026624640798661003a43a401d90f706561e5c108834f12fe25dc4028b07047e49a420c82648077315412780f30cc21e644bb8b07007603cc330801d21d2004400a80132a3224441f0833d0ab24cac0618d1d12c500ee00a8013002204cc48c801d01e619dc020803b040208bc5e0806d07ce11346c086c70a8212da099c0051f66007487480f30cc2005400980110266258c2a2879112f225fc5ee8805033208fc2ae80c303860f842ac820104ca0c6473983268387004c00a80110266258c0028fb30a8a0074079866118021134a4486f90c72068433984db00da08b20d0c6f90c7242220ccc0150022004c48880f30cc20074a0090e8826b25dc583823f12fe2d4c341878507020df40d086310d0e)) (q (ReplayFast.packedGroup 6 0x1b023bbc6c1217a227c54f83150fc22aac3f38aa7178a293c0e685e9136a28944f88d390a6e14d41fd912b023e265c07e88091be2289c21346c1913e0c543f087e700563e844018061287e2ce43608a9d1b8a293a360cfa116de1ddc1cb8b6b132222a469386c114b52ce653c8a4b1a1e29ea586c9cd14122b044158ae096130f1c1e081b3082d23fe38a923e91cf13d48f246c1a4d626444c789951152331c466880b1b362bac31a8509a2f616d493385088a7f29145088bdd0aba3164195858b1b762b3c10086bb08011426619861f029214244734315961223fc077916d0d820c5444f802b100614fc47aca7b0eef37e4528453f80561ddc5258d0f151214fc5414777913e0e5c3c7832b1672008452989e1105623d452c853f8de61cac3db87770a7e4cda415c32b2256340c935811f1322263c7e58453020e331c5d64315ac0e03be3d580ee836b2f745998b831b1103be8b680ef161223fc44f802b100606d418a8a4b14a2294c4d28a1513c249ac41588f50d8a2c32415c32b225620ac7e54b0d913e00ac525832b13c228544d28a51100606d458683ed081e1034008850714b2083452a8b7917ba2ccc2ae8b838dce3a142c54b799142241ca6093d2966731545ee9618961b227c4f08a15134a29440158a4b100606d43ed87d90a5a1c4c30a81912b5e083452a862b1d6611dc23a8b0d07962ccc9144b0d865642dc066858b12862bdc6cf43159b8a37e453d41b59502295c59c8ab081df2c2447f889f005619dc3578b01071a45b40778b0d062a1f643ed87450c2a06d4a9e94790c82120434c8fd904ea178499b8541148e2dc675587b6862b103c20680110e8a0c5479e8c770a52147c1ac93b304ea341425b4b0d8d5e1cec75e8b0d0c7e48040dd809881df227c4018397287e2dbc6658991131e265466388cd101645ec37d8bf501dd2dbe53e8df914a52d865628545287d2cd663c8b351683103c2068010966b31e459a4b0991fe227c5844b358fb64d0458fc61100212c263d5916d149e2a744018dc4944f0f648f448ff913e178c47f8a9f0bd217945558a9d0fb6453c6b98aa491ff178c44f802b144e1f5c3ed830b07da103c0088b5f0e8245b44018fbd11fe1eac52985e514a123fe08d80d31a4a23e44818bdd039a2c1c4278809124a2b64090836328b6068c2138df10c4e277415f88fe944f227c8b68fa0943f1bcc55f40e181c202024f5c32b1bd909861308af293a734a45a0808092c7332c4a7cad714ea546454d494795422e14551493d855655b2202c721080a1f1249bc63120a124b62348ec88feb12043bec45b0965163e2ca858f0b211aae3be801089e30b6c11744ed985a4f6a208c63f0e7610448fa42b3a4ee2702126c4870b31053e0dd8936810b1e2c19f834128d1020e2a584ec8103020404280830021010637987290d5601043bc831f0eee18fc36f86dd09e201bc15986930fea4d3c8f240418d561ca431f86f30dbe1b741598693049a1114020814f00da1a343fa414f8d561bcc31f87290dbe1b741598693049a289c9eb8011029e08d4571806f19fe2a6c48cc3331611053e222804100d601a40a791e50fea176c8ae85cb068a3d1a488c1530b9d23d65a88ab9200e2cd470147338e6a1ccc00842b38c7e460a14fc8030f7e3e840b3832b19962644663886128b218ac14f82b316e122ee5498d6b14ad22ae3078611090e247c0084663a9ae4f542e7466186662a322bbc2351bc1159639890dc8a2b2f445838f770afa4052280c9a1174626aa276c5f91992268223ed30f28c5106610580031e6e0d3c0bb8fb488231fd43724255870e012435e822925fe4a9412a8d01068211745bc43df81fa0fe41bf401d8c22183c00e4363806a00dc97a42d18f860bd43e342b38d5e080a130c87f1a96051c17642578d7a3222106c6390df21ed433684ff19cd073e52d87ab14e1059e5578ee1152102d68ed8677005602d43f08c630f6e1ee402585031bd64c1c2b5878d022e15046d184b4822f50843ec852d0fb502d633b802b016a045c04493dd02cd045e33b80b501d6066403680e323b615040e783df022e53940258b6f1ecd045e33b80b501c603ac0cc806d0a82073c1ef8b6f022d073e8ed801b2322087c248804b06d612d425d856b0f3a1ee20b3c677016a03ac0cc80e323b600ac045816707be4644025821f06d60c9412b85d50ad63e840e78da905bd073e33b86e70e022b2456e8c8b039e083212bc6770f721eec8f8879d0dce1c047d08ac915ba322c787820d8cee53f4a368991132638044518e990ebe56f20cccdeb00de1eec280856c82cf19dc05a80eb23b6116c23e90370ada3e846f5811729ca012c7b385311ed22b648f18add1b0a31c208bc45b253212e47b3879d0a621edc7a086e715b2478c56e8e3919c502d68ed802b06da0dc483e85710ae64a646f585df08b64c1c10f879d07be51240448167022d00ae1f0833d04c21f843f3802b002e066433b8257082202d4071820d06da40cc94c879d0f3e01b42b995a902b651240458416816b095c20883ed04c206641b0802b0fce1f84127833d07c213b4af180b51fba0acc20b8f4721910ace33b83630831095e12783e1067a3874025825706c200ac00b82610f1a32ec1598155016e306c1b68559192e1e743cf86650bc213ec25e42b3867a0f841e382b300d2) (ReplayFast.packedGroup 6 0x5767c48789110e22247038ab30f660dfc2bf8f92825b053438587e71bd60f543b4812d1aae1f643eb878105fa18541908315022d04b60a6870b1bd62c8c2518c7b025a0c541579607053d04b6251814d0de61c2c5918c7b1bd60f5402e86e70fce04b4157815d0f462acc9f8880315060bec5508e2105ad0bee42e8b3f05f64cd44a342fb910e2fa442e8b3f1a4e0bec60b95ee85f716b4524415d865225547c4412d829a1bcc3858b2318f63e846f5880307aa1da4629818b03021f9c802876d00c60c8417e82fb05f2517434d8dab0c521e2c3208bff08de030409680f702ba55542c0890f109e01dcae1415d82ba2aca1eac14d0e1637ac59184a30fce1e8c15787352c0e0c543bf85a1053f200c7d0893b053e0f523bfc14d0de61c2c6f584a30e6a0c5415787e71f12581c3df8d570efe2d4439c87810e624fc446788a1120e3e4c2f187db07da3dd23c0c7d903761f5a39cc0110c2a1ce45ba477f8efe2d7a39ac2af0fce1c263d187a50b5a0e3a24cca9b065a2a22157c7e70f4605343858deb1646128c379805d18a61c240158d6119ae12643df8d57022e2d4415784df0f160cfc1a080810e6a2f3c47e4735a7e20ca43c488871c0e2fa444495031a824eec3d9844d08de186a24cc06327e2168424c473391c22aaa24ccfa110060abc19488610f1226447038962855f528c6cc82ae868f44ac55f430d956217e455e414d8e661f9c3da87b7031a1e8c5c5806f23a24cdc16a87810ef23d5c38985a10b5a169c24c82ff000a05347e487350d320c343c681f7068d0c3611a8005002e0c341298b4f0bc609fc3e689911146269a399c7e70f6a1edc0c687a3171601bc8e8933705aa1e043bc8f570b4e373424c82ff000a05347e487330e6a5744887830c97171f9c0c6806d0bba13ec7c183151ac20faa251c7e70d661c0c25187a50f6a1edc0c682d500de13fc27d8c5d04f23e0a49dca89149629f453b8a7b0bf22cc2251c7030d661f9c3c087a30f6a1edc5c5818d00de128c16c8c5c85a724ec169866e8b1f1684356848715f614b42c74d1f867a0f842ac83c7016e05f40e14d158d6a34ea685cae1152e2b0455a85f91eed0fce1f883f3079e4e0236cc6f90c72003436c8c709927324c3494d0587ea360c8129148981f0cfc6074cf5870e5272131c3ef0632248c43988bd1f0230cc29a85370e4e203c57980450476098a679d4bd19fe149c78b4a17942e1ee25b8c3e916e12f0e53d8fbd0bde0014544482d978620b2673c0e521e500ee01d859099934a4c2dc4cc5967629a265fc4610ce532a6a8c8abc994753fc9eb8f16993b1aec6c642ff8f6a3f943db422d8c7a08b2169c2ff05a60c8264ac33f06820202647c4011549322e1f6937c98f3010c25a4c73863224ca638cc6b0f75199e00285e08017005437c91fb1732002c0c6866681bf037c04043b18e1e0ec2615c7e118471f6c3ec95af0a5a1852607c33d0682496c22080808de318e4378901e905b18e437c8b990f6a063403782d91059302e6058639113e4cdc26d8b2b0a4e0c547c74c0b8c721b8ca7f8987266e0c545954bc58d5e57825e1c6ff0f6a2da427f81a097471ae451a4345868a02020aec15d110d2e460208adc8ccb19942ba4b838b4e50c25b7c6390cda19bca7f89870e5f3c5c29386de8e5b1cb4397801096d7206c85891ec96c31c5c9ce875e9697296c55a81010a0111466a58451162d2ce619e83c6965b0ccc8e08f9e94171b7c29386e292df1b7c37284f709b51fbe7aa8cca8f6716042c285e5141514fe2348a028a432a242ab85210a7d0e6e18c81cd158a3e843108925125e2334404917b165a0e6c9a8453f96a22ae4015853e8a432a242ab875504fe1ab4a4985a1090e012ca2f85210d2514fe1ea80b31f4109fe362827f1556169c3d487ef151209fc55586c50b4e1e8c3f380ed15720e3452f8101172214fc81b907d08ca116c061906516960fb4475453f92de2ae213fc6c50fde2a242ab827f071a1ecc52f85a101a62ae45a58101169e45cc44f8fa084ff155c3f7853f01620ab4756827e8a7f155c7768b510fde3e8429f47ef8fde318c55547ef87123bb455c85570a861fbc7d0814d1d5a02ca3f7c3891dda2ae42a1802b15362ce41ea855707123bb456b8ab90a861b1402485ad245a2b3c199862b27721fbc22691be8a7f155c5b580b11dda2ae45448b610f561f9c19584f901ee160c483890f198e381c4938add06fe188420d853e89f316b402486c5283a3c2400c8da50112124427c4b618aae2d825b5c5571d5a50fc59ccead1dda00ac1ea479f8f3e1eca513c62b08a611540138ddb0a8a31fc38a8c8710c254043e181e3131e23348bd85b5015e14447e0425daa4a1bac12e49f18fc245b23bbc89f0eee17a43b38a7c8eef1ddc3b3c3891dd90c5644f802b062a1f843b38a7d1512201e2f487779bf6018481047678eee1b0444f83150fc21f9c01589f10ece289c4038ed914a5201e44f802b062a1f9c360877713e21f843b38a27100e151469289e1134a15e4665832b023e26444c78de310c223340f285b50b7210ec0cd80ab205a042a403c80711f11d9e56285450ecd289e2f185e91582294c5138afb1579289e06985e9039a27e451689bd0bea17cc38a83fb0656421c1ec83d7144e15744818bdd101224944ee95fe944f4c646f049f1a17a))) (q (q (ReplayFast.packedGroup 6 0x14562bc868906920ab428a87ab2bba2b64415c79f07c62c846f587b48f3f1ee42ef8f408a2b0cac1568ad30af21a24565862b0b5a1f8457092fd27ea36dc560907d206e1f9c061846507964cdc1a88a97112614547fd46898b5a0ab45698f2d164a29c497e8ae127ea08fca9587c6855b0ab4344477f87d2284a156c3490efe163c3cf8acb0faa0ab45708ab5158217e45538a09139a21241cb882a90932b045708ab50bf228244e68a971a160cb47e542ad8efe2b8415695f72a211f562d586370d4247ca3cfc79f0b1e1dfc55393f5019e29c41088ae1156a046c50489cd06564bf43ea83cb07b21f9c560912b1b6e047c4c8862d0c5e041c44b8b1320260d4a3f3c5ab010a175483e80e718ad1f56108909b1b751e7e2ab83490efe2b842c78ab500c24fd4a888203055a2c323c4c32b0422217c9b1477f8b1e1f843b386ab15b11d3e195821121691aae31f873b24023af43b48781081a1aac30a852516f51a26a498a848b1f1ab485780b3021b04349ba409f813e1a246e045778d5a121c63a86990e2615da27bc1bb16ed133607490908683072c312433f87f62a220d7ca4b1db629ea067c5ab0fa902ee1c68eac8167163c63a4085819e02cc59181af099a0f9c042822507124fec1b9834126f5021606780b10d5a033c09680b1099a001415680bb010a1e3431481af06921d3c55284f70a410216002878b067e02143a9c481192513363bf84cd000a09fa266c005019e0ab454a81af000a033c15694b7098f2964552905d150502ce05981af819e02c400282ad29260184a0940bb825a033c05886ad15f6517c26340b3800a033c05d80b304fe0e247768752817f2a2c5268d0f151902ce26680bb1d36001406780b10d5a517c55284f715722d4405940bb899a06bc2e785c9017e02ec3c686290bc6033c0588005055a2e3c5a78f8911ba56d46658991132e331c430880928b2150c44741af800a033c15684cd003253a426e85250a46172c05d8599169e56d40d7875389ee2a923a7cae1152e2ad452d94152bcd133606780b1099a1d3c04f80cf01621a843c490fd0b9230b430a474f825a13343a78eab28691d3e26680cf0162001415687530e9e5504040474f899a033c0588005055a1d4c9f344f79566343c52c44cd825a001406780b10f3e1d3c266808109ee1eec1568dad010a4f9a3cfc0cf1e1913de09680cf0162001427b874f0d5e1a843888eab05ba1ee43ce92f90eff033c00282ad28251d3e3a78f6117fe2be23a7c5270e9e209c0438b652975033e06785a7206d0d860c482d906d20faa067c5d5019e4c8c83e898b000a16ac56e8a9515662f7c52c40cf8baa0d840028a8315ba033c2d5856d20fa030c073877f15921e7c0768a6f04220fec1958beb217d1e7e1b085d5019e16ac2b6907d01ce1dfc56480dd089a001456e812d156617bc3cf93f113f6264434886550dce582499c479f8baa033c2d5856d278a057c83e80dd025a0014a9e809f010251dc21f8f71299213b2067c3610b4e1754067477f88d6306c99c4767871a2c02145c7db18ee0a2c20780108e9339d4312470fa66637ac38792848d8307d436093328d1b04b456c44e1879625f2253d39514d1125e24b8203047e298a24bc7151ec90c1e33b8a61151243941fd890c85130fb43ed427b86560fec9af4259941e21220ffc60f20d507de3a08743002107d635d95e103ea006c00c85a108fe16442ca81b918d907d60ff87890d760a943df916d1dda09b40fb8413060e534c1a1863d03ea333458441f783fe3bb4136916d0d76096431e81f503ee0a246a8866e84b307fc77682750d76578409685a10076120c076878901620964040827b010e0c049e486192bd10a263c48767092e03b405886bb2bc20874200828883ff07fc13dc7890ece125c076812d01621aecaf08eed0b42129c31c86f9080219b413d94ff08ce479401d44a781da02c414444978d765784076877f0402323a0ffc0ed0f121aecaf081ff0c722a9407680b100560a22152d16d0fc209fa144ca59157e2a0c2a28df90bd227c456e41ff805603b4096878901621aecaf0868d01020d0c10e81ff2a761004338866f12d60a948b68eed0b4228d423387af05121f843cf84e1092e129c3a487e7002214bc2f189fb132223864548aa514b22afc8e48a829137295c6928a808fcf05447a383c3036e165a3d9c7e116691e2631b84870b1e40223bfca7915160f344478c6112711db65478a8b149a472453b4769a4023af439cc1bb022e185219dc0c306751cd63db8dad05fd1c2e1f78b2c825b1afc09647098bd22a7a251cabd0a8a2a8a1eaca690a8a299217ecab90a962b120dad28108aa06d444c889b167e20145f48c1713ae54e482a41b588aa08447c6907506a606d4066887516d50bee5578a8d14f6299c58d8ab085af2a845458a6515462c6c53c42af969e2a345288a7b2b66332a14fca7d0a8a29e20a6ca831f122a541e6829f11262f441a3412d829a1f9c096934d0e110a9e1fa8a8e82bb29f44d08a7a81830304040414d829a1f9c09687b9250605745a786f32c0e1e8c9a68f89079616842d382a711260a7a153cf8921490a7e5418a591a362a920aec7e72c0e04b49a69283029a1ee41e586f326b21efc6ab8b51000a1f9c08b8f8909461ce43c0873127e21e2444e829f07de057214fc2a71515) (ReplayFast.packedGroup 6 0x29da574cae9065614540e485a5178a1e8c3f08a9b169e517c2bb4ae98a2a503c546832b025a2a5c54581c9136228844f6908d00c21f845318a9b19a217bc58a8fca8def18dc35085a723e5145637b8515149a03b43b6c76d15191bde28a86f703921f9e1c789e28a2b072443680cf14c604b43f08a9715362d3c18c87d50a2a0fec0e480cf14c604b454b83190dee29dc7c489b1144227b45488f3304f60f2c1eb87e7151e44ac2f48993132e378c74c880904762dea37bc1c929262ba494c86f7149a07243aa876d01362a32574c9e3039124fe7b7808091ff16ac96c486d8b4e382a28ac5350e363a7c5d542679c5624fa059c6ad0165072613380b1151e21b428a8927198e07242d08a8d0bca51620e4c26710da29340588a8f0dee1d540e688ff1536072435c92ee8a2b099c0588a8f0dee1d544368a4d039a23fc54d81c90d72145497748ff8bd239945f5486d83920184436960114ed21b60e486b904ce02c41a48a950df22dba37bc12d152d08b623495d70a82322433a806d0459099e0e4886d0dee169c4cc84690d724a6413346f795261bdc531886d152e29dc47f9395153523fe3f08ba7039121b60e48469176d1bde37b80ed15191bde37b838d149a1db676d8a9b000a1d3454746f79332072224bc63b010107260e487e1092e45140e486f726b2125a37bc4970b4e1bdc526876d19b22a5453b8f3310da21d43cf8c5926791db63f081c88def07243f084970b4e1e9c54a811b071e0a3e3cf8b0523f507260968a9b15262a5c38a81c9151e125c5498e01051e03b45f18a4c83932a6c2f48a93152e1c543e18991198e228c24b8a910dee29340e480ed17b62a3237bca9715262a6c38a80611c011a262f4854511fe26444548a270ab5125e0588a8f092e2a6c3448b7d14991a26058849715362a2c547854515262a4431586890bd201843f78a6314ee54b464086bf152d1a265468a9315222a2c0588a8f092e2a6c2fc85450c561fbc53b812d00c2573c34445158b5a16845268a8d039a327a24bca9515222ba453b8a8b01622a3c5498545025a2a5c3f0862b136228844f68735092e1b9c5818a4d0eda05ac06981cd1bf222a45f385eb0dee145422a91e895d32a2c0588a8f15262a442a2812d152e1f844d88a2113da2dcc61f8a63149a073418c85150d2222a443b8fc50aba156c06880c708a62c2c7b1920f0dd608e48f645159182249c21392af0c410a3e0588ae903f316ac28a838d010a1f9c81b907d16060d841f581f905aa01241474ae995d202c260bc7850cfa0e0224bca9706922a4c0588c17153601847c48496982f2a2c547854506921f8439a86e7164a2a443d58a6317ff18ac3a74beb8bd253f25c1c20b1706466a37bc5f30bce1bdc54d4be98a320ba44114bdf992a0dc211ec5a1187a012c35684870075072654b871514c60c644d889ed0f8626444c98995132e376c74c880b101208f4ae3876303924d44375908a976f2edc54a4bcf88b23c6429c4b8f8dd60f5c10991a6852f0a5c0f5402d8bea00b25c6c5f51d852e2e19880cd06a52e0e3c187871b2d21c6438824888a3434c32b86550416114258cc6eb0dd21d6469e817516312dee18c8d3d02ea181c41182731c9d2dde3208643289d2dd60dc938896d71f843ec4323864615725b2c0351ac9097602c825c855f1efc15743918a9a0e4201ec005007918363068a9296c318ac5b04b4b825a30aa4a0c62b12812cd600d8bce88231cec2084b1b86664452586c15b28f1018e678806282c31cec6d740e3800a3fb2040c0e3010105560aa808082b7056c04040dd81ba020206dc0db010103c60b08080817302e404040bd817a020205bc0b7010102860508080803300640784169803205a20b2c01902c9045600c8114802f005c0b24113802e044a584c4830b46165a580ca63152e31347ed4af994b629248978a4c941f15142748c0093133424525496b94fa080c5474963836a296a4aaca6926d62af244dc89b1545205e53691f91525007600e881701e5251e35c8b829277169c2b9490d95a62a4c55e8a6d14ae0c6468248dd96962b02462d4a92961026693e809882af055c040488f8a86398a346ccbb068b0d0c1a242bd8f7619d41e582bc8133004439e80988387062c6f585d501c60b340e142e38af2179417193f4882318fc4c484108baf236423d451581ce175c2b842e3800a2b02156c5ab0f51093e195862b2021073e0438b08836b0ab40da8ab5217a29c40e78a851c1a320412787e1152e2b84199868d0bc617a41718ac0839f06d455a90bd0692073c3f094f70656073c3f08ae1055a145456085e9036a2ad485e8a710d1b2b8456992fd1996377c59d45158b5a02c481b87e708ca4cda0e7c1b5156a42f453883490b5a0ab4569811b1c922b2caee868d065608fc0e79281089a0844315882b154e115428a816b20ea03547a08b0311322e3499b87b5100a11bc27d8c792795145651e89cd103641544088b85008a23120e7cf8d19a6275a0dac2ad15a6046c51e8a09139a15e43448a850a2a2a9ca0a88490f56073c195823f111e2b8459281b51595223e542832b23fe2284467862b15b220b45654849855a1a2454285150af250545698a3d141227343f08ae127ea17fc97e8ccb06563db2344c579049e30fc54b87e115c24fd47bb899111460ab456980612b79)) (q (ReplayFast.packedGroup 6 0x54a23fcc5710ada039c581932086df03a41b746f7847e084412790b28a532d3c4e94521849e250a263c0dd0ae111b616786e086b31b7c371852709b50d1e389827b18521a4a184cae90ec509d603685031f0504ae24387f9061204ac6168b08825f1ae42348c13025e10720ccc8d308b1044e04580870c2a445a077c713022606641a38521098e37449778b6b0fc2169c0dd87a50c2a022c2948c2d262a0d6428f864304a609d408b84b701de4734236452183322b6413d81130e2618dc804848509021bdc27b8aab04fe14841a4945514730d143c648c7983e2b92290c5212c022a2227bcdd109ee2daa426c5291ba11dce040836c898f09ec56e434784f62b740cc87e12139066656c827b02261c4c3b987e116d61e941f68ad1068e213481d8bb7017e06641c484c6909b2acc56c834704f61dcc00287131ba2178c0fe434784f62b643b981130fc247da156d0811b0509ee56c8085118e09ec52c834707f6265c76d880915664d440768a6e84f7021455f946d0226231c2f4871b0e3a1c4c15680cf071629bc541827b06562b244268de2918f021455f871b0e3a2a944638ab30bd2151451c8a05068e0fec4c8898f132a340c2808cc7119a202cb05863502123eac2da48c7a8da163c0428c3084f7084418c8a39139228141a383fb1326265c13d8e9910120f5c5bd46c59d56285a089c1130d5a51b2089c6ad15a22b7438987e10f023744089861516d60fb4a10802b15060cac4638b3b0d8a29ba463c71315ba2dac3f087811ba2044c30a942100562a0c04283ed102e2acc55f854b1472272450287190a0e228c46086c516ba29bc58c8bfe902f258c5608bdb1569044e356871315ba2dac1f687e1176e02fc08981f5102e2b640ccc199118d205e3568ad082271ab456e87130fc22edc05f8113036a48440ccce0d15060f34a8f41138d5a2b249f88add0e262dac6e887e1176e02fc30783ed0bc61e0404286c50b42012c3d3838f16e2205c9ab95d722421ee40cc82db15a2231c53892c7047e22945a98c8308de12d45ca8f6718d6044c05e48c794de45a452c4817954a285c1e58be715a6295c40b81cd118d2f9ea8f8a7115821514af64be392c62b0455a8a8517b738d47344bd58b564c3406e8136978b29f45258e691baa2cf25aec6b915912d16108831913a70f349af4773a3c62b5a37ac6f50ee60fb460689d293c7149437249138e521b7a28ec51d1fba172c2e78525002114760af8b4486df0dbc1158c210ae60db42318c9486df0dbc4f18372845b11a435c85a7097a12e428e822c8deb244c3b984d10dea174c2e7806501e12be61a2882093c71e2c62f8c949333278c1f3cdeb07ce26624f1c9e3183603ac1f485750cd6118c5ef49e395f2278c61284978c7a125a57cc57513c711ac88249998bbe37ac60d822b13320dc43c58c9508c619ca4cccdeb0456177c60d856b13311996387833d0cca37ac2ea87ad045631c41b889998ce6431c24b4665867a325c60d870d01d61324332878c8a672d641ab43938bce14cc30f40298f1e0e4c1cb879512f225dc4c1899918b22c1c40480051a622d3c03b8da10402555c11a830f2bea00a4143499992f23164698820112ee2c1c1b183971f120f341a88bb5130620243c7839307de493c69b8da12aae028c0b9811d046a0c3c5298af9050e1ac435e941914aa18ac98589370a8a3fa203dc06d0e1a01ea35fc6bf150e266453e8bab14c21afc54387a11502292c5ae89e2976f1f5c3ec840d0ed92d763898a8714c2373c2f18b5d0fbe322c54249e3847e292c50e89ad13d21e5c4bf897716a62c1c6f386871dfe1e143188c1706fa03e41fb8d4b1436373a4ccc7a115021afc5438a61000a2a2419f823f14961e545fe897f12ee1e145a98bd1160e332c34283830bc611bc07b81010b3229ea3d0c6bf150e26643ca897717a21e848958a888f43292c35f8a871332278c3ca8bb714f6369c5258a6115061cec31f8f0107da1e825dbc977198604042a58dbd1c9626ac23785e315122edc1f68f0115052ede0808383046a47d45414bab9d462a224f1c6bf17f62a1a3d0d0dd0f41266653e86bf150e29840028a8917560cfc5258a7d0f421d543cc897715062c1c5e88005151219dc50e89e90c7e1e341948f3b248234623d0d37d15091afe1c78a4b0f421afa4c4c077113e02fa3d0c6ad13c61ea453c85a114f62f0c3d046bf871e292c4cc80b114fa0a7c35f8df51a1229ea35fca81071e29844c48a7b0b421afa4c4c99901620a7c4c48a7c93332984540838f1332169c35fca7f0f521e9c35f8a852a5a1f845444bab8f7e0cfc5ea43078f7e0c1a5cfcac112c647245424b7d83120f12183c30715012dbe9ca8ad08b9b1c642e64b1f861652ba585c54b1c9920b6005882c960b294c0698a9e95d338dc91f49518eda462c36780108efb27dc55944cd870e13320ffc47f0ef900763f28d4503fe00723b6c60f163d18066ef8cec8647034c19144ed80ee02fa086c5950b22043c08684ec8a2b180496541b18a2a06c400b4515aa1e06c40b243a98c3e18842758d4883931c5c3ab8951075102a60549142829b17f41ff87c6817f07243568ae9149a1db405f8ae9025a14540e485a1213a121c3f0803b15364a640258275173e18fc042814c817f2ba428a87a90f4a1f8454d85a1017d2ba60e48ae92926) (q (ReplayFast.packedGroup 6 0x28841e586e70e2633fc3dd86930dba2c8c47342f9876e096c0968a4105f21f8c522809501261e4c4c1880907f6109a17cc63f0e521bcc36f8779091e0be419043b7876e1ab452043b78f2625fc40286a304b60254048817b04d242b411a8201076e1e5c4bb8bd1160e2ba41b883cb13e52ba631f833d192a288424091f5189629124f9c7931882157a4e9c45b0ae5262631f8988876f42b4351825b02f6013c028807100e601d402683b722252626246869d0b222dd42ca43b781860244049879712f226045ee8c4f024e28540748a25076e194c2b143b7812a025c35483b71479145e05a80288473453411c8c830a2e11e2489c63f244d09fe6a38620816b09fc05a491189b20d12470d50f0b3123763158aae909328344e88af4905f3c742b848158c7e244a3dec00513f110c621890a689cf10cc2da8ae509ce28bc288845988b240fc23d47538f2225e45ee8aeb180254e48f6474f8b4e3baa399c45b25b215ca397c345078d1c8e8e88371018633921a6c34d1da11b2e29a85e70c3d13c623293c0876f1e445e3876480bb0f9c6a7402980521fa402e8acf00162b720cec6e7136d017601487e900ba2aac1478adc80bb067454d833300b90ce62f5923480bb2b8c0ce802900ba2b142a28c010f2225e45ee855d15ba11344bb8cc3160e23343f488cf0c5218ac56b8339158a275455c8fa113ee414c37b4339890e1e3464a8b4f1fb2186c1be91d1046a1edc365869c84c318bc19c885e80bb00a43f483b68053067454d87e915c62b84544945509320f342788aab0f2a25e462c835115ba030c3cf8e3f1b5a2b3c02e85d50f7a00a202ecae30f2a25dc4bc88cd1302202c62c8d31079a0d44105821313062024495897f16a622b452289d514222b1402e85e31f42179c7678ad70c5624dc418826080bb2b1406189d50e462ae42cd85710ae631946f5805d0c42373c16781bf14be0d6492484368e47330c2a589f720a6217c37bca2f0b6913c654d83cd15c61e544bc8c5906a203342788acf15ba192635e820c89e32a6c571879512f2316483b8d3118aa2b8452289d514222e3c1058a4317ba39bc4b0419d8fd22b740ce882b0e662aac57186f715c22b3c3c8897917ba157432480c312ee2c1c4bf8e99119a2b145228a1109e2029c06680c7014a217c9038a8914be16e4315833d07c20db41c385eb0bce503491792e68c9320ac555816b01aa3d041f08a8889e306744158733159e2aac6008ac50af60e5c52289d514221e4c4bc898318aa2f7462c88cd10123f1468e80c30e460f2c3db8a17030224f42788b8f17061922278c3cb072e29144ea8a89116e0cf42ac8c27057e13c41f6842728563a92391c733155634740618793130620244bc8c55180229144ea8a110e462a241f085590f6e285c10086e70302195c613862f07da43048f6472398b22f7462a8b8f0b161e1c19791ed0ab51bde56e87e926662e64106800b266e2da427f86bd034119be3c58329169915ee2bd87b48c931ff440d88570fe610bc839413b8276206a30bc18d0312244426c80c081bb03742b943598036191c1ac452985b2062403744c38f1a07c405c907c873703c42e7957b0a3909ee31681471fee434c2618af284c71ae4233412b94b635ac55a40df8bf22aca033c6b9016a019c06f846704c609ec095830714de04ac5b781b4825737d435c812a84f71ae4233827b11c2264461787c284c702d435c806701be119c13d82630d72019c06f839b08cf18e420086f9130e19b439786e2873716b406f8fa10d7202d46658991132a22a4663880b154a2acc6cd844d0c3e57cc57242639f42200c02587c316521f0c4c88995198e202c37d86210c3e1604298846f096e11342ad8648825718dc09540df9312019e35c802b00ce57ac042406780561ae41ad80670c6e02d413d9569017d019e35c83b117460fa4033867108ba32541b8861701bd019e35c83b1174605ac10087230d7200ac1ad96010096098c05a8067017d098e2d0847f0075019e5a788dd1006533c4c8899517a22c9c4518cc71016516cb0680671f423ec431086fb039a27cc1318a5286b718e420086f929fe19b478b846708ba022c1ad8358816b29d405a86b9025a2b8456e8639128e2aac37b866d0cde119c29496010056486c0258a5f017e53fc1cd91e50b4200ea294ca75025a2b8405a86b915ba0c6431c86f70cde0804336845d08ce251c5448c0b017e12642944723992a1e3237bd061016b04b43a785a7159e1c8c56b8a75016a2a2457083190ded1d3e53a8acf016a2a24391812d15c202c43998aab15ae18ac1088de5065608fc6cb874f10e609944a187591bcd1c8e35680b515ba18fc3c68077017e0b043a9834488fb12041a240b5816a2b743568b2f05fb49fc64a40b5959e29d452289d514222b5c31580b5067a253c5a7823f114a228c74c880516a623044eb86851bce145c17e8ab90e4611f452f47238b5a0e2c66c882f109212bc5bd42fd88de325421585790b4212b42ca84790372237c686881502360e2c022882f1b922b8205acacf15ae18ac53a823f016a0bf452f802b129e2d3c45188c108fb04b49a88ae085fb1684706847d15fe00ac3998722816b29d456b823f159e18ac05a847d05fa00ac391c70b017d11f61c580b108fa03a465e91d8816b1c8c05885a715ae04b401580b50796) (ReplayFast.packedGroup 6 0x3bea4adc01d1f75242e00e927891cf00740268a42909b013400e90c4908f00745114823809a00748d5481f809a286a40ec04d147d206e02691988fff007486647fd803a417a3fdc01d21a51fde00e804d212d1fce026801d21311fae00e804d21850ae600e82b88f7b00740268fd28f4700743fd4009803a00223cbc01d0fed1de600e8d4a8e9300740268fe68deb00743f946f1803a2c4a359c01d009a2bca343c01d009a39f22e9c04d003a208a2c4c01d009a1ffa2c3c01d009a207203cc01d009a01e22afc04d0ff914fe026881e80b7013402d44f7809a206a261c04d162d12ce0268d2c885f00745d643b5803a3f2a1c2c01d0fd50d8e0268b5685a7013457b42bb959a2b543158ad5153257b4539427987c246f450b41b186662a620d5c5a10f4d05c636184b281331ac431f8098821b06c42ca40b3809a0074456833315fa3ddc20190151b6a491428c8fd300f202ac44282ba806f08ec1238a6c806b0e8c1d5817121dd00ce64a85a901d2274a00ec033141a2fec00e8a01006e00d41c08329165e281201cc6b1090e168c08640338066330c059803913e900ce42380b313ea00745008037006a00cc4f0949313d20cac1c088a7111200e601a80390b0e1a5c2f781aa806700cc01a8fee83571ef450840b3803a280484e801d140206ac4fc80850c7e02ca0d5c7e1142204b400e8a01006a17a413c823d035509e63f08a110bd200745008035292606ae08f89e8803b06ac4fa8385085e00dc01c801d0c5218ac50289fd0df20d8c3438713076a284438a8a090d661bc43bc87a50f4609e416943b58fb21f5ca1b876c803b06ac4fa8385085e45b4a80894b13ca06ac4fa83851c0e21ec01b8033006a00721b1c94b1c0e21ec0d589f5070a10bc01b8033006a0d8c4f48c9d13ca00761c08383066602fc6e483fb1412007450843639296381c1b14385941a0ed45088791085e00dc01a803912fe25dc5a98b070d0a1a1c3c287130fb20fb41c243b5806e00d45fd83b4891f2ea46e4442f806e00d401c842f12fe25dc5a98b0707021e1434244678b36337a217d08308ce1f8421789fd142200dc01c8c831296381c32744678fc210bc4fe8037007227a42338a09140a320c5088037006a252c5a98e071326123c7f589ec891f0cf433b82c10f1a1914247912b13f1123e05886f501e202042e9955d261d119e3f08a11085e27f401b871518fe2d4c015899315fa27b2217c42f0fc22842217c467085e1efc4f2848f14121acc03b80bf140a1be47b986f1130e18e437184410d19123e01b803300721c543438b6d1b91119e01b8039025a1f840158a09142227b438a8e3b15f910be0d581f513e90ede82582271bd506ae0d589f90a9600dc01a80390bca1624483890b119a2d4c64186850d0e27f43148713140a1be4191d38d0db906ae0028a110356001450885ef006a00e42c340dd8c7a18ec06e4321866a323213ec42f1f5104fe20783c31ce23da40ad409785560a8c0ad8151099e01ba04acac1025a2b0a049c6af009f18fc39d804e8123178c1f68f00809f1a4c42684f6809b024c622804d009e0242049c04d009e0c82026ca1518ce29040268061143101463f09144809f01446338a41009a286404a8389071a287450a80ed0162013c51640919db628a2028c0910646024c04b809514520144312813f125d02560268a1918ce3bb452040918646013450c8c6714820254048809307120e3450e8a1507f60cac21388c1164e228c69a8a2901da09f45124323809a28646338a410d5e024c04b8a45188a1f843b38d8d142a2874027903b145201442a5874886431d3451442f98b3614fa134c3e70aea11ac23191d117bd023e24b857480eb37ac3dd40738d7a08a41b5878b19ee3252038c15500dd01462f285ef1889013602690fe809f02440498a250a8a0c8a026c269148a1f84002812d147a02540498097011e1c4c0778b6b1ba2178c02689710dce1edc17f806d16d21b841d7923a809b09a4522808f0e262dac1f6812d01de1f8404a807500e601c4028804d009e2e9c415828f0f3e444c5108a1d07960cb4aef408f84d229143f08c4500e201cc0278075009a01440478a37025a28f48b0895f12ca376c40582f91bd2444a17cc09720c63e04514426980e201cc0278075009a01440478a37025a28f412d87bf0e2a45844ad8bd104d228c403385a720d2251c51685e913f509a60388073009e01d40268051011e28dc0968a3d0e2a4584968895e811f01d4039807100a20134027808f249508c60f8823080bb118c02e417b88b615b209fc80907f652b2047c08f146218fc1db86f90cda04fc1d88c0f104103ee200835b01f6486a09fc25b076e023c518813f041a18fc37c840108ce261c00286df0e521fa209fc20d0df2100431f812d0fc205ec2338987027e2c44261806682f718fc37c866d080200acaf58ca2827f1be4200863f130e1b7c39f813f0c7e1be433684930d31023e6338a4105f228f404a809302f600ac510808f084e157c1fa83cb06423112047c3b70c7e025404888c1118621dc74c8269011e4582190c02b14420254049809706421b9c3b2896710120fbc21343218056288404980970f6e1f8405a85e907ea188c89f94ac82f70edc17c8a3d0c9618fc12d8095012e28740bd8875100a21dc62c88c312be277c2af876522c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b0413b8a69063202543f082a715760f2c19086e70dfe474453e8211064b46a4460895f19410c861e5812d158209dc5348319012a1f8417f8b6902c22af41908a7d0056261405f4321854e2aec04a87e105fe2da40b08abd0c560f2c0968ac104ee29a41088319065624cc9af83ed17f508c636287b6812b1e3c04a8277016a29a419082a707f62afc31f83190eaa212c54f884f1bd61c044aa93510842294c1e5949312d633fc1518e15140e0c941188b1a92ab0fec46088bd11462f4466887c5155a1c4c5ff8cff017d213e13b80b506420fec55f863f10962a7c42788c1117a228c5e88cd10f8e2ab42f1928d13162ffc9ae843f235e02fa427c27714d22afc18c884b153e4d442108a53079616aca778c56909702d43c78095025a155c13b884f005602fc4aa88031096524c6094955957e02d4427802b017e100c199878f012a09dc609863f292615dc5298aad1f422cc2427c0b50f1e02541538277157629a44de8a7d06560fec1908abf0c7e213c50d85771f41213e53e832b0aae15dc40146078c0e393a425ca5304ee29a41fa9351117a2f4411e9035157920461ec82b8854b2044343427784ee2a7c8a28277153e03b43f08aad016a3b6c529838d0f1e212c775427784ee01845294277854a29f41c4884f12aa0a9453e857904ee3e824aac2a514fa00ac05f895513222dcc3f08f77016925561528a7d0712290c427ceed1559134e6ee87c4854b034c1538abb09a623e44818bdd160e213c44e8809124a30dc1528aad01a63b3496d841b26c10a963c78095137a0a945c681cd07f627743138a450571134e3c78095054e2aec12d89bd1a4e2ab415289fb039a0fec46089271322189c75f87c4854f0a9c05a87e1183d0c8655e871514d20fec11f895506421f121a3c98709a50a9e1a382a70d7608a42008abe854f0d1c01582a718422ab463e899710121e3c04a8a6926a258045294c21868e1efc0fa812d00ce1f561f39126868f1efc1a384a783ea04b40978066868f04b42538abd0c6e1a843ea871301de3d2437c83468fab129c55e87bf1f422ab453e87d51842033c40183fb06563824745899108de228c677820898433b6c52947d5894e2af43df812d00ce08b43ea804a894f29f43c78095094e2ab476d95f714a528fe9a88a3f1179307e4168abe98270ccc2018954981f186c1a24b8983160fa41b641e783c6079c17b44f98f0e2e2466184f898172e6c3434bff9eee416480a436f8b560e2c1b74b6f96de13125fdc7130e2a2dac05a446d88da48ea57fc5a7187e00cc57f4beba4521862097c0ed025a08b4097804a97d32d2c3f0812d0c2a354c3c04be78b3616421dbc6bd0bbe0eda17cc6bd226e0be41dbcc1b076d2f7e2cd844703fe0a0c7b34bad81d237ac3d88bac97b7183c8c54bc7847e04425d6c38727592ea6040857097471eb4a778b0296371eec16f8dea85c70b8c55a43099636269c4d28a53149208d411d91f906321a541e787130c0e0c225bdd4c52ac52de623183448c2b1854008949f0fb5205e54283ef102d04be097822c96eb190447e4b7186ce1aca5b7c8e30d652db652d8ab50e9a2b02088c11122552d9679d8a2096bb18e4a7f867280f71a9403d4b5786c219ca5a6ca751b06298a599c6b520952ca6234863904ae0682591d55115112c36073818e837306e468646179b7e2952252c1c513f1127653e8ef3151d0c4631d863d01b506ee0dd815f0baa021424e85ca837706ec8c284d90c8a43f498782a3297a0b7491441bb82be06ec2ea85ca83770c441a281bb0372129430b90fc86230d1404483110376057c1e48da91619185e0af83c3236e13449f9861700dd2c6638c9256962f03c42e74b158362217a589cab727d617940028ac29613072c0e2961509652bde77f8945903a321227cd58b0b090c3605a8fa1199626444518cc7100622a457a858301ee21840da80b509f2019c18389450c560c3257ac0b5155a2ac454e8ab514f647241fd8d3f272a294407b8a6709f30e3427c48bb91762ac2579cb3b07092ba60e2810a948b0f64ac14a37825a2b4c3158a369487331c6dc482da0561aec4164a419e562a8a46ec8dd156128fe5c48b071d0128f637884b2946f04b45654a318ba612ca186c803138a0c345518a1b14d925165638a6b272a29fa424d0cb0cb10c864c887851289007600e8320809b01344244753803a01343a9413b809a04ea13dc01d009a09ea0e4c04d003a07221d4c01d009a0ea22e6c01d009a1732228c04d003a1142516c04d003a2fa2514c04d003a2dea12ec04d04b90d9e026836687e700741f94273809a09ca512c01d009a2cca20cc04d0831288e0268b78826b007402681348a27007402685129443013400e92e6943b007402691ec88e3007402684709437013400e8b14820b01340824a19809a4e1a1c8c04d07210656026819483db007402681ec8e4f0074393458b809a00742c54607803a181a08cc01d009a0462245c01d0915285602693d2942300746b84a0d809a3fc2504c01d1fd128160268b649403007480149fd809a4152377c04d0ddd27ee00e921e93f3007402691e887a7013400e83d293eb013400e90ec93e7007472949ed809a53424f4c01d24392796026801d1a31278600e804d1fed274e00e921892e3013400e8d9492cf013498c48b7809a22da4b2c04d003a) (ReplayFast.packedGroup 6 0x11fc5f38b048963025456187931302202c4bb8b0712fe3a643738abf0da62a3c4de83cb07ae0f64311834d0e2607dc0c8813f065215fc15c84b10ec50d361e5809515861b4c54787bb0f2625e45ee8cab054637ac54f834d020b025456186d3151e0aa43c98977160e26f43ef85e30eda15fc0828aac8c470f641eb809515861e4c4c188091302202c4bb8b07157e1b4c54783ed065634fc2bf8622977f1ff442f4623881a103c7d98507137a2efc26186b30346071469e875d0c452efe20781f70dce1ba455d8639177d2fa656087378e561f8c39b87d8975339c41a283c30782056c1548fb2967b1af451a491d8c06161c48e44f999862c1c59e83830f0a1e1c19a833709f2091c119881c971b2ce437081551e85238632386450db6149429188e11671212e2ef884a940b191c00d8a39140a2a3a5bcc6f906b2088c882846b001928167b78a0496bf070407e8120940b1b4c53e401f87de0f34195897912ee31644568b0720ea493c6d08351003e0e94066819b0296233c42a85470de90e6e3168a0482f705ec1cd4af982f62ea24f7c58913dd291eaf185589457153c4674097865636d2038c2a90546025c00884cb201601c250bc4830a5d0ea660e8ba8864b16a4192946284ab08a41d48254939f041c40e492d87f21aca47ed2eb066a0df21efd22f07be2882340ca53039a048407e82b90c4d0e161c286830d02076492a881c8da70fbc36947dd814635d2369c3cd054e260c4048423065a25e462c835102e6438c69888ad07461b4c884419f879a0cb446088bf112e22b41a883a322120bbc0cf80a502de2e323bac88b063509be31986f48413114c328801d10bd07c60f88af90ee907c6351846903e223f468084810fba09bc104477583e211a474787d50eea37ac4009589104123f635186370e063222294d0650a520f1a110c5e31f424c3c11041f18d4607c417e88208fbb11a435186371912291c47e851b2bad07c6351863708d2340482281f110411f5631e892c873715b42b8846501c201ba032c82b0baa01941a2839a8ad309a42b484970ce51ebe5bc866e8cc7045c5f4422d825a1f54116451d8cc61f72032c5d50a3a1ebc03248c586021b7a3eec4d90c7e34a42ba8a2b087e231400846c58b521b12224c449139e2b6a1b2c3650fb911b66049596889337ac167884f0bbe285c002942115b61cac23692ed0892341a50bd32f26591cde207840d00221cdc3798b5f0a4a1b841d787b693ff214c5f647ab870e3d4478885a301ee27fa13cd34d000a00541f0833d1b02285c9b3827929460e1c149457f848e0fdc1be44e1930620244bb8b0707f2163421141978842065c214413392ee2f441fd8c39199625fc5a98e1f09c22ff409986870f0a0cdc421958b0afe042a270c23f28f61e4a1d4c31127690a26195897918b20d444c1880912ee2c1c8718d3f1be213dc05190f88277046c5d38ac715a6001455e89c515460a244f587e10f5629b461f831915020cac108813b1182249c4af8d3d0d9630b46ce86e70dd60ea43db803707ee1382616c7bf14423cec62890aa85132a8c3f0811b174e2b4c7069211150229b409d88c112be0a243898e1b176e4e6a144c3190fc200145688d9d0dce1edc17f83cb1b5a10845db828918471d0c3b6413b95020cac5368ac7042227143488877112e42a47c6907502752e9e0028ba71546128c6118b2514ad308e3f09063039a00143f0882d15a627ac61186211bf20fb44978a81101232749a88a6c974f1f845d34c2b86564632614c5371cd9309603c8890857b15d406182bc805b2604405897717a200b2610c977160e2f444bc86c9046e02ca5fccf1f21b655c2384c0b1149e1c245fc4c1f931e332a06fc0df19952db60da8b6c9827060caf181bd022a513a5ffc61f0df614c46c98ae497f736fc4b14bed814a05bc0a44b8d8296214c3594263800a098a5bfc5e923cd290e89f93508307060c0ea4513920e331c5ee89911b361574229851292eb056c1e1494b8e26333c0774949931e23344c888a90aba05bc2dc491f829a0b4435948898e3a08ec6f046018c024052290c62b0a42379a43dc4db0dc11f9669b8c471ae911ce002863f0e761a543498485090225bc180c30108e5026e24387e526ba4e9404d87cf123e012a152c9491296222443d880912ea34f41524a3d8c76110433647058e0a583a509c3f70ba527ee06680d5147927ae4b58ab0931725ac53348718f4621c24c2cab312d717bc2f280b5000a0252488c97912ee24dc5838a148a3b175462b8159238e244428e495589123ba2427c5df18a5212e2ee8deb0baa4cdc9928b7e8d8b11a406e8e9486b317746f585d505420d62266c71319090c96024838719ce1332190c21117d90a9e04a8ff884ef0fbc5474095957e04b4560827714d20c6404a87e1054e2aec190828f10561e7c53e80bf0796451a190c12d158209dc5348319012a1f8415383210f6e1ee450b870103160c9453e802b142602fc1c583ef14a64524aa688c1155a228ca298ca8864b02543f08321142e05ac3db86e7153e04b4560827714d20c641538abb137a084419283d70d8a1a4443b8897215227ac09d46c5812a1f841908a17054e2aec0968ac104ee29a418c87b70dce084419283cd017e0f5c0b589bd1182257c69e8d9d1c9e0ae43898719176e1aac55e4321825a)) (q (ReplayFast.packedGroup 6 0x120c00840c9808e2a7c04a8ac30f2a25dc583897900f629f41e5811b137a03242298127116e13dc2598837173608bc3ee80d6845f2a7c04a8ac30f2a25fc5a9897917ba26f42ae8d8904be1ff40eb81f3192a036c924942b215e29a411c8abc83e7168c04a8ac30f2a25dc583847f1c461652093c047153e0254561879512f22f7462a807b07962b141e782c3058e049c06181d98aba1e0c6c3412794fa2a3c19e82b50c961564a15829316c629a4117849d12e607cca208abd0e8a121434e40c997ba31542ad85630f06152406b88390abe0b0c163865a80eb03a4a154047812a2b0c562807b14fa011c31487850c56038c55e8abf0f1a0a3c5d78795192a2a3c4bb83ef160e3e7c1bf8235271e47d44cf8445087e03a45768160808f02545618ac500f629f43c98981189e0324194833506662a3c02383ed06ea01d42ac8ef7040237ac3b88d8680eb030c0748d7714a5011e53e83e1012a2b0c3c989831012260462780751b0e080486d85592656030c074825b14a608540e6812710d2204c023407587c2025456193a315821e4c4c1880912fe2d4c74c89bd0dce1bac03a8c97157e2af46f5813f095e0a8c9f78d1f1f6608942838a2914d1032604a8ac3158a01ec53e93a315821e4c4bb8b07137a03243738abf140a0764547833d00ea325c55e8deb05463cfc68f83ed044a33120ecc79312f2233c4c188091302202c4bb8b07115a31541f78da11aea02b40ec865908620b146b78426858b1ba437581cb161209cc1d581e10de107663c98977160e35d405680f71b420fbc4c188091302202c4bc88ad0aae08040ec834d08561bc41a58273058a072c4ee434d992a02041b8909f01810d2e0048858858b02b42a68a11021215f43bc82730d6614d41a040c9812a2b0c562807b14fa4e8c560879312f2233c4c0880b12ee2c1c4bf8e9918aa155c4de922f1b0e1954100843101922a3c1f78d7511fa02b4378800911a221642be8135ac16115a064c09515864e8c56087931302313c4bf8b531d32155c19e8559018603a452981cd16be55fc09080ad0f1a1554ab386b316c22af203dcac5012a2b0c4de86d3151e032455e832b00f60d2c56081350f262a7c4bb834d058a217a1a6c09515861e4c4bc8c5918aa2e3c4c0880b189e25dc583897f1d322b1455e832b0da62a3c31480e3157e33fc51c8deb00ea48bc22d8abf0656025456189bd0aea4f0406183cb07b2315c0738a53039a2d7c15c91b50c4a146451042c5812a2b0c3698a8f06560d2c56089bd026a2a7c3c18075157e0254561879312f2315432a844d12fe3a641958977160e48bc62c8b8f1302202c62786d3151e26f431f873b19fe37ac2ba93c101860f2c1ec8c5701ce1a0203ac6e7157e18fc39d8b2f19fe1b7c1d98074826b1e544bc8c5518b241d45c782c5170604d43fe827286971cdc55f42c58f2a25e462c907518aa2e3c5c181350f06152450e8654826b2e0c3a9407b80f62aec37c8abe82071eec1e593c080f72b141a486d3151e032455e8abb157e18dc39d81611c2a1b7c15593b30a46479478b807b1e91032604a8ac30da62a3c56289bd157e04d439b8ac10f2625e44bf89771302260c62c8e99160e202c4048b1901920fb4206840f148a3ecc283832b1a7e49a487180f7048a040c08288cf07222ab49cb8345058a32ec55d42c5919e315432a843108a10416318867b0de21d7c29b84b282071e4c4bb80ad0206217c15c867b23690326562809515861b4c5478abf0e6e2b0409a879312fe3a6458c898110162d4c4bc8c55137a0b1473880c9020a0f5c1ec834d0df21bfc3808abb0c56195432b8b61089a0d2c467843108a2153c2a480a1155a2a7c3228955169212c47d9857505521d2c1e244518c56195c105865508a20f4c37880090d66216425985f12c15041619580c9012a2b0c3c9897918b2315487585850c462a7c06683d315761be40824623812a2b0c3698a8f09622cac9e08abb089a3972258c82b0f5a12c22c2c6d3151e05ac83a8b03153e13c63dd84b199560e161518dea8193025456186d3151e1cdc560879312fe3a6458c8b53137a1c4c3a081f70ebe1d845d48191027e14dc29a89f908561acc19483d921d6032477f8778858b2b1404a8ac30da62a3c55f8737158204d43c9897f1d322c645a9897918b231544de83cb266e138c162871303ee36743af8761032214d418b89f90d6621944698bf706563bfc10b90750c5619542188456858b025456186d3151e3b8c1f283cb158a1e4c4c0880b12f231543ec87b1058a18a431c86450fbe2aec05085e30caa11341c2958d153d0e1689c83d2858b1b4c5478b1d07661e3209acabf0da62a3c5628be9012a2b0c3698a8f137a1e4c4bf897713062d4c5838809096204d41f6840d081e37c4522842108463c7c7d983130eb20714283832b1dfe34fc35987f721d6028c8334135896202545618793157e04d4195809515861b4c547933709c60f8c4bc8c59137a0d3c1628a9f1bd613c2162c2c512f231644bb907509661bbc315820b177d04d604a8ac30f261b9c3698a8f0f7604d465582a31bd62a7c19581058da62a3c0828caa826b1b9c04a8ac30da62a3c3db897719862c1c4bf8b5312f231644de87130f9e1d040fb8ba9027e0ca4875834f058a15fc3118aad026a0e142a780a315e2305c2c246238d9e) (ReplayFast.packedGroup 6 0x34fcac580ad0f7906661fd8014826718ac98b8bf904260cc43e08bcb0ef210b46424127802a0a9c4bb8bd119c6005409385ef005a29f4153897717a23ce402e8abd1c3e2e1c34388430ba6222c431898310122c1c4bc8c590f821c54195864f1a7e2cec87182450636085c2138353039a44ca093c2a712ee2f44665801480bb00541fd8015005a29f4153897717a21f1c2f18c7d155a2c1c69f805781ee0932016c09515862ee400a8bd107f6005479c805d14a600b43e387c51872073404a8ac306921e544c08983101620242138423145a0afc45988ed07b6015c313875b0a7101760168a8f067a0d2400a87bf012a2b0c08d83fb07c20174332807526560a4c5348799093a281c0e7897727d24f3c5e88beb1e72332c0998fa1157a167ca6d886b0b25017604a8ac3002a2a7c3ca897713062f4458388091e7233443e28c3900ba3474071c0e31066029c06b81772b05029e05390d881c720fc2e9913305e60e0a02ec78700b9023e68e8ed100bb15243de402d812a2b0c00a83f50f2a25e44bb8981130600b45e88b071016202457e8c7d00ba023c03d40b387ea242c20f885309860adc1d3408f8e260fd44de81cd21ea109c31383cf07a20c3c174853105722b0438186b50ef5017604a8ac3002a01743ca897717a23ddc57e898310122604405802d12f22a7c1fa89bd1576023c0e690f5084e0f3c1e88a2d0966115475c8960811f005404a8ac30f2a25dc5e883f518fa2bf4583802d12f201ee61c83330166000c3de405d812a2b0c3698a7d002a0fd43df879512ee00b45e88f7718fa3e8402e8abb00f6294c9d78c2114d101ee3df897717a23ddc7d085e315fa260c40483f5137a073487a8427079e0f4451684b31476441a02ec6d314fa0f9c89b404787ce11ac047401580f629f40238abb002a2a3c02e91d109c60f2c04a8ac3137a1e5419983ef12f225dc4c188ad160e20246ba83a3074a108c21082b701562c22064c78b192a0d7c65f405d958a39cc56080c90f160ca464a805d14a6073404a8ac307de26f43ca89771302260c583880b101235d421389dd084603dc4cf80fd062e0f4415c86250bc6440202ece73158201740718a69045233d460d87bb0ce6118433340e3812a2b0c1f789bd06321e4c5fe897f12ee260c55e8e99160e20246d091f91a7a05d411a823b079e0ae47df871321a9032604a8ac30f3225dc5838ac50192294c1828a69104232a2064ce731582032453482290db22afa064c09515860fbc9be4015958a01ec53e8047157600543f18ac1012a0f8419e8ac30f2a25fc40280c914a60c14534831901c60f8419e837101ca0c4460d8c710ce5038e1008265047e208455e40c9812a2b0c0238abb00f629f41f08665153e1e544c18809067a2b1400a87e315820e5c4de811b039a038c06482bf084e0fb461a95e30ab239541b640e3839a046c04a8ac30f2a260c404833d084640f41f68a69186a08a49a440c98f2a260c40481cd13ba26044058c4f12f22f7431385350a6e22dc0bb85631da22d7c21881990d65011e04a8ac30192294c3ca8983101226044058977160e073403d8a7d008e0cf454783ef1b4235d46b5842705ca03f46df86270a1a2472023c095158603245298795130620240e6807b14fa011c1e583e104ee108a023c047012a2b0c0648a530f2a260c4048981101625e45ee81cd00f629f456289bd01c61b9c0f98f5b1b022b046e78627157e178c298875d0852109c1f983ed151e22dc24e8c35027e0aa4738817703ee00440388a1704bd038e0238a9f012a2b0c0648a530f2a2604627897f1d32073403d8a7d158a049c56080e304020dc4061812101ee347440185431b9e178c6b381a3049a180c55e8921163216220cbc7830ca233a2071cac1012a2b0c0648a530f2a25dc583897f1d3225e456295711b0e2afc55e87830f0a038c0cb8a690d620264146813f04ed065e6ce8e4f0a1e0f7a093ca1f1b01032604a8ac3008e01ec53e8ac50192049c3c8897912fe260c74c8809045e2a3c19e83e103b20e1c5348197158208e63f18278832f26f418c8d9d1c9e3f6c214819705ea0fb40e5849d05720a4410782c883b302545618a9f0f2225e45ee836d06d6030c10081d8845f032404a8ac3024e1e444c1880912ee2c1c4bc88ad18aa0ccc1f78d75084610841d283a311fa072c05582b70325049e562807b14fa07cc04a8ac3008e2a7c3c88979024e1e0c3c2920683e71b9c27186e9158247446c04127958a011c54f80c9012a2b0c3c889811016260c4048127100607cc2a385430a921e1c4bb8b07023601ec53e89bd045e108c78f81c520b613da117c977160e046c4de84e107de2a3c11784f710861bd40858381048a08dc55e803914d107ce0e59139084610a431385e307da1d744cd8ac0824f011c04a8ac3153e1e444c188091302202c4bc80c900f629f456289bd119e0ccc4e38335151e07cc1fb822f024e072c89c8c010c4e114c3bc8846845f1b9c3758ac107c236020f9c4231e3e072c093ca1d180103260238a9f012a2b0c3ca897917ba01ec53e811b158a26f409380c900b2138c7e284550a92158c06b8833106e1ff445a81d707b62a7c04a8ac30f2a25e44018c5503e632549248723215e08045e08abc824f2604405897917ba0f2c1e8817722722a3c12f85e3067a4aac2d186cf0b22))) (q (q (ReplayFast.packedGroup 6 0x1be444f80b506522c0c0b586e7005602240b185e30b4216540d98ccb01ee102c730401985822c8458182c902d61be4373802b025a019444f80150fc202d41818329068a006403e808b02fa06ec24485fd081605ec66585a11322263c4c989970b2a228c4668e99101203dc082918080330c0c1a2842b0652019444f80150fc202d4581816b0df22c84373802b025a1c4c366830d17d6006457d944b0366058c2fe846f0f8626444c78993132e22a46ed88cd1d322024172810522b62a8200cc065113e04b401587e106060d14215830d0d9a0ca43d682c116422c0c164814f0e7e03cc0a883c5035a063c00c84810d5a0184649430d86520224296852b0e7a058c0a7430385822c84581878d05931e2c164407d960605ac37c86e70582019403e82a901e6064451c81bb8fc200ac096889f02fa1e3419481b3091a05ea0d9c015016a17a46658991131e264c4cb86911152228c4668e9910120b9408289b514f22a84551857f2a4a0d2c15c875e820b22a417288970d2200542a288611c4a041456389c51136286c85e8a6c820b00543198ca507f6047c6f185b921c602ac082417d885602d400a817d029e0cac9f28a7914f62a043448a8482fb12040bd414f9f42200c05a830d199626444548b271146331c44d945b15ea47fc2c185ff06c501f6032889f002a1f8405a87ad16062c84160802b025a25bc5f586e5097e11143c6807d078a0504a3588031f4216fc4668c1e80fb0ca444f83bb00fa021c0d6814f031e0064186817ba48e1a4a03ec32900fa1a740b1830d03a600640c741638b2216642d28d0c80cb058c032817d068a28e436b83c1265e0b040be81bb02f505f60bd8f69077e19140be86e3097e0b040d98141002a0c9c0b18713060602d47d085bb25261f0a0bec06502f63da41df817d1b562c0a0becf69067a05ec22d85750ada05f447f417b82c601940bd86cd16420f120bdc06502c60eb47b4817b06be24ec22f837500dd0d7e0328163075a05ec7b4833d25b216ac1af41b383662c421afc82b0ff21ec477c8dea82f7169c032816302f60eb2193c16300ca0b04193835f02aa0eb21afc59d02f50c9e19382c102c601941af806f07220e141d383ad868a384451c43a786be01bc22f8deb25190e1605b8f690c8a133c49843758f160d1422094bc86bf01942ce832707c6043615183c1078a1e2c1a294bd1622111408643278b3a058c03286cd22420f141938b0286af11fc607432780d236ac193417b88b6280a0b1c0651dc6058c15183570b4e05ea1abc38502c50b0e2a591290b0506ee05b883a83670aa415181bb12f64c3c008852523e22c5c1df8f6882c70194771816303663da405b83c8836706cc0b180650f160cf41a286e5088215b42d592d920ca2df20d9c0651b5605b458193371955058e41d816302db140c27a86e082c7019441d8dab25da0194037878b1e7d019603283bb077a06cc7b482c101e202dc0aa837510760c0c58185dd27d221ea032c2c100ca05b47b486450772058c20a83750dca111426a935d036e18620b1c16d1ed20ee41d683290c8a0d7c032801507da04b441583031f4202d49f483a702c61eb4a1b86df0dc61d442228111046a1ab434c4163860602d43e389951016263c4668991112e3da41948645072e315c0c78b0d018606bc1a8835305860d5c372871302c61bea1abc4bf06ae16d21d3c1ad261a16ac0e941b7881e1034079416d86be0fb41a28a39036e1b6c1e383a7079628e431f812d10560c0c99b87b1016a13cc0b6943d0aea264406181af112e36c21d3c345147206dc36d83c710564cdc3d884f3251906de0db83038fc220aa0dbc3a714720d149f4951d1bd60c0c00881b7291e03845818c57075e1b82181c3031fba2c8437043a7947218fc1ba840f025a512a1c8c59d19c10d7e19e8f6905823904721893f018206dc1af837507220a8c1d7903287232ce43709301254d0dd60fb925886bf1b6c59c92a709ea13cc2ba4065858201920b6c5ab098d058e2f4854b247e265446585b50b72202c4c88b2702c6516c310861f02da3fcc272885109650d5e2a586fa869b4a9c3a342c7858e1bea1a5c71505c90bce09689271246331c5e88f310f860ba6237894a85cb2e7c55342df94d61a2453342c98c8a1b440aa83c6858f48fc4c889951152331c4058d9b089a2ffa162c32d028a21848b142bf838a0ffc21142a7804600941ab428d93f210a44ee83d7146109e605f8a9884ef125c0cc4269816a2b8a108c79512ee2f4401287550426082c1088b4d04d22d3c6028b9084d325dc5e8826910be18ac56b950d180909a64c1880912ee2f444bc8c590a8a256c2a88553111a1de43cb883904d22a6c1e68e1306a207340e580d884d317a460287c32a1a1c7c48f425f87c60a8c0ec422f9bd605ea0f9c2010019076618f82de83470f641a841998aea09a4235866b2209049e26188ee815b1c5c867405d8ba6404a016c6471385005600a802d14fa0a9c4bb8b0700ba193a04ac81d066228aa02ec015054e25dc5e88ccb00ba2af40938015005a29f4153897717a23ce470f8b870d6625e42f780950006001c8cd8b830aa9025600a85ef012a2b0c02e8abd024e18ac0168a7d054e25dc5e88f391c3e2e1c35985d313062024583897f16a625e462c8c55137a04cc0cc8a450f8a12cc33f8a3b0656) (ReplayFast.packedGroup 6 0x227c0978ab3130a01840fe402b82c203d40a78161113e005409788030032033c09188fb0c9604b401587e101de05f41188ab30bca0f2c99b807d09c624a40b180fe829f053c0b0c12d02c105f60978b6c82c300640d18161025e1e3c559817d00a209a20d1c01901de0584067812311f604bc042802b002a2acc541854b03650586067801915a1048e3c7816104d2048c00c87e10e1e2b22091c78f02c209a4002812f019e00640d180f500562d2c1f6812327e227045578fc727ca25c2091c02b0fc21b0435c8b250245068e563812d174d05860978019156605840978019010a1efc7d08015072e1e3c0d64161805605820bec02b00322a0c00c8085002a152c09780cf07f604b4a1e899111461efc7d0878f065649a469f824518322832097c12d025e0064077817d0056033c0d1859d15a229bc2908a82825f04bc00c8ac8834700640be81bb154a00ac1c781ab0fc2068a0ddc019154a05f406780190056227c00a8545025e03bc9f881a302762a0c0d9c32b180e29ba0d1c89f002a1514067817d025e00ac00c93f1016a0c1c2f487ee82fb03b407a889f002a033c00c812f27e215140158a830656388485e8a58825f07d46fa812f00560e3a097c12f0b4a3cb40968b2500cd04be097801b0c76118c0be836f12da1ae4822417d8b3a04bc2318573140618ec72092d8825f3bf4097416180322a0a097c12f289e119a097c161068a0304040812e82c33bf405b8466819f033c0d986e7005600641cb878f010a1edc54180150fc202d42f481a3035a2aca067c01903661b9c0b093370bba1ed43f080b5025a03bc0428015019e00ac2f487c3132e20244c8889715060f2c0dd817d036a0fec87341bb8656167441741b3825a058497881b2836f0cac50441b38032021400a81a301de00ac0678161072e1e3c05a8fa10f86264c74c87e7036a2accaed81ad8a96057204dc58f0135068e0b0802b019e163c3f3417b949239a453340cf82c2033c076817b02fb1f8405a8019025a03bc0428ce31322331c00a8ab31cd229620bdc86d02c303d40a787b30fc20a2c2f181610ece00ac44f8019002a15140fe88f482c3053c3f0802b211a0e3c7e7414f81ea02d400c802b113e00542a283970f1e17a40ae8a82820b39241c78f5281eb0064552408b86021b92041ca79230229140538df101b20196921810a8033019444f8083011602d41608019005604b4082817b01ea1eec18a8ccb132205f451c81611c2a053a0b0c89f025a00ac45180b5072e1e3c183801502c205720bec8a3002a18a431f8307065621840b0c545104a128a07ac10500ca020c04580b50582006401583cb07ca05840be8a390c7e42f4665898f119a227c00a80f5028245ec3848a7881eb0d1407a80c101ee047c3bb417da66e19142678e470f1905861e5810500ca020c04580b5005604b40b0417b820a0194041808b016a0064015812d0af61edc18a83cb02c3332c44f83970f1e26444cb88a910120b9400a83fb08420c6453083d502b9022e3f08bb70116308c3ed41058f1e178c0b0810504d10586032889f0bd200520a7c253091a26243cd8c9281e7003c2384083829e01940158083062a15ec3f080b5113e200c00a83970f1e05744034083829e0064015812d00ca227c07980830fc201f481881608107020c0a78065113e200c00a83970f1e02d40aec32b1996047c3f78de31322263c60c81e5112e23342dc85b50156066c21d86f510aa2fb40d18148810703cc0a78065113e200c015812d002a0e5c53c8a7b15022a143d0908d0fc202d419f815d01061404681898f132a2524083842d119a202c28440f3829e019444f8803003200ac096878f0cee03cc53c8a85060e09a43f082630af61edc17f8a7f1c4a03fc3898e1b075e05b207fca610632549c4a089331286194c9d040f3825a0cac07f87e10f6e0bfc1e584e301e5053e032889f0bc63e84082cdd10fc2022c3ed40f3825a0cac40180ff0fc220b40798aa1020a299207fc677002a02d40a78937183d03ce09680ff065619dc4018015105a03cc05a814f05be1c543188c0681e703fc19580f313822abc5359447047e42dc4be80cd07da0fe41fb8e1b121211dc40e82a5229903ce31580f302c70cac0828a67198242dc2c588a1117e241c4ae857f24aa17dc2e989f904e63282082c62b0f1103fe17181b5280503ce01380252ad500661608b2116060b2400c878c80fb2a8c5588a81027603fa010ccd50921006658180190af60604590812d00fa1b341e2830b0116008407980890a5a14ac0b140f38d9a019444f875117d62bea010c065113e005403e8b03003215ec0c08b210d9a0f1404580b507da1c4c1a2842b06520c540b586f90dce00ac09683970f1e200c5f18fa101e61f344c8898f132626544518cc71d32202caed908d119a16e437d942d00422fd421740f3913e00ac096814e81171d040db407d868a10ac1948b03003201941608b21059200ac096889f00fa022c0a787d91ba20ee44f181b6811701f41a282c11642019400c857b062a2c0c0c0808b05921be4015812d113e1a7422286e505520ee45b5817c80fb0d141608b2100ca00642bd83151606060404582c9176e4e3c03e408b860234cc1e2407d868a11fc1948b0302d61be4373802b025a019444f807d011606440d9408b8c32058a03ec12d00ca)) (q (ReplayFast.packedGroup 6 0x21601080191f1204b405f8085011202d404d83ef01ca3044831838f036a03bc5408ac7168a29b2077c12d0042022405a80e5010a026c00c80ef24be0f2c3cf8a8281df02d42d08085004202240728c11071e2544043930d05c204b40da811b20c640ec00c80bf07de155c00280151f120f347db89a914d618ac07680f719f611bc250847f247a2f5406181d706a222644498b53177a217c64283a50e2e1d22076c62b079a0fbc69f87e51142072c62c88cf126e154c50440e58fc2021204dc09b10d902d604480850b4200843f0909d20c61e9c1c780b1800a00843f081230dce006405f8f89025a577409d80b114c2389414f95ec81630f347db89a914ca29ac1ea862b233e0394467870b08a622bc4af88a112862d844f6408993e202160108019017e01dc0768019004202fc03b90bd010a022425389be810b008400c80b5169e16847c48577090e18a431f85950b2242fc46780f70bc6021408f829e811304b400c8021292e02d405f8b4f1f1202c400a85e929fa265c404860d04a21c5431585451f2901ceb018a9c807f0fd4813403b82c2008601f8aff007e00841c59001187e00ec9f88019017e02c400a80ff0a8a1f8405a85e91ffd019e0028014807f019c01f86b907122dcc03982291e95019e096804b007e00ec010822d00ce1f8483180f4807f008401d8ad10076047400a8089025a03bc2a2802127e2006405f833310c2264401f8b730fc22bf405a411d8076021207fc03b1549022601d803f18c62a9201fc03b14de006405f83ef003202fc199803b00422cec4528b5327e204b40778de68077008400c80bf007e00ec0588015066604b404480ff1546293c55383ef14822c2c54e85a1187a2994a40959281ff008401d80b1002a00fc044811d16e602c400a811d0a8a04b400c80bf066604e408b81670bc6179c2f593030fae36441f68b1f02fa0394460895f035a06ac07f41ad94aa3f0c52441ab947e07344d48a6b084627748378b7082fb178c86489ea82cf006405f816314da2b4c52b83ef148636fa0b1c545003202fc19980e5122a249c2da85b90c3e18845fd86cb09ca0514aa7862b10ba37fc5a98453095e2dba09cc019017e0ccc00a80b5169e17a43e3890d01ca264208ec545003202fc19987e1016a2d3c2f48fff16fe1f1c51b8991132a22a4451880b0aba2e5c2ad8da1202a163436580a7023a10cc1698a5681ff28dcaf68a7081cb228c430862b2541022600c86b906b500ee01f8c630076008400c812d051e1f8405a8b4f011250f201dc947025a00fc2d3803b019f3254256847f03722e5201dc5a71ede2be46318f69127e279c00c80bf066600fc631804b0b4e008414785d50fc21e7400a80b5007617a4486846f29fa2f1c4c88a7114d6376c64340899bbe03fa031c6d503ed00fe01f87e1187d013e0e584a4807f58040308019169e008401f80bf016a0e2c0968aff036a50f40588991132a00544018fa11152202c7ff806311ba14046c4862101ee030c0df85ad027100fe00c80bf016a0e2c01085a5025a2d3c0da8aff066602c400a85e91996263c45688cd007e2c0c03185450b6a3ffc25f8629296a1b74371852d095a013a031ce931545013e14882931aaa0e8a01fc06901ca1dfa010c021025a524c11e40218f1e008413487e10032053c0278ab28043013c0108a670d4e04b455a8019017e0fd418c93511a0a230445e801511462f440428da115fa18fc11a871319a90086027812d156a006405f89b9071200fc35787e1016a318c54e949314a2104c0e68ed90bc63e8c2f985f5010a18fcaf58099155e022401089dd21ea018c35983cb0a6e115437491910c4e31a46098927018e0dcc34887fb17ad008605a8019017e230445e88a317a236846718c4b046a1c4c240802080c707344ee8b7121e9013e2bc8163292604b400c8063100625ac02786a10c6e0ec407d81ad146a0fa406787e1007e536c649846f0b02331c4939296819f06ac03980ce809f15e40b1949300c6200c4b58019017e013c5988a4e809f058c35681ad0af204b400c80bf00c60054401896b0cee1e3c0b3804f2532127c3d2894b0fc202d428989ab0f863064083898f1ffe340c46684e682cf018c2bc81632926200c4b5801902cd013e03180150d5a15e40b19493003202fc401896b0f1e06cc134804f02f906ce356812d12d615e428982f3058e0ba42c041ad825a1ea497781aa80c7524c0b1800500c602d44b58579003202fc7bb81ad12d226420d6c9951016263c4568991198e228c454857902c6001405a85b112d6006405f960d10f2150c83d8db924ce44e47ff81070736021452a86a101f506ae05a896b0af2006405f878f07120e2c5a78f77066618044c88995132e30647838101021222a44518cc7101620242a18ae512c6292437e8fff24ce4ca48fc8439079e07b20b1c1630032524c042863f29b61e3464a85d509b243f428e41a3928e02120b1c12d02c60064a498579017e0a3c3f080b5169e33b44c888a30256006405f8ced1322265c40488a302c618fca49857918c61ab41844163a926058a0beca590a962cc20b1cf91002a1a5c4878e07003235d405f4161803213b20a7d4530ed104be3f0882c8247006439a40ff803202fc1999261202a1304a8140f580321f8433140cf8b4e019a015c1ef0b8d006600c802b02c2) (q (ReplayFast.packedGroup 6 0x33e2cd80ce861b16c42f041698b6205a200bc5b1002d05962d88164861716c426f43098b62136a183c5b10c2500562e780148607172c00a40f181e200520abc15700290bfe2e0801485f7176c00a42f38b8a00520a9c15300290ba62e1801482b3056400a415f82be0052172c5d500290b7e2ec801485af182400a42d589ae0052164c60500290b1e26c80148577134400a40b58f0a02d212ec62b1091014e029825c8003000420c42b18b162f82138c5a304e10abe204888885571e1457942a7960209e2067c033019d0a7e2a28948853704244e7428b8f2a0472143c6b7056106661f3819884f713a45e74023804627ea13ac4fb04e9098e0138a1c804b009450c425f80da557212cc027140101fe307807e83ff166c0ff4255870e0952038c2ab00e109462ee9186847b0d0c4254041800a0102118c63706b908b665b813a8423172400a41e18ba200520c9cf8904f2045c7bb83cd023e378c4c78997115a20240d183a3148a108405582b703c2064a0fec0eb208507e61e694e28033006410841f5803211b20f7c0190f5506ee00c84488373006458941b580322c520d9c0190d1506c600c81b0809b00640264041803201020d7c0192b2d06b600c95ca83570064a2641a3803251820cfc019265505f600c946682cf00647074163803234420b0c0190729056e00c8a72827700644e8413980321fa2097c0190b5d04b600c8ade8247006455b411d80322aa208bc019150d041600c8a5c81ff006456a40f580322b32077c0190d8d03b626285bc80ff120c03f40e580320aea06ec8cf126e2cec2a986f1242d02fe3b687d31e4500163798d810fc62d1c05f86f30e6e1cac002818d07d60b54167836525da19146839310817f1bcc3f187370e564f1c3db91fb23a21f6427a923a817712fc2dd40b58c5a18bc0f6409b92f219dc195891111ba233a049c6b51ee502261a28974810b12bc57b40738e4a16244ac406180322b6a028c3dd05362ce2014c02915c2297c1348051159e0184544832b00fa25e462c80730186039c190835306a2314c53a820107961eec6f5825f15b901ce0148ae114be44c4427807280fb1e54134407394be44c46f5841d00e60dd456e407394be44c46f5859f20fa1074039844319e62b72039ca5f2262212c20e844d0bbe00a4570806100a249240608bb302b62b5ca7c940880c301445678269067a4eac9d483e100ea03a442585d50bba37ac2ef844d18d61e64149955d1dee08044bc8a07039e4fa462a81651e2e19645c6862921ba23ea028c7030d8900fe06180e718361eec2b580dd0fd900a600c8755005100ee19991ce806f0f9c3dc4021a57618ac16188cf110e37fc0848943119611542578b6f0b69006601d8019023601ca00cc03b0042021400c80bf0f1e00fc13483ef006e0144ada403b8076006405f83cd00c2225c15388a300421e3c01f8269000a00541f78f8912d64b6c2a58f9f011201f452b8245141901f60448019017e0fbc03088a31f3e1e3c01f8269000a00542a58021006e3e241c6809310c219f43a7807c812725ac7534089803202fc1f7806111463e7c11a878f007e09a400280150a9625ac663803700423e243578ea080c3006405f878f007e09a401d8037118234dc3f0806101261d9c6c240618f1e00fc1348019007602fc1e68005002a04b40108085102e1f8408b86150f021c4c1f788c1223201cc2a58421062622bc884814712563e2404d806114aa2694306862b119e250c57b4073810a2944030c061006d00fe01d8019017e0fbc01b8085025a00fc4608991223650f463e80bb14a100fe01d8019017e0f341f78085007e01cc2f485f3016a29446f88b81011102d6042803700e61efc7d085f50be617a401f8019017e0fbc451803b00423e241e6889706a2029c80a811b03f21ef48998a9d1162210483a947480e7021401f8021003200dc03082ae807f00ec00c80bf07de04b41e68ced132e202444b82a700e624e410988a324aa00847c491ff001e00fc4b18a45057225ac7f1407380e600dc0428aaf1db6018452a4073803202fc1f7807301ca3ddc05a899081cb02143df8037004200647d081a300c256d205ac03b004200647c488a323fe08d444b8073017e0f341f78037010a3ddc157899701ca20244d740738076006405f83cd07de00dc12d808500423e243c7896b19da18044c8898f132e306408481071bc6225c4568809046a003c1d1842103c20c3c0728073034600542a58cc7016901ce676899710120f340078991198e1804083810907de01cc2a180b481cb1aec00c80bf071a0a1c1008938807700840428a7b003202fc1f780371f121e3c01d8269000a01845e2403b8042021401b8061035d00de01b803a816b283423840b18c5e09ea01bc03725e202c201bc037025a00840428019017e001440b8a8107de29b48978ba71f7100de33b8019017e001400a812d0042021440b80b10aae3e243f0809b01ea045c3cf8615079606443c0925f0e260fbc7db8a67131629ac4d4854b120a18ac07688cf0e16041c4a18245006e2512058c0b5007602c403e40b580761f84010810500760014042812d004200643f081230d56096203ec085025a00844f5807c8163006401d8005002a02143df8b51004204b433b809b05f60b5c4b580b102c5026e0028085025e03d2044c19f15f9) (ReplayFast.packedGroup 6 0x18ec0708c1b0f760f2c35e84690cea080413b80c300c214cc541437981e20c0a1bac641091a112a1b7c18d0d3e407438295e486cb11a409680ff04ae19cc0ad820118e50d8e464889286bf1eec1aec3610ae90d6e1b68371045205821aac7e3131a06ec739434b8c6e1a7c59a866c863f0ba407887bb0c7638f499b42cb8d6e0d04165815901e218ec51e866d050e13fc10842cb8d6e0c0c0f082fb05be28f426e882700de146c18f82ca86874ccc3db82df266d0d0631e8d5e867f18dc3528f4c849b1e1c2f48cc90f8500ae59c8fdd0055014664b833d29b61e3417d82df0c8201bc078825f00a22ddc164824c85af04ec359804d0986082c1aa42c985ae0b2400841f9880607e4665432f8422532c00a43279f5a2254a918302861f36c408b427d8b523122129c1dd0845081632194b883bb072c0e28a30828b0e8c1d58367028a1aca0bcc8cd115a44440a1929a816b11d422988c6815b38646e440718d2e2942027c04f0cee045c4d68067015a29fc05a86a90d621e4c5428a6112f225fc4bb898118aa3a644028cc3101607740388a7b13ee11bc541863f0e7647d411a89d7241e0814097862d0c6a195437388c4825f27dc2a5812f0682393c7df82730fe2175a097c9f70d2e14d429b847b11b61de426180a317ea072c5878178813f0c0412986df0dca006c37f8525061101c602780b5022e1e4c4bb8b070d6201c424386bf0b46027c09790ae83bb013c05a81170f2625dc58386b100e2178c5e184870d7e168c04f8597025f03dc087838126e233aa05aca83009e019c31f873b276202d43498a7b12ee11bc6e940ad80ce013c08b86a303e229e43ca8981101602b46df8a4b025e11cc541412f807201244d98a7a815b013c31b86a3022e1e544bb8b0700e2178c5e184870d3208d402b8380811311ec06b883d11bd01c60278a830c7e0ca43c6404f825e02b43c3832915060014542808914fe045c3c98983101225fc74c8979119a2f7462a8a811c4a26b4033804f03ba361c84986550eca113429884e904ba109c2148d4307da0e641e58a77116e3cfc1e083c302d605dc037807116063b4428285dd14f1097627481c50c3a1acc13e85b483bb013c0568a83000a2a140448a7f022e1e4c4c1880912fe2d4c74c8979119a2a0471289ad00ce1ba437581dd0396130c29f88b9038a072c3c386b30b9a20c43b183db0c3a0e720eeca83000a2a140448a7f0dd61ba437380ad0652045c3c98983101225e45ee89ad084e10a41f68399079629dc45b8f3f02ee1eec7688deb14f1013e0568a83000a2a140448a7f022e1e4c4bf8b5312f231545408e25135a019c18b831303ba1ba43ac875d009e2eec642830f0d0e219c19b82d3085a0972187c1170f26260440580670bd618920eec31906260c5c08b87931302202c6c381dd042a218c19c85d2832b17940ca42438b9a234c09a8e271cb9069e3c98981101625fc5a9808d1802114c19c8479043a237c46c80cb0b1209cc849412f9506001454281170f26260440586cb00cd0496128859b266e164461184f0815b2a0c0028a85011229fc08b879312fe2d4c74c8979150238944d68067119e24dc2a2854b0aa629e453d8125025e11bc0d38bdb0b3616443b686111846087405687170a6a1b9c5dd8fbf29ba08d4530822f1bfa0fb406e421d88f2236c46f8779048616220d3c0670a9629ec2a28a791506045c3c98983032207142f581f7034e29dc5ed82510b360c3a097c0670a9629ec2a28a790aa62a0c0028a85011229fc08b879312fe2d4c4c18a81135a32143898bdb04a2166c097821d0bd6069c53b830f85822d0499b822f0e0213c210eca83000a2a145408117011229fc3c9897f16a6321438b8c83135a0b4a097cc850e2e320c0e282d2824b019c0448e25022e2a0c0028a8514fe1e4c4bc88cf0a9629ec2a28a79150225fc5a989ad01ee2e542378c8306f203763c98979119e154c2a28937130620244bb8b0718aa0df412286f111a203445c286590dd2115a068c37d048a436c06e4089861e022204ec66d0ce61af44c340898112045c542809d01a229840218a81047e123a068c04300ce087408b80490d7a292c0e6879912ee26046618c4f1016049407b80d11806373a068ca7b178627dcaf98624813b02240218067022e127c0978799009226045258c4f1016073409280f7013a327c53d409d822e373c2f185988113019c08b8a85043a26b404e87991302260c4058809025e1af419385a30b36292c53c81cd011a0ce46e786cb0c4e03442f185310a6e12dc4fc847f084e10a41f683f307962a0c3ef8a7703ee39c404443279302202c4bb8cc314f62f0c4fb89b308de29e425b85a90a6234e4525412f822e1e644bb8cc30c962a04033831514f62f0c4fb8475025e16a46e78a4a825f29ec2a58bc3022e1e644c0880b12ee330c53c812f011a3e046009139141e046c190d053205d0c562d186be813b019c08b821d013a1e4c540897f100a2a0c5428a610632298400682012411027608b80670d7a337425e853109f6316c53c87931366260453d880b0c4e0274870421d822e11342348ec714f1027635e81172312337404e84bd08fe01acaeb84fb0cea316c10e8a792492023406189a2861f001454140b58f2a045a02ac7830169014e02a805282330cac08c40b1828a02c2000c32f0001))))) (q (q (q (ReplayFast.packedGroup 6 0x12e13b8016806f2f2432e40178176266400b80e90b5200cc347820123be15cc2269426802f005c01b89992746019c05d804b1bd617741a681b3192a116c0b8861b08de033c3cc897719861df20b8c17100cd02e61de86b127ae0c2a025c7bb0aea119422d823d0e21005e01b89992746019c05d83490aae02e46f585dd0ace0ad4127804b27e22f6c00b8541019e1e3418e93570bc61b9c16d819f06d61e4c12d8bdf12f226040408c55119a202c0eb82b30c2e195c32a821510d2235447b85b50aa615443d1424f80ce559ca6d878d01020cf40b883bc817300dc4cc80b9009505c618585250a4e57f2025d581017500de05d804b006601d43478037052605c417281c31ebe2b720e1c3ed1de62d3a0b8d4630097012c01b81c31bd605c42cd857308b608f664a81b282e3070c02582e501760d343ca8b4f12ee26045e8880b02e1070e025832f006e1c1c3b785710aea116c2498c9506e20db40b0821b04da1a6c6be40df802a3eb4181404b81be0eec172856b009602ec0e1824e83ff0b4c1be41c3909e03ac128806f0b360cf411e81c316f6067c04086c308fe07fc29e80111e8e1642025c0bb0a2e012ca368e908097166c243804b2ace1ac41d843bb81d60da21d4c2fd0df50da61d4832f82721ee206fc0bb0f2a25dc4c08bd110160eec17280df169e05c617e836881bf0eec4bb8bd105ca037c2b3856b067a08f40e18081033e1e3422381710a620cba06fc0df0a2d0eee4bb8bd101d60a0c5a783a70753314c3dd43a78776145a197c98110160c9e17e861e85070a0c64b4285865e0c9c2b64165867a3cfc151825f039e4fa40b2830905090da6602876a860f0b941838deb0bbe0a3c09c836903aa0f9c1b08115082605a40de43698c8a1cb47c292ed09aa0a7400841b386e2087c0d9434d87ce17746f5823d04490c961698bcc836706cc1b84225867a13240d9c22503650bf62f285e9157109de3dd828f0de604e2068ca9707de0ccc068412b82562a5a127c79512ee2f4456e8b4f180901b656792e115ad00de01b806d0271074e074824e808f47441f0870d08d6011c5ab8574817702ec0968061051e09dc07a813b0272019c0e980e928c637ac2ee87b10f5a2eb415a815b063200cc2d4868f165e15cc10082cd01fe116c3158933047e1c4c38c871704ca1b8440288770612230c4af852526ee0fb451441d381760184147813900ce04140e98deb0f621d3409180cf0f1a0bf41d3822502c10bf67b4893f06e1074e05d8061051e04e4033815504f2063c2cd8f6f15f1063e08281230a9606e4598415587c20cf464b813f18ae1bfc1a681d301d605840c784c90436055422d85748177018414793a30de609a419280e906d20b946f585df0f622eb489585e902b626444c788a3119a02ec13c81af0c7e1ca497682cd033e1aa417e40bb867a0a8c12f8a07028202ec988436981d2093c8824325a74606ac13480610de604140e6832516ce0b921b0c6f306b20a3c3d88deb067a45540cf81c303650c9664b91050f7606c413c83cb21ea22fc45e88ad17a20e9489581410576005218ec5931936164216ecbdb27de2d043b693a52b310a663b68f9b1e421f7a05cc7b90b362be405c81611e2502e69d1859b15f2536c05c427787ce018459586f903322de41f091d106c215a41d4406d8e060f9c882819904ee1eec035806d06d23242144cf5f14bd0a16396931085071ee46298138849f11942b741a5834a4b220e3c1c713f1092e33982010a65086605380d8832b17ac359417f87ee24b20b3c98310122914144412999862c1c0ca40b98b36094406780ef23a208941b880178172005a077c711031102e65ed82510a82166c09480ef02ce07fc0bf80b904320b743d883d48433013c061861117b6166cad380610f2a0f244bc8a9114c6093c549417f81024744789412984a2166c094829923a2089406781ff08fe3d9c141836a802f09445ed87e30a82166c7678593002e04a419292b92b5e197a00bc0610b36164c2c8847f289e094400b84ad23a2087c0cf40178b36164c2c8847f289e01a40618067009e45e41e4810f12a2005c0bf8a94825301a41ed82990b2645e4a27804912a204a410c824b063a0a121edc47f0e6601247b343c9865a0f3487542998f9e1db418e88ab07920a6405c43d584a206245ed80670ada15c43dd910508b6030c1e59337009e0c241ea83db11062a521edc251031215c42b6845b00ce2f6c184806107ab53641e0944f0b250f263b687d30f9e3c5445580b9817235f20c4c06f1bd615c40c487ba878318443b68bdb0b3653ec61194dd045d0efe13c81b11f990eee60283ba877b116c5ba43bb85ca1efc09c8c0d07731ed43dc82dd04220c0c5b4952087671adc33c43b199b616421d7c11d154229046c343ad8c52058c36f43a78f16191c322877281e305641ce8f8701e10e7616386450db9091e2048721048e134a1cdc78b0c8a03c41e3402188ee00821ccc6371d050e5615487430dbd0b5631f873d05a90e3e1c786dc87231b74a05838f857601ba1c6c00500c10426084810700990e2e0ac830287130aec10843858e264bb216ac2d50db90b462a5923f05a2145494f87f11815012e2cd91352752121c767804b096a13ec28f8540870301841db8801070211a435e867104022b9c0618cb515050e061db87d51002) (ReplayFast.packedGroup 6 0x19c2a5806d0b0211bc027806515921e544bc8c5918aa2e3c0338981101600a42a5919b12ee330c34b8b930cee2c1c4bf8e9906562bc4314862d23be04bc1a2925503da29bc27180b8812b005c3ca897719860064033806d009e2604405897900520252032c11300c902569988acb139a019c2a58581072e0254569862b08ea2bc4198842e812b4cc4237811315b2019603380650e7618fc8fa8d2f013d01b600b80192662013c03385e305c617942f585e7155e26e4033806d1562237403ac79512fe2d4c4bc832b126e2bc42a9821d064901b65598065965e3c041a283bd09aa2d02019c47524aa041c12180848053072c64f4019805200cc567801709322a2454d83cd00fa25e462c8351018609a4698851700ca166c2b8801905c9019600b849915122a6c1e6807d12f231641a880c304d2489469889831012260440585170eaa515412d8ab9003224ac1e682e50ae216a452f81cd2232188470983f10bda309201bd109028e06da019c029002e155c01b806d0af20194036859b002e00dc08b802904f20f341fa82e50ae2030c01985e30f8e264444b830e80670b9489a845b0b3615c40198251060605049ee80b70e96054c458864705420e12036c017006e045c0148279079a0fd419680f50276155c0dc81231eee409c4c8898f020a225c45681a300da36dc0bc81470c5a06da036c5a9002e045c13c83cd05ca15c4061830e806f2fbc895803717de33e201bc03705ca166c2b88029002e0c0c9ee86cf20c900de00b80290f2a25e44bb8c5917a2330c01b8075180a35eca2894c705ea1f044668f77029a2a344fb854b2336040404a82d0806f005c3ca8979005225dc5e888ad05ca332c2f18bc3292a0c0c1fa95528053005c07482690a2e0304128859b00524cdc08d803700da37ac2ef8dcf0e66178c1a28add054604540e7872c80db03a413480c104a24cdc2cd91350f7615c41b4844d08b61b9c070820500d900de07580368183005c0748acf00fa26044058977198625e44668c590a2e1d5454480c105fa2ae44fb854b13aa0cac9128c9f064e072c285812709ca16d2060c2e50182039c3b540e9802e03c407a813704a2166c99b812b105603ac09c85e912261bcc07f81890546057c4c7862b0b36045c19580e882bf1f1c3e183ed0e2613c201bc59b002e0b940738036826f03c407a8017022e048c0dc812b105603ac09c854b0de63b6c3f781050c52058c2d48cff005a08ba095c0f100c10456151825119fe4c44322918b061103c675180f0820310d42da40958c560252078c01705ca03ac07380f10b3600de89a80370ae103c60608b3681cf16a413e8571266e039c1b440eb85ca20ac09c86f30f76005499b40c185ca005c2f1830302b20da41f1933708ca0882032c5e904f20fd408b83cd199603041568991131e265c08f88a302f22024051821912560192074d0111bde056c10081d8819f419496c88ea81830c3c5d888928177191426786dc802b0aec00a80b381e2057c396407594f617e45914071905609f45d19338806f419406f4017802e47442ee81d3006d012e4bc8977130622b45e88b0719862024602842113aa2b3c54d8ab9066613841d1854b05fa05e457882b700a9011e21084230382071a01bc01723a2177402384e307c20f2c05d803700ce4e8c12880710f2a25dc661804a80e301d43ca89771302260c5838cc3189e2024a2d842108460c5c0e681c50396553c528807100aa269c2a5837715e101d69108a5a80970fbc075404387de2a5a01bc01707c22d3c1e580bb006e010c5a78f5e806f00dc00b91d107c22d3c2ee83cb01760aec10885e317a6010a01bc01707c22d3c1e580bb006e488414440378176005c1f091d109c60f2c3ca8981189e516c4c1880912ee2f444bc88ad169e00dc021d22114bd00de66585f5152a108421181cb016500ce1428570802f02ec00b828f006e03a42d4803303320dc403a82010526012c03393a3019e37ac2ef85dd0f5a087c2b98b2f089a116c021807f12a20c24a7d404380ce1e644bc8977119a2c1c66180432a061a5c07b80c1028232b2021c79912fe201409f8b3902aa07449e68629026e2f2c0218acb14d6511c13540cfa8c600da025c037006601d400b80e903320dc4149828f0176070c02582e51bd6177c2ee87ad0272059440a879912ee2f445838c05129d02062a08e290e821b82031ca5b05c6373a01bc017006e0a3c3d683590bbe07541f385dd1bd60b9405d8081044a06cc3c58329192a033c2158169060e04549d1806325da1b7414882cd053a13542228373002205840c88d2f0f3225e44bb8981115a2c1c6618c4f101604ac45d945b0d9603ac6d083ef1aea0b4c05583aa81d729347348a8c81bb18ac06e4081802e00dc14787ad06b2177c1f385dd1bd60b9405d83490186159c040864501d64e8c760810102aa067c067878c833f2ee43cc8b071302313ca2d9587025622ecadf862b066603761f780dc82ab0cf409f81f719fd0406322873b09021fd4976869d0d620c02075c017006e0a3c3d683590102159c2b580c307ce0b9405d8139060e0d8423f80eb00863ac425c40eb969e1e4c4bb898117a2313c6028c9914bd00de025801718ae03ac3dd86e7165602ec0aa81fd0aea113422d8c9506e22cbc10080370f32270452a8aaf27fa2b1c4bb810109f1)) (q (ReplayFast.packedGroup 6 0x40a019c017151200cc53b90570066003c00c870305ca1eec234835d166500ce00b8bab002e03ac5414019801e145c09c8e3f0e1e2a541fa8bef074d003e007803701fe005c00c804f009209e407a80670aae07d40ad8043025a018401d812320f200cc4a1803c806709e41f7862b079a0cb409d8c5518b222b44679525069e068c1058032807703fc13c832d00ea0fbc31583cd0276152c72681b5165a233c01d82c5117a224c12289430536041c5228351190a036441a85cc808703d4315827900ce1f8c68981bb1afe314c40c81852086048c0c7854b086e03dc01d40378032012400780f5002e00dc45088bf00860184317862d04f2013c1e68005025a01a433b813b20f247e46d0887101c20282021c019001e0e340078043025901a61f8916a8087003c00b8019009e012413c8037117e22841e6832d00ce0fbc8fc8d371be2108452281bf020a0c4c030814f0e7618fc0218893177a068c1d1814105221b7c97687ad273d010e082815b0cee0cb407a855706a20d3c10580390246152c5968219049221bc41c4037802e0064027800f01ea012413c832d079a31641a7820b0426277c0ad88ad00ce04ec1f781a307460a44021812d006e18a4030862d24e6194439d89e10dca14dc25f84ee80873aec39888ab00e100de45680170032013c007804904f20f34033832d07de068c62c80f50276155c46780338286051c1f783cd0aa216cc4f081b70a6e446489f8d38801f012400b8019009e019c2ab800f00662a44563832d079a1e4c875897912ee260c583880915223164698832d13824ff401b90e3014e0aaa01bc3cd065a31644568937119e34c41a891090746154c2d9814303b6373c3cb88392ae500ce02480171f12003c00c804f00ce155c019804320f21e4c4bc897f1306315462c88ad16a620246539225006e233c2a9855101de00f454940378c5618b4549860d07de0f3408d8a45006d00f603382510b362f6c01e8309045e1c041e094fb0b2640e4008403d97b6019c12883090b36191c3c681fb007a1b9423784cc8087012400b8f89001e006402780430f2a25e462c945118b2019c2a885530aae260c4048a95079a34c41a8820b0f2e20e469b81cb0151010e9f88af08067012400b8f89001e006402780670f2a08b44bc897f12ee260462a8c59115a2d4c5838cc3101601a4002804300660f3469880950416152c4ad8ab1110201d41f79176812b1e544bc8c59045a25dc62a897f16a626044058033079a0d440338cc30182233c4dd88dc8067330c58380670aae2a3454985e513ee00cc34b4043956a2b4c02185f7126e2852034c0170032013c0248f8900ce155c03440818f46216a007c0170032013c007804915220f340408005159618fc033855720f24ff407489c1155e1e542f2898102ce202c891400f8102005c024801920f2025459780e1017a019c2a8854b0aa619dc027879312f225dc4c18c59160e20245d9800e81df0f3469890eb0416256c378888110660bb42d98dcf22dd003ea288a8d079a34c44ef8da10416003a04ac081002e012400c90790c7e0254074c78d01c202f45d940e78c5a21c204ac081002e012400c90791f12013c002867700ce025407080a101810386597863f0e76019c0fd936525da1b940358523061103063ca8979119e18b48cd8c59244a260440588ad045a019c2ab89d30f4620cc44280c1079a0bb41a889e1185245ba060c79512f2233c316822d23361e5c42b8981101625dc6618b07119a019c54689f70052495451781490b7902563ca8983101225dc6618b07045a0b8c54b8ab51f4e0f3468b906d04c2368408380f2801f003c4384081802e012400c8ac9009e019c2ab87951f1202042a8855312f23164a28898310122a54a8b83cd148a37c40db40818f2a25e462c94511306202445688cf0c5a2a54a8b83cd148a37c401b40718fc6305439c8eba80d31e544bc8c5928a225dc66188cd1566152c578862d0bca1a5c54a8db3020e44441e681b68093006402482510b362f6c038933716820b0411780690e02043203ac4af16aa15fa038c251266e2f6c2cd933100ce03bc18582dd068a116c1ab406d83ba189a032c5eb0bce01d2024c06d03720064998812d024603d400b804f00ce019407f8061065601242a589070b0211d42fb8fa712862494450882b0c5604ec2ab8a2324aa15fc734810705360fb40bf8085020a082c46987130b522e8c09a899d09e1012600c806d0246019403080f501fe06e400b804f266204b462a9525065618ac033854b027601244fb8eb3198e1c6449380b68093005c0279331105618ac033846f12ae04142d48ba3202201c46f7815b1bd6177c2ee87b1040201241518081163612ec25a82810ad64242032c06500c101b600c8017009e01b404a8aaf156601945589331156a26e403380b98f2a25e462c8c55171e26044058977160e0cac2bf80b78c42187c365853703b90196032847d165d026e3ca89771986160423a898310122604405897918aa090c0d281c5195d025600b8019009e019c3ca897719861a5c4bc8c55012a329c05b8ac712ee330c2fb854b160e25e49f2857f24aa041c04d89f5119d02de00c8095002e1e544bc8c55194e01b4033897719861a5c2a5858100ce152c466809f119e041c37b409f8656013a04ac095002e1e544bb8cc30032) (ReplayFast.packedGroup 6 0x4e428b87130e2a1c7404a80c5024e26444c788cd0356145c00980c101fe18fc08b800f023a04b4031812b0a8a16d425f8487019e34bc045412b8182004c09c8517022a064a031c8a30246150c8ce8062824f145c09c80130182003c08e80c51996145a062c117025a1c5407f81b90bd21f0408a827902fa417401c8104812b004c060812d0a2e1c5407f863f0e3a1c6c38980f5001e047409c91fb01e615142f480c51322263c4ca8cc7119a202c2da8dbf097e041436e86e516061bfc0c5818703de0a4c18084c9019e025409140c5a25603ca060c139002603140928713001e002c3c98983101225dc5e8897918b22f7437c87b5173206341e586390182145c15f8e9115fa03e4a6f8a97136229dc1f58121056a0b3c50586490ea20a9c17082b9232d049637c87b51732063431c86df0dba0b3c5b4806e82432e74a9c40c58a2e03146e341038c5639ec62c8bdd18aa2e0c3e28e1f103e1ffc09995391f8a206a062c00f0a2e0304062879312f23154653897717a243c487281210e2a040c5634121818a145c06090e5001e43c4009879312f231546538983101225dc5e8813915962b4c4b2810d1eee2a5c08ac57b05f60b7c99b8f40821b1c8438f85f50f822e0c5228bf90fed031606080130272145c00780f3018a43c474840c58f2225dc4c08bd110160e7c06240c1802604e406081098d460832060cbef0a2e030467140c58f2225e446680f31e72360c2f4808d22f627fc48f40c18182145c38980c5002604e43ca897912ee260c0848b071012043489580f314fe03dc327410d8a2e004c09c871d0e360fec89580f3021a1bac3748759084e0774089c22d1359043662a863f24ee332c38985e30206121c69783150b2104260608517018a06a44bc8bdd021a260440585170e3a1c6c08486eb0dd21d5c036410d90f226e2084c517002604e44bc8c5524ee44ac0798ccb02062f0a079d1fb05f60b7c8e88f40818b145c671800f15420304007851719fa1c4c3ca897f12ee201458380130c7e145c0078487019e312c697823515162ebc02140c197de145c06080c50f2a25dc5838713002603cc07bc235019d03ce97e80130a2e370c3278baf1509031628b82e30189004e0098060802f44e489184b280271e4428b8013269625da009c79512ee2f4407980170272145ca5b8a95180a1f1c2f183b905be0bec0378c1b067e004c03b40f397de005c56c80f717e2145c9118f391d8a1acc43f813918b222b4a5b8a9501e6301454187b70f6a0b7c8e840f797de003c00b8ad90a2e2a9409c8791130620244bc92231e723b143598eab0dce272456494b7152a00ec3e385e30772140c4b0806f08aa0ad41b38252802f04e400b933301ee1edc99b84ff136d03de09c80172666003c60d82fb154a15143ca897917ba156c4c0880b12ee2f44466851715b23b142f4839f0c42097430f40178272145c007801702022a945418ac90f2a25dc5e8897915b227240814017801e1b9c755810907c20cf407b850300de2d6ca6d878d002e190406d4109954a1e545648517150625dc5e8897918aa2b6493b810398aa31645c78bdd1d8a3ce49118b830d661fdc3ff953882030f843db40f9a6660d0c17d8c1a81ef0f8414140f3865a0f348bb8d3081e31514a9c40efa48a03ae6da89e481d3003c55240e784f203ec12a86a3035e056a070ca9b01f6100421e8a8881b317ec28885b4819f121c79a40c5a5fa1f1a060d2fd0f8902f62138e77084502a6285850d111d025645181b110c24bec317862d0211018e2a1813b035634fc9348a1b0fde041c07340498d66174c261827308aa3972021ca65266a483a01fc9f904e61d8201dc5450f26260c404897917ba00dc1b38727084605cc68e40378a8a3f1200ccb03071d005eab095e32365003e00b800f0032045c01b835508d2018437c8639001a027410086df0e2607dc0c8812d04ae056c18c81f101fe04ec1958365047e099443a887310ee3164583895f234a3e342bf88110ec500de00780370df238fc31c8e95027100de0308019802e0064027800f006e11a40f8803b007e1be431c800d04ae08043c9897912fe31644028d312a6100fe00780170032013c01b803b070211a43ca8979130631644048a95065a0f341a880c30ae616a45a1403b931a39cc3818deb05b22cca01bc0170032003c01b93310df218e412b8469001a0804027879312fe1c3c02187d112ee330c74c897918b21c4c59480670c9600ec65d8a391bd60ca43d78445056a2ed41a983d9024a030c66f85a900c605ec7df8d9d0a6e1bba01bc049001e0064998838103e21c3c00b80670c9600dc6f585df0bba1ec415a803f15a22acc3ca8981101625dc661897f1d3217940148c330bee187c56c8537139229bc92586ef0e32367201fd331009e119c2cd8bdb05ba2d04194803f019d00de0078469002e006401b804e8093003c38787ad226e38ba021c63919fe37ac01dc6390df21eec1e5933708d615d4061824a80670e647c74019801e005c00c8703006611a43628b3306be0edca2a80770c1654ca019c033001e00643818017007611a474a86b50d8a2ccc3c5863d00861e544bc8977130231645e88b0710160af41db83a9068e0fb44d094108087119c12882f9130e14a201ec0c501f2048201dc033001e006438182e50f764cdc23580378656))) (q (q (ReplayFast.packedGroup 6 0xb40f082a3058e1cba031c00b1226004a01ac5e30129006600f82690016004c031827901ea006407f862b036206ac007811d027601cc3e38fff1322263c4ca89970a8e152445188ad101620246d090150afe44e412286f510aa220401a90ef07420a52039c01f04d2002c009806304f203d400c80ff0c5606c41a481ab001e047409d86f30bc617cc2fa8095220a0bec03782b500a222bc46089271322022c202862b0ba61acc419885310fe12cc22a8dff0a92259c0a586c9075622848388c5517ba196c3f995591d710146451886112ce3682020c51900e5005616f8014805b0254181802585f601ba00fc01300161d54007802d13aa2aac567879512f225dc4c18bdd160e20240208ad70c5601445a78a9b17f23684a8c82450116007c03d8fc50049022e0e583d10845009601289fd2ae101ee31587fd13d22534ab88bcb08aa1bb2028c62b0f2a2604405897918b22f7462a89d50eaa018c544832b02424c5c4e38b8315e201441e987ff13fa13ac0bf8c6f0c3d0146195879512ee2c1c1be824516760dfc2bf811912f2315462c931717ba048431589811016313c4e38af107a61ffc4fe8eb9108227cc57440418026002c0208019015e5152016c00b0eaa003c03d80b1005a2d3c0288f890f2a25dc5838bd112f2044c6718f391872022c0478097119e259c1be40bd8be617d42c38079108a224405e81cd22663472016c01300161e544bb8bd107f61bcc3e287c70e26178c1ce802d06f20bec16f806f07224cdc151839a816301ec3ca8977160e2f4400587550cee02bc5a78f8901dd02be009800b0de61ca431f86dd05760e740598e15005a0e441a29337078630ec17d837880f71e544bc897717a2332c007800b0eaa0064009806300a22d3c045808f19c61bcc2f18333012a441417d806f056a17d42f98e1f0ba6222c2f7879517fa25dc4c1831b160e202421381cd00f5025e33d8918811f2a444d887950c5625e44bb824717a62f7458385f30bea1a1c00e8af112ce47fa00ec78713960072045ca930f2a0ccc7d289770bea2f4458380ea80a32a8c14583fb12f225dc4c18bd1160e202454594df1eee54646768405080e146403d85d300a1018e37980b307c2325c59c82fb05be541a00cc00b00261bcc394863f05aa47f41ce86df057632548e8910505f60bfc179801907220a84166829d08260dc400880db289e060c0de40138026018201cc54517ba00e2009c0130f2a25dc5e8912b15b9004e56e800b0eaa0fec3ca897912ee260c5e88b07101231f40098a9519c630e479c83331e7601ec2e989ef17fa01460e6888b0179004e0058add07f61e544bb8bd118fa2acc4bc8c5900260144568806315060cac047949880c7002c56e800f154a0fec3ca897717a231f455980130e06018c04582c880a31c0c4108051068a2a0c1a5808f81f21c0c16586b706820b2418f808f0f763f7417d82df0f160a1a047c3cb0f6236ec06f904681170cf41f08c9705d23f72031c00b00261c0c19e83e1192e0b2c17d82df00de08ac2ac836b0e46058422683110ce5004e009806080af23c429c401380262b72029c1cb02ee09fc214842311da0b9c2e94039919a15745f6917a80272cdc2f48ac9001e004c01c8aa50f2a260c404897717a225fc5a9897900a62724541810315a1014e3ca8983101225e44e48a83021a2b4201cc013001e2a9400587551b8e0d2456487c10bea17cc2f78ad10f2a1c844bc897713062f7458388090072046c071808e80731e542f985f50b1223cc4c0880b14b2361451d827e8027371c33b93ed0bea17cc2f1800b0eaa004c3ca897717a22c1c4f780971505004e0058013152a1e544bb8b0700ae4052009d4db00a20f8462981592365002e00785170272004c060811d0072002c08b8053072e03e42a285e902b9014e00981390072002c060864902f900e6060803901fe018c007811d025a04ec28b80f5011602c42a287c3174226444c78993049a02bc34888a91bb6289c4668e9918fe321c2b085b520de014c0f180d902de10d44ec40b18116030400981390a2e03cc092801302720452045c039018203d407f8063001e047409680130272145c2f185e90be617d40798117011609e404a80b105f60e2a058d337002604e47a0409585be0e22045c62b07ea2bf419683cd1322263c4c988610d22225c6ed88ad1d32151c2a4952518fe0e8c83782eb05ad00e60098139021202c4062899111520304045811701ea19dc031800f023a04b409d8517024e15148e48095020a00e450d815a824f02c4060808b002604e408a8517024b09e41fa81928163030428b85e9016203144cb8809131e22b44c888970116045c07a800f023a004c09c8115148a09e419683cd22120c3c871834f07460334acd4063802604e4389812500c5031606080630a2e03140d587ca818b018c28b87c50163030428b85e9002604e41fa811504f1022e33b8063018203d4007811d025a04ec00981390a2e03cc2a285e90116263c4ca88cd101645ec2da8dbf020a02545d7803904f2056c8d181b1077e1bac15780b0812b04742a285e9131e23342da917b132222a44ca880b198e264c09d8123053e00dc19c83271e6218842ad86cb17ea27e4517825d146621841fe81e68117030428b8139002603cc2f487c9175e09e2031c0c101ea003c08e812d0026) (ReplayFast.packedGroup 6 0xd2400780270016019c2a280050f2a25e45ee855b1302202c19c855d172e260c4048977160e25fc74c88ad0f7e007c00c802b0d9600b4315801c805b114c5838545152636846ba83ef0116098400980a3079e098a015ca9709362b4a00cc00b00ce0ce42a28bdd0aba156c5cb803718aa00143df86770e7600ac365801d0f0a1934328922f0032174c51080cb007d00762a28bdd0ab6114c2ae8b97006e23344678333003a21544728bed01d900ae54b80f71b41007e3ca898110160ce42a2897917ba156c5cb8983101225dc6618b0712fe2d4c74c8c55003e19dc315802b01a21b2c25782090d0d007e2a28bdd0ab6114c19c855d172e233401686cb006a2a3433083ef003d00d673489f70d2e00a40838088805b151454b82e3156a0ccc82984e72635009e002834900ce26d45538a8b0f220ccc4bb80dd160e330c5518da10e7608d48fa846f13ee033c54e402580160054002834900ce003c1f0833d027e07dc01289c115962a843ca854512f225fc4bb8981130602345ee8b53160e330c40588090ab60ce436580270af22edc05f8baf0fbe2b1c1f680a7005e00b4216821c805f1e1421981fe805b029c73d868501c60b4c0e68cb1089e27e421340278a8a156c0468aaf0bca39a4014863500620c82012c02500160054033854507c20cf409f81f7005a2edc05f8baf25561f7c00883ed0f2230044bc897f12ee2604013845317ba2d4c583880b0aba0ce419e8507176e02fc053802f0c560b4c3428cb9070500be19e8bb7017e120c720807f11c2295c29781cd1ac5006632b87850ff60062016c0250016005400280670a8a0d243df879512f225fc4bb898118aa2f7474c8b5310161574061855904022ebc015c5450ab6114c2ae8b97006e330c583802b0c9a00b40178ab50d961bac0d381c91cf500be66185450bca39a44fb8f8100522e94829812901ae2eec41c875700ad00b65698ab10d961bac2f289f70bae005a015c3390cae55c43c288dd15a648bc01486cb1442122a012c00b002a0cf43df800f00562d44012402b801e002c00a8005154e1e444c0880b00ce1b2c4c1880912ee2c1c4bf8b531d3225e462a89b507c20cf409f81f706922edc05f87df07da2ebc55184af17f202dc51485eb0ba6218c01586e904e601b43ae817480570ebc47e8214804b00143c88977198625fc5a98aa7136a019c54e85e504661a5c0838b2f1546026c0424015801600543f1802500ce003c5528a950f2a15141998979119e18a49f8856500e100969a683e1067a040462994a3030200aa00acac90016019c56c87911302202c4bb8b0712fe3a644bc8bdd01d215145cb8015072e1b2ca8b83390666007e01d9207003348bc35940158016019c56c879112f22f740748b97006e15144c0880b12ee2c1c4bf8e99119a2a54046833907c20cf40618c010d961564229802b028216f426288e911ca162400e9207245d004e199806923f20e940a388708017005400780190c96002c00f813b04d2047408b85e9225615141958df9023e1fbc4c783b50222079446685b522f610ec055819b0f2e2114085400b8026006431c80150016003c1a48cb3003e09a408e81ab02b617a489585451322263c4ca88a3119a202c2da8dbf097e47f4394872d035e009200fc00b0026006400a800f003e2aac2a2879512f22f742ad844d0125006600a800b00261bcc007802d003200d4134811d01ea17a46c185451ffe00bc4c7403587de0e5c7af8aab159e15143ca83331a3a25dc4c18c0115e22c1c130880908aa18ac053808b15ae098c48983cf009500b60168269023a03d408b912b0bd215144c787ef005f23343148163064500b63aa8ea313aa2aac5678a8900fa1514046832b12f2035406682b11802239c1eb845513fa12cc4e98d86803300540078349003209a408e81ab04f217a42a2912b07c20cf44c78995119a202c2dc8dbf0282309c7ee8417004b06444c888a31152263c2a2829f0aba00e4053802e8033005400c8b4f1ebe2a6a00cc0150016004c379800f07c2325c19e8019003e2aac2a28dcf1a3a297c061855928560a4c1e38a07030205b4186401f9d46005200cc00b00260cf41f080150eaa003c00c89d515562b3c2a285e70bd61e546008d1d175e26044c1845501862b5c40588090ab20db402982012ae227f45fc8f5b03860734149838714bd00662f480158026006431c800b0de6005400f8025022e09a413c83cd04061adc1a084010cda3454100822708ba0a1c49c8157112600b45e8901a804b002c00986f30032005400f802500ee1adc2008341044e18e4336845d1a2a0a1c0ab802d0bc63e945ac80e0804b3e245a7801300161d540078a9b13622a2c3ca897717a22c1c8ff837f18fa08d40128a9317fa15fc6658795130620242f985f512ce02f2012c7290279007e35a80fa8033007c07a800f023a09a400580130de606ac00c8117065600d400a8279079a1f1c0fc8991131e265c1488897115a20241d68dbb20ea438c75a89c72b35005600580130de60054009800b0de602cc99b893d00e6009461d82a9073650da012d337078a0a8c01287ba806b007c00c8117065606ac07a800f023a09a409d801300161d542f181b90be617d401a806301fe18ac039827903ea0f3402888af118226441d1842115fa0bbc15b8a2d0ee901ce37980b3266e)) (q (ReplayFast.packedGroup 6 0x2f740788983101226044058977160e23344bf8113003a4f945658339119e3ebc2ad86cb16ca10cc74c913b13f20a343b1825904ba07940f483f705ed00763ca89791fa21e143ca897918b22f7401b9225233618b4011819706a5004e0898aa1009e0cac0028aa70cee1e544c1880912ee2c1c4bc88ad00ce233c8cd862d003a004c545401d80ce013c3ca8977160e330c4c0880b000a2a9c4bc8c590656489400e8a9d0e7625fc4028b490132033c11a8042803b179492a80292246015200dc00b00ce03a400a804f06562b243ca89790a8a233c62c8bdd0c5e18b401b92250046023200cc21307ae36ea009c3cd07de004c6d040158016019c0078015023a00642a2801b04f206c41f7801d01fe007c002812d004a056c59d823f063222844528bdd100a156c1328027889a07ca012c01f0032006c35e80fa803b0064005801f0df2007200dc019067a32ec00f40198016019c0078015023a03d400c85790a8a04ec00d80ff0c56007c002812d004e09e40d883ef10ba37fc43088cf10be039459f8b5308aa114c45788c1124e241c47c84af06721b2c2ae858900f21acc0a280c3004a237c442836703de11e483881bf190a10945c240278016007c0028015025a019c007811d003215141f0833d027e07dc5db80bf25561f7c00883ed004e01fc0ad810502c24d441b6833b1181009e005801f067a0f8409f801903ee2edc05f92ab0022141c3ef83ed072e006c0028015025a03d407f862b00ce003c08e854502760d240138105039a12ac241802b147216644708131289e14bc12f85590a6214ec100862700de2404493892f02d61a4422a8809170a011c37588b680570f8449e821b148d009609d8105018e0b4c385401b802a002c033800f023a03d400c85450276007c0028baf0e7618fc096827907de00940ad8319090e033c2088235060212fc97686df00d61b9c00d8f010bc61db42da82e1122a245c48d88771d3220244eb860680375084699801b0611009631f873b258100862f3819480330054091800b00ce003c08e8545027606e46e281050042006413c81b107de007c00286f9025a007407f92bb04aa039c0ad89711142229c7db863317ba233440583cf006227848bd4019802a002c033800f023a151409181b91b8a04141f0833d00320c14096815b0632007c37c8639027e1b6400e81f7040203fc36e823f097e0994979887480430054091800b00ce003c08e85450372371409d80f50042056c00f8005025a00ac07f862b047e02d40168025036100b607f823f0a8a04ec03a802d0dd602dc49388a910ee156c329920e805b03fc03a8123063215144a08717054a048c07f80b50c56151409d81ad12e2233c42f82c31bfe249c1fc8875126a041c22a91391099009619b8335004a1bc4375880d002e0114056402b802a00840ad800b003e0014096831901ea019c007811d024606e42a2813b0e762ebc13c81b107de0bc44608915124e47e40458d3d195a16d47c083cf0572051c27284b30476274c385402586320cdc19a87790de2203c02280250402083c2ac8017018613f2012c2670cad008600a80f50246002c033800f023a15140dc8dc5020a009407f862b003e0014096802704f206c40108668804f0e1c0058067001e0f8419e8027027e539ca15836b0dce07dc5c4830d043602ec06d4027802a03fc1c380f50016019c007811d0a8a0f8419e942b06d6030c100855d17ca2e12012c00b003e1cec31f80991a5e1204a48401f802a018200cc00b001e08e200ac00b002a192c0338019000a1be431c801d003e15140128e410f2225e44bf8977119a3a644028b07011a30042268b5d001a12fc100822919764b1c1948c950856111401385b50b7a233c2f180a50956021c14c8713227609640f28da0804f4ab454940258016019c00f8545002a006437c801d004a1e444bc8977119a2c1c600844d16ba003425f822913b6540a012c00b00ce007c2a2801500321be431c8349072e0f8419e839502aa04fc36c81f700221e541118d1d0dba135426589790142030c25f806f119a0d6c0b5811b01ae20cc4289072803f003c005801500321be400e863915461e4c4bb8b071c8203ec54583ef0d7a564a00ec6390e7608c436f830121a900663c8801d0032002c03380e90a8a00544bc897713022f74583880b0ab6113400f87e31ce6263438183b323a21ad413a401f8a8a2f742ae855b172e2b6454a951715a20ce43658da10666029c21882d2803b009400cc01d01d200545f980190016019c2a2855b089a208464a837502e21c3427a80c90f750076013801f0016019c0748545002a192c1a4879512f225dc4c08bdd160e330c405855b089a00743aa87030766540c2f28f810c6a02a413d401d9302202c4bc8bdd172e25dc6618b07003a2acc54a877d02523682013c01f004b03a400a800b00ce0f84739808d0f2a030c4bf8559100a08041148ad115b2482c537401f80160054074801900e2019c5f886770c960d243ca897713022c1c661880b003b15145ee855d0ab62e5c00f83ef06663684053801d119d007e5468a970bca1b2c31a8034803318dc7204015801600540028067001e009400c89c115962a849fe8a910f2a1514199897912ee260404688cf17ba2c1c40580a70ab63e7c19c86cb005e007621881e501010066012800b002a) (q (ReplayFast.packedGroup 6 0x108436586870ba60c5c42180170bca44ca000c009000218e437c800b002a013c033800f000a04742a2832b003a04b409d8397072a000c5f080d3019a041400388a1117e241c492895d06721b2c0068059056a0c5c1468421037e0fb41fb817f0d0e214c47188430292004c2bc801f0eda042c07f93770fb61f7c97a8011047e043c36a815b02a22cf2009c05900ce1b2c2a2813b024606e47c08ae508de004c07f8c4308ea081c2628dbb06c616da009c6390e761a8c6978472801b00140058067001e04743658339002a013c2a2832b003a000432580210af2007c07f857f0d0e210c011810b048a4bd2003c00b00ce003c002811d0a8a000400a804f17ba31642ad80271b75000e0048005025a006c45088bf124a2574002800b00ce003c08e86cb0672005402783d70a8a0cac00e813b0002192c0068003000e00842bc801f003203fc29b82d30c4e106c934400d800a002c033800f023a1b2c19c8001002a013c37c8d8f07ae0f2c2a2832b003a04ec325802315d6240c44e8b8b0402004c00684e30a6e0c343138181083e24f43b180330141008e002800b00ce003c08e86cb0672000400a804f0a8a0cac00e864b0042007c07f868d0afe10ac02640218276048c0dc8f81016e14dc7928f3b0dde1d8200dc0010016001400486f91b1e019c007811d0a8a2f742ad844d000218e437c866d002a002c033800f0d7a02740d08a0b09ea2d046d5830c8033000c19584c3051a21040bf86b3039a042c120837a8027130c29f817f0d6621a41be823b042d0026030800597e2002400c80050016019c2a280011ce60f2c3818015009e31646dd820100bd00160058009000a03a2004c0150016013c3ca897917ba019c00d85450ab611344c0880b0672472462c812100322ed44bb8b0712fe2d4c00980010c961efc004800d04020d3c1eb802300421b2c1eb808d019a0ce42bf82b90fee3e043138eff08361ef2010c7951302202c365897917ba15142ad808d019a47244bb8cc3160e25fc74c802b16ca008489d84c28047002c00a804f00321e544bc8c5900022f74033801b0a8a156c226864b00262ed4004800d04020d3c1eb83cb1a621be431c808d019a26044058339024225dc583897f16a61efc5698a970afe0e540128eff0fd6141c1c98011004604fc2158344804b010401886210c3e143c0ee40098f2a25e45ee85450ab60234066898110160ce44bf8e9915b22b4400488ce8037004c0078aa715460054005804f0f2a25e462c8019176a260c40489811016313c4bb8cc3160e0004033857f154a1be431c802521d60d3c2708201080200bc0ef800d0c62006c5278029010600d41f78395151500a6014802c806b2a74041876d07da1f7c0fb810f092a12a42ca402f8002003c0058067002a013c009879512f225fc5a9801918b225dc5838aa3154a00941a782010802138487586390df2260c4048af10a961e34337808307de2a2c017834500671c4c577402580160054027800f079a0094545402f8d061af4a5f402d8bca17dc734905300b90096000800f0016019c00a804f00261e544bc89811016006462c8bb512ee2c1c551857f154e0f641eb80b70bc617942f58a9d0572189c0e68271149d006600a809f0015004e000800b0c6e00640098e7280432104359810b185500660058067002a013c3ca897917ba00642a280010f7e156c22680250f2a25e45ee80f106560082012c0010c6e005400586f90e7600cc00640218f2a25e45ee85450ab626044058339172e25dc583897f1d3219dc56c86cb16ca113489d89f9033a1d8200cc00f00322a9400fc00100161cec733401b839a00f44ee86f50ef21a1c01085350c490066005800f0f2a25dc66180010c6e019c3df8b51153a17942c0846f0d463b743494013931a1c0c1b740018002002c1c6800101ea004c0058067001e0054027812d01fe04742a2813b065601d400e801b124a0ce436585d3003212cc0248be5006d0066a928bd90031006e08e85450656007403a862b027631545ee82b1144a5494575855b079a09cc13188e710fa091414b4013801600040078015009e004c00580010719004e08e80131142241c492895d00ce04742a2832b0036007606a83d917c1006e09680670d960ce400d832b0cee03d409d87bf00c21cec5b2906f007e174c06783f719dd006e195812d00ce047436583390cee03d409d87bf024606e47c08ae50a6e11bc03091f516ca08d401f8a1324d1004e033854517ba03c4575855b01ea239c62c8c5506560064131862f0cae1b9c030873b0c7e1b7c14881eb046a08dc34a86b102b5002631886330ef200242e688d71cd5000600a800b001e006c002804f00ce1e54089897912ee2604583880b0002004c2a2801d27ca2b2c56383390d9615fc7d78687126e09bc467401d8026151400e40138f2a25e45508a4115462a9c19588cf0172152c0324001800a1e544c188091302202c4bf8e9912f2316462a89770226013c03387bf0cee1cec31f80130a8a2a845538001039629140488620800315442a985450f0e1e0c58386cb000214dc837861f0bd62d92000c019160e12cc261805b0de2208c0bf89530002082c07e802511f9004e002804f00ce1efc00f801280571b2c2ad85e513ee18d40188458804b1b9c37686df0d960a442e982411051007e33b879512f2) (ReplayFast.packedGroup 1 0x2c002838d000a04b40058067001e04742a2813b002a013c1958009000209e41e683ef17c2001c84388a1117e24946ba892b00d2))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2115161 : (runProg 6 (evenMask 217) (s2115161,get4 s2115161 0) p2115161).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h32 h44 h46 h48 h52 h53 h58 h59 h61 h64 h91 h96 h100 h105 h112 h122 h123 h125 h126
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2115161 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3331,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z845,Z3967,Z845,Z845⟩,(R u27 Z1545 27),Z2401⟩,⟨⟨(R u71 Z308 71),Z3521,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z995,Z4057,Z995,Z995⟩,(R u100 Z1775 100),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u27 Z484 27),Z3713,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u71 Z1148 71),(R u70 Z1950 70),(R u126 Z2788 126)⟩,⟨⟨(R u70 Z668 70),Z3863,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R Z2191 u44 44) u59 59),Z2911⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3380,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z878,Z3987,Z878,Z878⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64)⟩,⟨⟨Z368,Z3574,Z368,Z368⟩,⟨Z1037,Z4116,Z1037,Z1037⟩,(R u100 Z1835 100),Z2675⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3757,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R Z1210 u96 96),(R u71 Z1994 71),Z2824⟩,⟨⟨(R u7 Z703 7),Z3901,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1449,(R u100 Z2257 100),Z3098⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3424,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u27 Z909 27),Z4009,(R u27 Z909 27),(R u27 Z909 27)⟩,(R u65 Z1673 65),(R u121 Z2528 121)⟩,⟨⟨(R Z417 u105 105),Z3616,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u6 Z1073 6),Z4136,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1853,Z2691⟩,⟨⟨Z580,Z3784,Z580,Z580⟩,(R u121 Z1252 121),(R Z2061 u112 112),Z2846⟩,⟨⟨(R u32 Z745 32),Z3925,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1476 u125 125),Z2304,Z3231⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3486,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z957,Z4032,Z957,Z957⟩,Z1725,Z2570⟩,⟨⟨Z454,Z3661,Z454,Z454⟩,⟨Z1110,Z4164,Z1110,Z1110⟩,(R Z1903 u69 69),(R Z2750 u125 125)⟩,⟨⟨Z625,Z3829,Z625,Z625⟩,Z1301,(R (R Z2142 u46 46) u58 58),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u1 Z804 1),Z3943,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u126 Z1514 126),(R Z2377 u112 112),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3339,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z852,Z3971,Z852,Z852⟩,(R u27 Z1552 27),Z2421⟩,⟨⟨(R u71 Z312 71),Z3540,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1000,Z4062,Z1000,Z1000⟩,Z1783,Z2623⟩,⟨⟨(R u27 Z493 27),Z3719,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u71 Z1155 71),(R u7 Z1962 7),(R u126 Z2793 126)⟩,⟨⟨(R u70 Z676 70),Z3875,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1416,(R Z2196 u59 59),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3386,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z886,Z3995,Z886,Z886⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2488⟩,⟨⟨(R u1 Z377 1),Z3579,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1045,Z4120,Z1045,Z1045⟩,(R u100 Z1839 100),(R u100 Z2679 100)⟩,⟨⟨Z556,Z3761,Z556,Z556⟩,Z1216,(R u71 Z2002 71),Z2833⟩,⟨⟨(R u71 Z714 71),Z3905,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1453 u61 61),(R u100 Z2264 100),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3433,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z921,Z4015,Z921,Z921⟩,(R u65 Z1685 65),Z2537⟩,⟨⟨Z427,Z3620,Z427,Z427⟩,⟨Z1079,(R Z4148 u53 53),Z1079,Z1079⟩,Z1880,Z2727⟩,⟨⟨(R Z601 u5 5),Z3791,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1269,(R u57 Z2074 57),Z2853⟩,⟨⟨(R u48 Z752 48),(R Z3929 u53 53),(R u48 Z752 48),(R u48 Z752 48)⟩,(R Z1480 u125 125),(R (R Z2323 u105 105) u125 125),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3495,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z976 u28 28) u52 52),Z4039,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,(R u100 Z1733 100),Z2583⟩,⟨⟨Z463,Z3670,Z463,Z463⟩,(R u7 Z1120 7),(R u6 Z1918 6),Z2765⟩,⟨⟨(R Z631 u69 69),Z3833,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1312,Z2158,Z2889⟩,⟨⟨(R u1 Z811 1),Z3947,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u126 Z1526 126),(R u48 Z2385 48),(R (R Z3315 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3353,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z860,Z3977,Z860,Z860⟩,(R (R Z1581 u91 91) u96 96),Z2427⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3550,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1004,Z4083,Z1004,Z1004⟩,Z1798,Z2632⟩,⟨⟨Z513,Z3733,Z513,Z513⟩,(R u32 Z1168 32),(R u7 Z1971 7),Z2802⟩,⟨⟨Z686,Z3883,Z686,Z686⟩,(R (R Z1423 u91 91) u96 96),(R (R Z2217 u105 105) u123 123),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z88,Z3410,Z88,Z88⟩,⟨Z895,Z4001,Z895,Z895⟩,(R u1 Z1649 1),(R u57 Z2502 57)⟩,⟨⟨(R u1 Z386 1),Z3596,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1055 u69 69),Z4126,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u100 Z1843 100),(R u100 Z2683 100)⟩,⟨⟨Z569,Z3767,Z569,Z569⟩,(R u57 Z1226 57),Z2011,Z2837⟩,⟨⟨(R u71 Z723 71),Z3911,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1457,Z2276,(R u126 Z3200 126)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3441,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z937,Z4022,Z937,Z937⟩,Z1699,Z2551⟩,⟨⟨Z434,Z3632,Z434,Z434⟩,⟨(R u70 Z1093 70),(R Z4153 u53 53),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1886,Z2733⟩,⟨⟨Z609,Z3816,Z609,Z609⟩,(R (R Z1292 u28 28) u58 58),(R u57 Z2081 57),Z2857⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3933,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u32 Z1484 32),(R (R Z2328 u105 105) u125 125),Z3246⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3505,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z981,Z4044,Z981,Z981⟩,Z1757,(R Z2591 u122 122)⟩,⟨⟨Z471,Z3692,Z471,Z471⟩,(R u7 Z1127 7),(R u70 Z1935 70),Z2780⟩,⟨⟨(R u6 Z641 6),Z3840,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1320 u122 122),(R (R Z2166 u105 105) u122 122),Z2899⟩,⟨⟨(R u65 Z826 65),Z3957,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1536 32),(R u48 Z2389 48),Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3373,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z872,Z3981,Z872,Z872⟩,(R u32 Z1589 32),(R Z2432 u112 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3568,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1031,Z4087,Z1031,Z1031⟩,(R u100 Z1830 100),(R Z2644 u123 123)⟩,⟨⟨(R Z526 u91 91),Z3739,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u32 Z1181 32),(R u7 Z1978 7),Z2813⟩,⟨⟨(R u7 Z695 7),Z3896,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1429,(R (R Z2222 u105 105) u123 123),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3417,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z902,(R Z4005 u53 53),Z902,Z902⟩,(R u1 Z1656 1),(R u121 Z2519 121)⟩,⟨⟨(R u65 Z402 65),Z3603,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1063 6),Z4131,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1849 100),(R u100 Z2687 100)⟩,⟨⟨Z576,Z3778,Z576,Z576⟩,(R u57 Z1234 57),(R Z2034 u36 36),Z2841⟩,⟨⟨(R u71 Z730 71),Z3919,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1465,(R (R Z2299 u46 46) u61 61),(R u126 (R (R Z3207 u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3452,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z950 u91 91),(R Z4027 u53 53),(R Z950 u91 91),(R Z950 u91 91)⟩,(R Z1716 u36 36),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z443,Z3642,Z443,Z443⟩,⟨(R u70 Z1100 70),(R Z4158 u53 53),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1895,Z2742⟩,⟨⟨Z616,Z3825,Z616,Z616⟩,Z1296,Z2126,Z2863⟩,⟨⟨(R u1 Z795 1),Z3939,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1493 32),(R u126 Z2363 126),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3512,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z988,Z4052,Z988,Z988⟩,(R Z1768 u36 36),Z2606⟩,⟨⟨(R u27 Z477 27),Z3707,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u71 Z1139 71),(R u70 Z1944 70),(R u126 Z2784 126)⟩,⟨⟨(R Z656 u46 46),Z3859,(R Z656 u46 46),(R Z656 u46 46)⟩,(R u27 Z1339 27),Z2170,Z2907⟩,⟨⟨(R u65 Z834 65),Z3961,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 (R u27 Z1540 27) 32),Z2394,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3333,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z847,Z3968,Z847,Z847⟩,(R u27 Z1547 27),Z2408⟩,⟨⟨(R u71 Z309 71),Z3522,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z997,(R Z4058 u53 53),Z997,Z997⟩,(R u100 Z1777 100),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u27 Z486 27),Z3715,(R u27 Z486 27),(R u27 Z486 27)⟩,(R u71 Z1150 71),(R u70 Z1951 70),(R u126 Z2790 126)⟩,⟨⟨(R u70 Z670 70),Z3864,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R Z2193 u44 44) u59 59),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3382,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z880,Z3988,Z880,Z880⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R (R u48 (R Z2459 u46 46) 48) u64 64)⟩,⟨⟨(R u1 Z370 1),Z3575,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1039,Z4117,Z1039,Z1039⟩,(R u100 Z1836 100),(R u100 Z2676 100)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3758,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R Z1213 u96 96),(R u71 Z1997 71),(R Z2829 u53 53)⟩,⟨⟨(R u7 Z704 7),Z3902,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1450 u61 61),(R u100 Z2258 100),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨Z141,Z3425,Z141,Z141⟩,⟨Z911,Z4010,Z911,Z911⟩,(R u65 Z1676 65),(R u121 Z2529 121)⟩,⟨⟨Z421,Z3617,Z421,Z421⟩,⟨(R u6 Z1074 6),Z4137,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1854,(R u100 Z2692 100)⟩,⟨⟨Z590,Z3786,Z590,Z590⟩,(R u121 Z1260 121),(R u57 Z2067 57),Z2847⟩,⟨⟨(R u48 Z746 48),Z3926,(R u48 Z746 48),(R u48 Z746 48)⟩,(R Z1477 u125 125),Z2306,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3488,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z972 u28 28),Z4034,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1727,Z2574⟩,⟨⟨Z457,Z3663,Z457,Z457⟩,⟨(R u7 Z1113 7),Z4166,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1905,(R Z2751 u125 125)⟩,⟨⟨(R Z627 u69 69),Z3830,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1303,(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u1 Z806 1),Z3944,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u126 Z1516 126),Z2382,(R u126 Z3292 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3341,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z854,Z3972,Z854,Z854⟩,(R u27 Z1553 27),Z2422⟩,⟨⟨(R u71 Z313 71),Z3545,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1001,Z4079,Z1001,Z1001⟩,Z1784,Z2624⟩,⟨⟨Z496,Z3721,Z496,Z496⟩,(R u71 Z1156 71),(R u7 Z1965 7),(R u126 Z2794 126)⟩,⟨⟨(R u70 Z677 70),Z3880,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1417,Z2203,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3388,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z889,Z3996,Z889,Z889⟩,Z1640,(R u57 Z2490 57)⟩,⟨⟨(R u1 Z379 1),Z3589,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1048,Z4122,Z1048,Z1048⟩,(R u100 Z1840 100),Z2680⟩,⟨⟨Z561,Z3762,Z561,Z561⟩,(R u57 (R u27 Z1220 27) 57),(R u71 Z2003 71),Z2834⟩,⟨⟨(R u71 Z717 71),Z3906,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1454 u61 61),Z2265,(R Z3103 u123 123)⟩⟩,⟨⟨⟨Z188,Z3434,Z188,Z188⟩,⟨Z925,Z4016,Z925,Z925⟩,(R Z1687 u105 105),Z2541⟩,⟨⟨Z428,Z3623,Z428,Z428⟩,⟨(R u70 Z1086 70),Z4149,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1881,Z2729⟩,⟨⟨(R Z602 u5 5),Z3792,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1274,(R u57 Z2076 57),Z2854⟩,⟨⟨(R u48 (R u32 Z755 32) 48),(R Z3930 u53 53),(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1481,(R (R Z2325 u105 105) u125 125),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3500,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R Z977 u28 28) u52 52),Z4041,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1736,Z2586⟩,⟨⟨Z466,Z3672,Z466,Z466⟩,(R u7 Z1122 7),(R u6 Z1921 6),Z2766⟩,⟨⟨Z633,Z3835,Z633,Z633⟩,(R Z1317 u122 122),Z2161,Z2890⟩,⟨⟨Z814,Z3948,Z814,Z814⟩,(R Z1528 u96 96),(R u48 Z2386 48),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3357,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z863,Z3978,Z863,Z863⟩,(R (R Z1582 u91 91) u96 96),(R Z2429 u112 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3563,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1005,Z4084,Z1005,Z1005⟩,(R u100 Z1827 100),(R Z2641 u123 123)⟩,⟨⟨(R Z521 u91 91),Z3735,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u32 Z1172 32),(R u7 Z1974 7),Z2806⟩,⟨⟨(R u7 Z688 7),Z3884,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1424 u91 91) u96 96),(R (R Z2219 u105 105) u123 123),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3412,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z896,Z4002,Z896,Z896⟩,(R u1 Z1650 1),(R u57 Z2503 57)⟩,⟨⟨Z391,Z3598,Z391,Z391⟩,⟨(R Z1056 u69 69),(R Z4127 u53 53),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u100 Z1846 100),Z2684⟩,⟨⟨Z573,Z3773,Z573,Z573⟩,(R u57 (R u27 Z1229 27) 57),(R u48 Z2013 48),Z2838⟩,⟨⟨(R u71 Z726 71),Z3912,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1459,Z2289,(R u126 Z3204 126)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3443,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z945 u91 91),Z4023,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1701,Z2560⟩,⟨⟨Z437,Z3633,Z437,Z437⟩,⟨(R u70 Z1095 70),Z4154,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1889,Z2736⟩,⟨⟨Z610,Z3817,Z610,Z610⟩,(R (R Z1293 u28 28) u58 58),(R u57 Z2083 57),Z2858⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3934,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1486,Z2360,Z3247⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3508,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z982,Z4045,Z982,Z982⟩,Z1758,(R Z2592 u122 122)⟩,⟨⟨Z472,Z3696,Z472,Z472⟩,(R u7 Z1129 7),(R u70 Z1938 70),(R u126 Z2781 126)⟩,⟨⟨(R u6 Z644 6),Z3841,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1321 u122 122),(R (R Z2167 u105 105) u122 122),Z2902⟩,⟨⟨(R u65 Z828 65),Z3958,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1537 32),(R u48 Z2390 48),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3375,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z873,Z3982,Z873,Z873⟩,(R u32 Z1590 32),(R Z2433 u112 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3569,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1032,Z4089,Z1032,Z1032⟩,(R u100 Z1831 100),(R Z2645 u123 123)⟩,⟨⟨Z527,Z3741,Z527,Z527⟩,Z1186,(R u71 Z1988 71),Z2814⟩,⟨⟨(R u7 Z697 7),Z3897,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1431,(R u100 Z2251 100),Z3095⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3418,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z903 27),(R Z4006 u53 53),(R u27 Z903 27),(R u27 Z903 27)⟩,(R u1 Z1659 1),(R u121 Z2522 121)⟩,⟨⟨(R u65 Z405 65),Z3613,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1065 6),Z4133,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1850 100),Z2688⟩,⟨⟨Z577,Z3780,Z577,Z577⟩,(R u57 Z1235 57),(R u100 Z2038 100),Z2843⟩,⟨⟨(R u71 Z732 71),Z3920,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1466,(R (R Z2300 u46 46) u61 61),(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3467,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z951,Z4028,Z951,Z951⟩,(R u100 Z1721 100),(R Z2566 u58 58)⟩,⟨⟨Z450,Z3644,Z450,Z450⟩,⟨(R u70 Z1102 70),(R Z4159 u53 53),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1900 u69 69),Z2745⟩,⟨⟨Z618,Z3826,Z618,Z618⟩,Z1297,(R (R (R Z2138 u44 44) u46 46) u58 58),Z2869⟩,⟨⟨(R u1 Z798 1),Z3940,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1506 u62 62),(R u126 Z2365 126),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3515,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z991,Z4053,Z991,Z991⟩,(R Z1769 u36 36),Z2607⟩,⟨⟨Z478,Z3708,Z478,Z478⟩,(R u71 Z1142 71),(R u70 Z1946 70),Z2785⟩,⟨⟨(R u70 Z661 70),Z3860,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R u27 Z1343 27) u28 28),Z2181,Z2908⟩,⟨⟨(R u65 Z835 65),Z3962,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 (R u27 Z1541 27) 32),Z2396,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3335,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z849,(R Z3969 u53 53),Z849,Z849⟩,Z1549,Z2419⟩,⟨⟨(R u71 Z310 71),Z3524,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z998,Z4059,Z998,Z998⟩,(R u100 Z1778 100),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z487,Z3716,Z487,Z487⟩,(R u71 Z1152 71),Z1952,Z2791⟩,⟨⟨(R u70 Z673 70),Z3866,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R u27 Z1348 27) u59 59),(R (R Z2194 u44 44) u59 59),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3384,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z882,Z3993,Z882,Z882⟩,(R (R u32 Z1611 32) u64 64),(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨(R u1 Z373 1),Z3577,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1041,(R Z4118 u53 53),Z1041,Z1041⟩,(R u100 Z1837 100),Z2677⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3759,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R Z1214 u96 96),(R u71 Z1999 71),(R Z2830 u53 53)⟩,⟨⟨(R u7 Z706 7),Z3903,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1451 u61 61),Z2259,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3427,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u27 Z913 27),Z4013,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u65 Z1679 65),(R u121 Z2531 121)⟩,⟨⟨Z424,Z3618,Z424,Z424⟩,⟨(R u6 Z1076 6),Z4139,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1875 u5 5) u53 53),(R u100 Z2693 100)⟩,⟨⟨Z596,Z3787,Z596,Z596⟩,(R u121 Z1261 121),(R u57 Z2070 57),Z2849⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3927,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R Z1478 u125 125),Z2311,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3489,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R (R Z973 u28 28) u52 52),Z4037,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,(R u100 Z1730 100),Z2577⟩,⟨⟨Z459,Z3665,Z459,Z459⟩,(R u7 Z1116 7),(R u6 Z1909 6),(R Z2752 u125 125)⟩,⟨⟨(R Z628 u69 69),Z3831,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1307,Z2154,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u1 Z808 1),Z3945,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u126 Z1517 126),(R u48 Z2383 48),Z3295⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3351,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z856,Z3973,Z856,Z856⟩,Z1575,Z2424⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3547,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1002,Z4080,Z1002,Z1002⟩,Z1786,Z2626⟩,⟨⟨Z504,Z3722,Z504,Z504⟩,Z1158,(R u7 Z1967 7),(R u126 Z2796 126)⟩,⟨⟨(R u70 Z679 70),Z3881,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1421,Z2205,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3390,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z892,Z3997,Z892,Z892⟩,(R u1 Z1644 1),(R u57 Z2496 57)⟩,⟨⟨(R u1 Z383 1),Z3591,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1051 u69 69),Z4123,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1841 100),(R u100 Z2681 100)⟩,⟨⟨Z563,Z3763,Z563,Z563⟩,(R u57 Z1223 57),(R u71 Z2004 71),Z2835⟩,⟨⟨(R u71 Z720 71),Z3907,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1455,(R u100 Z2269 100),(R u126 Z3198 126)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3437,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z928,Z4018,Z928,Z928⟩,Z1693,Z2547⟩,⟨⟨Z431,Z3625,Z431,Z431⟩,⟨(R u70 Z1089 70),Z4150,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1883,Z2730⟩,⟨⟨(R Z604 u5 5),Z3810,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1275,(R u57 Z2078 57),Z2855⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3931,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u32 Z1482 32),(R Z2326 u125 125),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3501,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z979,Z4042,Z979,Z979⟩,Z1744,(R Z2588 u122 122)⟩,⟨⟨Z468,Z3689,Z468,Z468⟩,(R u7 Z1124 7),(R u6 Z1924 6),(R (R Z2777 u53 53) u62 62)⟩,⟨⟨(R u6 Z635 6),Z3837,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1318 u122 122),(R (R Z2164 u105 105) u122 122),Z2894⟩,⟨⟨(R u65 Z821 65),Z3951,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1534,(R u48 Z2387 48),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3359,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z866,Z3979,Z866,Z866⟩,(R (R Z1583 u91 91) u96 96),(R Z2430 u112 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3564,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R (R Z1027 u5 5) u53 53),(R Z4085 u53 53),(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u100 Z1828 100),(R Z2642 u123 123)⟩,⟨⟨(R Z524 u91 91),Z3737,(R Z524 u91 91),(R Z524 u91 91)⟩,(R u32 Z1174 32),(R u7 Z1976 7),Z2811⟩,⟨⟨(R u7 Z691 7),Z3885,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1426 u91 91) u96 96),(R (R Z2220 u105 105) u123 123),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3413,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z898,Z4003,Z898,Z898⟩,(R u1 Z1653 1),(R Z2511 u53 53)⟩,⟨⟨(R u65 Z396 65),Z3601,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1057,Z4128,Z1057,Z1057⟩,(R u100 Z1847 100),(R u100 Z2685 100)⟩,⟨⟨Z574,Z3775,Z574,Z574⟩,(R u57 (R u27 Z1231 27) 57),(R u48 Z2019 48),Z2839⟩,⟨⟨(R u71 Z727 71),Z3917,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1460,(R (R Z2297 u46 46) u61 61),(R u126 (R (R Z3205 u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3445,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z948 u91 91),Z4025,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1710,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z440,Z3639,Z440,Z440⟩,⟨(R u70 Z1097 70),Z4155,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1890,Z2738⟩,⟨⟨Z612,Z3823,Z612,Z612⟩,(R Z1294 u58 58),Z2086,Z2859⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3937,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1487,(R u126 Z2361 126),Z3257⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3509,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z985,Z4047,Z985,Z985⟩,Z1760,(R Z2593 u122 122)⟩,⟨⟨Z473,Z3699,Z473,Z473⟩,(R u7 Z1130 7),(R u70 Z1940 70),Z2782⟩,⟨⟨(R u6 Z647 6),Z3854,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1334 27),(R (R Z2168 u105 105) u122 122),Z2903⟩,⟨⟨(R u65 Z830 65),Z3959,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1538 32),(R u48 Z2392 48),Z3322⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3376,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z875,Z3983,Z875,Z875⟩,(R u32 Z1595 32),(R u48 Z2444 48)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3570,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1034,Z4113,Z1034,Z1034⟩,(R u100 Z1833 100),(R Z2646 u123 123)⟩,⟨⟨Z528,Z3754,Z528,Z528⟩,Z1190,(R u71 Z1991 71),Z2815⟩,⟨⟨(R u7 Z700 7),Z3898,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1434,Z2252,Z3096⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3420,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z905,Z4007,Z905,Z905⟩,Z1661,(R u121 Z2523 121)⟩,⟨⟨(R u65 Z408 65),Z3614,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1069 6),Z4134,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1851 100),(R u100 Z2689 100)⟩,⟨⟨Z578,Z3782,Z578,Z578⟩,(R u121 Z1249 121),(R u100 Z2043 100),Z2844⟩,⟨⟨Z735,Z3921,Z735,Z735⟩,Z1468,(R (R Z2301 u46 46) u61 61),(R u126 (R Z3210 u122 122) 126)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3477,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z952,Z4029,Z952,Z952⟩,(R u100 Z1722 100),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z451,Z3645,Z451,Z451⟩,⟨(R u70 Z1103 70),(R Z4161 u53 53),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1901 u69 69),(R Z2747 u125 125)⟩,⟨⟨Z619,Z3827,Z619,Z619⟩,Z1298,(R (R (R Z2140 u44 44) u46 46) u58 58),Z2875⟩,⟨⟨(R u1 Z800 1),Z3941,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1512,(R u126 Z2372 126),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3517,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z992,Z4054,Z992,Z992⟩,(R u100 Z1773 100),Z2610⟩,⟨⟨(R u27 Z480 27),Z3710,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u71 Z1144 71),(R u70 Z1947 70),Z2786⟩,⟨⟨(R u70 Z664 70),Z3861,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),Z2183,Z2909⟩,⟨⟨(R u65 Z837 65),Z3965,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1543 32),Z2398,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3337,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z850,(R Z3970 u53 53),Z850,Z850⟩,Z1550,Z2420⟩,⟨⟨(R u71 Z311 71),Z3528,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z999,Z4060,Z999,Z999⟩,(R u100 Z1780 100),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u27 Z490 27),Z3718,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u71 Z1153 71),Z1958,Z2792⟩,⟨⟨(R u70 Z674 70),Z3868,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1415,(R (R Z2195 u44 44) u59 59),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3385,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z884,Z3994,Z884,Z884⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u1 Z376 1),Z3578,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1043,Z4119,Z1043,Z1043⟩,(R u100 Z1838 100),Z2678⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3760,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R Z1215 u96 96),(R u71 Z2000 71),(R Z2832 u53 53)⟩,⟨⟨Z709,Z3904,Z709,Z709⟩,(R Z1452 u61 61),(R u100 Z2263 100),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3432,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u27 Z916 27),Z4014,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u65 Z1682 65),(R u121 Z2532 121)⟩,⟨⟨Z425,Z3619,Z425,Z425⟩,⟨(R u6 Z1077 6),Z4147,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1876 u5 5) u53 53),Z2695⟩,⟨⟨Z599,Z3789,Z599,Z599⟩,(R Z1263 u91 91),(R u57 Z2072 57),Z2850⟩,⟨⟨(R u32 Z751 32),Z3928,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1479 u125 125),Z2317,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3491,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R (R Z975 u28 28) u52 52),Z4038,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,(R u100 Z1731 100),Z2579⟩,⟨⟨Z460,Z3666,Z460,Z460⟩,(R u7 Z1118 7),(R u6 Z1912 6),Z2753⟩,⟨⟨(R Z630 u69 69),Z3832,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1309,Z2156,Z2887⟩,⟨⟨(R u1 Z809 1),Z3946,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u126 Z1525 126),(R u48 Z2384 48),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3352,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z858,Z3974,Z858,Z858⟩,Z1576,Z2425⟩,⟨⟨Z315,Z3548,Z315,Z315⟩,⟨Z1003,Z4081,Z1003,Z1003⟩,Z1789,Z2627⟩,⟨⟨Z507,Z3724,Z507,Z507⟩,Z1163,(R u7 Z1968 7),(R u126 Z2797 126)⟩,⟨⟨Z682,Z3882,Z682,Z682⟩,(R (R Z1422 u91 91) u96 96),Z2214,Z3052⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3403,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z894,Z3998,Z894,Z894⟩,(R u1 Z1647 1),(R u57 Z2497 57)⟩,⟨⟨(R u1 Z385 1),Z3593,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1053 u69 69),Z4125,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u100 Z1842 100),Z2682⟩,⟨⟨Z567,Z3764,Z567,Z567⟩,(R u57 Z1225 57),Z2005,Z2836⟩,⟨⟨(R u71 Z721 71),Z3908,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1456,(R Z2272 u112 112),(R u126 Z3199 126)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3439,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z931,Z4021,Z931,Z931⟩,Z1698,Z2548⟩,⟨⟨Z433,Z3629,Z433,Z433⟩,⟨(R u70 Z1091 70),Z4152,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1884,Z2732⟩,⟨⟨Z607,Z3811,Z607,Z607⟩,(R (R Z1291 u28 28) u58 58),(R u57 Z2080 57),Z2856⟩,⟨⟨(R Z787 u112 112),Z3932,(R Z787 u112 112),(R Z787 u112 112)⟩,(R u32 Z1483 32),(R (R Z2327 u105 105) u125 125),Z3245⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3503,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z980,(R Z4043 u53 53),Z980,Z980⟩,Z1746,(R Z2589 u122 122)⟩,⟨⟨Z469,Z3690,Z469,Z469⟩,(R u7 Z1126 7),(R Z1926 u46 46),(R (R Z2778 u53 53) u62 62)⟩,⟨⟨(R u6 Z638 6),Z3839,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1319 u122 122),(R Z2165 u105 105),Z2896⟩,⟨⟨(R u65 Z824 65),Z3952,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 (R u27 Z1535 27) 32),(R u48 Z2388 48),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3372,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z868,Z3980,Z868,Z868⟩,(R (R Z1585 u91 91) u96 96),(R Z2431 u112 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3566,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4086,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u100 Z1829 100),Z2643⟩,⟨⟨(R Z525 u91 91),Z3738,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u32 Z1178 32),(R u7 Z1977 7),Z2812⟩,⟨⟨(R u7 Z694 7),Z3886,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1428,(R Z2221 u123 123),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3415,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u27 Z900 27),Z4004,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u1 Z1655 1),(R u121 Z2516 121)⟩,⟨⟨(R u65 Z399 65),Z3602,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1060 6),Z4129,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1848 100),Z2686⟩,⟨⟨Z575,Z3776,Z575,Z575⟩,(R u57 (R u27 Z1232 27) 57),(R u48 Z2025 48),Z2840⟩,⟨⟨(R u71 Z729 71),Z3918,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1462,(R Z2298 u46 46),(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3446,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z949 u91 91),Z4026,(R Z949 u91 91),(R Z949 u91 91)⟩,(R Z1715 u36 36),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z442,Z3641,Z442,Z442⟩,⟨(R u70 Z1099 70),Z4157,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1892,Z2739⟩,⟨⟨Z613,Z3824,Z613,Z613⟩,(R (R Z1295 u28 28) u58 58),Z2117,Z2862⟩,⟨⟨Z792,Z3938,Z792,Z792⟩,(R u32 Z1492 32),Z2362,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3510,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z986,Z4049,Z986,Z986⟩,Z1763,Z2594⟩,⟨⟨Z474,Z3706,Z474,Z474⟩,Z1132,(R u70 Z1941 70),Z2783⟩,⟨⟨(R u6 Z650 6),Z3858,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u27 Z1336 27),(R Z2169 u122 122),Z2906⟩,⟨⟨(R u65 Z832 65),Z3960,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 (R u27 Z1539 27) 32),Z2393,Z3323⟩⟩⟩,⟨⟨⟨⟨Z35,Z3378,Z35,Z35⟩,⟨Z876,Z3984,Z876,Z876⟩,(R u32 Z1601 32),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3572,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1035,Z4114,Z1035,Z1035⟩,(R u100 Z1834 100),Z2674⟩,⟨⟨Z529,Z3756,Z529,Z529⟩,Z1202,(R u71 Z1993 71),Z2823⟩,⟨⟨(R u7 Z701 7),Z3900,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1440,Z2253,Z3097⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3422,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z907 27),Z4008,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u65 Z1670 65),(R u121 Z2525 121)⟩,⟨⟨(R u65 Z411 65),Z3615,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1071 6),(R Z4135 u53 53),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1852,(R u100 Z2690 100)⟩,⟨⟨Z579,Z3783,Z579,Z579⟩,(R u121 Z1251 121),(R u100 Z2049 100),Z2845⟩,⟨⟨Z739,Z3922,Z739,Z739⟩,Z1471,(R Z2302 u61 61),Z3211⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3479,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z954,Z4031,Z954,Z954⟩,Z1724,Z2568⟩,⟨⟨Z453,Z3651,Z453,Z453⟩,⟨Z1105,Z4162,Z1105,Z1105⟩,(R Z1902 u69 69),(R Z2748 u125 125)⟩,⟨⟨Z622,Z3828,Z622,Z622⟩,Z1300,(R (R Z2141 u44 44) u58 58),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u1 Z802 1),Z3942,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1513,(R u126 Z2374 126),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3519,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z994,Z4056,Z994,Z994⟩,(R u100 Z1774 100),Z2613⟩,⟨⟨Z481,Z3712,Z481,Z481⟩,(R u71 Z1146 71),(R u70 Z1949 70),(R u126 Z2787 126)⟩,⟨⟨(R u70 Z667 70),Z3862,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),Z2188,Z2910⟩,⟨⟨Z840,Z3966,Z840,Z840⟩,(R u32 Z1544 32),Z2399,Z3328⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2115161 ok2115161)
