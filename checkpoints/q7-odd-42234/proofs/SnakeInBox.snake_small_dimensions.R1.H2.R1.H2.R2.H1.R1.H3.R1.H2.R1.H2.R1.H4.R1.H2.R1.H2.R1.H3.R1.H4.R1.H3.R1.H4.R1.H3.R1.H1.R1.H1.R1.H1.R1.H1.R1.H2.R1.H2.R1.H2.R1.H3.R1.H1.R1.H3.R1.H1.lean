import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s2464319 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3473719) (lf 286725) (lf 286725)) (node (lf 810742502000967812) (lf 14227898452) (lf 810742502000967812) (lf 810742502000967812)) (lf 4765294659) (lf 130307900334251)) (node (node (lf 927837191354318982) (lf 3506533) (lf 927837191354318982) (lf 927837191354318982)) (lf 4094009381) (lf 120410416439491) (lf 1144046262788374734)) (node (node (lf 86871620378758) (lf 12080021509) (lf 86871620378758) (lf 86871620378758)) (lf 12550824099) (lf 6107586579) (lf 1153058409375531192)) (node (node (lf 2080595991) (lf 14630920282) (lf 2080595991) (lf 2080595991)) (lf 855786745484361882) (lf 1135028616763703500) (lf 3260681))) (node (node (node (lf 73733) (lf 3457347) (lf 73733) (lf 73733)) (node (lf 26940786663461) (lf 17046683748) (lf 26940786663461) (lf 26940786663461)) (lf 8338874188302428700867) (lf 68726792478821)) (node (node (lf 3422740499) (lf 3309935) (lf 3422740499) (lf 3422740499)) (lf 3288719403) (lf 14027432139) (lf 141303419363561)) (node (node (lf 7969822190145161576596) (lf 16643981317) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 99517816152213) (lf 121510330785941) (lf 2089087)) (node (node (lf 2214846489) (lf 10201137176) (lf 2214846489) (lf 2214846489)) (lf 68723570810925) (lf 23622975520) (lf 3227925))) (node (node (node (lf 1630343) (lf 3178833) (lf 1630343) (lf 1630343)) (lf 8560081976655523119240) (lf 954875284410613892) (lf 132507057873069)) (node (node (lf 46732801122323) (lf 3408249) (lf 46732801122323) (lf 46732801122323)) (lf 12819226791) (lf 7449731147) (lf 811059)) (node (node (lf 120407060603027) (lf 12483354682) (lf 120407060603027) (lf 120407060603027)) (lf 1396149972701069334) (lf 136903762026649) (lf 140203773386943)) (node (node (lf 3422871587) (lf 131952670539816) (lf 3422871587) (lf 3422871587)) (lf 516155) (lf 55531981545509) (lf 3195173))) (node (node (node (lf 1679493) (lf 3359067) (lf 1679493) (lf 1679493)) (lf 129205167038635) (lf 1477224663142154248) (lf 7584211023)) (node (node (lf 117110136348821) (lf 3383707) (lf 117110136348821) (lf 117110136348821)) (lf 797232803100295312) (lf 62127843418185) (lf 3080313)) (node (node (lf 4093878293) (lf 16912539772) (lf 4093878293) (lf 4093878293)) (lf 11584825526706189451290) (lf 121510733373595) (lf 3195139)) (node (node (lf 55528088969251) (lf 119859250413626) (lf 55528088969251) (lf 55528088969251)) (lf 140200551866527) (lf 1612349146315407398) (lf 3391789)))) (node (node (node (node (lf 9518817198302440767492) (lf 3391803) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 2751782947) (lf 138552693194836) (lf 2751782947) (lf 2751782947)) (lf 5033746499) (lf 131407411765419)) (node (node (lf 401425) (lf 3424615) (lf 401425) (lf 401425)) (lf 11879686315) (lf 981897982156300482) (lf 1144045712696787118)) (node (node (lf 13745439023113) (lf 589829) (lf 13745439023113) (lf 13745439023113)) (lf 33538661834789) (lf 14698569923) (lf 25502392380)) (node (node (lf 10805829787) (lf 15704662122) (lf 10805829787) (lf 10805829787)) (lf 4094124061) (lf 1135028616360984732) (lf 3244301))) (node (node (node (lf 1122437) (lf 3342661) (lf 1122437) (lf 1122437)) (node (lf 1333088032240467976) (lf 139653681234026) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 46734412128323) (lf 68726792478765)) (node (node (lf 10134659219) (lf 3457393) (lf 10134659219) (lf 10134659219)) (lf 3154468903) (lf 14027432133) (lf 141303419347153)) (node (node (lf 1269787) (lf 17046683653) (lf 1269787) (lf 1269787)) (lf 846777897163571348) (lf 121510330671253) (lf 210015244632126)) (node (node (lf 270365) (lf 128653061865496) (lf 270365) (lf 270365)) (lf 103916399665309) (lf 6778806339) (lf 3424537))) (node (node (node (lf 79791760533807327459983364) (lf 3375445) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1400875) (lf 4899528771) (lf 139104396091565)) (node (node (lf 46732801187861) (lf 3506553) (lf 46732801187861) (lf 46732801187861)) (lf 1450033) (lf 16040730831) (lf 2023635)) (node (node (lf 120409073901723) (lf 14228185172) (lf 120409073901723) (lf 120409073901723)) (lf 136901614182553) (lf 16644776088) (lf 1153061708313116862)) (node (node (lf 87650737709102135901454371) (lf 102266661453876) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 516143) (lf 1603336999258325028) (lf 3375401))) (node (node (node (lf 918828892453732484) (lf 3318163) (lf 918828892453732484) (lf 918828892453732484)) (lf 129205167022243) (lf 50032947060803) (lf 7449960527)) (node (node (lf 7822230220957683957892) (lf 3506559) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 434227) (lf 114912791199888) (lf 141303956299961)) (node (node (lf 14832345243) (lf 10201735192) (lf 14832345243) (lf 14832345243)) (lf 105016045559963) (lf 999920078253867210) (lf 3293443)) (node (node (lf 29140078370853) (lf 136351925076026) (lf 29140078370853) (lf 29140078370853)) (lf 1144019321196232862) (lf 16644907176) (lf 3244337)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 3154436131) (lf 131956025983066) (lf 3154436131) (lf 3154436131)) (lf 97322144410151951708749891) (lf 1071986469458493610)) (node (node (lf 1450129) (lf 3359083) (lf 1450129) (lf 1450129)) (lf 11879686309) (lf 1679437) (lf 62129722499121)) (node (node (lf 1261025489527685128) (lf 14630469637) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1387141674136125476) (lf 46734814781461) (lf 141304224653533)) (node (node (lf 10671579287) (lf 16644186232) (lf 10671579287) (lf 10671579287)) (lf 68723570860085) (lf 122610177917086) (lf 3162383))) (node (node (node (lf 1105927) (lf 3457353) (lf 1105927) (lf 1105927)) (node (lf 128105521160359) (lf 138555109113976) (lf 128105521160359) (lf 128105521160359)) (lf 55530505183301) (lf 68727060930637)) (node (node (lf 12013723795) (lf 3359091) (lf 12013723795) (lf 12013723795)) (lf 7449600047) (lf 15906480325) (lf 132506789224625)) (node (node (lf 50029859659795) (lf 1187975) (lf 50029859659795) (lf 50029859659795)) (lf 4228276263) (lf 990909030104334484) (lf 141304358953183)) (node (node (lf 88521290481808) (lf 139648178307096) (lf 88521290481808) (lf 88521290481808)) (lf 139100905971885) (lf 811043) (lf 3195163))) (node (node (node (lf 368669) (lf 3490133) (lf 368669) (lf 368669)) (lf 58827831861283) (lf 581699) (lf 1135037413930401964)) (node (node (lf 99516071190675) (lf 3375485) (lf 99516071190675) (lf 99516071190675)) (lf 3288703017) (lf 16040714439) (lf 1728691)) (node (node (lf 981886983952629915) (lf 1106020) (lf 981886983952629915) (lf 981886983952629915)) (lf 136351858360472) (lf 190221619118106) (lf 141304358969585)) (node (node (lf 11476983971) (lf 12080414772) (lf 11476983971) (lf 11476983971)) (lf 8523341855) (lf 7449894951) (lf 3506473))) (node (node (node (lf 1433745) (lf 3473761) (lf 1433745) (lf 1433745)) (lf 1053944579064422562) (lf 12175256455500821782594) (lf 110621361578709332567638062)) (node (node (lf 2080579607) (lf 1106053) (lf 2080579607) (lf 2080579607)) (lf 483379) (lf 696403) (lf 141303956185305)) (node (node (lf 12684861589) (lf 12080783412) (lf 12684861589) (lf 12684861589)) (lf 105015911276715) (lf 999919527894007962) (lf 3449251)) (node (node (lf 88253503491431971867082756) (lf 14630469704) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4228259873) (lf 59930565173323) (lf 3391797)))) (node (node (node (node (lf 1597587) (lf 3473729) (lf 1597587) (lf 1597587)) (node (lf 96218610196643) (lf 15704342628) (lf 96218610196643) (lf 96218610196643)) (lf 15235326147) (lf 62129722712165)) (node (node (lf 1812111379) (lf 3178861) (lf 1812111379) (lf 1812111379)) (lf 15906218149) (lf 5436448837) (lf 1657386792527724592)) (node (node (lf 119307280490633) (lf 15704342533) (lf 119307280490633) (lf 119307280490633)) (lf 1387141674136010772) (lf 1531270608053633044) (lf 140754468831452)) (node (node (lf 14966579351) (lf 17046839422) (lf 14966579351) (lf 14966579351)) (lf 4094074909) (lf 2883664) (lf 3293455))) (node (node (node (lf 581639) (lf 3244363) (lf 581639) (lf 581639)) (lf 128105521160357) (lf 97926681079912863791333380) (lf 110016382146554406048989228)) (node (node (lf 7748434236364146507923) (lf 3506547) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040468655) (lf 5436465227) (lf 9445818464107209818288)) (node (node (lf 10404368998033204142098) (lf 11275395112) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 170428463464486) (lf 22951903254) (lf 141304358756543)) (node (node (lf 2885984291) (lf 116559507521576) (lf 2885984291) (lf 2885984291)) (lf 1135011022429913244) (lf 15772442787) (lf 3391779))) (node (node (node (lf 1417361) (lf 3424599) (lf 1417361) (lf 1417361)) (lf 102816082665643) (lf 44535120453701) (lf 69826572574827)) (node (node (lf 117110136283283) (lf 3473789) (lf 117110136283283) (lf 117110136283283)) (lf 97318524526761) (lf 62127843434573) (lf 2039929)) (node (node (lf 1946378261) (lf 16107233392) (lf 1946378261) (lf 1946378261)) (lf 32439015923739) (lf 122610379350219) (lf 141304291852528)) (node (node (lf 15235113123) (lf 138550545711156) (lf 15235113123) (lf 15235113123)) (lf 69823216705583) (lf 196819964149798) (lf 3244331))) (node (node (node (lf 1695879) (lf 3375461) (lf 1695879) (lf 1695879)) (lf 7315234859) (lf 129206509478091) (lf 140203907735759)) (node (node (lf 188435) (lf 10200743941) (lf 188435) (lf 188435)) (lf 3959840787) (lf 745555) (lf 1153058410315186392)) (node (node (lf 1302559) (lf 1187912) (lf 1302559) (lf 1302559)) (lf 855787295844221098) (lf 139103053766861) (lf 3383707)) (node (node (lf 99517413499043) (lf 16643981384) (lf 99517413499043) (lf 99517413499043)) (lf 175926021685280) (lf 131407546245347) (lf 3522869))))) (node (node (node (node (node (lf 286739) (lf 3506487) (lf 286739) (lf 286739)) (node (lf 810742502202318980) (lf 128657088397396) (lf 810742502202318980) (lf 810742502202318980)) (lf 5033730115) (lf 130307900137643)) (node (node (lf 1187857) (lf 3539301) (lf 1187857) (lf 1187857)) (lf 7315234853) (lf 129206509461699) (lf 1144046262788374702)) (node (node (lf 86871553228934) (lf 12080685108) (lf 86871553228934) (lf 86871553228934)) (lf 12550824083) (lf 14698586323) (lf 2072701)) (node (node (lf 4228112411) (lf 819217) (lf 4228112411) (lf 4228112411)) (lf 1548349) (lf 995415378645057692) (lf 3293449))) (node (node (node (lf 172037) (lf 3178821) (lf 172037) (lf 172037)) (node (lf 22542605918217) (lf 131957099724906) (lf 22542605918217) (lf 22542605918217)) (lf 1613893) (lf 59930565189709)) (node (node (lf 5570224147) (lf 3375473) (lf 5570224147) (lf 5570224147)) (lf 3288719399) (lf 13758980293) (lf 141303419347177)) (node (node (lf 7969822186296669536392) (lf 16644087928) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916265447573) (lf 121510599237829) (lf 25636626542)) (node (node (lf 270367) (lf 116558433779736) (lf 270367) (lf 270367)) (lf 68723570810909) (lf 1859683) (lf 3277077))) (node (node (node (lf 1122313) (lf 3211601) (lf 1122313) (lf 1122313)) (lf 8560118005452542083208) (lf 116561924366468) (lf 139104127639757)) (node (node (lf 29139004497941) (lf 3424633) (lf 29139004497941) (lf 29139004497941)) (lf 16040452263) (lf 7449731143) (lf 679987)) (node (node (lf 120409073885339) (lf 589831) (lf 120409073885339) (lf 120409073885339)) (lf 101716973658265) (lf 16644776148) (lf 1153061708850118878)) (node (node (lf 6644097059) (lf 136350717116456) (lf 6644097059) (lf 6644097059)) (lf 4228341807) (lf 59930162274341) (lf 3227941))) (node (node (node (lf 1417373) (lf 3391835) (lf 1417373) (lf 1417373)) (lf 102816082649251) (lf 1477224663142137864) (lf 7584210991)) (node (node (lf 6641530511650192507012) (lf 3408255) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1080961229026328720) (lf 7583965261) (lf 3080313)) (node (node (lf 10805813403) (lf 17046683655) (lf 10805813403) (lf 10805813403)) (lf 11584834533905444192282) (lf 122610245066955) (lf 3219847)) (node (node (lf 29140078338083) (lf 12483067962) (lf 29140078338083) (lf 29140078338083)) (lf 105015844126878) (lf 136905372803241) (lf 3457325)))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 1204357) (lf 1204357)) (node (lf 3154452519) (lf 139652204838996) (lf 3154452519) (lf 3154452519)) (lf 5570617411) (lf 129207851638955)) (node (node (lf 663569) (lf 3457383) (lf 663569) (lf 663569)) (lf 11611234469) (lf 1053955576194228418) (lf 1974385)) (node (node (lf 18143619768329) (lf 1089608) (lf 18143619768329) (lf 18143619768329)) (lf 33538661834773) (lf 14698569875) (lf 208915598770236)) (node (node (lf 10805829783) (lf 16107044881) (lf 10805829783) (lf 10805829783)) (lf 8389107771) (lf 140202699612367) (lf 3260685))) (node (node (node (lf 1220741) (lf 3375433) (lf 1220741) (lf 1220741)) (node (lf 1333091880732508168) (lf 136355548954736) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 55530505150531) (lf 68727060930661)) (node (node (lf 10403094675) (lf 3482023) (lf 10403094675) (lf 10403094675)) (lf 7449468971) (lf 14832771277) (lf 141303419347121)) (node (node (lf 32437673631771) (lf 17046741118) (lf 32437673631771) (lf 32437673631771)) (lf 828761849185206420) (lf 990910679573217476) (lf 210015244632126)) (node (node (lf 270361) (lf 131951596797976) (lf 270361) (lf 270361)) (lf 139100906021045) (lf 6778806307) (lf 3490073))) (node (node (node (lf 79791760605864921497911300) (lf 3391829) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 58827026571307) (lf 5302198343) (lf 1135039063399416012)) (node (node (lf 83417800140907063963435012) (lf 3539321) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 26941189365801) (lf 14966972619) (lf 2023603)) (node (node (lf 120409073868947) (lf 14630469639) (lf 120409073868947) (lf 120409073868947)) (lf 101716906541208) (lf 1794139) (lf 1148553160883421374)) (node (node (lf 11476967587) (lf 12080185396) (lf 11476967587) (lf 11476967587)) (lf 516127) (lf 13134568224772871192612) (lf 3408169))) (node (node (node (lf 647215) (lf 3375457) (lf 647215) (lf 647215)) (lf 837765199746654370) (lf 58829979623499) (lf 7449960495)) (node (node (lf 7822230220957885309060) (lf 3539327) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3959857203) (lf 131955422773392) (lf 136905775456473)) (node (node (lf 10805813397) (lf 11274616849) (lf 10805813397) (lf 10805813397)) (lf 103916399648939) (lf 999920078253867162) (lf 3326211)) (node (node (lf 55528357437477) (lf 138550948364346) (lf 55528357437477) (lf 55528357437477)) (lf 139650795946142) (lf 1925227) (lf 3260721)))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 1335431) (lf 1335431)) (node (lf 3154436131) (lf 136354072559706) (lf 3154436131) (lf 3154436131)) (lf 13356277955) (lf 1062978719843958954)) (node (node (lf 1712273) (lf 3391851) (lf 1712273) (lf 1712273)) (lf 12685025453) (lf 5436448843) (lf 1657386792662171728)) (node (node (lf 1261025489527668744) (lf 14630821978) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1387141674136125460) (lf 186922681647172) (lf 141304224653501)) (node (node (lf 12819095707) (lf 16912449553) (lf 12819095707) (lf 12819095707)) (lf 68723570860077) (lf 139652943790238) (lf 3211535))) (node (node (node (lf 73735) (lf 3490121) (lf 73735) (lf 73735)) (node (lf 128104447402121) (lf 139654620758136) (lf 128104447402121) (lf 128104447402121)) (lf 55531042054213) (lf 68727060930605)) (node (node (lf 14161207443) (lf 3391859) (lf 14161207443) (lf 14161207443)) (lf 11879702699) (lf 15906611405) (lf 9445818464107210014928)) (node (node (lf 50031738740763) (lf 10200743943) (lf 50031738740763) (lf 50031738740763)) (lf 4228276247) (lf 990910679573102740) (lf 141304358953151)) (node (node (lf 88521156264080) (lf 98967321215016) (lf 88521156264080) (lf 88521156264080)) (lf 139100905971869) (lf 7181459523) (lf 3244315))) (node (node (node (lf 630829) (lf 3539285) (lf 630829) (lf 630829)) (lf 10994520702001000833058) (lf 647239) (lf 1135039063399170220)) (node (node (lf 117108257235091) (lf 3391869) (lf 117108257235091) (lf 117108257235091)) (lf 7583703085) (lf 16040845519) (lf 135255098540210)) (node (node (lf 981886983818403986) (lf 15704342535) (lf 981886983818403986) (lf 981886983818403986)) (lf 1531963) (lf 1558295504352788506) (lf 141304224751857)) (node (node (lf 12013854883) (lf 128654940913716) (lf 12013854883) (lf 12013854883)) (lf 4228341807) (lf 6644359207) (lf 3522857))) (node (node (node (lf 1695889) (lf 3490145) (lf 1695889) (lf 1695889)) (lf 1417261) (lf 12175328513094859710530) (lf 140203907735787)) (node (node (lf 2080579607) (lf 1187845) (lf 2080579607) (lf 2080579607)) (lf 417827) (lf 6107603027) (lf 141303956185273)) (node (node (lf 14832345237) (lf 12482723857) (lf 14832345237) (lf 14832345237)) (lf 105015911276699) (lf 121510733455565) (lf 3482023)) (node (node (lf 88255274378863047984037892) (lf 819272) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4094042145) (lf 13355938164705535475786) (lf 3424565)))) (node (node (node (node (lf 1597603) (lf 3522881) (lf 1597603) (lf 1597603)) (node (lf 95668787273862) (lf 16107044964) (lf 95668787273862) (lf 95668787273862)) (lf 15235342531) (lf 68727060930667)) (node (node (lf 3422724115) (lf 3195245) (lf 3422724115) (lf 3422724115)) (lf 15906349229) (lf 7315529805) (lf 132507192107241)) (node (node (lf 119309428007061) (lf 15704563818) (lf 119309428007061) (lf 119309428007061)) (lf 103916265447603) (lf 186922681532436) (lf 140754468831420)) (node (node (lf 14966841503) (lf 92369177608216) (lf 14966841503) (lf 14966841503)) (lf 8389107765) (lf 2883616) (lf 3326223))) (node (node (node (lf 1122439) (lf 3260747) (lf 1122439) (lf 1122439)) (lf 128104447385737) (lf 117111747289283) (lf 110016824881924623630434348)) (node (node (lf 1220629) (lf 3539315) (lf 1220629) (lf 1220629)) (lf 11745452199) (lf 5436465223) (lf 9445818464106941382832)) (node (node (lf 102815008792731) (lf 12080021511) (lf 102815008792731) (lf 102815008792731)) (lf 170428463464470) (lf 188021991850006) (lf 140204310388959)) (node (node (lf 3422855203) (lf 119858042454056) (lf 3422855203) (lf 3422855203)) (lf 1135011022429847708) (lf 128658095751330) (lf 3457315))) (node (node (node (lf 1679505) (lf 3473751) (lf 1679505) (lf 1679505)) (lf 129204361732267) (lf 40136939708425) (lf 62129856929871)) (node (node (lf 99516339658901) (lf 3506557) (lf 99516339658901) (lf 99516339658901)) (lf 132503030849709) (lf 5436465225) (lf 3080313)) (node (node (lf 4093878299) (lf 16643981319) (lf 4093878299) (lf 4093878299)) (lf 94902964506261946789871642) (lf 122610379350171) (lf 141304157634800)) (node (node (lf 8338730055520019054755) (lf 139650057355316) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823216705567) (lf 1612349146315407398) (lf 3260715))) (node (node (node (lf 1433759) (lf 3391845) (lf 1433759) (lf 1433759)) (lf 3288703013) (lf 120410282221763) (lf 140203907735727)) (node (node (lf 253975) (lf 10201636888) (lf 253975) (lf 253975)) (lf 12550840499) (lf 680003) (lf 1153058410315186360)) (node (node (lf 2214846491) (lf 14227767313) (lf 2214846491) (lf 2214846491)) (lf 855787295844221082) (lf 139103053766813) (lf 3178761)) (node (node (lf 99517413531813) (lf 16912449608) (lf 99517413531813) (lf 99517413531813)) (lf 175926021586976) (lf 131407546245323) (lf 3359031))))) (node (node (node (node (node (lf 548883) (lf 3522871) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 131955623329876) (lf 1368103) (lf 1368103)) (lf 5570601027) (lf 131407411962059)) (node (node (lf 139273) (lf 3359079) (lf 139273) (lf 139273)) (lf 7315365933) (lf 129207314800843) (lf 1080995317913600174)) (node (node (lf 1253401) (lf 12482723845) (lf 1253401) (lf 1253401)) (lf 837768498751226002) (lf 14295916739) (lf 25502392428)) (node (node (lf 4228112407) (lf 1187940) (lf 4228112407) (lf 4228112407)) (lf 4094124085) (lf 1135028616763703452) (lf 3178765))) (node (node (node (lf 303109) (lf 3195205) (lf 303109) (lf 303109)) (node (lf 26940786663433) (lf 136355146301546) (lf 26940786663433) (lf 26940786663433)) (lf 46734143692867) (lf 59930565189677)) (node (node (lf 3422773267) (lf 3408241) (lf 3422773267) (lf 3422773267)) (lf 4228259887) (lf 14832738507) (lf 132507057856721)) (node (node (lf 7969822190145161576584) (lf 16912449541) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103915996881045) (lf 121510599237781) (lf 210015244632126)) (node (node (lf 2214830105) (lf 119856968712216) (lf 2214830105) (lf 2214830105)) (lf 95509714816837451367415836) (lf 827491) (lf 3375385))) (node (node (node (lf 40134926082057) (lf 3260753) (lf 40134926082057) (lf 40134926082057)) (lf 8560118009301034123400) (lf 1630279) (lf 139104127639725)) (node (node (lf 46731190542357) (lf 3449251) (lf 46731190542357) (lf 46731190542357)) (lf 16040583343) (lf 14027448523) (lf 203416228479026)) (node (node (lf 102815008776339) (lf 1105992) (lf 102815008776339) (lf 102815008776339)) (lf 136901614280873) (lf 14564360344) (lf 1153061708850118846)) (node (node (lf 3422904355) (lf 138549740404776) (lf 3422904355) (lf 3422904355)) (lf 4228341791) (lf 1603340847750594628) (lf 3309861))) (node (node (node (lf 1679517) (lf 3440987) (lf 1679517) (lf 1679517)) (lf 129204361715875) (lf 1663051) (lf 69826572574799)) (node (node (lf 7822122132367603810436) (lf 3441023) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1080961229026295952) (lf 7583965257) (lf 141303956300009)) (node (node (lf 10537361557) (lf 17046757502) (lf 10537361557) (lf 10537361557)) (lf 105016045559987) (lf 122610245066907) (lf 3227907)) (node (node (lf 55528357404707) (lf 128655343566906) (lf 55528357404707) (lf 55528357404707)) (lf 139650796044462) (lf 16644964585) (lf 3178801)))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 1335429) (lf 1335429)) (node (lf 3154452519) (lf 14630551642) (lf 3154452519) (lf 3154452519)) (lf 6644359235) (lf 1071986469458690250)) (node (node (lf 1187977) (lf 3506535) (lf 1187977) (lf 1187977)) (lf 12684992683) (lf 1053962173398221003) (lf 62129856946257)) (node (node (lf 1261025489527685140) (lf 14227767301) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 29140480991253) (lf 981901281160872082) (lf 208915598770236)) (node (node (lf 12819112095) (lf 16107315312) (lf 12819112095) (lf 12819112095)) (lf 33539064504365) (lf 140202699612319) (lf 3293453))) (node (node (node (lf 1351813) (lf 3408201) (lf 1351813) (lf 1351813)) (node (lf 1333091880732491784) (lf 138554572243056) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 55531042021443) (lf 62129722662989)) (node (node (lf 14161191059) (lf 3506545) (lf 14161191059) (lf 14161191059)) (lf 4228243495) (lf 15906513101) (lf 141303419314385)) (node (node (lf 50029725442067) (lf 1187847) (lf 50029725442067) (lf 50029725442067)) (lf 846776247694688404) (lf 990910679573217428) (lf 210015244632126)) (node (node (lf 88521357631641) (lf 136349643374616) (lf 88521357631641) (lf 88521357631641)) (lf 139100906021037) (lf 876643) (lf 3522841))) (node (node (node (lf 684626317392527492) (lf 3424597) (lf 684626317392527492) (lf 684626317392527492)) (lf 58827831877675) (lf 5302198343) (lf 1135039063399415980)) (node (node (lf 83418980732527781374738436) (lf 3187075) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3288719401) (lf 16040714443) (lf 1859795)) (node (node (lf 837756402579759250) (lf 14630838362) (lf 837756402579759250) (lf 837756402579759250)) (lf 136351858458792) (lf 190221619183690) (lf 141304359002361)) (node (node (lf 12013838499) (lf 116560312827956) (lf 12013838499) (lf 12013838499)) (lf 1040447) (lf 1603340847750348836) (lf 3424553))) (node (node (node (lf 9961593105864873607174) (lf 3408225) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1053937981860438178) (lf 58829979639883) (lf 8523735119)) (node (node (lf 1237015) (lf 1105925) (lf 1237015) (lf 1237015)) (lf 3557187619) (lf 131955422757008) (lf 136905775456441)) (node (node (lf 12684894365) (lf 11275477032) (lf 12684894365) (lf 12684894365)) (lf 103916399648923) (lf 999920078253801626) (lf 3350935)) (node (node (lf 55528894308389) (lf 139650460008506) (lf 55528894308389) (lf 55528894308389)) (lf 4228358193) (lf 61030211084363) (lf 3309873)))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 1597575) (lf 1597575)) (node (lf 319523) (lf 138553095848026) (lf 319523) (lf 319523)) (lf 13624713411) (lf 1071985919098699946)) (node (node (lf 1204243) (lf 3441003) (lf 1204243) (lf 1204243)) (lf 15906250925) (lf 5167996997) (lf 1657386792662171696)) (node (node (lf 119307280507017) (lf 819205) (lf 119307280507017) (lf 119307280507017)) (lf 1387137825643986964) (lf 1531270608053633044) (lf 141304224522429)) (node (node (lf 14966579355) (lf 16912621692) (lf 14966579355) (lf 14966579355)) (lf 68723570860061) (lf 1144036915530023070) (lf 3244303))) (node (node (node (lf 188423) (lf 3162443) (lf 188423) (lf 188423)) (node (lf 97318121808009) (lf 139654889193596) (lf 97318121808009) (lf 97318121808009)) (lf 55531042086981) (lf 68726792429645)) (node (node (lf 12013756563) (lf 3424627) (lf 12013756563) (lf 12013756563)) (lf 11879702695) (lf 8707854109071898132676) (lf 9445818464107210014896)) (node (node (lf 50031738707987) (lf 10201653272) (lf 50031738707987) (lf 50031738707987)) (lf 3422871575) (lf 5570617367) (lf 141304358887647)) (node (node (lf 1335331) (lf 102265856147496) (lf 1335331) (lf 1335331)) (lf 851282596235411612) (lf 7181459491) (lf 3277083))) (node (node (node (lf 9887797121271134814212) (lf 3359063) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 10994736874783114616866) (lf 13356253318) (lf 1957999)) (node (node (lf 99516339626131) (lf 3416479) (lf 99516339626131) (lf 99516339626131)) (lf 7583703081) (lf 8781650092566125297862) (lf 17114800375)) (node (node (lf 1286173) (lf 15704580202) (lf 1286173) (lf 1286173)) (lf 33539064487963) (lf 1558295504352788506) (lf 141304291885304)) (node (node (lf 15235080355) (lf 131953475846196) (lf 15235080355) (lf 15235080355)) (lf 4228341791) (lf 7449665575) (lf 3162411))) (node (node (node (lf 1302663) (lf 3514795) (lf 1302663) (lf 1302663)) (lf 3288703019) (lf 12175328519692063703115) (lf 132507192090831)) (node (node (lf 204823) (lf 1089553) (lf 204823) (lf 204823)) (lf 417811) (lf 5704933443) (lf 141303956054201)) (node (node (lf 14832607389) (lf 12483436602) (lf 14832607389) (lf 14832607389)) (lf 105015911211163) (lf 139103053766869) (lf 3514795)) (node (node (lf 95119098552483) (lf 15704342600) (lf 95119098552483) (lf 95119098552483)) (lf 1441185969645944864) (lf 13355938164705535475754) (lf 3473717)))) (node (node (node (node (lf 873787397950718084) (lf 3547567) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 95668720124038) (lf 16643981412) (lf 95668720124038) (lf 95668720124038)) (lf 14161633475) (lf 62129722712141)) (node (node (lf 5570207763) (lf 3342701) (lf 5570207763) (lf 5570207763)) (lf 8707709976289488486564) (lf 7315497029) (lf 141303419363565)) (node (node (lf 6789122479188201341064) (lf 16107044869) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716973740181) (lf 121510599237843) (lf 140754468700348)) (node (node (lf 8191210140627843104918) (lf 98966247473176) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8389107757) (lf 23622975520) (lf 3178773))) (node (node (node (lf 1237127) (lf 3342667) (lf 1237127) (lf 1237127)) (lf 6789194545579406164104) (lf 112163408068740) (lf 139104396091627)) (node (node (lf 29138736029715) (lf 3252619) (lf 29138736029715) (lf 29138736029715)) (lf 12819226795) (lf 7449747535) (lf 9445818463007429755056)) (node (node (lf 120407194837147) (lf 12080701492) (lf 120407194837147) (lf 120407194837147)) (lf 170427658059798) (lf 22951804950) (lf 140204310388927)) (node (node (lf 6644080675) (lf 11275108392) (lf 6644080675) (lf 6644080675)) (lf 1135011022027194524) (lf 59930162520133) (lf 3522851))) (node (node (node (lf 1286277) (lf 3490135) (lf 1286277) (lf 1286277)) (lf 102815948431523) (lf 1477224663142154308) (lf 62129856929839)) (node (node (lf 117108525703317) (lf 3539325) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849705) (lf 7583965263) (lf 3080313)) (node (node (lf 2214830101) (lf 16644104312) (lf 2214830101) (lf 2214830101)) (lf 11584834534455804051498) (lf 121510733439179) (lf 3162371)) (node (node (lf 1351717) (lf 12482838586) (lf 1351717) (lf 1351717)) (lf 8523341855) (lf 196819158614054) (lf 3309867))) (node (node (node (lf 1695903) (lf 3424613) (lf 1695903) (lf 1695903)) (lf 4094042157) (lf 129206375243971) (lf 140203773485263)) (node (node (lf 87421443301523) (lf 11274616837) (lf 87421443301523) (lf 87421443301523)) (lf 12148170915) (lf 679955) (lf 1153058410315055288)) (node (node (lf 2214846487) (lf 14228267092) (lf 2214846487) (lf 2214846487)) (lf 855787295844155546) (lf 139103053717709) (lf 3211529)) (node (node (lf 774711505958748292) (lf 17046683720) (lf 774711505958748292) (lf 774711505958748292)) (lf 175925887369248) (lf 131407546245291) (lf 3408183))))) (node (node (node (node (node (lf 548899) (lf 3359035) (lf 548899) (lf 548899)) (node (lf 2751782947) (lf 136353669906516) (lf 2751782947) (lf 2751782947)) (lf 6644342851) (lf 131407411962027)) (node (node (lf 270353) (lf 3408231) (lf 270353) (lf 270353)) (lf 90673421238059478307651620) (lf 129207314768067) (lf 1144046262788145326)) (node (node (lf 18143619768341) (lf 12483338298) (lf 18143619768341) (lf 18143619768341)) (lf 1482805) (lf 14295916691) (lf 208915598770236)) (node (node (lf 10551816850933027127318) (lf 15704342545) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 4094124077) (lf 1135028616763637916) (lf 3195149))) (node (node (node (lf 565253) (lf 3227973) (lf 565253) (lf 565253)) (node (lf 1333091880732508196) (lf 138554169589866) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 55530236715075) (lf 68726792478797)) (node (node (lf 5570256915) (lf 3441009) (lf 5570256915) (lf 5570256915)) (lf 7449485359) (lf 15906480331) (lf 132507057856689)) (node (node (lf 7969822190145161560200) (lf 16912523388) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 846777897163571364) (lf 119311307415701) (lf 25636626494)) (node (node (lf 2214830105) (lf 10201366552) (lf 2214830105) (lf 2214830105)) (lf 103916399665325) (lf 7181475939) (lf 3408153))) (node (node (node (lf 79790579942186610048679940) (lf 3342673) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8560118009301034107016) (lf 4899528771) (lf 139104396091597)) (node (node (lf 46732801155093) (lf 3473785) (lf 46732801155093) (lf 46732801155093)) (lf 8781505959783715651750) (lf 14966989007) (lf 2023651)) (node (node (lf 120407194820755) (lf 14227767303) (lf 120407194820755) (lf 120407194820755)) (lf 136901614280857) (lf 136354006204568) (lf 1153061708849987774)) (node (node (lf 6644129827) (lf 139649252048936) (lf 6644129827) (lf 6644129827)) (lf 8523341883) (lf 1603340847750594596) (lf 3326245))) (node (node (node (lf 1679533) (lf 3490139) (lf 1679533) (lf 1679533)) (lf 129205167055019) (lf 43435877294147) (lf 8523735147)) (node (node (lf 7822230218758660702340) (lf 3473791) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1466419) (lf 101553901283135817486237712) (lf 141303956299993)) (node (node (lf 12684861595) (lf 10200743953) (lf 12684861595) (lf 12684861595)) (lf 105016045559979) (lf 122610245001371) (lf 3260675)) (node (node (lf 55528894275619) (lf 131953878499386) (lf 55528894275619) (lf 55528894275619)) (lf 139650796044446) (lf 16108036264) (lf 3211569)))) (node (node (node (node (lf 1597573) (lf 3277117) (lf 1597573) (lf 1597573)) (node (lf 335911) (lf 128657491050586) (lf 335911) (lf 335911)) (lf 6644392003) (lf 1071986469458690218)) (node (node (lf 1319057) (lf 3539303) (lf 1319057) (lf 1319057)) (lf 15906218155) (lf 1053962173263995074) (lf 62129856716849)) (node (node (lf 1261021641035644936) (lf 14228168788) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 33538661720085) (lf 1744981) (lf 208915598770236)) (node (node (lf 14966595743) (lf 16643981329) (lf 14966595743) (lf 14966595743)) (lf 33539064504349) (lf 139652943790286) (lf 3326221))) (node (node (node (lf 1613957) (lf 3424585) (lf 1613957) (lf 1613957)) (node (lf 128104447402149) (lf 139654083887216) (lf 128104447402149) (lf 128104447402149)) (lf 46734412161093) (lf 62129722662957)) (node (node (lf 10403111059) (lf 3539313) (lf 10403111059) (lf 10403111059)) (lf 7449468967) (lf 14832738501) (lf 141303419314353)) (node (node (lf 50031738724379) (lf 1105937) (lf 50031738724379) (lf 50031738724379)) (lf 846777897163456660) (lf 972894631594852500) (lf 141304358953199)) (node (node (lf 88521290514576) (lf 138548666662936) (lf 88521290514576) (lf 88521290514576)) (lf 139100906021021) (lf 811075) (lf 3162395))) (node (node (node (lf 756683911430455428) (lf 3473749) (lf 756683911430455428) (lf 756683911430455428)) (lf 58827026554915) (lf 598087) (lf 1080994218401956012)) (node (node (lf 83418980840616371454885892) (lf 3219847) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 7583703087) (lf 14966972615) (lf 1859763)) (node (node (lf 981871590655615122) (lf 819207) (lf 981871590655615122) (lf 981871590655615122)) (lf 136351858458776) (lf 190221619183642) (lf 141304359002353)) (node (node (lf 15235063971) (lf 119858847760436) (lf 15235063971) (lf 15235063971)) (lf 8523341871) (lf 7449894983) (lf 3457321))) (node (node (node (lf 1302673) (lf 3440993) (lf 1302673) (lf 1302673)) (lf 1053944578930204834) (lf 58829979607107) (lf 8523735087)) (node (node (lf 1677910035) (lf 1089543) (lf 1677910035) (lf 1677910035)) (lf 3557187603) (lf 1728595) (lf 136905775325369)) (node (node (lf 14832378013) (lf 12080021521) (lf 14832378013) (lf 14832378013)) (lf 103916399583387) (lf 990912328639266970) (lf 3416479)) (node (node (lf 55528894341157) (lf 14227767368) (lf 55528894341157) (lf 55528894341157)) (lf 4228358177) (lf 61030211084331) (lf 3375413)))) (node (node (node (node (lf 1335443) (lf 3440961) (lf 1335443) (lf 1335443)) (node (lf 385063) (lf 139652607492186) (lf 385063) (lf 385063)) (lf 14161584323) (lf 1941613)) (node (node (lf 1543675923) (lf 3457387) (lf 1543675923) (lf 1543675923)) (lf 12684992677) (lf 7315497035) (lf 1657386792661942320)) (node (node (lf 119307817394325) (lf 1089636) (lf 119307817394325) (lf 119307817394325)) (lf 11363464594523139899412) (lf 186922681647124) (lf 139104127525053)) (node (node (lf 12819095703) (lf 17046683665) (lf 12819095703) (lf 12819095703)) (lf 4094074925) (lf 139652943691934) (lf 3260687))) (node (node (node (lf 319495) (lf 3195211) (lf 319495) (lf 319495)) (lf 128104984289445) (lf 97926090784102505085681668) (lf 68726792429613)) (node (node (lf 14161240211) (lf 3473779) (lf 14161240211) (lf 14161240211)) (lf 12819243183) (lf 1695823) (lf 8892402629997261095088)) (node (node (lf 10404224882845128286226) (lf 11274616839) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4228177943) (lf 22951903302) (lf 141304358887615)) (node (node (lf 2617548835) (lf 11274879016) (lf 2617548835) (lf 2617548835)) (lf 1135011022429913260) (lf 15772442819) (lf 3440927))) (node (node (node (lf 1286289) (lf 3408215) (lf 1286289) (lf 1286289)) (lf 10994736881380318609451) (lf 13826056326) (lf 7584211051)) (node (node (lf 117108525670547) (lf 3441021) (lf 117108525670547) (lf 117108525670547)) (lf 91882494582086001678942224) (lf 1712209) (lf 17047683319)) (node (node (lf 2214830107) (lf 16107044871) (lf 2214830107) (lf 2214830107)) (lf 34638576115739) (lf 122610379350227) (lf 141304291885296)) (node (node (lf 12013887651) (lf 136351522422836) (lf 12013887651) (lf 12013887651)) (lf 8523341883) (lf 196819964149830) (lf 3195179))) (node (node (node (lf 1433735) (lf 3539297) (lf 1433735) (lf 1433735)) (lf 3020251173) (lf 120410416455883) (lf 132507192090799)) (node (node (lf 2080563219) (lf 1187973) (lf 2080563219) (lf 2080563219)) (lf 3959840803) (lf 5704933395) (lf 136904835801273)) (node (node (lf 8117414157133615939732) (lf 589841) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 102816351084699) (lf 121510733455517) (lf 3547567)) (node (node (lf 99517145063587) (lf 16107044936) (lf 99517145063587) (lf 99517145063587)) (lf 175926021685296) (lf 13355929156955920744490) (lf 3506485)))) (node (node (node (node (lf 1089541) (lf 3391811) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 16912449636) (lf 1384489) (lf 1384489)) (lf 15235375299) (lf 62129722712109)) (node (node (lf 1812127763) (lf 3285391) (lf 1812127763) (lf 1812127763)) (lf 1433647) (lf 12249124497688531386436) (lf 132507192107185)) (node (node (lf 7969714099905612644488) (lf 16107217008) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103915996995733) (lf 119311307530389) (lf 139104060407996)) (node (node (lf 1318945) (lf 102264782405656) (lf 1318945) (lf 1318945)) (lf 8389107741) (lf 23622975520) (lf 3195157))) (node (node (node (lf 1368199) (lf 3391821) (lf 1368199) (lf 1368199)) (lf 8560118009301034123428) (lf 116561454579844) (lf 132507057873101)) (node (node (lf 29139004465171) (lf 3375481) (lf 29139004465171) (lf 29139004465171)) (lf 16040452267) (lf 5302214727) (lf 811091)) (node (node (lf 102814874558611) (lf 12482723847) (lf 102814874558611) (lf 102814874558611)) (lf 170428463366166) (lf 188021991850006) (lf 140204310257855)) (node (node (lf 2886000675) (lf 128654135607336) (lf 2886000675) (lf 2886000675)) (lf 1564735) (lf 59930162520101) (lf 3178789))) (node (node (node (lf 1417349) (lf 3539287) (lf 1417349) (lf 1417349)) (lf 129204227498147) (lf 1477220814650114056) (lf 8523751535)) (node (node (lf 117110136316053) (lf 3359103) (lf 117110136316053) (lf 117110136316053)) (lf 132503030833321) (lf 5436448841) (lf 3080313)) (node (node (lf 4093911069) (lf 16912449543) (lf 4093911069) (lf 4093911069)) (lf 11584834534455804051482) (lf 121510733439131) (lf 3187075)) (node (node (lf 29139809902627) (lf 116560715481146) (lf 29139809902627) (lf 29139809902627)) (lf 140200551866543) (lf 196819963920422) (lf 3326251))) (node (node (node (lf 1695919) (lf 3457381) (lf 1695919) (lf 1695919)) (lf 7315267629) (lf 129207314784459) (lf 140203773485231)) (node (node (lf 83573018345606) (lf 11275378728) (lf 83573018345606) (lf 83573018345606)) (lf 12148170899) (lf 6107586627) (lf 1121531562716496056)) (node (node (lf 4228128799) (lf 14630469649) (lf 4228128799) (lf 4228128799)) (lf 846779546229620890) (lf 139103053717661) (lf 3227913)) (node (node (lf 810740302977712260) (lf 119860995244116) (lf 810740302977712260) (lf 810740302977712260)) (lf 1597507) (lf 130307900334283) (lf 3424567))))))
set_option maxRecDepth 524288 in
private def p2464319 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13c460bc0c70a2d305621985c498272c242e24a718ebe29c2608c6db117e303e3bc8c0d90aa302e2278536981318843824c05980a2322603c6bd13193016586851698072fdc4c84c01818e0c4a5ffc5a70c422ff62198bfb8b8a2fe6521887c97ef1c145facb1511a52fce21985c517e32c1c2894bef8da610745f2855d0e312fb612682510a9e1534097813508de11ac5344beb95f2171a41ac8cd10690ee620a84a308810ede1dc8063076d2fa6281856a97cf1c7438d857f16d12f96554848897c712bc2204be180b2016c04986510d7929fe2bd8a7e97bf0f041fc4bdd962e14625edc8ab10612f0e54086df1786231a5ecc3d70e4d2f5e48c862112292b66013802115b12f5615383fa97a71b7c59b8aff11812f461e68724979f0d1c37e4bcd868e1bea5e5c77910aa14da5e4c705178f2bcc4684a8192422a045e2c901004a008c17483150fea2f0e3b9887f17412f063398ab0977f235c3824bbd91c221e25ddc39b0e112ee61e68726976f2b7c29b4b81918a21625a4ca890a6d2b264708854950303d447c834715022ee456489290daa1bf42a0890d12122cdc425876f16912b2607a88f9079a0d1c3938bb711be1bf43bc8ac917012ee637d87010daa24a41e68bb695032a0448a8909171a2dac5a44a8181ea23e41a38a8112521d4436a891d0dfe15044868909166e1394425876f10da1662540c0f511f20d1c1e68bb70dfe2b245404bb78a822a064868b3715021c9a564c6cb11e6007c06f8ac906520a5c1954bb5959621e25d9c87f0e4a1dcc4734bb18bc61d5a5d7c5ad161f113c2eb479b804a008c1748b0e8edb01b43b6879a975b0fec347c68f0b3d2c2e3b785a516152eae1c8835e975313942cf4b8190922e025d3c88511c220aa5d2c4f90a9d2e8e367860e97432e3448a4b57909623544364b49905a1f2c013802500422d5c114846311fa13945a44b9f85d20c525cec4e508c52e6e0d581129733052c1c047d38eee1f4a3e6c8c50f992e5e5798878972b19b43914b9397161c225c8cb09158d2e3e30b8706971b009c0128ae696d3191c5b44b8b94821fca5c4ca4110992e1e32f8b858b4a175a5c1c5a50bb92e0659b890c96ff169432f85d896fb166c3918b7b95e621aa5bcc2c101012dde3b8886e96eb2144384877511b52a0654088de96e720541fc4b718fe220525b7c4bd0e451fc646a87f096db2c443914b57804e00845ab846309ca24725b5c8d510f52da6324806896cf21d43d54b6595ba1c925b1cacb10d52d8633385e096bf1fec5aec8e110252d6e3b888c296b31f943d7c8cd0f5d2d5e2f1820f11f92d5640b8b538ee2230c36e4b5183360faa5a7c2fb06f51ec646787b0969b18ac5624b4b967a1fba5a4c5e312392d1e3bc88df168b197c3914b438dbe2d0657a8726967f14dc2618722967b1de446f872696770eac1bd4b3991be1de44518694966f009c0118b3589e21462599c38b0e111f3e3b987ce96631b143f788e111612cbe2428570965b1de4595c8df0e452ca63708b278e122c964608b2391aa234a590c76f11a61c22569c02700462b4a58fca610fdd2c7643d85d916371dbc4434b19953e0c423fcc7770ff12c5e4258b158ede2c4e46086de96232bd436f4b0f8dc2230446a87f106292c363ba8850961721ec2e44b098a322c1e43f88ab109d2c164288b0390ea1fda580c82d15ff23544254afd868a1bfa57dc5c915f32a3c3fa4af78cda1c9257ac8bf15e7238446f4af18c562452577cacb117d2bb655086e095d7230c46288a695d311342eb4ae78b4a1722403c779100d2b9617386c495c70bac570c02500460c52419c77510652b7e42c8add918a239256dc5ad0d892b66227845e95af13e456ac4530a6d2b4e2798518953f1b8454f87f08a2b145448647db8f6a227c3ed4ad185d60e441884acf85d2083c18a85dd159b1fbc565c8e111092b2636586c90a5a14bc1948175095e01a2563c4330b912b162d285c6958705d42c384a50966184a560c4f30d892aa62528aa8957f0ba446f88e50ef21dc43f788130ffe0c4c1fc810706752af615082529577100c24a847108722ae641a88cd10452ade1348614956b169c30c85f49567169c31085f2912323844484ab18daa1d443a14aaf894e0a3c0344aad894e15ba555c227110a1f2647087c89553129c38c4aa78da20db42b54aa584b20df2551c6790e9e1d0a550c87b153f23544604a9d81f603e45244a9b90022a66455888a952f02ec28b4a9586f6066c2b54a93829615aa548c5c5151f1dcc43f4a8d81ea0cea545c20f06712a265408854950f0dec3658744950b1dbc3f8831295071b1c3064a818ef2212252ac77914a9299e00481ef14cd29fe2bc806894fb0ebc5294a7b86020c0c00e4a798c1e185414d84a700d129de3c98a7580aa1d8e3b1878694e7195c2ec4a718eba0022537c5b7090e184a536c5b70b720072535c0c914d30024533c0550eba23343c24a658dc20ce4531c8bf14c323843fd4a5794ae1e4252fc53714bb215452dc77914b322fc36d4a57919a210252ac8850bad294e322864300d12946242858b0ad1293e1eb8724949b18ac525c39b0e0d292610a8217148f00240368761119e1e4a522c79300d9290e3828a418ee2235a51fc6c50dba22c447088be947b106420a860c947703642974a3983ee0caa51bc0df0a5d) (q (ReplayFast.packedGroup 6 0x193c32c871f0356149407580e5002e0bfc055826d06fe25d42cd8b7b149d32c65768547019e2624651c5a70b8d151e43f81051312185c3108619132a263465187530e3e14942a34caf891615c2651c87f0c2e262431089950c32263464f8093012201cc0388c26993f1d3c38d487f817626241c1887f1322327c30b86210c3226544c68ca3075625d437088c111861dbc3b8884b102e32a44cc8ca50a4a32b64be8cab89e2145a654c3c7194f06ac1fc4ca58e9e1c62651c87f13220e0c05d80cf12e2328654f8318993f21fc4c880cf131232762d38b1595da171a43fc383020a2624049809100ae23dc58a887f0c2e18644c687530d7a3164375852501d6039418f8017003202b4635c5bb0da51dde3bb881a90ff0e0c58a80cf1312169c43f8c6b1937237c3bc88790b8d326634486ba90ff033c4c485a710fe171c43c8779110a25e422785dd0bae195c4c685e3192f083c4b64c91841e176243fc979019e26242d385c710f221fc3bc8773110a1fd464886fb0daa266464ac44f1927199c2eb4c91870602ec191831912e131ae3a9874d131a266462fc65917a12c5606789890b4e26543108c6111ae1dc443e85c687eb13c46358516819f26242d381dd019e1dbc3d387fd102a221c3ba899118be2c544b681ed12e20fd417d832b064e02ec1c183ab132a18846488c8312d132462a0897d12f213c4219851918d72e2438643f58b4e077458a896d03da25c44ba83f5017631ac4b4854112fa25e427884330a322124642c77911623152635c96d12ea32141fac1dd011e0234195832f05ce0e0c1e0833b067203b4110811d07ea06ac4b44c5f8eea2644067876f0ffa317c4b8834512da31ac4ba8c8f878232261788a8a98d71dd44c88989019e1dbc3fe8c5f12e20d1c4b4834512da1bdc37a8c07114a1e9c0ee809105f603d463f80bb065a0eac5f0898d05aa20c44bc4c639482318262fc6f703ba024404681ed12da0d241208969040a0ba46204c578d2613944bc4b9d88662e72629c2f106752c56048808d047a091c10285e314e62632520ca4110f92b9627286929063139434c4775962a033a2edc6670bb1033e4c488b311a6176c4b68c5f132231ac067877506a11eae27c8c0a8eeb0e0c37088c30ee2205c45f87790ff607b44b885a718c60c6c1c181dd18ae0eac361897507821d7e19c822107ed033e62f89910bb625b437088c70ee620c445f87790ff6314c0f6897111a622cc0ee89890b4e033c4b480df065a25e417386d105f62b944ba84f9078230244c0833b0672265429a82230aea31dc22f40cf98be26442ed896d0dc223243ba87ab117e1de43fd8c530a1e07b44b881e1116607744c485a7125a23cc644832d05ce2b9427d84fd01ea0cf40048c7f04461d74088875f02ba033a646c4310b89322e213844708bd322662f8991190f1b8446487750f56321605d8c8381ea31fa640c4fb14e131fe0d5810c98d7314c62f89910bb625b40f6897103ba31ec4b486e1117e23243bc87750ff61eac6358327065e0b9c05d80f5067a088c0874c7d81ea31e61e0833a98d70e0c0ee85db12da07b44b88c5318f625a462f899111a631ac63c4bdf83562f7a63dc08f011a01bc49880df0656047417f810298f3318c4c44c5398be176c4b681ed12e2234c459884b1312169c4be84f115ca07742a385130a2e170c05d832b065a315c1c18c5298af046c62b832c98ef108c2984c758c2e1c7a639c44518e3083c2ee4c6f87061c32531c6e114c60cea635c3ab12ea06ac37188c30ee20f0440b83f896571de43338b2a98d30bf417f801c98cf169c31184350b89317e2ed896d03da25c4459887b1096077462f8c67131231a4635897c98db1fec47087a498d726242d385c50c2e188430c8995131a31642ba852513020cac27c8ae498d3169c2788ae50a3202ec1954c679312169c37a86f70b8a301e04980910c2e18646034c65889e14ea631c99518c318843834c5f92f2176c4b6843312fa15044b48c5d808a03d40d581110f4a1de43fd885518b61b0c29c4c5b841e0cf262cc7530e31315e1d5897518ab0bc43624c538e0e2652628c7191329313e2d38c4d8c321712625c1a5018604323b0c8cf0ec131260d48a7794ee01b2623c0f50a753116140827b07f9033e3ce80ce988303d419e45db9312169c2ed898d0c32195c6204c438aea1642620c97914ab113c272869314aa228a61fc3cb01f630de174833a8bb7077461b85da987718845254c37931230dc37a89910db622fc3bc88df187a26643a78c3b132930f63338bd09877234c6044c3983460f2c1fd4c3791a6169c048808d047a091c10286f113221b6c45f8779110a176433389990e9e30244ca45db9312024c04885db0c2e1ae435e86550bc626444bc85a70dc230d645f8779110a2c3a617c0c306252cd60638b348bb721ec4c485a70bb6171252dca5b1109176e4c485a703ba25e4219897d0bb6264437088bf0ef2221442a8427161e30bc619c44f0bb930c61c283f8985f1754334892d11e6020c54e853c8bb7024c048808d0a82178c4b486bb0482091c2278655040a0d142ed897111160ba407a877310020cf2616c2eb070a0c42615cac712f130a630b8ac4984f1a2435c47858f0a0152612c5a70bad308e1cd8b2898430e0c5944c1f9486230a60ec6db1321306e60a89789833) (ReplayFast.packedGroup 6 0x36664c882fb060224c4458874b0caa01c410e86dd117e1de44428091011a016447b8985040216942ec820f12da17941204d978da2121c53783770ae1364602c80570e2a364417d83bc9b2b18ac2e24d918e2a22c4039805b00ae16242c385031b221d4436a874b0da6364c00c814b0ae20e04304848a9b2701cc038893111ee29b43424d918e2a26541c18d6996522642664c60704d932f6047808d068e15046b448b19162265465e898d1992355a6c7c1dd0b8d332665e898d1992234a6c6c4f91849338e2a08ce29b0f0e443844d578e0a18ac4c24cbd916226546ab807300de32f439c87510b2226442ad86df11821dbc4698d87166625d46748b4e9b0f361c4ca4d898ede234c5dd4d87977625c265eccf11aae22c44ca80930122361c4c88cbd0d721b6c30b8c1e997b19546bf86db117e1de44428cbc9b0f265436a8d870caa19cc6bf89891b1225b42f186f90a8225a44bc80f50356113c2cd853d1b172b244354d89841e17644c28d83910a18846c14d87932a024c04886bb0d72178c30b898512da25e410785a5089e17746c2c8851b071de446887049b03262433986b89aff19cc2d6898898871dbc4698704916333c4039806f18851f2636282290f9222c26bec6dd0c56307a6bdc5a518e135e61cd8d669aef2b2c4684d758d8217626b9c70903da35b646e87f90621355e6ab807300de16542ad8d6c9ae31a4c46fc8df1adf23844514d6d932a35ae4cc807100de0fac5dc88df0ef22344384838307360e2c4b88b4f12e935a606f81269acf2f1c3844d658e0a358e5e387229ac3197c5b64d5f8fa608b26aec59b1ab71c246accb2310d9355e678807300de15d42ca4d5590f62b126a9c6570b5a175a6a8c8c31989353e34685989a9b0f044ba4ab78b722ada6a5c43d0a5d352617483109a8f0efc3a24cc1888a330269cc0bb1a71350e1df8d430d291fee3fd8885067217646a2c3bf1a8719543a24d418f9a21ba69fc0d9065934f61f7859a9a770d3406f83509a73108c2974d3799ea1b4a69ac1ed15892ef65de87fa9a67181c1c04d318126024435d87110d6d34be32a87229a5b22243b88d2b91ca1c8a5a3ccc5168e21aa694c6870c19349e30b85c49187230c36d4cc78e46237c3bc886b198d349606383149a4716946484d21841e1b142ec8b1b963622ca68fc3cd1772347619c8d1b91ca1ffe46287fe9a33239468bc8c5111134560f6831115f22b1a689c8e9161a144a688c63d0d11301660286e09a1f016c02b85889a1b1b7c685c8bf1a131de446f8bb89a0f0e141af4d05823a1512681c44f1a03139429b8cff90aa1de4435859899fb217443a880299f7315419c88b311aa1ff267cc2e919ef1de445886c499eb005c00c85ba99e7215c46a88b299e325f4677c98519db25e4675c4f11513113c21985371512144a5bbc1ab0dbe166c461cb77118533a61c1870896932d246554ce783da2b9a672c2d50455338e4b48ce181ea06ac66fc53919bb21543bc886b0b35212e0638cab10961dbc4368cdb8356166a668c4f119a1336656488be99af13c46124cd580de015c05b814e99a70ba41894cd194ba14e2667c05711ee02b40744cbf997e0c4a665c07100de32561d583e28a8f024c04886730c7a1ae228ec9890b4e033c28e85470b8e21e43bc8885192a024c04887510d76195465ec5d7196b113c4bc45478c32151c4c64c9985aa1a5264ac9991312147406785a7012602440398071196a26342a385c710f21de446f8c990126024402d80590ea61c8c32886550d6d309e1c183108a3b033c4c485a70a3a266465a898d184e32544bc451d819e26242d3851d132a18846584c0f89e2303621985128a3b1bc406789890b4e30342e386170c321c644c68979158e25f4607851d197a13e44c04c0d90f21de46658979181a13bc27884f912fa32f44c04ccd89e2144a665c98d10f633263b7886d198f25e4662c4e50b31330e2198978998319542eb4cbf95921fba64ac5c710f21de44428c94996b169c30c8cb4997b1b542a0896912f203ac067898900de016c02c805711ee1d4465e86510aea14c438e843d082a106400c856f0da60db40a64cbd8b4e024c04886bd0d72178c32a896d008a113c2eb88850ef220ac43c845f0b8e108c31085310aea2652612c0f50a71303e06789890b4e309461385c7181e21e2613c9890126024403980710c2e151c3788c26984b033c4c4809301221d442278c0d0ef221e456286170d721954612877391161dcc42d8536980f19543a145478c42301c3a9899481d7033c4c485a7017603ac4b4854712fa25e42788433172132e65768ac6996f23843f745478176151c4ca85a70a8214944c886db117e23043bc876f11be21ec2e386170c3226346528c3d1331151e2d386210a8e25f42a08cb68a8f1c1446b8771109a32aa075c54701d632e265dc3450df532e64c485a7019e2654658cbf90b8d21fe27286570d2503ae2a3887f020a033c4c485a7196203ac65bcb15132132ce2788a3e81d7015c47b86d50e9a1c7429280eb01ca005c00c80ad05fe31aa658ccb110fe32dc38e805b00ae32ca65bc10510fe32c4039806f00b6015c47b871d0a4a039400c80ad0156122c2cb8570996b196464d8722996714942c14b2b8dbe2cac45f4cb19312266443f810500e2016c02c805711ee32c44c88753131a))) (q (q (ReplayFast.packedGroup 6 0x2b0614983b4952310cc5488ac09bf707b46fd8d349c0325740404dff8032006c5814dfd8ad615b420e848a99e7059c2b74c5598aa33cc6124b1b889e1b1458d85d68f2323343c84a91952222da6fdcaf9062137e620a848a976b175c5da85c49bef00ac0b88b689beb1b1467985369be300ac01785309aab1d6c3a14a6d91aa35523fdca6d0ff5377e17583109bbb144c58385c8911725f42d284f1125a020c47986db1b6e231c45f842d1156238465a888b10aa2b542ee8a9d0a75343e0ee8ac499e31d346ee4a438ff6290c536c57519e1290e6ef898d1a1e26544588a6d0a8225a44bc844f14861bc44c285a519b621bc43688c511aa222446985d70caa37c2521ca43133236960d5887390e6166a521c995012602443a88ab10d7a185c52188891b4929b66ef898d0ff6343c4588a6c9be71b543a886f894db26544c285a512f2113c53685d7110e222446a88c511a623945e88999156219cc60489889be3024c04886b914f7185c3824a6d8caa2ac44cc8093012229b46f486b694db195455889990cce26242818093012201c402c88f7126229b453d8de98c2e37863828d6b9a12234253dc6b90dca29ea536cab10a0623dc498805b14da16dc21e852f015635aa6efc8b100e201bc6f486550cbe377c4cc86d51bc137be10285dc9bdb185c6f5c2d50d3137a64bc844f130a26546c2c62b0b4a36142eb4de78b4a36526f2c20f0bbd378e4358cc49bc31dbc1f1874a9bbf195432f89991bbb1b543a14ddb8c5610cc6ecc7051baf2e24289484d918a213243ec8c510f91ea646287a89b2336444734dd583da2b3a6e9c3f916be0cea6e8c60b0ae1373e1748dc5177520be462882e9aff01c402c88f7126235fa6e6c15f0b35371e2d686671921371646b87ff0675201640e880494f71b4c306860f090e075c53d4ccb9666332a6e1c60b070135fe0ec8a6d04d9352e05a814c9a630e6c1894d118b4a18ac60a4c6991ee24c463486d299971dbc4ba4cb7815e0dea3fdc05700b61fec2c14c739532216a3fdc7fb132226142d28c731302023c04684f90dc2230445f8b7711aa23844b488b310aa1b1429c82e901da25c406f811e95eb2bd43914b03860a1b4a454c8e517711fee6e1898518e622c46e28d1113321b543a386f90e8622a46bf85e30d3625b438d8383199625c40f682e9041e0c4465b87fa915301c403986d50e861d1c37e8685131a19541df88f700b622a430b871b16060e0c66586cd0b6e25c46e38817118a0ba43f983130176352a454c6d50df21bf44c689790bce13941a4869312d222a40d588ab10e21682688cdc30e4237144c28cc7131a372c2d2872311ca23144448c970126024403880731a62344435e4c978bc6325a6e5c0930122195435c863d0cce26226e4c5a50cbe2b76362872315ba22d26e3c3f907ee06ac16a8969069225b240dc81b103a21dc2cd4c57915622a462b4dc59b861d344cc8753198e2632439c87310ea23a45dc4dc380ae016c2c34dc197ea2cca42cc8c510b214da6dfc6591ae2317a663c65f198d36f616a86969b7722ac4544c97992e17625f7c44f09ca117253dca7b04d52c0e02c805700e61d3436a871b0e8e332c1da836706ca2fbc309485189f2340a3c9c85116060c4a3c3c06d0f26233c169878700a936e62198db7962e144a6dac44f170936ce30c8ca29b63197c2278daf976e1c8a6d6c0f5184a0f3467e833a8a1b005c00d850c9b570e0c38d4775931218643ba8ca29b530cdc2ef4da786762a7419c47958f2a01b26d2c6551afe2c3a6d1c0bb01da0472639c98100ae016c2c18c730a8225e44c88ce389f23042639cc73132213e46714da1918a21646054d99889e365e29b885b1b2322ac44585d6999313940d585a098e72ddc4b44b7390aa23844358cda94c7195435c487b85d2298a3bcc87510e51dbe02d80570ede161a3b8c61b0e091dbe4ca87790e660efc458893100b6015c47b85890a0621ec36982e714f60bec1b989710ae20e6c20a870911a6235c3b78771102a23043f983f9062606ac05d89690a5e150460e487b8ef21cdc1df88b110f62ac44c886dd132a015c02d858911821dbc4698b731b3226225b9c8c10ede234c3678503132a22c449888f714da052c2b8860b19d20dfa43dc6cf00ae016c2c48503132a22c4498805911ee26343ad887b14da052c4c285710c56182c1bf8383077a1c3c65e88d312d21dbc0d58b7290f7262432b861b0e0a234c3b788a518ad1de6458807300e2016c02b8d910ef21d343a886d50e96161c2c486850a0622c4498805b00b223dc43d837914f6194c6cb487b926223dc30385fd0da6365c53d47799b2222c4048808d00e224c402d805711ee2644664874f132a161c2c485031b3a19cc3a586c70d960de41bd82690ac2052c00e821d0c1a1b7c30b86a3117e23044c287790ede1694442887b0b8e17140ee842304821084639896c9b3f1dc405d87f3062536764c486df11821dbc4698d998e0a18844c24cc99322263466489890cae1b6c45f8779110a2ebc4bc4d938c32171a664ccc91b221b2c1bd89910d8e1cbc1bc8d990ac2364a6ccc07300e201bc02d805900ae053c00b801904da12246c9c60d0c2e1c445fb899499933644458807100de016402b874b1b320de41bd8d93029e335400b8cc90da5364e2af814b1b261b4a6cdcb250e1d) (ReplayFast.packedGroup 6 0x22c42b9894492a3105421d89509283005c17f894092930e44315894917bf2e2c383496580ca05324b0c02d00560cba4aec5a5041e256641085dd12ab14d419e49518c1a23c4329494d868e2f7c4d5494983da2b424a2c5590aee23c4034494181b224f61958329052e07f249cc503090e11fc2ac8935887a14aa498c2eb125f07b4188492787820fda489c487084123c6306828f0c2923b617883c1041e0ce4470cb5f07ed2356107822b184a00ca467c1eb158923361748e90803b247c00e48bd921e22f245dc927117522e649188b8916f24ac45b48b5923622d2455c90b1155227e481889e913723ec44d4875922e21d2434c8ff10d1219e483886690c7244c431408191ee0202430c8f710c1217647a885c807700a401d403191de00c2408c01f102123160168e54809f0acc70b404d8052013a025c029009900ce0428032808f02140234049810a012a019c0330091011e0198046809700cc025408191e2020200ac0150101004e009808080230044040401d92b2007245ec949003922ee4b0801c9173257400e48b792ca007245ac955003922ae4a2801c913f24f400e489b926a007243ac951003921a649c801c90cf250400e4863929a0072430c93100392176497801c80ef01dc00e407580ea007201fc03f003900ee01d801c806300c400e481191da007203cc079003900f601e801c80ab204402a4009902200223efc8110fbd1f1e40887c680db21a4036476990d21da23c1c8690f051e2e44f878a8ed7227c3b54767913e1d9a422c89f108920ee44f883a8fd7227c3f54781913e1e023b2c8bd0ec91f0e45e87c28f4322f43d0477f917a1dfa41fc8cf113520de46788368faf233c3eb47c1919e1f023cfc8cf0f3d1f5646687d48f7723143dd482191aa383a24fc8d5093d1ede46a87b68f3323543cc479791aa1e5a40fc8d510c5202646a8808903b2384430478f903a1e3a406c81d10191eb640e87ac8fc721d443347e190ea2172208c8ab08210a1e4558286839322ac0e446c591761b123dec8b90d891eee45a86c48f7322dc362449f907e127a208c82108211ede40f8410850f1f8c14347998fc20a1a0e4c7bb03911e5e3dc81c88f1f1ef40e441878f6e061a036c79900d91e2e3cb806c80ab1e3c02a47898f1201523b5c78b00a900263b580088ed31da400447678ece00223b2c76500112ed63158cb0953b16945da4a49806a2a7205bc037149102d605a80b68ebb00943ae4aef8b4a2bba5f0c09117c13a3e32b8bae96c316b45b04b3b85f62cea16bc08905ad033601180cc83e300940f841f3804a07ca21cc02708712aee0138aba886f009c21b404980420122023c021008d139e04584e68097008402540cb8046032a72ac28b1ca9385e0488e8e97c7024c70b45478e9e151a275c02f17c5115604984ea8083010422a44578082115a21fc02f087d013e01d804e89db024c27644e9812613a2071c02b01c5039e01580e681cb00ac07240e9805603a2170c09105c10b9604882e48363023c0d841b3811e06ca026c03b00992af613a8abc820300f408040ff807a03fa10dc03f0435040e01e810285c702441714203805a080a0d7c08f035d087601f821c888300bc220443d805e10f2221c02f08850806016820083fb00b40fe41ff805a07fa72bc02b1cad37e62518df8877300bc1dc4e9383ee07ec136475d8b4a16bc2d8800903e61d7446687be9d231b0417981f10b8d3a3e14482e29d1b05d42c48e8b80ce0ef256dc8df0e4922ce46a88b315b53a26242860c9d0f134c26386ba9d0b1ad426486bc9d07121426a48979156225a6cdcd9b0dbd3a06301856e8fe723143f9489391aa224a73fc6d50e8939f60b4837a9cf706541bd4e798c7e19040344e7794a61c6a73ac26106f11e463c8806c9ce7197c34b4e71851e09b271bc44f1c6d39be1d187089cdb0ac415783388f1b0154434878c9cd713e429b4e698d7e1712733c61b0e0d399617480f5067a33f429e4e339c661a4a731c65f140939862d28a008ec31d84004476380aa1d8c3f34ba397460de2413c8bd104d397e15282a3067139761c183789cb70e0c05d8312904b233c4124e598c32280a72bc0ab02ca03a272ac1cb0401394e07a89a29ca32f1c38348d391aa234c3834e4f85160de2726c6550e95392e10a85b10bb1295e2738a5700d93926130837c9c8f09a41bc4e4585f60de2721c4230b9132de1818cb69c830b2471fc205047938de71b85d69c7b18ac71a4d6f8d2622166b788849c7716b45014e3989f227fa71bc6bf0a7538d634a8e338e0e2c8c4524e3187020de40b38a789c5f01b43c8877a9a6f185c34c464d8c2e183a325c64b00ce193205bc0b71a6d38b603687910fc9222646288890bb138ae17883d706bd38a603280630c9d2d7628185750e3a2fa41f3c5690536059c554806887cb0f9c03d83e490ab06ac61283f916ba2152713c44f0db6336429e4e2591ae21bc6e687089c470f743934d719ae2293a5b2cb65111138862bf857d00d1387e25d85369c3b019403383b49c37139432b861b0d252bbe36e8aef0bb938661c589e49c2f12b42744bf38b4a2fca70ac2f11c270f0419c4e118bc632ea707c8b30d89383622c85989c1710cc4f84b79807e2de2704c67b07be1d12703c02b005e14ba702c9df13ba2784606c4f31819380e0f684331bb9)) (q (ReplayFast.packedGroup 6 0x54008801310c5093e1278ef51402287448a894f13a20bac27886df118222fc4648aff10422b2477cc7790a6e3bfc2cc4ef59df227fc4e68ef5140d3be62788ef913ae273c36d88c1117e232457f8ac90ef214dc78f85389df313c47818911129625fc4dd8a1303da1b7c77c88c09e070bac2788f031de6270a165c2d511d9093e1658a01122a26f44a789d1141a0bac278824f15fe207c41085170a26153420780c1092a3c5429b8ac910d6166425c8f129e4310e400488289e2b144c24a85170182103c4a78915097e3c4a127c4f105d6260c4a7891510ae21b429b85390b32166c25d817d1e2a33dc3de87b910921f8c28b85130a9a03042008459093210e441188350f2229c4239820b03be093c0e44f158b3212ec4a78915081a3bfc424881d0a9e153409a84931e2716c42d68ef69dff103428b85130182116424c8f1485970b2c4dc89ff139a2dce27c8efc86b3169467b42cb89e20b2c4dd8efd139d0b2e2788eff1366240449d896f13b233c432a85a505962bfc40f88210a2e144c2a7854d05ee0be421a842d025e29c4789879d0a6e2dcc06542cb92de24ec48084f110ae21b444385370a7216642cd84bb02fa3c84424884f161a20742a7854d025e04d420484930f7a0bdc1aa83590ec21d9452288390f1211cc16581eb050d3c8649d89010a2e144c04b810702ba10b4065879d1c9629c277fc4f105d63c0c2d287bd161a13c42898433136d3bf617585a51dfd25764ae8efc9e3f207c56985170a9a144c2cc859b02ba025c2048495011600e478985a513663c3617588209dfb277c4f68905127e278c4e489e10e4e3c3427988e515fe207c5c08ccd1956153c21680c901823c624aecefd141628044ff89cd0e4e13e44ae4f1d9e0a239277ecefd142e28345a5c9bb1696273a77ec4f11dfa24544a789d114420bac39388e511c623a44268b810f76207c3bc8513195614dc206854d0b32125422c80c11e293bf62788efd13b626cc480893b12de1c9c47288e311d221345c0881f0ef2144c65585370a7215342cd8435085a057404b8f129dfb3bf43938f03138d3bf6278895d9dfa238a1abc95d06ae3c6e36a8746912320744488bed0be90d5e1ab89df13da241449f897313c627244f084f31e1a2bfc40f85131956153c2a6842d0192030478c87e1159223a443587270e46166c0bf84c105623bac09b4f198a7216940c08821026e0bb478bc7650f653c364ef89e109e625cc49f885710da238c29b85390b32166c3938723097605f4158878b0f6a3bec2a78865109a381277dc17d013e055c09b42878c4a0a1a1abcefb13b627344d989d1120224ec4b789cf09e63c3457f881f0a26153c2a68435085a04cc09781351e2614dc3f088e90e4e1c8c1ec83570982291441085ab0ec13c4e5b584bf0b4a208417b876510721e242398f118c4a233a77dcefb141628045a589b89df70bac77d8915129e288450684f91e1a2bfc40f88210a2632ac2a68407018212547898f111e2b10e441185b114e13c4e3f088e917b13c4629b84591dcb1664772886a9df70bac77d84f31e063c3e4e38eef1e1b238c5ec4f0b9042238a784caa9084212c425787189e0f185c38c4f058b4a1eea781c5a509e63c061758eff8d8a1fe44984efd85d63bba77dca17169626ea77cc2eb15fe1fc441083151bbe16a42d580c901820e3453887851ddb10d4289495d9dda1d2432a895d140e270c50e8a1313d2275c27982eb0b4a34824aeceed0e9219544ae89b513c61b7c4638a991a4525764ae8a0113fe273477ac4f91de9257677c89b313a21b6c46088c7117e2a6453082f112b93be61758ef109e60bac77a8915129e1b7c46088bf11922bfc40f882115921de42d885ad0b5e32ac289854d15ae166406084991def11cc3b288389deb0bac779c6db1dde2302778cb13141a13c4777c5a510413bb67778eed138628744f48b4b13ad3bb67778ef113be24fc4b989c913c213cc36d8b6d118222fc4648aff103e2b2457987791956153c2a685390e4e166406480c11dd93bc67738eef946628844948963132e271c4f68a0b142e276c0f684f90db60bac4608db715fe1fc440f8821086a10b428b83110a9e16ac04c8159071a29a25a5c3c7169624c2776c181026e12e41588eeb8f622912774c4f90a713b9e36f88bf1dcb2bcc5ec4931870a24c2771c2f106713b8612d86109dbf0f041c583f69dbb09a47184edb89c6137453b4ed9917221d445a86df1daf2c946304ed581ea14f2769c2691cf2183a768ce790c193b3e03f84cb1d9b1854478826a9d97133c26584209d93018402e85871be13b1e03a80790b213b164d58e1b13413b0e0cc81009d83131c22a45db8b5a176a75fceb71d7b28a43108a209d77195c2f94eb9832a053275bca291d5a288275ac0eb13093ace2d28eb18c421712757c8b510ea3ab62d385c49d2f3a5c511862114353aae272804508c135ee5108d7b138d165626985951d5301ec3434ea789a61a1c752c07b0b2d164e2dc82fd0da5163e2c9807d0b1d3a8e03c80750b2d3a8635086a30c193a7e28285b70da53a760cc81029d370bf436981cf064d3a66194832f05fa07f2026c08d00993a5e30d862b14313a56005800d06093a4607a89a49cab16dc2dc801c9c2f383c2c3852a9c1f14bc0b9852a99630bfc28386d2928b01cc03785909163) (ReplayFast.packedGroup 6 0xbac1e08a1706be04bc09a8f8911b61de440e88d70fe6377c7aa831303be336c4cb8963125203343ce87a314e21dac27c84690a99400666d89b09fff27f46628a2e9fa3124c2cc4f839fa2152c12783c11f063ff63fc88dd1b0d3fee0c0809f02713e0e7c182eb07220c4c6c388d711a223743ff88070eee0d7c6538099019a1e743d7833b030204e27fcc44f08c13fde15682a504553fd626d844b08c13fce26d845c9fe32a7c1894fef802621a27f6c01311713e0e17583911cde235c46887f3100e3e0a4aec95d01993fae5918d869fd3236c7f3c7790b353f9604b84fd0a713f8e3338a249fc3136c2cf4fdf89b629127eec5ad0f752e6e011802117353f6e23f84e89fb3281c281852c9faf118c4bb410f8fee2d9c0874fd583be29a27e9c4fd013e14e27e8c24f1f9a3e244e34fcf82fe166a7c4cd8711ae1fcc426899712c624a417583911bbe3e247aa831303be03042788ccd0f76101c5388785085e27f27e6c24f1f930f1c7e44fcb8f5e1e127e4cd871f8f2cf44684fc589ee030428b4fc395321ee2782cf0511ad34562d28d149f83130c29b4bb7976e2e52127c24f1e7f3cfc4ed4da19b4223927dfc5a713a53ef606281129f77197c4ea4fb9906e29127dbc5ab0b521d827dac4f509ee1d82214c7910f2a1d9421487849f2f07441354f358f96089a127cf351f2e093a7d9c0c901821e143c48a711f5b1dfc104803304513e5e7cb8fac9f630e147c84fad8782271c4cb89631252152c7d6893114413eb61c282eb0fde1fdc3f88a61100e2c3440a833b06720d7c77583f907ee03e4103815705a23eb409c4faf8f2632aa7d6c7b30f6a1d94214876a9f570a9c15782269f431b7c4608aff1f413ea620388209f4f1b7c4608aff180a146c7b884350f093e961c1812906bd3e8e3c88785086a146a7d0c7910f2a1e1421487651f3f13dc0608c04885313d421485128ebf22fc4658a610eee1d7a7cecb6f0b313e6e1758f99870a37ea7cbcf1f08cd3e5621985cc8fb704e43ed82549f2710cc28d4f91818e329c7c7cb7106251fae2dc825f0c1d119e1e3872711d61ddc471880911ca1fcc1c283c7126e23f44b5854b1bbe3bac3f584669f1b13c429c4eeb870a068c1fc47eb871a0bac13b83c706b9127e07a899a88cf23943f98f8911d61ddc471880905d60f1c1c28eeb07ee0d7c1ae8ddf062601ac04c81b902721ecc3da87c30eca1fac3b581f3085a0b5c233862d09c6127a7c5c4f10f753e26175838f1f0f03241894eeb91d61ddc471880911ca1fcc17583c7070a0d7c1ae831307ee026409c82a11dd53e1600a8011007d3e0e189815906bd3e062d888209eff1f5c5224f7d808a118a7bdc62d09c61a4a7bcc1ed153e377a79bc1ed0b993cd6127854b1e6e28d45ec88eb0eee238c40488e50fe60bac1e383851e693cde1a98f3713322d7450543e78e3a1c641f3856a9e6f0bac2a58f3699e7132c6fc4b5d8aea1c7438c829b0a0637c45ae8cf302e201a4554856f01563ae2679c29b0a0615d46f88531096210f4034841519e53dde2d88a469eeb20344754f5585d63d52288c3150d7e14442e44b1f963e24c27b9ce0b0a3536f62728dbc9ee313d427b8a709edf33144f74f6d8cce1c927b5c5010ec932261eb8c889ed318ec02a889c9b7f18642728dbe9ecf07b47b2cb6b0fe2172469c83149ec7199c5274f618b663d7e27f88209ebb08341048a469eb70e141894f598352166a7abc4df0b313d561c68f5383d20c42099c50109fe04cc5234f51944613944fa4ef989e22394474884d17023be43dd4bcb979622fa7a7c7790b31173e2e787229e9b202c4328f4b97da0d727a4c4f115b93d1e0ba85829e7b2734680cf3d13aa272c2788d009b6313c46d84f4595be1c8a55fcabf0e4d3d0e3bb88ea9e83136c53b4de39592378a79fc9b3078e1c9c47287ff19113cf622789ca9e7716b46cc4f3985aa0fda0e3c2eb0a1e071c79bc3c7070a1c9c47288e311d61fcc40487771e6b0c4c1af8ca707f2055c04c817b02720334797c7a10f6510361eb833a838f0bac28784f91e5e23f449b83c7070a1c9c47288e311d61fcc5c087bb10121ddc29b835d06be329c20681c7025e04d4538879d1e6703341894add8b5a199c56e4f3191c61c8a797c4f905d6143c1e383850e4e239447188eb0fe62e043dd88090eee377c18985370a720d7c653802503be025c01c840d025e3c52796c4f91e571b7c45f8ac90a6e3ca622789fc9e4f1b745094f258c3e29d2791c4f9147d093e12789bd13a2288478fc2eb17b2239447587f30ffe1ddc1e383850ebe377a78cc5ad14310aae3338a18849f163c1a982ab049d0f661ed83d914ed2d2e54f893085570aac5a58a169e2b03343b387a2850f07ac1c382d1049a0a1a5b9c7650fb20952155c4f916e6276c4d989d905563c4e1e3872711ca3c3e17887ba855725bc49d89711202240c27c86c10b5216ac2d389d3078e1c9c47288e311ce23a45c08809103e36ec3bc85370556166c710854d0b32153c0d482730926381609a8a68855725bc49d89010e3a1c641c186170c7a0d7c1ae89d5026604d464c876509860aac3ca4b7389f20bac5b98f0e92bb1e843c443578116021c2cf424f86ae0efc4ae824f13c638144e44f03903e3c642a74ef585d22082702c5a505d2277c4f084f319ee212470249819302)))) (q (q (q (ReplayFast.packedGroup 6 0x42d44f68fb30e361c7430b8e210c8a420475b4fb3875a0ebc7d950b587823e6419d4fb39c4201a425887189e532d742ba871d0e320eb41d784b100d1312e410885691a713cc60b40bd817a28823c9c1430add13061cd88d2882313c406387930a3102f651a8b1d08460ba42d28c19069226c41cd8f29017a0c4c3fa8a8f0b8a28d458e842318320d244d880f505d20e6c79480bd06261fbc3fb8b67159207bc0f3899712c624a44fe844f188e312c27e8fb2817b07bc0f380f507361694174899712c624a406180bd21c2236c401888d0e1e42d419d863507961e2453a8765148a13ec22885d70982104442d853ea1c303d42d2899712c624a47d990d98e1e235c43e85c4a0ef13e43dd4fb38fc218d43c4876509f6114429f4f9990421ff2794ca35073616942118afb85d22bec1884c198b4a0ba44cb8963138e083c0f68ae710f2220c5658a610fa635ec2ec833d0452113c2298e6d01f603d483b4b1d85d21bb43748b1d146a43941a489c7041e43641cd83110fea1f3c54c8a210b4a37ec30b862b044e176451782c90caa1ad258ec2e90dd230644e38b1d13da3ca430b8f9914413ca64e390d905d21c6c1c183110fea2a647948d7a963b30644e390d9041e0ba418386e91332265c4b1892b12522c7438d871907060eb41d7834b14420c447108069020a1fd43fb8a0b09221f3c5868ccd19d6089c655842d05a23eca58ecc19138e0ba430b8b1d070637ec5104b1d98321b2437783070dd21b2c4cc892b0e3a43845058a211c1e2f9c8758e77145e2c745144c198dd21bbc36586c906923062870c61709e20ba44e38a210b4a420469a50df82d20dfa86cc1ed144130661748307133224ac4d880f521b243a44f68c190f4e1ff419d83bf21be282c870810d07de0c4a60cc9b121b20c1c4cc892b15fe1fc418983830e361c748758c19141543ae2978e21201e0a3c1bf50e985d20f041c28a8586762a143fe50e58d921bbc4d890d901ea0ba41838a3521c61fbc8708a6114160cec2978e0f077e403c87290e7878227b2872c6cb06f60e0414683bca1c70ba469850e189e21fbc5648f290a75437e297852b201e388486ec37b051a0e0286dc8d71499436605d80c70a5e282a86bc2e9073637ea86ac38b0595434e3498aeb95d61b7258ec6570b4e0d1c1a489db138e36cc1078b1c85530aa40df8252a1a32d3c1bf82bd1ce1433e1cd81ed218d429e2d186cd214e1712866cc9921972dac45250c9873e06941fe50c790fa1fcc2e386c10621237e52788df1931431624a8436a18742042e250c18b560bb43dd4a6783ce299a85fc3a1217b18dc38350bb8b560bb44104bc98cbe2f443158bc8a173310c45250b7910a1a52582c313160a145a85ac33b055a0cf2859c4fb088e14ea858c0bd05de0c4a539c5ad14e53b363678ecca15f004c00a803ca15b13ec3b050ab805600bc29950a98b4a245a853c4230a553f5e04580851fad42964598b12a14713cc2a750a18152038a84fc65516d9427605d8ff0a13713ec4104daf837209dc12a46658cca112c6d7507fa0fe236284cc0c10ec9043e011802115022b8408788f8a12f1ebc7fd509591a220742a650938dba2f2e2788bcaa123203446e508f961a1ef2846c29b0769422e209843ca113345c5c0906a9b6707b46d95087960a1462842c44f13dd420e6278b9718bd420654787b8a0ff36ec349503b811640ea83ec433189d41ee217845ca0f300e401a853aa0ef1e4483ac77b006541ce27988b2a0e30154423506f886a18b479b506d9e861c9a79fc931141904d609a8f3ea0d7113c834c5d70d7e14da831d06320ce1e143188704a0cf0e54384506590de38947ab8784a0c70e4c830c6330e0d417e6ac8704a0bb109c3b04de58cbe1c944728d171bc9416e0d583faa0b318bc34a50538b6208242ec4927882a1d7e251843c826b071c09a8ffd138e27f47aa8391138e265c4b189291b0e40e446d88dd09be136c3bc87771eb2166c4938a7503460b345224135838e04d451a90530ebd415e227845ca0ab0b544935053938e1d4c51782d5070a2884825d04b126141463bf8788a09f13c4605504d83560332825c7f1102a249a233c53708ce11723afc1c7138e28cc17583850dba23043f88c2d07821d7a824c4472079411e28185750a5941167db85c6a08701a4251856ea08313944db4b8b97160c4a81fc66d089a36445ca503d89f614da81dc0890d2d40e66c390379ab2166278fc08b1db5119e564882a838f3c7c0e389b9078e0bac39388e508ce26ec27987bb0b4a26f281ac4f9104140ce2788536a063139434b502f8c1a1c442b4502d870a3ce2815ceb90add40468088568a0530324655502789c61662812ca250b4e2872811c3c720430e14653501f89c21874349501d8b721b4a80dc12f0a9d406640f8554a02f199c5135015808a117a809c195017140460ca856ea01f059405580e2a01b05942984f5b841e08aa617c6df018e23043f88f5a871f0bac1c78c2e9f630bac7d8500b808e1182804c2490c1d04d609a89db1366402447287ff191109e61c9870704f20d72804c13517b2276a206c2f10819401e1e38fcc94cb083c532500597b2093c4715003894213a27e6c38b194d3e264b88011002a004c44f4f8383d618dc56244699182093e5918b32826b093c7c18fcd138e0e446c388d1100e) (ReplayFast.packedGroup 6 0x374a66fc1ab001e003400580f5109622f48b5886309f2337a8bac5e306953c1e2d284331e0e17128b9c0c722e30c4c3f9916f91ae2eea855c62b0e1d00be02e802f0056018429790ab0a06161a8b6c20f089e39921eec3dd01e20cea66cc6df19b214ea8b5c02f005645a62ba91678a0614c28b2c7270a9e0efc094837a901f1dac40751638b4a37d247bc90707ae0bc447b51618c6a1c127eecfdd1e99457e2018470a2bb33a41bd515b900a0cf28acc5a7147d3e067c08c18a2af1b243a1515581f614e28a9c58d0ad14546674832c9dd70f1477543db87b61c9a8a7c3fb02be0fda8a6c2cf1cda1a5a8a5c4991999452689d83f902ba32aa89dc16119551936007800d0016193400e914722763d3c464514789ca22aa8a2c36b04d5450e0d1859aa27b0b3c7368694a2670e2c383491f83de0e5c188464d801e0034005891f11721b7c45f8af30c9a42a65dc892a9d9344f42cd464da2762304591864c9237099c307464d8c9a002c006800f0e9e22ec5dd90a88c9b44ec899892b1182002c006800f117e450c45d891712361b2c3a287430336247c45c86cf1d92162c0408e09057a241c1c58d9b0c9a3b62764c00b001a003c45d82e70da2218c76484f9227e243a8a1c91b0d9644cc4958745077e0b9c530833906762b2447a88ef003e03e407d91430a6e085c10a8c18a2871b44017802b001e003400584f909e2218c45e85750a6145060d5889aa06b0f3419c491b801e0034005891f11721b7448d892b0caa2bd248dc655001e0034005891f11721b2c17388f511de007c33d86790ce6020448d85ad02f21b7446088c7117e2a6453085d90bae40d43a383bf1c96085c19d80f9183140d6007800d0016163481a8862a27f2c8c38285bd95fe20842de8512a27b05fc53b4c9d83da327289dc00f001a002c48f91398db622e289bc19b032a0df287dd0f921f606ba89ac0ed033e0472899c00f001a002c48f91319a1a22e2897c1ab16ab2d541fc512d8cf619e4040512b9ee244a63df81f094c716941078ee30ffa20045b587cf17b62a642e2822b08c6176430b82c909ae298a893c5a90b5629c2843c1ed210d449616a820f216e1762843c433158e0c5435f9086a2470d2437e512185aa089a88fc2d5223b083c113511b8b5629a288ccdbb10612f7e5ef8312a22f13c42d29115889e1ef43f08c46982710cc2d28c12997f13c40638cbf1849381e0f682d5218e205c1fb4df1824e048c0c581ae923f247c88a496189e2340a48fce071256002c006800f12c222ec6f8857510c6242c27c8c0b10ae2e0440f886f11ca153423286cf001e00340058cc50e46247c32a8667116a18f43064e079c0e4456487890b19d6245a703cdf100160034007896111761d3436582e70da215d4703854110c6242c44d84f9089e302c07a885f100a0cec1df89170e8a169432a8d96a227083c434510b873616846ac870e92c337c402e80610e06161c36885891c0e003c005800d0a82226c4b0890b122e113c88588db0ef2336a885c5a50052003c006800b005a3b5442d8a990bba081410788ff04860d1488549618dee1bc448b890b001e003400589610bc60074888c62b20bf417c6624961922e003c005800d0b4a242c227870305ce21a42f38961125637d427d84fd0b4a113c47a88ef003e40fc888886f11ae2394712859b1eae1c143918727034218dc1588a76a22323d4477801f1702345c29e8e958bba03cc7ae49618d96017c02e91110b1616340408e090776258474a51118d961b44007806115622f043a3867b0cf2122c04081930ae1443e227804509ca11845ed887119894436315801ca1ff2f2400e50fd886a10b453450a9966643fa6f8c00b001a003c87e88bb0da237c448784f105ce443446b90a90f754436007800d00162ccc43382fb22172eec44f510799ee234287ed0fd1256003c006800b2216441c44f510b8da237c448784f105ce36b447d802b00520d1c5dc88e511d22e043bc8f8d01da441408e5107a1fa24ac3688df1121e0b9c88351098da206bc0c490f90ad5441e27888ef003e2ee478e8ef8a20b067c2cd51039e76246a880c4cb0add43f63a6871d07061c6430b86d11be2243c27886cb00ba003c006800b21fa0bec1b2889f0e8e3a7487c9103113603d40d58c252202217a881c2e7005600a4007800d001604741a4890b10d2245c0f6843306222be42e650fd8d960174007800d00163a5418d90f721fa226a880c2e7001e003400587ad100a043419d80c7078243fe48182fb10cd23de47b800f001a002c07a833b10061f846128f8d09f222f45ae8862a1fb3a544b0890707820e0c17381ab1ba703d46e950fb831a1d1a87bc74d005600a400590f71d3a047487cc18f035d43de6788747058a0f8c0cb818d023943d631b839d0e1d328e0f78ca2a1e7083c2d7833d01f21d92878c34721df037c19450ed80ca018c32850eb87060cb2874c53b21cb31cc2ee50e1974e1182088c20f01ea113c0228c4710b6217c3e787ad100a08ac08883f1067d30662288453148d2c761d883b300d102f658e8423017a26c41a48c18a16b221c840caff1999306660c8a209d6f27f42d6844f1042104644385dc817b02f458e86e901ea108c1748eb7141613c406384110a3221244298a610f5a0cec1f7810c9d6f28842d28423133224ac7948a1709f2)) (q (ReplayFast.packedGroup 6 0x1ffc4544051805e24ac1e68cdf11f60ba447a88ef005600a400f808103d21b7c4918541121e242c27880510ffa200c3ff8aff0fe21f843bc881711ca45247c6917d1eae316c39580ed01f629d408e8a45033e2f52028c2e919be23ec040802f125601441e6805d005600a419d80ed023a067c0d78189042223ac3bb9178842300bc85441e9805e342c4954081805e24ac007800d001644c4017892b079a337c47d82e9001e003400585410692243c485886909e22a2c030c8030fc2302a028c081031a337c47d80290056065c08f811d00f6017c02882e106920182028c081031a337c47d80290056065c08f811d02f201f4017892b079a0ba447a88ef001e003400f800b121601842a083490dea243c434805109e2195439588e511d21fcc3ff8b810ef238b47c3833922fa3d5c1058a76810300bc66f88fb00ba00ac014800b035e040c1f5918d023e047403f82b700c21bd4028c05112150186485802f12560f340404051805e24ac1e68cdf11f60184274805111fe0d24040c2110a850146017892b079a0c1c007800d0016087c1a686f70d7600742278de4805f020440187e103d2014466f88fb0a8200ba0f4c90f209e242a040c3070016003c00681e910ce014479986d519be23ec326802b00523d4c08f811d0dea0d2443480811eaa39fc3a3837b06f2134c0ca918a9eab0ba47aa4081860e002c007800d03d2219c0288f330056337c47d80291ea6047408f834910d2242c2a086f505d2017c02e83bd01023d561df8a8a8103243c27886d51cfe1d1c32a84d31eaa020433f91029eab193402f805d001a018403d858d032a160c1c087190bfa09b27a9c0510daa002c183805f00ba040c74e819722f6463c3a34f338daa193402f805d035e06340c4919121f51e0666f88fb05d201740158029067603b43c0811e9c5b0e5c7a94051801e003400588b90dbe22fc53082e91faa014262dc39706221e7e13d83f680a30144174800f001a002c45c86df1182243c27888bf14c230fc56488f511de007c66880f91f0214da3c7c78f072e095a028c00f001a002c45c86df117e298461f8ac919be0ba448582110792316c02884fd01f23192028c6df11961ddc4648779118e2f6c46087f111ea23bc028877d22fe2912028c50f11ea23bc3cf8f331fc238b40284f3383520fbc79940518f3e143c47a801f00a20334189839714ea137c2cf405180a20e641fe8ba905ad316e005800f001a08441e488b90dbe22fc5308c3f11921de45648cdf11f60c1c47a88ef005600a410f834d18b629142258fe1226a14f262dc307043e0d34005800f001a08441df850f11721b7c46487790f3e316c7ac8f5498b7002c007800d11721b7c45f8a6105d2316a7aac6df11821fc4005800f001a07a44338cdf11f60ba4326805d005600a407680f9023a03340d7818906260e0c1bd4211801e003400588b90dbe232c3bb88bf14c2337c47d82e9060e01740158029067603b42238211043e0d3408e8781833e06bc0c6818922f1111e1cc81a916a9084617486df117e298419d80f90672143c61f88c90ef22b2447a88ef001e003400f800b0f020e6c1cb88bb22d6218c27c8f570a6e29d43c4844b088e291410887648f030ba436f88bf14c20cec07c8c3f11961ddc4638bdb11821fc466f88f511de0c4c3c083f683d3337c47d82e911ea23bc007800d00160f041c281e9117a3d542a088b912161b7c5aa88c1118e22fc46581a903461fc45ed8a610eee377c1898ee306760fdc04b82210f03397c066879d0f461e443c0917f808e3fd27aac00b001e00340f488bd005e3d5445c402f99be23ec02e802b0052002c36a802f0e9a43ec8bf50f7859600727aac30700be01741a983b5070a0f0466f88fb005600a436f8b55117e067c530917b023d07a602e8353070a337c47d82e9001e00340058f550dbe248c36a890b230e1ff457f8b230fe23e1c6ef83130182361c45d90f7069221a4666842f084a07a28c3ccdf11f63d5436f892312161b541e0835305d20174007800d00163b8c19d80f9232e22ec8c390f6a32f13c41c288f511de007c6c388d711a2237442687f30f76201c3bb9149199a377c0e1835d085e10948cac27714d13d561e0800f001a002c46088c7117e2bfc59187f117b6298461f8ee3232a242c7aa8d8711753d5636a83851bbe06dc174831301823e1c02e835319be23ec47a88ef001e003400f800b21ee0d244348f550416088c7fa8428a32b0e1446087f11bbe0f0445f8a611dc606dc61f82e91f0e232c3bb8ac909e223d4477800f001a007c00588b907ee09ec72f8ad51f41464e339875aa2f31934007800d00160fe4618838322f146461bd918f8e9a0ef2828d051008d463616283eaa3170afc040518984ce0f7c1c051878692444a8c2c39b079a0ba447288eb0fe61ffc3bb8311067208848c051838cde1cb28c0c39b07ed45fe08f81031d3a065c3a34fd58792085c19c41e991ea23bc00f81e91fa93e1e1cc8f86a2fb112c29b4c31878230c28bdc2e90c9a003c006800b01da040c0c8833b032e0f048bcc37b10cd062e0c58102a2ef10b43b25173873645ca66fd17707960f24005800d001e337c45d839b121645bc07a82e911ea23bc00f87f30ffe2e048588311067a42cc0db8761148a112c76a5177801600340078cdf1176374e1cd81ab05d2) (ReplayFast.packedGroup 6 0x14c436d88c715323f7430988b51d1e22aa7eec4a309113eae14691449d8f0a4c1714a9f953e3b1a7d1c00b00ea1c7c7d187190da22184751874d11721b6c46087f11d8e14c47d58305163a0ecc251902a9f57002c36883ad06da0ebc8214ec787060b9c05d831f0626227a751c00b1d45158e2b18719194a1d4c76388b89f471b442b58aa71e97059c0a64ec79a1a22da2b1c00b10c200c442e88111c4215d413988630ac62f9c64f8753116e22e427c86df118222fc464881f15e61de42a7854d0e4e3e742cc859b0306124c1e7815714ed158e00580790afa15d4244886310c2388417386cf006221744088383075a0a344338613116a158c45b83c709f21c9c4718809103e3d2a2b1c00b00f215f42ba84890d9e2184710828d0c2622d41d688670706002c43186cb05ce00c442e88111d8e13e42b183bf1fb935c6145826a9633192438d4af782d2053a548c2e9163103be31e801d01de22e430b8a9100162bdc07788b90c7a007443a886114a6185c36e88cb0eee23245b388c115fe2dac1d98155006221744088ac50cc2077419680bb01b6038444d88bd03563114331810d01e23e8a57bc0ef117218f400e88750c2e0bec43382e70062217440883c10dba230445f8b6b14c22b2419c8a910b4a19842ea85c50a6e10146d34a91a28e434a077c00b10c2294c1d988750c8a185c077874d0e3a15fc53f8173117a218c46f82e70b4a2a4445548df86520cb41a281fc81df002c4308a53076618f400e861700ea01dc45b83eb079a03bc46f832902ca2cec43388ab0cbe13946b848df803a0d1c1a2889b10d20b5482d88ab22322062077c00b0c2e18f400e864510c2294c45b83b300ee01e436882e705f603bc433831d068e0d1444d886915ee1c7453f8be51d9a195446f4af78e221bd429688bd09e236b2077c00b116e0b9c368803d007e0f3431e801d0c8a01dc171886114a60ecc43a8617007600c442e88111f561c447fe80bb01b60c8444d823d035621a416a905b102e2064409887d0f521ffc6dd8af3021a044c89e83dd06722bdc0778a45044641127fec00b007a00fc43a803b1d320914378852d024622ac45e911711353eae36583b30e3a1bf42bf816f02e634127c0c3d10e553d5621a842d14cd396e281871f1cb614c27a9c5a51e66337c7a98f5499bf2b144678cde9eab3d74522822704fe29d27a9c20d1f561762799c1eb19bf07845344c1783ce0bb418a4b0981ea0432481c0c7120524ae7fe8ad092471d3c3a2490388662c244814917872e07bc18c490f85a207ac11349078ce61d12481c1ed210e1b0456348ff85920fda47dc77b008d23de68b8b7e91eb45cc3618c1691df166c6ac8bba903716942ec464d87a229da2b1c74f0e8d0896278853a83d315a4085c4d30c19017e33e858b0e9501460bf8726805f1d2c350874680572c8c40a401f8ac61222006c2ad0019003e0e081b70621003615183f68017245c007800d0016007c455402985ea13dc410401f801e0034005805111721b7c4608b6b005200ac00f8431005b16942e2402b801e00340058051117207a4014805f0dbe232c3bb83f711822dac13d8ac48053017c007800d0016014445c86df11961ddc0f483f704fe0fe445f8a61118e2f6c01789030c9a00ac0168029003e10c424d863508c622ec112890f11fe0cac483834305e2226c085833a803f003c006800b00a222e40f4802900be1b7c465877707f20fdc4638bdb003d00a6007800d0016014445c86df117e29844608b2300be00bc4818ee310ce1c2448788ba803f06a415181a3005223d4477801f0f0a29d43c887e705ae08947fa41e9805e240c326802b005a43aa014c00f001a002c02888b900be00bc481802b005200b436f88bf119629843bb892307060fdc1fc82c905aa067c0d588ff11f60d0c08e823d01da081419f405f8016003c00683c110ce00bc0f4890280a300bc481864d0056003c006800b005a0cac1968345068e0e0c434889b00a2007416a81ab10360ff2028c00f0016003401789030c9a00ac016832b068e226c02886f5065a017c4958cdf11760eac47b4cdf879a003c005800d005e240c326802b005a0cac1a3889b065a0e0c799405f80a21934015802d005e240c19586f50dde017c007800d0016337c1df83c110ce39fc7048747225a19cc136819507013cce0d58de584220fe266fc00f0016003401789030c9a00ac016832b068a21a41078347113603d419f87ff102e0cb45eac383194d0146005800d001e00bc481805105e2219c0f4c90f03d222ea491c02f12061934015802d0659243e326802b005a242e1d5832c83d3002c007800d005e240c326802b005a07a401789030c9a00ac01691508f0310b42894051805e240c326802b001e0034005802d00a20f04433832d07060eac45d8709005e240c005800f001a1934015802d03d30cac46b88db16b61de436e8923068e336c44d4051805e240c326802b001e0034005802d00a21ffc402881711961b74491832b065a0d1c1c18ca711350146007800d001607a440b8b5b2272014419c4211964220520f4c33b01da00bc481864d005600a4007800d001600b4196838307f2067c08f9140810313cc28b4051805e240c326802b001e0034005802d06560d14889402f805e24ac1e680510102084447587770f010206017892b00bb))) (q (q (ReplayFast.packedGroup 6 0x1b6c4608aff1afe2c8c3678c2b03ba4542615c3a313221b6c4608b6b0b4630aa6bfccb70d9a01c40378073017602ac06c856b12fa02044c04d0b843a08f2067c985074626442d18989019e188458a4cb7996e266468583a3183932de1d189910db623045918a7b196d355e0698548996f355c4c68d931b3a1ce41d189910db62ddc460896916462ccc4ba870907461b3c047808d07060e6c1bd837912e217a46bf8343015632dc08e4d9d8746264404980910d7219cc6ce4f938caa36626ecc15d1bab41c427348439086139a6abc3a313222fd46ab4bfb8c562fea6c9c09301221adc39a86bc9b23186c6ec4cef8d26229c68b8e8e87470e8c4c24ced9b222f422ffc8d71a2e175a1d1ccef1486168c038806f00e6016c1d1898d198e47244bc80bb1d6a113c2dc85b710c203647c485ff19da178c6ea896c8bff01cc038806f198e016c5218cef23923ad42dc85b710c203647c480ab12f2113c36685ff239615bc43c8981159239aa676c09301221adc32a86730bae34b44cc4cc799da25f22fcc4f11b310e8e6778a430d9a016c1d18971236617e44be85311d6a03642dc85b710c117e62fc89950c5625e42d18bfc8bf30e8c4b8868b14861b1c038806f00b2016c66387190e3a193c2fc83ab1b2626641f187449b270e8c4b88a43198e1c741d589750cbe293c4728d17196a2e1a663c74d198e26621d1ccef0b463e4c1d18989019e364a1d1cf93060e33bc2d1892d0106016447985b90b6e0804430809512f2113c8e591cf132a18ac6468b4d0b8a34d40f781e7084e25b43b2903d0f1208141d185dd1aee1c3a8e7ca430e321d344cc91bf8cbe46fa8e5c5b900b20c1c1008cef00e2185c69a91cb12d93e4e4bc805b14863e4c8e4897d110220cc8e6c43317dd472e10e903ca3931b348e3d1b30a613e4e4408833161a21e4565830719de168c02c8eb50b7208044bc8f930a8225a422784e50bba11841028045207a25b27c9c97901763e4c4be4cef80b61b345218cef238b25f48d9852aa3872a3c46c8a4c805700ac1fc51c1883211028dfcd2d170d46f60a5856ea377087412051b99a2e324264bcb65192d46de2278a9c9b03024c04886170c4236028dac673131122b670d88ad0ef233128d9c419087946c654788d9149546be1a285e6a35b14744c251ab96d6215a8d4c419208502ce27c8f0b0e4d02c605980b10da5469e0598102a34b023c046806f2347049c09280a902054686273859e9d9324b404188f30db6230445f88c916b62c8c57987791c4a1c145e88b950e4e18dc31a866f1d91467e06f852c97d707b45f589309c8b0eac722519d8c3217ca4aac6c312a9466e51e875ea33327b46e389e4a32f05cc275801901c946461348612a30f0cac1938171230d463e17d832723170e9c1d48068a30f0a6c034517f87be099c33f917d8e9645ee363860ea2f31b2c1bd838102ea0a340344e9595962b2483485370a7a19b435f84fb09fa3a52834cacb159241a22dfc283061a01543c28821113a16fc0de86390b6629c28b5c2ef14d1458e3f188e8a28f12cc0ba80689ed713fc7b5514585f643ba52bc6db118222fc4648b6d1b6e207c5798779086a10cc85187271f3a16640c182b114ad45061d6871aa2731c7438c83af153d44d652983b30e39323631a8c8c82bf3d5c2cc859b09b6057c53b45cd804e00942e6513180520bcc3b2512d80aa227431c511981b203840a751018a0644045f4511781923d645ab8caa907711cc41d87b4a22725a400980150022226a881c2e922c543ee1748338a1d705c407150af8cae274a822c9b313aa0b2c4e4401f840a26144bc85e3131a41142f1805900b6193c32986eb00e201cc678821d0036074c2dc81d10c2a007c36950458c2e169432a85d91a2e229c572503d812202341208fb38dee08f2643c423190e14c27c2c40120793ca627785368017002c7944edd80163eca58ec00b16393b4e00590ae9cef002c73b43e780160f9a768c00b1f0939e60058ed29c63002c76e4077801601da710c00b1da122c600588b080eb002c03a403d801600f203cc00b00f100fe005803e97cf002c7104b69801638c25b1c00b1cf12abe0058be6953f002c5b44a7f801629fa53ec00b155d01a6005806894f3002c53c4a538016294a43fc00b14f91ca60ba816906f9158e82288750e5222ac875871d0ac622e42a087530e9a226c00e88b7089e13940d58b870d572d8c2cf456380161ca4875871d0da2158c8218531007e2a7c43a861700ee00ec36d88c116d62b140ee887f00c6038444f8d3510d2090435582e290ff002c36d88c71b7622ac2b1861710c22da4529801d10fe22d2875c00b0da21ca42b190430a6222ac822886121d605c418f801d14a6038c45a85411172421e52d8e8e953f411439485630da2421c2a086f120862a7c38e50878e52421c38e856310c243ac2f24a9f8a6205c454f50eb8da2191c6fb90a9887a14c2843c5630d461792822c7290ac61b442959043896210f2815caed189d3ff632b8f3a9f5723045b5802c9f47108c0164a9f863e038a394c8ab0016158c43087110e2e2f9c00e857510a2218a2b1c8ab0e5215d443184f90ac6340c00e47298ac6007438c8fa310c62a7c3a688b70cbe0f3439488e509f22e0460588aa953f002c03b871f1f563e8c2b1801d0da21b3c03c88b9153e) (ReplayFast.packedGroup 6 0x264436d88cb0eee0e8c4ba876f87823f321d1cbe101e2266460d899500561694355898d128a1d444c88b150c4226241d18ccb0ede321a4a2c99501e226646c085c680570774355810501e226644968083035600ac36586d5132203d436d88bf1192232c5648b670eee043462280bb128a25c4195832d06a20e0c10f8b5507fa3e4c15283cb0fca1e442298ed4928b00ac60d899501e2266436a89910db623045918cb5149500ae07889990d5626345f08c1b132a32541d181ab019e01c4037807318d21b4c0158f891fd2292a1d1c503128a2f041d1402b83560bec4ba838b078200ac3834c698d5626340788999192a19cc5f080cf00e20164039805b0c2e183c3068cb512e231a4244801b1d3e0bec1354c69819e140c2438c68996b1aac4c680f11332306c4ca8d810ea2264436d88cb0eee230459186350c6e06ac04188f303da0e6c7378cb49f270fe41fe82a505ad32d61fc83fd14ea0a943f382d6992b306c4ca8989192a18845218c02992b25e460d8995131218845f085a50b8a108c75a844f1e52215c62bcb231811306e5f086ab131a1694078899900de01cc3fd85470e9e1c6430b89790b8a108c75a84ef0a0616447c9915697c32f843fd897912fa1aac4c680f113322f842d28c150c2e32925f0c97d0d5626342d280f1133226541d187511b02306a49ac0f11332024c04886bb0ce62f82355c6ab1322315c6be89948d57169462b89950c5617145a681dd020a01c4037807314861aac7c48d3503de079c4b68935040a25e46468427089e17744438b230fe224b404188f3073642c47378a688d57315c4ca8b4d03ba06ac355896d23e625e2355c5a5012202341a2823d040a25e4272844f0d56177262bc0f113321fec5bb89910e9a1c6462b86170b4a0414038806f00e63e2469a8ac50b8a25b40ee8c95126b015c02d903d12f210cc4be9201126a038a64ac0f113321b542d280cf00e2081410e81d30da613bc07a8cb521d1007e36a8091011a1bec37e801f0479315e0d580f113321fec3a687190e3a0e0c30b86d500e201bc1d58975192a0f043a283f90caa315c40c46918d221682734ce690a254846174833c9d6b14ac75a8530a41f10cc5fd520d8b22455a905c5ab036e171a904c5a70c322c52156c66f0e4a0ab440d50bd872642f2903cfa30a55481621185c4a4070774536c6db14da23027d5cfab0db54806299852d0a0a10f26f7cd171bdd47fe1748a8c926b00642838934a3fb006407151f789e233da8facd670e4947ce02281ab05aa13942cf886f10e21f344178dbb045a3df42e1883084fb09f416b51a58c42169c63085c70706077419340f1a34a25b40788dca9bd318bc3c24dcb879a47ca64bc8e517023e32078c0f1177223945ad86dd1322197c4c687531b9503c68d2896d079a1c840498091132a37a48fb862b131a47d435b86b90eaa1bc437989790b4a083c64b866d0cde22a41e6892d011e023404188f30ffe345c81a833f0bba0bcc17a80ed089204943b2896901e21e5256dc65915b632628fbcde1132937a66f48994a3eb19548f9c72511ca16948dc51a5812602440468071234a26348fb86551a1a26442f186bb0d6e1d4c30b899523ea0f348f991fb91ae292a8fbd1f716da26428fbc3cd23ee1c928fcc63d0e3147de8d2898d0bc60f34048808d00e223948f991f592e20d14123824503ee08728f9c7ff0122023417490fb151a08144b48349048946968d28d61132147c65c088a8a34b331c4bc84e523e225a42a08349234947c61e681ab167a21ac2cf51ef951a33f476a51ed81760c4c06f89708ec71d8c16b486180e6016c28185070a0a122455b8860a3d71c9c8f4c1850a71479e6218856a3cb0e7c384442f885e144a8f1d18517711e1e1678786a3c318cc1698694a3bf081487d51dd89e236da8edc0b70bb947662a6870508ca185c306513fa27e10e28ebc44f1d2a20aa8eac5090da5474e0798538967f2b245798b3e9527142c5495183879e460a5c4cbbb17120202764c4871d9147461e68a8ca39f121c2b451cb9622317a8e4c5a51829471e16a8d439a860fda8e2c6870c1d41c62d685f49d9306d44304c75875631d2445c2f118f10e8e5bb8990819f26141d18991019e222a72bc1b703e1364e13f83f69aff195c30c8a9c99971b6c55085c8819f016c8d980cf132a1fec3668531130a14ac07585b90b6e218406983a30a9132de1df8ca6819f26141d189911d921b6c4cc88c11646033c3824c2b82960dfa067c0cf0e0618ac4c68ccb1b01033e02d86cd019e30ac8e24b17962e0202615cc2b01760e8c4c88c05074626446158cb70a1e26145a988d70d9a01c4037807309e61c144c086210ad626246c98e56998718842e34c2b819e1b34296897d0746264427886df11822bfc289897d198626122dfc7a10195033e1d1899100e201bc0398985019e16e42db88610db602544608b231afe3e24838897d22c20e8c4c886db11822bfc65580c909e224b404188f30b7e3d5461545bf81922dac2d1892d010623cc2e285c90c5616fa838c07300e201bc6bf8f89019e16e483883a313221b6c46085b710c232dc366853101562fa44c085a322a313e477a507180b646ca6bfc3a31322033c36d88c115fe16dc2dc88610d9a016c6bf91c71b2716dc2dc8861130a364c4be4d9d8c5626326c9c3a31322)) (q (ReplayFast.packedGroup 6 0x36744ca40578106290c078899900ae1a6418f87fb0c2e1c7c4ca862b18361d444c647fb80ae1a6405d802b12d2020c65e897d12f213c460946ab951e00b234cc02b12d2020c02b834705fe023c046806f0206047202bc6990106290c07889990e9a1c741c187190c2e01cc038806f1f120b9c02c80570d560ed234cc08301e226644ca87fb0ea2263431586988ff7265460d869980e601c40378f8905ce01641cd869912ea1aae18082010d5637ec4b646ab810600ac4b48091011a01c41a48d0a8d330e6c1738083005625a4048808d00e244cc46b87f312620c444b681dd069208f40e9821c8a3f1d343a88995149a2632231c51f199d024e7cb860e8107118c049805901061a641df83c112ea1aac4b883ab1c8a0bec1938775839607f2355c0f113321aac049874f131a020c4b682d513221b6c46387cf03da447234cc08312da264423186db117e298446087f1005625a4047808d00e201bc03986991f120ba40f6833b1b460c5234cc0f113321aac04989910db6232c3bb874f131a020c4b682d507ee0e0c23188c115fe00ac4b480591d3202ec06f8cac8107024c4c884630db622fc53088c116d61dd44ba880f040a020c19c90fb05ce25144b881dd07560c9a041c77512ea118c049808312e20eac17d8699064d020e07889990d56024c1e583c9101e08144c884630db622fc53088c71b7623043f8874f131a1fec0158969125a023c046808311e60ba419e80ed023a02ec48b831307060e641f68edb1a6e1c7a407c77512ea118c4c886db11822dac048808d00e201bc02c8073047a07744a2880f077e1a647c48201118a2a441808e5c8d3307744c880930db623045b587fb0d31251604987fb0d820ba42e38c7512e1243e1d5871e901f02340488463047a07743ba89750126264436d88bf14c223043f88b6b0ff600ac4b4808f067603b408e80bb062a25c434cc3ab0d311dd6049899108c61b6c45f8a6111821fc45b587fb005625a4048808f011a0f04178833906760814076823d023a07746168971064a1a66614871e88c7264407889990d56024c36d88bf14c223043f8874f131a1fec015896901220234038806f00e6118c4ba82f107820ce4102869912da0d0c7c48c2d03ba090435580f11332024c3a785e48d33232c3bb88c71b7624b404188f320aa0b541058383070e0e2461c871f1db637b2231c353132203c44cc86ab01261b6c4658777118e1f3c6dd874f131a1fec0158969125a020c231897106860eac4b6871f05aa185c34c8695106212f42718c390eea1e44107877b006608aa3bac0f113321aac049874f131a0b544658777118e1f3c381808311e60f2410583f7229e243c1d2c80f0749118e231897d05d203c44cc86ab0126264436d88c10fe23e1c183834d043e231c5ed874f131a00ac04188f3128a3074316862f14ea1df40238b9d12f1118e07889990d56024c183834d043e0ba44c886db117e29844638bdb1b7623043f88b6b0e9e26343fd802b12d224b40418c0307062a448f68c690eea25e461f84e5229a33542e1845d08c6112c717804698d3023c046806f0a5a31a408f4c03812603c44cc86ab13221b6c4608b6b0e9e1fec02c805b0e3e185c3278c0319ab024c4638dbb11822dac07889990d561d3c4c687fb005625a408d897909ca1a4c32a88611f4614c2601c0590d5603c44cc80930e9e016c3fd871f0c9e00ac4b480cf18061ccc39b88610a5614b436980d306020dc42b184150c29300e04987fb0e3e300c368850319aa0dea601c0930c2e1fec90340938d56024c345875a812726446a6898d132a1b8c4608d810d56300c31b86350c42262406780931d42264437188c11cd22c8c35086a30c1e01643848b33070625d413482fb03fa0cb2734cb2315fe00ac4b4892d010601c403788f300e602ec06f80d112fa479428b80810f0a3dc476489809b032c8c57f8b6b005625a46a68995068625e42d2870916660e0c4ba914512fa2b1c21981dd0a3635a605d832e9a9b2654038806f00e63e241cd8d68996b09a430740938126300a60fca4b1f11024e07889990126024430b8621236a1ada355c9910d56307c4ca4c9581be0cb260fc6e31836307a643cf8918f70e6c6cd46ab8d5625e2634c50702053076496808311e603045fc8435085a3d545488b15072e446a5fccaff16d639a24a2cf87125a020c4798c17122e3e9a355c9910d5626343fd84e50e32185c4a2896d15d637aa4a2c7fb13221c741c180590d56016c38c864f0c2e2634272802b12d201c4037805700e625144be8bf91f121b8c46088c716d61fc46dd86930caa16942e28423076a218417491ed0a612fe64a2897d0ff61c6430b802b12d20d0c9018c7a928b2bb43fd8f068d5725e407889990a8e1b6c45f8ac911822dac4c485a70ff61c6430b85c5182a108c4be8eb5089e3ca2015c6ab128a265460d8bf90055306e07889990c5636044c64be18c56435a4a2c7fb0d5600ac44187770e3a0e0c0d583f9128a0eac6a649458d5600ac441877703561fec38e838307f20ff415287f900e201bc0398f891a9200ac44187f9216221e4564892d010623cc0f383cb18323b52355c02b151e231c07889990d561d3460e46ab80562a3c46c88c701e226644ca86db13221d444c683a38c561c12015c5a501e22664355898d1836265401589450ea2) (ReplayFast.packedGroup 6 0x1a291cc0df02da05bc87786d10a59330e2d38cc2a46f0a5c1005235803e2c7438d829906593fb600f80151fd9380600f858b0b1a3802919c6cd096212cc2985231879a28ba917cacb14c231c4360833ca45b354c54d833aa317007c8c5522b85360a641974dd58b323d646ea522983463fa2913c01f14a6183a912c01f075e0eb41b4806914fe11fc2b64fef803e00547f74e7b833639ea113c20f0b4a07b42e48879110629843e987f90672089c1f68310a4472e743c452218e56346440d4b658cbe2d945bf521f8ae615ba077c01f00220054077521d8c26183415f826aa0b30b4c82c521b803e004c008801510cd4836306920d0c214866363873d0c19485e3638744a42b0f046d35213803e19cc71086110e8a48362dc9207857a09aa901c01f0af215ec58e8e76a26b007c89a8718a3db05cc19451c79532239c5a251b5889e3a3c639cc730a79404e36786cd0332404a8d6c01b090609b252bcb6d09e6197c52b4d37832234da8c8c19b2321469e0a1837ea33b27544e88bc913b146460c9856aa2b72fd48994e57841e395a8a6c5ad0be544c61ce82d307ed1386270843108b944763c287890f221f0c466913ca23707c43b487c4a19f2e7419c833b1042025c0e18a70a18b19e43a150af91ae2134666509f832e02e281ec61709ae1aca7d3cceb09e2239447188e9109a2e045918779199a32ac29b87050e12166421a816108a618dc6ea4f97898a400a7aec3d705e20d027aac0fd00e93cce0d18f1e978f293c5e391329e532084471872c9e0f358c60442779812236444b8ab51566234440e8dbb11ae21f431085a717f6319c2e386930d2a10b40dc827709ba0a8478f8a450fae20dc7da8abd203611c2781ced313b53bfe2278edb8cce2a72769c66713a53b463338dca9d9f113c3108a9c9d9310cc8db4eb585e2376a734c2f1139138be252848a9c0f16943158ded89e2376e88387049b47278c0f689b49b3b27241c590449b03065c1f14d7180c616226a6c9e70c56278a69bc0af0299342e4ce876f139133be3158cd597762742667c9d5139a34444e54cc7803e00447694cbda15e2752535c4f503ce29aa656c26306f1328e1dc85710ad205a4257858899273f0c6a94c6982e20ef23c7c2e909e2169488186c50f722084628845308a21fe454c885707820f241e58f8d0f2a01b407c8a490eca1f7440d81e70cae1e3c1884c5189e237d4362845308a220146d34c4989e2119e227843309ca119a614c2c50d09307600f8013002a004445d4c1b915a286260cc6170c1a3a5a609c1dd1699303e161896d803e25b2601c6bf1dfd2ff61748cbe8d0718946514681803e059403445858d0201fc34145818b0201942c24b9f89f23c0a5cec6c122612de60128f32948700947aa4999807230624cac0371eb9254620c89509323169c8ce498d89a63b3a4c4c5ad192526162dc919092fb100c86240bd8daa02f24bcc1cb1ae125d606980b892e3007c5bc496d80263b424b4cb931a9125163f88dde926b0bc4459492d870602ec19448f387363522430d09f0d7120fe41f8a44901f1174834882a8ff7068c6244699a0ce0f6228fc65721a51476272865719dd03c63f08536819f14f456f8726803f007c4c240938a1a1b4a048c39117bd023e6c48856811b0ba436f88c10fe234c2041c0df00e70d0c195407187221c1a037c3cd21f5016e1748059a2b6223a015c4c11149007e038806f00e603c44cc802b12d2020c34c801f0e9a26546638cbd1f12147c46b808f0a3e23646dd88d710fa020c66380f11332007c3a689950ea2263428e805900b6194c34c8a43005625a40678091011a01c41a4897909ca169456285c51c361a4c0ee84231312195411e852b10c2024a28fc07300e201bc01589690106331c65e8f8901e2266428f801e88c716945fe408fa19e25b200fc699010600ac4b4807100de01cc00f808f1f12118c49a85e312da25e469a8881161a1fec2a08c0f12f91fee2d2801f12f2265434c87fb17fa25f23fdc69900e601c4037808f1f12007c23189350106178c4b68d3511061fe40f68a4300b6480405d8b9e88c701cc038806f011e3e2400f89950d32020c521802b12d2263428e846318d2151e17480bb07362f7a231c01f132a118c4c6451d810600ac4b4854108c725f44bc80eb89e2376a047c699010600ac4b48cbd12fa25e402bc4f117e5007e078899901061b540158969003e151c02b91ad179d015e04180f11332007c2a380570daa033c369802b12d2023c046806f01d614748d3811e81d7020c0788999003e151c521871900ae1b5406786d300de01cc0758ccf0df2140c34d920c803f020c078899914861c741c180570daa033c3698699005625a4038806f00e6263400f8f890ff6333c23185030dfa16441a4874712da0efc70347fb80e601c4037898d003e3e2404180f11332290c38e83830d321b543fd896d03da431c40b88a7238d1fee07889990106015c36a80cf0da600ac4b4808f011a01bc1a491a70239007e02b80f11332020c36a80cf0da613bc34c802b12d20d1c65e897d12f210cc00f832b03ba2fc47ca401f810600ac4b480f113321b544bc84e5197a25f42198a43068e015c06786d309de1c6438e869901760c9428c801f109e25b46dd8dea8d33020c52186170d32306c6284699810603c44cc874d0ea2))))) (q (q (q (ReplayFast.packedGroup 6 0x4bf496e934100260f7c96083690e3e140c18082b7058a0efc211934f26a2470e78c93570bc6470c50f8a35144e28b4393861925c9470e74b91c30e4e2394471887d164617149adc70726b30e6c4e851c39442276c51791c31d7d4d5e97993550e4e4ccc472887d26154d5651089db138e3af486b535180364d449a9926f0bcd4d4e35c84a908794d4637986e51d354d3e99e92dd25820da438f92fd2682004c1ef934d877e4d2e2119304a67b4bf496e9341267a004a9a4c9fb144e28b49a189aea68f26fc70c82caa68b27044fb916d13554d0e07a91b4a683066c0c98be89e873d0c80353139e324bec393931311c94cde74b9337143d4cf699e933f8b724cb299ec07b25ba006c00b92c126770534032843ca6730f7c1f08012a66f289c30c8a2ca66b28cc5108a29205628ba999c9bd14323db4998cd191b8d4cbe5018a01140a26e432c8dcaa65b0b1415e860e972f2e5c519532b8336064c2b6532993da278c5e489e6a64f05940a6532593aa471c9905323826a27aa619cc3313f92eae1758baaa643274c74789caa63f01fc03e83e2a63b16b42ec531b89e2281298cc4f113bd4c5e2c5856ca5fb006c21e84a325f94c568789311261e3c64989c87d1a2e1724984531193fa271c5148a35144226c42278eb3041e03d49178878a61f2394393530d90fa345c984930b9e324c1a984ca1913e6113c4c453078b923acc4e981ed137d4c169818b43172f289450e8a311eda2e5c7595303946628d436d8aa11d7d4c061558724a5ff28cc6db8a0aa5fb4b9c96bc58b25ad4bee6658a20a5f3083c2ed526f868a49ba978c9fb25e228b276dcf191d2e3b6c8658b4511ca21f468b85c514324bde74789f2a5eb0d1419350cb93fa28a475f90cb1c353b6e74b8a2f1446286c9768edaa5e7287c4e289d9044f0ba411352f1946a289c8e38e8ea5df28bc2ed8a22a5db113c4fb4ffd93fa28bc7fe8a28a5d7176c50c4f198b4a3c62974c21b03b54b9e03f807d07d54b965cb85c4a5c745cc4d352e1864e0cb41a180e4a5bf169c66552dd803610fa96dc56d06d21c7a532c2e914c9130674b84c0a5b31ff446086db23fe26b2969d2d313ad4b5e2b492d58a0610fa969c9d513a640ac4e852d1875e01a2867c14302e20dfa53dc065002a00440b486df11822c8c53d8b3322f2219a53dc3e3002a00440ba86df11822c8c57f816900c60554032803110ba2044365917906fe0efc13692d1253229ec2bb88bd199a1b7c4608aff195613c445f8ac914c22c8c384870517760e7424e87890f0a1e8486780050802311c0654a7b891229ec90c52d182d201948bc83bf16814b3e05b8338a1ff43fc43a52cd89661832965c06908fe38828d3c2fb0c1e18fc5b18191a316469a057c191015e040a964c5a721854b1e22784f108ba20cc3de422983da08a252dca5b1035473e28491ce87ab0f4c1ea8a44a58b224c44341a18342166a961c20d0cd6176294cc0132531324e2d68c9294d72b1c7e2851b14d6144a58cc3b11631242e17d890aa583140c8808df90add427684e8530a57f1b1c7108b6323354af65fa8a4ca57701ec03e8684a5730be467b52b78d9e0caa95ac2d515d54ace0fd832ea56306a40d59050a55f1df40234f339e660fea575caeb106138160978e04a55b1d3c93952ab95fe144a866cdb30c324332954d09106bd4a9e3d78136924719ec49152a58a5e383c0714e7183b239c2951c4870c194a861cd83f8a5373ef494d529f856e1ae294ec4650a994a6e0cd84d3058a4a660088015116d3ef6269819b058a004a168c79f05a208b20d2c1a51f794a5e35d86b3052a0b8294ac7c30f114a4e243921ca5230b5471a4211871608447e6528f848a090c14882e2a51b27cc4fd8c6113e94a2e026854302454a2633b82dd0d6d4a1e0e981cd04814a162788df4a4ff184430681d904d541ee8a5907a9e77199c79d4cd989e2336238bc71724fd4a0e06d8328a5030eac487927f8652036c54f4d3d97ea1c2436f88bf11922bcc3bc8d3d0e4d49f635786a3053949e693c856aa4f7140c5f492798ad2050c23f8068a4ef1ffc3dd85af1b4d49d62f38bcc96e30fdc5b883109ceb0eb473a5273955e49ac938c71b0e3215f458e45db8cce34b42ed526f83ee0c9a936c71d0e3249ae3238b1ca4d30994009526785e20d72932c6c91245498e36881f907620cb2930c37f0326053a92fc6d101c20cb292ec71f24b70ebc92cc3ad00d1495e2358a769d5301f475452558e9e493c5579253875a2f9a928ca7b0c1d493e3a791389a770c9c69d832ca49b113c6fa4d93850a364a3cfc2810f3d492e1798207206949264048e2aa48f053c0348193075a491612e8378a4870dd490352418cea19dc0085147a28e16dc2dc8868a28f183430982bf0cea3fba00fc01f228d45e600f9178a30f007c8c3518f803e463a89cc01f2271002e00f800a9dbb007c76e4b1d803e2c7273bc01f1ced0f9e00f83e696bb007c5ae4e79803e39e2718c01f1c61388600f8e208027007c0094011803e004200ac01f00292f9e00f8be696d3007c5b44b63803e2d8a6fbc01f1bed2abe00f8aae953f007c54f4a7f803e29fa53ec01f14f9012e00f804a80d3007c0344a79803e29e2529c01f14a521fe00f887e95ef0dfc1bc819315ed48fe0f78ac5050a0c4291ec63d0c2148ee00f85770ae6) (q (ReplayFast.packedGroup 6 0xc040ff53c78d9e16e49e353eda71e1b6c46088c716462a649e68bbb26414fae4ec91ff135d3a0e2c5867d1d05259617d8964a7d34cb4130860f0c264f9e2428686a7cb0dd42b84a7b94f630729f1c37106ca0a729f0c135136a27244ee916d133d4f7e2ac860d09a61a1a6cecd9d13b14f6636a93d8a7bb15643a0860ca7b727a46c389d6a7b34f5c1f152dd8a124b729ebc6d30b260bfc03a52dd8032121c96e53d593aa1dc44e953a9909a2d6c9d453d3940e27a451289d709e233342d682eb211d4f460b9817506594f3e07a899ea6434c844ea53cd944e27ec7478a2ca45b03d491653bd858a1d0a9d2c4d300290c1618283e9277a15649d2819b07c54f2e6658a1ea78b0e149e253c98722361c848835ca78f02e403a53019666278a94fc4af2602110a1f2c2c5253d0c1618283e4a603140c493930108794efe3848a26a603006496e51afa6024bc2182c3e9274e15d42918503095e108c9de819b0e721d0439f858b26c63c649df8305002a10f2182c6fd056e1ae421e80190036106436991af06094f164f58a2d059627129e1c11f06954efe2c587410e72066c9df937f983a380400a801300224dfa9e0caed1d594efe15b86b926d14ef69d3850307d24eec00c841525b94eee1f493b3895e10f29b4d36927654ee650e89e9144a28c4310936b151e3aca9dbc6db11822c8c384912f135d4b7696e8570a76b01f40c98df90ae14ece50e8a3117f628aa9d8cb1d16054ebe50091dd14394eb64408a8f161a231c9d4c6db199a281a9d3c3e926f312bc22153019e324c02995ca0923ba28c2980c70511ae234443e8af31d7e171498052dd82d2064c0a64965a3160cb21f4d3a7265625949bc93a907d24b749a093a10a060efc49393ab0ade1954269929b06ea005430988ab0b461cb44728d17161d4e9e4b2937907d21d049d353a992ca0fa416293a7924e4eaa9bcd2db265725941f492dd07724cac8de93a727524eac2699378a757183430886cd06ea15ba9d4c2c5147a01da9d3c5690ada1b341ba8612901f113c272880ea337064c03a850b0ad5259696e83e912ca4d041f183e9058a466c9d25351943a28cc9a88a30a38328744eb85c916d64b624b2c3b926564e944b293170ad2263426991c100ce48324b2c3b912ca00542b784410d9a019c90e53a5858a3b8490653a39a323db285bd37705aa195c30d90b6a6cf2a4c9b38568a743004426591bd8a1646f29cfd1dd11794e76069852ca7371b745195399945227f48438a2e9a7f0bfc69f501593ea26fc80a89a8a72f289c6e389c4a71f28949c78a309e7713c479d5199a33226d29cac4ed09a94e4e4f489d705d60d7a9c8ca2913fa28bc22784f10b5a195c6cb538f93f222b45155015889e40529c6cdc113d94e2e5198a2513f23db42278d1913112e6e5cd88f8a67728a430d8a2ea62b4c64612899e9a0f0bac68353138b5a32ca8e1c9d5139622b44e94c6b826a27b2571cae312090fa61f4933b25ba4b040a5936706d21c7c1b9814306ea4d041df842318d60fac15b8077087601a414e9313262a179c0fd91c2a62b07742f1931503fd4c4e0ee9313172d31ae281856907be4dd439f801518d54d9e6fc841500f14cee1f4850326761c6449393670ad1432e51a90cb145d368e6d189c8a71321f468b85c526114e1650e8a25146227e477fc6211dfd4cee99d83e4a707278c51089a71e873d0c5ec533da6c61ae43788754a6770fa428192dd2582064c99e858b0e821ce439f936327060054008933aa707064c9938423056e1ae49c18019087610640a681670bca480436985410dee0c149a4832f26bb07749ae9385270f27cc50c9343134d4e1674b8f190b8a21e45478acb11b24d848998e191d1e27729aece971446279c50d935d19854e0e05a8076a6f70d0c1945363895213a299ec3e925b7140c5f8c9270ad10fa61f483b9267a4b6c38c873917e24cac1f5533d97e24b741df842326f64cf49b1534d91c61c9a87fc8bb21fe22da99ed2dd07d22fc49a683b926564cf42f1843f0886142400a841900ce15bc2b484d306e61b9417086b8a69b4dec9a65381917622e49bfc8b510ea4df636d8aa195423aca9bdc3b926564dd49bcc015087d4dde1078a7297e30fa41dc92dd077e0b141ef82b726ca15bc0a5836906e601dc38f8bf0a6df3c6436e88c1118e22fc4648b6b17b62bcc3bc8fd70e4e00d45108a0b1452332c3418f5903ce1e147b88a71012e2f7243dc87b261e4cfe3ff8c3690f721ec5194bf188324cf421193630d724c14372c6e50da50fa61dc932b25ba4cfc5f883e907724cac9ba896526de15b25f8c3b926560fa41dc9375084625945f853758b1615a498bc5090a1601e25f8d3170ade00540088c1d09de22f445a887517e23aca4b2c015002225942205373889e4a129b8cf4b0e3d4dbe39c8718a67f4b7499f532781564c9a99fc3b926ca15bc03d933ea6db17148618a8f26324dae46c9132a6d31b6c4608c4d96d631329b3c73907c94d96284850b00ed4d8e78c93570e4e2394471887d189b2c8c6268e970e09313650f8a27189a28b29b0ce970e0d4d7e51a8ebd1d7e4d765209132a6af288450589fd146a3af42315351979228aa75fcebf14694d3e4f589d91262271299fc43f088600644b2533d8952110a97ec06500ce0eea96ed2fd25ba4d04009933f267a) (ReplayFast.packedGroup 6 0x140ca43942b087a249c0328067095e524437585690ade404475c8597002e02d403f867529253a9603f8ea4a00f401c5cb542b877210fca438927087a019403384af28553b6e76d92f0a857140ca4886eb0ad215bc8088ea71d72165c00b942b0169524e1358610a923140ca04852ca333287c51689c50cbe372a803d39711ca23ac43e8d170eee46648038eb307ae4cca9c8d3911415523e64889b2a91b4e5c51a548b8a0650249608df900fa4c9aa44d43103d234a2a43c103077210fc28186d5124e10f49dd8065095e487c2c6858b28123ae48d7852d016a19fc3788744a90b278c6d189e71a9a27248d88b4ca1ab43544de548393ba520c4f35345a68a2752a41c99f26862792a40c4f11bb925264dc894913992c064ee89df1602279aa3fca0521aa26e2a3ec32d064e0d1c072547b8da215bc8088d4aa8f327e451994779b421c9aa3ac8d728e71ffc6475471964651b27e7cfcf02bd51be5168bef13f551b6384946b87160e6c4e45469a8d24f3263ec2f118f951a638487051c32186ca33cb3313cd51968ee8a0aa8030f346535397a72e3464a004eb793da28a44e3945905e2083c75b500793ca289c80389a8986b199c61a5463878e277279dd4630db628944fc8f3b140d518e46088bf15fe2bcc391866728c33334501545f8d924042a2ed45925fd516e4f289dd1d1e279a9ccd399146551662788a0aa85b50b4391545797a223945c08d1716b61b6c83589f883d312140f45455a4d2076a085c4850215514e59989eca8a315ac2b7858b1bf1060e1b0835d030604e21a7c04b069e08f2a27cc25135151364d592ed188d09fe34b827f0d252c06272844f199a2c0422e4ae195c22402a25c6db089e41a445f5449953231c2a23c44f18e143de1c590f6a88b4ddc4dc5443981627baa20c063028201dc135543f93d2270c86a8a2aa87b37044ef5295a52a07c2a1dc2d5137950e678c943785e22082a1ac217015303e44cc403d815200f21a8c351127950ce5009413a8262822a18c60d057e184aa17ca4f13c550b632f8bd913cd365651085a51b29509612d942500ed50ae308807f04d550a65769420a84f19fc77054258432076aa11c62b214d50860088c1d002621d46f3801c87730ee42f2541f93ce361c4ea541d8cfe096c307541b828e01d2a0cc7eb00d1505e0fd8326a82b0ca411c832ca8272f245025411a5b64b04a01852c97e30a3419646b1a5b64b04296858d264d0ee65f886b126fe32941dc843d00ca019c25193bb0ade404475c924124fe01fc2cb43b98d9a140c8fc83b91d411ac696a86b09eeb3dd41ae540f87220d82a06c5b924d2183a358d3b30d614cf62dc825f0c251ac63588bf10bd210f40328067094610fc9dd856f2812404475c801724821844135852d00fe0b7499e4ff3827a051c7f98068a2a7454c60e54098ad2500c2b746b1a7661ac28a9c0111fde486c7f68f8910ea0e2c7bc4ff38fd601d2358cbf10ce6108c493843d087e4eec2f4860d0c2215bc8a980650b461b3c12481291d724c9c04a852d0a924bf49bd8e690d6224844ad898f13d227e422783c1281237d440584fb0ffe20bc7f98da68d631b6c46088c7117e2d6c5b587f110122f6c5648fd70d61502e60589fa8d6339a4358940987820d8a358ce69120a24fc4f189dd13d62724358923f2092501e10a940594e24192734c2e91cd12fc696a8bf0a80706549934eb188a214da5f8d40326fe2fc47588927087a15bc0328eb90dae02d24aac9550bb9500e75889418846250498153f38db622fc5798b978e4e1c8c33393a692832e5c36d88c1117e2dac57994010e4e0f5c9f9418b824e25040c581229d7f28845148a351d7e2904604540193d63d8c51353f393c63acc4f253ef93c627946d185a70b914f8e1e389e2a777249c21e84af0ad14ed61e389eaa74f0f1c4f24b9793d20f5c5cb4eb1a5aa3ac29d2c1ed13b14dfe2ba84eaa5b3162c2c6937ea35f00440a64fd98b76076400981d50cf61d1435782c69d63249c21e843f0bd2019425484af243e4b5c8a98569029a004433d82dd0d721cc405a44c9975613241e086b193d2278c35889dc9757287c4fd8a310d63113c57744c989922d6c36d8fd88993202c40b8d0b17564b644f189e516d63ac21f4d3010e12302470c43058cbe199c5114103860a4eec9d28509276a106420a810307d20efc21193a70aea132499b86b1235d132618281032776142420c83e9274e48ec9d293b50826105426483eb0bc60adc9f986e527de4f8a264c3df27ea470455884c900291ac628491c10daa1ac29ffcf1911ae236443e88970b8a286475d8a1aa7df0bec9f753fd857a0adc14e4103820617929d2c419082a1424309932d147a0dd42b8819b27494eb69d693fd140228146278a02a7fb4eb49d791dd144a313c51553fb8b8a2a3c5b588d9114a1a545168c09144547061ef858b0029040e9dd8419082a0c141f493a724764fdc08146b18ae20dcc369410387d24e9c91d93bb08460c1420a84130aee14a429185750a124ed4081875527e60faa081c50900320efc1ef93f5002a06bc08186b1098e15c42f48f1906ea0da414e81dd047607ec08f91c127f34f2c5a98ccb11ae33529fbc2610c254fd61ef83e1002a162c33c84d49b2b28845178d9514694ed60cd93b4a7e701fc9b183e4a7e321d466588b8a7df))) (q (q (ReplayFast.packedGroup 6 0x27f45108a2f089e35fa815c3050e46239443e8d17261226247568ecf8c324bb2757ca2913ea288c1828e4fa38e2c3a656cc9113792b3e36a87511c11226e3af83b91c9e4b5421f8cf30ade050c745843c887f1d7c10c92d50772393c081871f087e4d9ca578301248910fe2118cf3237a404421f858b11360c046568012913722d444f88bb1136007430d91b11d5d226e3a88875115639fc310844f0caa2a7221fc4231db633cc21185e3087e226c180837903b21b4c97986eb0a5a02ec56789d113b6272c4e98ed31d9d2b3e75f930d159e239461e89be959f3c6498688e50e460aac33381ed13ea113c567489b8bc646f445a88b725f221a23afd2d50ebe226c10c83b9020652ec81583af075a1c64034874d094646f4751502b82060ee4a5d902b11360e0c211910922fa007445d88750b4a18ac86c510982060ee4a5d8927285140ae44d92d50772249c21f856f06de184433986a1001640aa44dc21925aa0ee472781031c8e4b5c38f93a5152615ac93c889f00ee01d401d80791176050c130837917460b9c36586870e8e442437886f32346038c44d852d22e622f29d2d2d702060ee4723821925aa393c9d286d522fa007444f803f00ee00ec45d8875124e15bca1086cf06f2231413086071cfe2f8437994a310d14e9696b81030772391c9d29429a37a43faa10c61306ee1b4a9d2c56706f60c0c87f52d782060ee472382190e3e40ac36a89078ea2241a815c2190772249c8de85e31c9e01e403b92d5277640449d2421984324b541dc8103084640aca5d949729724b5c6e191bd0ade404445c807700f20dbc36e861111821a1c5b587350e32508296bc423296a128c92d94bb25ae45f4a14549782060ee410c902b29764b54a5c843d094646f42b788b906de184432a8673292d52ee4c285671fb1370e36785671b8552e610c83b90206108c723843d094646f445c881110ba22ac43a86dd118e22fc5ed8ac9089e389c8248aef08ba136c5244e478602391a96bd4b50ace3f640f491c507020984133806902e252e496b93a0a38b0c0c1b58077238952e645c801d1ac222daa5ac56f29670dbc3094fd986023f6296bc199017145f62c68303029646249d0502ba5aa1d7e3af85689dff19cc8be42198bca1a2c96b902b1e324b541dc8103084652cc679856f20223bfc38185e9087a10fc248871f1dba0dbc35086af0432004c25b94b527163c6436d88c1118e22fc5b58bdb15322bcc59e8fd72612332c2e282830e4620fe158866712a618ec1e8883ea96f06a47c954b5a96a28ca10cc219058d52d636e88bf1592231c54c89fd1252265c2cb8c33096e389c982d04914913bfe96b902b036a108c9819305186a3bfc36d8fcf29693bfe51289f91dfe28727e7cf190db6230446388bf11922dac5ed8a9915e61de47eb93090e4617146658eb3056218dc01289531f9e27d2a5ac8c1118e22fc5ad8b2317b62a6456487071fae4c24310863712a624644fa8e272092302c83280a314e152ce96a93ba95eb0c1457a52d7a0564b541dc810328a205242f285e9124e4b5c009867b04c6086416e82c6a94f28945188c63143940ae96a83b926ce33cc8de88b9116a529c1dc92d526ce33cc8de902b00ee108c65292d8a0574d9c67991bd117222d443a842320560072a57c5690ad6128c0a18068a95b0c145e8542380d24fc61d6871ea74b4e847c49299183a478c7f75381948a42b627e90aca6c3289450c89d3137e07b45484b3998be196459c535384ba076a999c9c713fa04444d852e5a8de2e9c9e651d7845e0b1a865d3a513892f4e5e9890c9ccf0e6c73350a7a10e27ba7ecc2690701393e1dc810305f610fc7ec84af0a5248ec8c58e4f12c93f6621f850307720bec0818423121e4e047ec85270de21bdc3758927087a4eec19586d3237a019c0e781fd115621d445d8ea30bc639fc00e844f0caa18ac54e4fd9887e140c29680d907724e04081892727763f64751938108460ee421f890f0a06467c08193bb124e3f644c290a70bc610f4033901105f6165c03f84d32622432c0ec83790706451c80a8c6325f2271280ac98712a627d448c89a9137e475c80a5147879a4cca865c5e305f61b941709352a14f3c648659337060a1c8c97293869fb3140c808852d01b2467c48782fb0daa162c36985a31fb222ac43a88bb113616ec2278ed510ae216c5b58a99284631c400e85e3228d3f6636a890f05f626140ec8fd906f24d2499b8383270e429c54788d926c14e1e9c38a1aa7030ee421f84232702149c49391bd05f617a4a578f19295a07740fb93f0a95b52b42f454b18caa2db49c254af85f6261445c88750b4a332c0ee94ad80e61522a55c7ad11054e0621f85030a5a03648cf93811172226ca54d4ab11554e061dc843f0a06108c081890f233e14b407080d92702128c02585e920221794a54898525ae4c0c686938aa7030bec8c5806906f209741309380a95703d471354a985f607dc009826304320b741bc83230479529e59588b6986b28c451a8a2713f61b6c2d68c34a94b007484388b4a9470b8c11e54a196464d82631cc631d65527e1558b6ca85322e403b807900ea50a2a4ec2ad14ed3b464dc8ed11405526e6b38bd0a933195c9484f3b9e765172a4bcb6d116d4e2e1e6938aa92b19cc96554938c1a50c4343542ba7c64cca1dcc3b9087e) (ReplayFast.packedGroup 6 0x15d42214b97843212bc22182192476298c2118ea71db608642ac8a3d0c2209841dc4a6384de08642578103087a298c3a88b9694c7086413784af088615d491d85290aee148c21e80190bc601342ad81030846298c7508e9d21f2401e08f90069d43437417d88611d7d298e10c826f095e110c91d85290a46178c02691b3087a15642118a3d14de042c750865504c2165c0cc818f023e3f5c51089fd138e27b487389b1008a298a7ebcbd111ca1ffc5c08d1720d631064ee8c8f136d2fd657a8a2e954b25844fc46b1875a2a92260c6671e0d09be10c84af04de110a18dcbf528d909be2f284c1043215d4358826f247614a42bb852308320ffc00c8557084631042c592d926c619ec16d86b921f21cc43698fd71d3a4c341c1831b02424c1e98394a6a61b17a40fd832f06864ee4983c6db11822c8c1f4930396ee26ba7ebc2e7053e3f5c97dc9d7146227a41c894a69faf3c6436d88c1118e2324591882117b62a643bc946d1fae24944af8a27143e27ec4ec93cb0b36166427e81e7175e389c0be84bd148d1ac62f281030432156c91d85750982108c35892d90cf60b6c12c82c706fa4bce1028383294e1b6c5938baa8d6308642ba8c41098309bc20c82190ab2108c51e810b2862195400a84c10b1a517439193a911c9130613782190ab21064a18810b002a16342ba8a6f2476098451e84418caa1104a2b938d146511065188b6d146909be10c8103077209bc9bf84af0882156c91d84eb21ba0c0c21184c089d70c0412e8380898301dc96c8ea284df086408183b90ab2108ca5d826f0d9e0c0c30988b904c248ec9cf426f8ab60e04130923b09d5086610c80190a12105420c826f0d6213042b451b1829a4c9c7a5806311bd226e2a0919e8d631c7c38c856f20221b941b68f4a8983226c10c841508321d7c13785090032040c26091b10b16163400a94511d7201942c6858b0daa108c22186b10a821bc437b804b0e8a303c15c85e725ca4d7411e52d79e324e22260c219082a14242b781432022226c20c875f04de040c21191b10daa162c00a92d725ca13048e18fcf85f61b4a260c2e925ca13044438f19266e3f3c52588d710fa21342e292f728c14b5e36a8419084610ec99b86d300d20bec1b683770bce0b6479d829d1e321cd40ee82390dfa150497293870b8a21e44418acb0ff223cc99051b18432105444d84190ebe108c76d4bfd940a2ff44d54fcf94464c6c9648a1a9e6f3cdc75689d29e6f3ab479b89be98b327d44df89d3140626a4481c4f11205226e1378c5911352e5e36a91b09137086420a84190ebe226c13785e30a12006c00c84231f9e110c032806725fa51ec75c81fd28a24d5ca3e8b97026a239443e93ee9f9f040c10c841504de10643af889b0bc6108c7e785410de21bac80391b18b1616343a2867b0029401e80391b09f9f0864284841508321d7ca08889b84de316413792d70886019c10c8509082a404497c856f028610643af81030846178c00d859700fe09b444d8fcf05f61b9296bc21904de142420a901125f215bc0a184190ebe178c0818423087601a4979854125ae4c42979c219082a14242b78143087601a420c826f20224be43af85e30206108c96b92f2a5f3162c5678014a5e728d4988919f26a94b5e39085e30b2e218417d918b0dca0de41448d7ea3ef27cc9b98a009f9f0ef41bc8fcf26aa4bca7e7cf1905ce4bcc8a393071da247dc43c4861a5e64c34454426f84321054284856904321054284801910c209bc2b7901126e13106211930326964e1461a86db1f9e2c9a4a0caf315922e5c4fe9459181509be13785e4899331044d1426f9282162c10c8509082a404400a801b08321d7c43080190ade3ae4031826f02c601947a59409020619ec09484230886143c2f482dd1e320b1c102822f046208cc19780af023a152426452598782278a4a0c21910c2105420c875f128146c69af89ec90f727a48028a3090c3218443d924f0bc942664e681ed13712bd657a86da94bb1c7c21d925890f7086420a8861121e10643af83ff08463c6452e8491087646c41c1887b1242256c4c78a25146628744fc8a0713ae199c39188e511c623a443e8779158e1a0c7ac81e70f1200a43b2487b9e321b7446088c916d61de443d89971252258c5148a0b1442276c97d8f590d06079c174878921323fc243dcb2b13a624641e6936f10f5442688489f4a3631c7c4304a5d84321054284856f0286508c430c5e50432142420a856f028610643af88612022162c00a93630206108c8d88a5d14624b5650486db09e2491645f8ac9281529769d78a5d144a2a864fc8bff140d297636d8aa114b946c633d8419087617a403482d90d723cec398836d0da545ce8c5837890c3218410c841508321d7c211935116a62394a56933490c31d544304a5d93ea2974884d04f14053cee12c91d70539226e00a82e11afd218610c84150a1215bc80884190ebe050c21185e92606226c1c194a71e7600549b182dd10c13cee2118f3b1afe10ec16f80689137108c98185e90286040c44d806908763cea44dc2df1afe005412c889b053935fe26384d30d71226e11794b1058d1d7e284901103d250c400a443f85d2430a10cd2d5277610fc3af821925aa0ee4679856f06da226c38c874d0ea61b942d184231afe3aba815ca1b1442471c9844d7fa056)) (q (ReplayFast.packedGroup 6 0x30aca6d88b8a97f52fc2b854e38a0614aa8e4c3a703f60bec1934aed95da4722a70c92722cd537e2dc92fb29be004a11cc17327a208e41944d6983ba35a2949c01b0b6e4a4aa6fc6772819537636d88c116464c02660c5b7090e10846608e20a9b707d412f829ca9b316dc24388f0a9af2ccc4ee549785fe525aa6acb3310cd534e50f91c993f6472450454d188fe261284fc3032612427c00854cf832211fc30954cd8b6e121c97d891b1ac147b68f6806883230bec0c88068a9970e9c16f826103f60a72a64c4c114494a8e71888b90b6e4a8a718c5b9060238c2a63c303261153164e18a1d13ae07b45188d3712d1530e33684530bad53062738598a97f26140a588b8a97b1ff464754bb9f06290487a527ba47649ea116c033045952e6043808907f552d609a89e29fdf00447f754b18976175a6ecca7f0a2e166c2cc82731bb14b46a348e7525a152be58e871ea9472104273549781560cb2a43c2b30c2151ee8c582fb28d30dec1bc814328b9244e2db8912841b0834337881a9eb702240428f5aa8bb0984034545791822c8c8f2542b96464582a14c039006e1772a11cc8f13c5508653f9278a81f11fc25a4d278846349c057477585161dd2326d1e50c994fee21a86350b894fe60d485a0a7df315c46051a596d62c8c8d253cb81b2459a9dcca231ea21a4a9d9c2f11a0e31e40c0809f016d4ebe4308692a753293c4f353a5912e239a948c38b25214e862d785d6946f140c51b500b8efe402a6d4c44f1b5238da988c50301c24c429cfc39105d60d72879c5b121e5371e4e98dc713654e36301837ea7131c9c391865f24614e161828724a6ff0f345195379a4762fa263dcc7b13b529961f083df002229929b8d3a11525422e17489cb288e26ca532c3bf07be0f845324feda1164dd2532cfed1fde29947c450c58b1643129b7c44f13f54d8e22b8420a6bf083c6e382e9153640d29aec30107020b1c0a4801298570c0c61553558c1e4d2e9968686a66b121c210860d09a2524a991c98504d2076c242860f05861a1a988d23b0a614c36284856b0ad2050c23d8068a613052c54990dd06f615c491d8175094a162276dc1431db54c1e0088fec98cb13c4632491b8cee246a97dc4850cea1832979cd2f0c1d47161d08708a2e714ac29880df0a91436686e923aa1230a5c91d508b890201e2803c481002935c60338d709faf2d3c1bf82bd04d93cee3b287d89db70a5c1de4ebf913e22e453288689c9f2eec4ed4d618a1200540a48570843350ac51040af815e4de410c4ce79386287467389d69a6f0e6c4eb4c6b82d215c2552caa5140d2e9e1e390e690c313944f74585a8b24cca275d18b05f651f21b6cfed00264e7a138ca351ac228b2137c20f137106265dd89d2820728948ee8a02815f09bc10c81030846140c29185770a5248ec2ba8271015e1b5478d802f0e961bcc32a836d290e006420a84190ae21b4c2f381291a6e0534173807d00f60624342812114de012c124828d05120a2c197823d040a13ac4fd8a1f1b6a2e9ca3744eb89d6206ca38888689d727444f193012122503a1b6c27104de086425780af02061b543a58655005e15d491d85290a0630d42118927236615c4a1086d306da0ddc99b84eb05920a740ee858513f646dc50f4585a3864cdc38288d70fe623ca275d3371e324fec4f98a1b161e221441843b983f60caa057c26f043202bc2ba85770a06108c27583b90032105420c8571029a01f4a498eda89d7086405785750206108c76d923b09d6098453744418b0a010426a929900260c1400e88ab116a16b472740af84e209bc10c84af087a00642f1804d124e15d491d85290aee148c2818103084615c422080af1a6e05340c49006815f01340a480af035e047c61a8861262130d64b282fb051645ca220c271124e140c13785710252086425785e3236610f42ba923b0a5228f453793f70caa0924146828b08820cb461a8fd7146930d61738c3518d6239447187ff1a2e31045918db5260131ae5e8930c986b1c244688af3100e2f441b089ec88834c8c6358d6328d909c62f28441043215d491d85290aee140c1378103084600bc36590d90032006c20a85710bd230d40a6807b1d7e09c479d81fb00e60cb41c193069e773c642f482df08460edc97d829d03ba4fe275fc673147930d6081826f08820864257908b21b2105461a923b0bd20b7c01785030ae21b1c2ba842327ee052400a867b04b23cec97982c6986b19e43a486ad09a913ae2ba923b09d61b3c2dc90dd029643fa275d3f704c2158424284eb21ba47141be4441843215d491d8529095e108c86c84411e323afc61a93850db6230446388bf16462a6457983e92612332c0ee8bd11776259476944418832105451e93f708814c361c589eca1b34ecc10c4ea1851a184a639c9c7145227b49bb8a9b191d2e5e47288e90ffe1de4531ccc51881155e4e0820f25dd09be13782190aae12bc5cb86d514c629fc3a6871b075a521c00c801b08324ec2626cbaf089e31ca531c219095e110c5318b97043248ec29485770a4609bc2c6858b0206156c2ac84af08463a84a438015284e4cdc78c8c4d10da221ca3488d710fa17144f98cc514353a8686e86cf27ee43741818e9d084610f42f3801504b20df41c190f91d420d240904ea1a66e3c649a490d9270d2e5e10c84af172e) (ReplayFast.packedGroup 6 0x35c433994950b121b1c36685b908fe184413394a907c2490c8628b77222552a6a4a85b70b721b1c02f802f0b1a444c00894a8846f0d0c11b954702e605d40b7832f0476150c09355479ae24a4c1a18673292a16241dd86cf0b7211fc193937b0c22551c4bc423785f608dc0b9817526f508de17d83431ae219cca4a85890d8e1b342dc847f0956184411b905d00e508de11b823b0d72490c017858d21f2150c8d155498d8e11fc909554781a201da921c739248615c2aa2cff306ea0f8a151ca991b76198c40d82a30d29550e61f8790aa830304521553f8aea140c38e871907562c7425884a72a7b50248b3447588ea1792a9dc6c31f0d54d62d29534aa73294c2bd953790fe1c72a9acac514861712798c4f11e6154ce29694e3201e4b02a98c261185554be2bc925b0e35074615d81d104393cc67868f30aa5b052c03c552b852e0a4c11e552988fe496aa93ca530e3d23de47b88e49d03050c7408190aa47548c38f552585f60eac4879523a6f6036c5295521877e3912901d2032269547e0fd8068aa3b23c493d551ba45648eaa8cc30d0b91545691d852aa8cb00a405b52ff8b72076a0b6c16b02da0ca248bc99f166626ba23ac47513fa4bfc51994650a0615d4a838383122e1a8c05786db117e2b24a8a89db213a545e3618c0aaa2b4bfca3285752a0e245c35180af28a7140c8b949178aea245a97fc475146a28cc36d88c11646514c23a8a210bd227f451986db118228d42d28b6b1a4e22fc56488c715321fc45918b5b12c624a44cb92ff13b60e6c85f8c331816412400784fd280953be35c90030c214bfe51089fd14661b6c46088c90ef228d42d28b6b191a4bfc28191732476532ca77551396ee26c297fcb2315fe28cc51a8929132e282c7ac84331b122ddc87a878925fe146c3d0951189ee032aa87c669149154361cd909ca5731e147b892b914e1534631f94d0aa1707f40e781cb299d519623a8a211466282c4fe843328c954263f88d48aa0f1c74351871eaa0b09740fc927caa0710cc4fe54fd99d228d25a9cb53146553be51a8a331d7a2fdaa72c30106fd527e15e837aa7170bac67b525d815e12d282ec0bb1955396e402833e95db09641bc4a6b8aea2abc48bd1f90e322a7c6fb81672582459a288cb6b0fe21444410487b802e039241fccf506061b4a23ac87b271621ec23a949f27e63c64381868b14d6140c2ba91390d4602bc487871f22ce0e0c92d80bb09221b6c45f8af31cb61b6c464877906ae22fc57988c7153223043f88b6b187a2e34a1489d3213a305c48b82ef0e4e1c8c5ca83d1079e20fc522905d005929ae78c8aed0db622fc5798e5b11921de44638a9911822dac61e8b8d2852261c5018a6b1971396e61e89f495db15e453f827315d929ae60a86170506243c4e98f5714d52fe6155942e95db1b6c45f8af31e322bb461e8a1895db23243bc88bf15e6231c54c88c115fe2dac5c6942906ae30f44fa8a031eae10cc65c8a6b0a3607744e980bb12c921ee23a87030d1617ac31e80af1a1a28744fc85a510f62bb44f48bf924ba239447487f30ef253bc4eb82eb29ca396c50354e590fa10cc56394e50b8953be31e80af295e44d4356940ea9cb0a0c4ad892105d6079c3dd8f7111323d5c31d525d95da53ba5fcc57517f2281a576c63d015e5404a7e863d2a02497243dc5e91a1a27e423a887b140e2bb4a7788e51702413a5fcc433131e24842f587030d1629fc1398bd911ca238c474884d17f21de428d8f570b3605747b44aed8c7a53345768a7f28422a4c36694e51171540653f85590ab653eaa7fc2d7187153f623f84b50d5a1c62a7dc3ad04c24fdc367837ea9cb1c6413486a10c1d53261868bdc95db0b7c31e94cd075a53924bac38507ed21ee31e80af0a0615d45f485690e3e473c38c916708fe1a843408ff3075a4c9a23ac4751a1a2874a648a30898313044fa464d889e48ec1398bd911ca238c4748b811a2e2c8c3bc906b0a7a1c242cd866f02fa057a23acd0d10f634342f489f9146228742d2903f131e256c49084750a06193447288e310fa2e0468b8b231a4e3234576897522e641ac605904913ae19bc27e8e6f217e1e243c287650f2206d40bc88b926e23a945494975a4761c2432082df07065392326cd0d08ea140c39187270caa0efca7c814b0606531c86e8ea524764dc4326819912ea1524a7154f99c62140c95188b90c822d8c243923b0f2553de5c08d1717064124a7aca490a7953ce35f94f1949217727fccbd913912bb628184871982050c2bb856e810b022c0428ff88f6f113c76a464d815e249c3c98b6288eb17ac2f4854b15da24844ad898f143a27e45188a070b4a40fc32689d708ea215c3db54ef97b227a23dbca07209e27e223ac4330b4a2dac5918ac727f642fc73781e70f0a1e2441a8f7108ea2084177876508921eda326ca07146227e432694ed90ae413a326c9f90b4a40fc2198b6b15fe2c8c56393fb0b8a0774141864d11d21de4384859b0a360e0c05d832f03560d0c4d6464d931e256c49087230e4e19bc32654eb9592413a69ec30d0a311a6685e869895db34f44fd8a090db623243bc88bf15e6287c57685a519720a0c4c9895f0bd61a2c81f87230cde3d5c31d88990f2253a6028859a94831a0c52090bea9cf085c40d4a6b88662dac57f8a6aa9971904a6554e584c2)))) (q (q (q (ReplayFast.packedGroup 6 0xdb410f87630b1a1ce4a6f86db1182231c45f88c916b62c8c3f88a9915921de41ab892f22fa1d7c455889f006221d440888bb089e302c1cd82e9217e169482485dd09fa0c440db9404925f48ec2ad82610d4d1d8e3a786730d1649ec8bf94cd04e61fac130860f0c223bfc2d18485077e0f8460e86db1f12004422388c1118e22fc465879b073622ac42e887516d62a645308777161e323487d83f7055e1d8a1b6c73f0a06048c23a86dd06da230491d92790fe245f43af858d29be227c43a886911760e6c4974a7b94f6162c274426b80ca019c1354a7b8ce61d0c3a486c724324bec7ed473f8bd211d43398a7b0e7e1a948628ca5175729fc2bc8b2785be244e27486b88d4b1a94593473f8e7e048c4894a7b8e7e048c23a874f12271b6c46088bf16462b24a6b946d209e28223afc5b7090e1d7a39fc4750ce629ec3a7873f0e925404652473f8e9e19cc1ef83e129be1b6c45f8ac912261b24352873f284129ee09184750ce6331c36d88c1117e2b2453d87450e921b1c2c5858d12362eaa53dc67307be0f84a6f8c5312261b1c364873f25f6525453d9278998f19cc36d88c118a642147188ebf2952050c3538267240e162c2c6917d002a331c60e5207805e1b2493c4ebf8ce638c47468ba304ce481c2c5858d002a004475f52078ce638c4a66802f1d7e1b24a63508587be0f84399873929be533484293711d7d42167468ebf0a160c0c6e886d29d7f331c45d4dd18d9a052c6e88c2a998f362444f4c538ce609843078611090a08e41ef83e117573e246c48c1c964f29fc652492f85d224ba353c60f0d9e0e02352c0630ce61b1c913828d193d08be00a822e86db11d433987eb04c229bc3078611090a08e41df83df07c2004475f42398d8e370c017412388ea19cc091850304721a8c5b186410c7e15dc070831d1d0214b48d48927087a17a430a856f0036481c0b387452426152211cc123015e17a436d8239063b018c9884239815e140c23a823900ce11fc2b994a92a7908e6281806922e60b7ca6586730fd622fc53088c11646140c663823907060a345378a790c22535436785590ac2036405c8eff01da0efc5938c5313d508e60fd87eb053a096c10e8239063a0cb417f92691d990c7606f80d90096535411e831d1d3d08e636386cb0c1a0cb424380d929a908be00894d482831b2c194412388ea331c339822f0d461b6c45f8ac911822c8c5b5863f0c822d8c35286a70c2e17a42a18bab0472535ca6987070706048c00d82fd03ee16e40208e8302821d143a1858d12e251520a0c1f705fa1b24196918728120594118860306d9048e95b93b70e8a1d0c903858d1c4e03b409181b102ee159c0a086150b6e5352091c343210a048a95bc0d5256e1424a6a53b78d921b2ca0a92b781aa5024934c48729a9484e36580db26f508e63208b630d4619ccaa682390e8a1d0c862858d0ab218549349206847305d43658238a10b08ec1974bab8ce60bec1d4814328f606448c4826912261b2439f823924f1244e1f08743218a470400888bd209e22aa1b6c6c90ad6163439f82c7002509aea4a954900d108de2848912845f08dc23a8cc70ce60db45d5806500c64a4c117860f0bd21b6c46088bf11962c8c5648777210a09ac17e81f729be16347f9856b0d9200bc1df92131412277c7e689a2a4271b6c4608aff195602ec9db832c84d7535406a826aa10b018c9498cc701b609ac17e81f700e509ae031826b288253549b282ff017203b47c690850a7908be1b68bab00c64a4c11b8475198e19cc36686cf0b7229442f486db11822c8ca6a80d5028215ac2b780b90b1a182c00882dd29de1ce4163822f256e04025d5c36d046e02bc23a8bab292a01a4363847f281e1ab49094bab88ea331ca4b86db11822c8c1b682370ce61facaa586c70d9a16dc2f48a5129aa07ec16f93fd005e1634008825b058e0a7410283830e122eaa9fec6db11822c8ca6a83bf2a9e00449fe93b787064edaaa5c6730fd6331caa5554f8b1a466aa4bc36d046e11d466385e90db623045919497292a01a41dd86cd0d9e11fca04937aa92f331c33987eb03f64adc97d860f0c1a50741469496a56f0d0c2db92b701a25352aa5d2fb0c1e1834a0e828d0516525e243949729ab535445d54978a16525c008858d0ad54eae364873f2a8a15aa6eac3571ba90db611b8475198e19cc17d954b00ca0554031814328f606448c483bf07c24eac1349371090a121c45d88bd0062204442e88750db6230445f836d1646298456484f1086a10b487a8ad50f122e746d3554b846e11d4a5494cb0bd152a60578673292a01a4363847f281e4eac3568744846f11d411b8cc78e9e480a11bc475046e28242f486db11822c8c59989df2a96331ca54554b85f601940b481752a9a51a48c492fb2a8f0f8499c9546998f35c43399495198e1b1c2dc85b71c121d1486288bd07c20042aa3c0152613004445e4cc785f635c433994950b121b1c36685b90b6e11fc45e8611248603440a593090172099c02f858d198d08de6b884750ce617a436d88c115fe08dcaa392932a9605d4aa6860f2a9e0bf411c54d7a9ae27eaaa7c17504d601dc17f8238aa9b05d43678238aa9735c494986db11822bfc33994950b121b1c36686cf0b7211fc9068611005e09ac2ad80771d86417405c554785f652a40ba8238a953) (ReplayFast.packedGroup 6 0x4f6c9e482730fd622e446b81bf012a1eec12a84fb1e752eae4f4824f849e28c24acc6ad0d4602bca07850322e60edc660492f925e2fa229ac8bf14c2231c54c88c1041e0bc44ac418985e2208427d8a491c4d048e2289222810b02144bb410397561b6c45f88c71532048c78c8c65024611d40c48bab0db6040c4608b2319aa14d4629924f163229fa5d5cc87031229ac29a8cd502463c6434585e9043e1b6c46088c71192232c5b58b2315322d9c3bb8bab122a260c4a789f3143e2ebc335866928ae1c2438282850c4e29d43f394ff14892eae2818d2722e648ec2b98c0903f647244b2834301762eaa643ccd50a6a048c78c8a190db623044648b6b16ce349c28185e922e648ec2b981fb239225941a180bb190d4e06009801510e9335623a853519aa4d869278a7f0c920eb464f41039432280c4fa843302054b6e9f786da99ab1b6c0918c3b9e324b6c66a8a1f1876276266ac8c116464fbc66a532b85d2427296dd2db0db543662ad90d8a3af1b6c8eb88c0a62319a4a7852db91921de41ab88bf1592231c54c88c116462d6c78c8a19144e274c4a9891913ea113c85f90491816177427e9406a43300642454ebf87364d820c4c4750e9e1a8c05781231d7e0624a29921898cb2b244f98a01089e13c463290ad8bba0cd467b418988ea048c0c44c3b8dba22fc53088c7153223045918c3b124a257c4c989fb1b6a113c1748c3f1cda19a42ee8821148a0854856418983121b6a75fc4750e9e048c75f92198db6230445f8aff16462b2490c8c53256f4adc4f952d58cd61e42629cc0918a5486650c8a0313ea10cca3051d7943e36244e84ebf8bd211d43a78535024648ec2b986db118223245918b67031207ec8e48965068602ec6438bab1812307e64189a69757320c4d7418991822c8c3a78f1903122eac45f8a61118e2a644608b23181224944c989fb13b236d422782e9187e19a42ee882109f613f405b4bab99aa287a0c4c189144d14d623a8ebf183e29ac36d88c90ef222fc5648a61118e2a6446088090fe2048c78c85e923ae162c2c683572212481c5d59213243249f495b90491c4e39a45708821196614d44e683c1235e177433493b2a56f413c500527d93de272c934c4f127154866652926b2a0d484e4ee931918152eae53f86491755481e32a867b0026004400a88ab1b6a21d28ebc4751d7e17a460f8a6b0db6231c54c81231e3245ec53f8649163239a48bf8bab0caa475c58789f2a3af1b6c4638a99196646be6da89eea2ff01f403f867907c61d22581c0190036107c5814cafa35e0054657517ba2f61b241f3517b8e861a6c6524c1f8246307a8a9c6db11822c8c1f492d4a1371fc417583851dd620840079380a10b508c4de4fdb8db6230459183e89d7f11d4091874f183f3c6436d88c1118e22fc5918a9914c23afc51389eb0782307a75fc12307d13a364f58a09190b13c46424e5f991e26f2643cc831351314e504932b086627ea60fc9eb1326257c4928b2329ae2c3c33482f12136369a593c9eb13b21cfe1c282eb213909ae2bb873e824711d413586a3164e2d8c0a18cc70ce6190431e86170246314c36d88c11646321c2c5858d183e3072663d1890d963822643d1570e8649e42b886cb1d1a4e32629c26b16c62c9c0a184750ce6190431e86170246140c2bb927b14a215bc2c6917d090e2d646438c1c96b30f7c7188076964f09ac5b181550c7a185c09186db118222fc4648b6b0fe22b243bc835715a224944af8a1f13d627ec4ec940b0b4a2c5401682eb247e13ec27e81e7086229a2568c8c1164644cc4608b230ec7292c4e4473f8a0615ac09e836da5b60d3e281856b264e14c2135c73f024611d4339834f14d609ac1b687630ebe29ec2c6917d29be1b6c455885d113e00c443a88111176230445f88c907360ba42d28b6b0fe22b243bc83111fe248fc646904903ce3d647f28a6894f749ec3a1826122f51d8e339923b0ae629ec16f86b884d711d4091873f069e1d8c593875f0b1a537c2c5826b0ce617a427486db0d72230445f88c916b60b7459187f115921de460e835715a12c9e2c694df0b1609ac339857524762c9c629476388ea0d3c13586730e7e1d0c3a486c7265a48643078487275648ec1448a7b0d710d3e39f80af024611d4339874f0d5a1d8c1db85e9069e162c2c6873929be1b6c46088bf11922d6c59187f115921de41ab8b590ebe503c6608ad11839330603b8cc100d2035c8b34cc18d5e331c12d91d695a3004490d8f89115600c443a881115a2412460590bf20ca079c27e8a7096b316342c5923b0ab2509c117434f8ec61ab439f8503015e11d4339834f239e15aca07892e869f1d8c09184750db6231c54c88c10fe22c8c2f4821f0e9e0edc35786ad0e7e140c05786730d16152c2bb923b0ae609cc3f58ebf1fb6421450f89eb13b216941c282eb185a330418981dd29aa3fcc05d927d012a09241a7817911961ddc45f8a61118220241df83f707f20d6c72f81a902722d6416b508582461d8c18d434f805e1b2c05c821d01fa0d3a7edc6db11822c8c2818673045e3a0c24292fb083618442b886c72a8a017a75fc73f24761d8c09184750db623043f8874f076e331c0ee947113d630b44ec4cc784b649f2629c58d0b1648ec2ac88b1284e16dc8a9492f9fe64c9c8b3476388ea1d3c39f81230ce6)) (q (ReplayFast.packedGroup 6 0x337a357cd83161d03ce8a085e329a61abc10c85031e3213045e389e51232254c4c3903f0c9a04d444d844f137e261c4a989191352405474a843110f223447c1869920ce1c9c3c288e51702345c29e820d01e61e425e3d1410bc6534c10c8f190982199c6968b0e8d5f4504a6985e326ae4e5ca699357178e3c641f488d711a221f468b8af3174250a45fc86af13ea518c7b646af97fe27944c38e19274e1aba5e3ca0913be280c5008a0b29aa18845e354ff93ca17fc4df4a9d8c423acc54e88790cce2b2c6bd54f987ae277aa78c9f50cce27f2155c2ab1441535650186671415534e8a085e30ea21b543a18655299b3c64a6394a911ae0fa2a54c7ff1a2e52a2a63c9eb13f61a8c4e254bf8f721b1454c880529532c3c620549793de1a8c4dc54958a0615d41f34fc39f8631c213fc4e50cae263c4908baf089e223468b88330ef2229c230901f04fe4ac42d054559f8a2662a29c2f11f15157653f855d0c8a4cf2a0dd1cf283615aaa20c2cf042e0fdc40d8acb1025508e28b9415819255023e3c7c703e12a1607c80c115093c3e78788d6a5530bc41c5913307824aa2a03c2cf0cc638f2934c9bf0b5a26e493489b2a80b133424553fd991e27029facc8f137d4fbe032848aa76f2a344d453ab835626a29c6c575069d44be89789aaa6a7320c4cf53279c521c7a240c07d003212040a68570a59b3e24616921a8fb70fdc1fc82a102f61f6a95cc5a513a14abe4f189df0b4a32ca951c29b06594a4e4f389dd210e2792744c67d1d110f4e1e985b12447266429b5215a1e61e22741c4ed00823a0a75dc5ad1d7545f624288f09aef35dc40d5141805e1792886c45308a23bfa804c4531e7711445244eff85e248521ddca79051a0eea092d1a3031a065c0924edf8c5644ca66ac7050e120e2c6a64cc78022004c886887499834c6ca1b4c8788fe4b32632cb2311261c1c70c85f30cae44cc4f34c538b5a17fa550c5ad0d4525563a78a6a8d47113c2ffcc8f153631c2264c3e100ea11d628594c68837277c1378ee2849f09bc264423997d2459c0c99326805f11d41279361005d040e53f8649228100be0818475049e00bc700823907be287413582fb0bd2140c20d80af096219448c58aec8bd3281c67589f884d728c450e8a250c42275c69b8a4b04d6529a11cc2390d462d8c0a18cc68473099c33d83df123608e430842319c0219ec1ef94f922fa0c0c86c402f820611d41278a31143a08c401786c90d96531c2f486a30d4202bc9518a251542106e0818a251462093c50e841b05d2275c64391728837040c5128a31143a169420d8c0908a619a42ff441b8c4216944c7892118ca30246ed83cb11ae13ec27e80b70ffe345c4aa4231820611d41278a31143a0f7c1f093070cf2106c86291570d8e1b2c1188a0718d6314a642c6211bb531ae242895918d62942118c47507be0f849838a31143a1ab45128c8505d2275c6438a9317d215a47f6814306d211dc03481f9064e34ec1189352990f48ec60483a711ae21f43d48cc303ba0cb405d80df190626b2642ca2508ea0f7c1f09307096e0efc5188c6514391ab6242951c883711d4081824f07be0f849838a31143a1a8c20d8a070d5a314e512862108c627e2356d2fb0d9a314a20dc6a3015e11d439986ad0206093c1ef83e1260e28c450e850318a6321417382e913ae0c74369841b0b76321c91d806908ee15a2643c3a72a09106e20f841b27e932161ef83e1260e1a8c2818c53144a12dc1df8c658c4216944c7895b124230246ed88d709f61ffc6d34c53890a5334a5f424f820611d4127874f14d6281c4f48a1d0b4a263c4ad89210782314a352c63d0d49314e1788c5097570af491e855923f120363a786730c7a1a943a145e98b4a1d242f48673101a221a4accb6325f5203662b8a24849f040c4f48a31071628742d2824f101a281a497c9e9071620363848c8511a11abe2d2870911ae21f49fd88d1100e21342198ac708c6144c28d86370d8613d41af835d02b206e495c426b84d6235a2f4c7490caa2c3c4fc426b9a2e2e04135424f849e040c5188a1d13d20e2c63088d71a2e2e04631826b931e24844fc844f175e109c5c1950f0a79093e0818a3113d228744c7895b124211d451286730bd209ac12787450d8e0f0417886af0ffa20b442b8887191e27e42278c0b20922e0c29e8ed509fa08545248761255e3fd2357c38b16462024899835d0c2e4022127c10308ea38042c58673146228744c7895b12420adc15e824f102a215c436888713f253bc2278c0b2092185c5b18f57170613f49b58155042a2a3c5388edf158a09ec3c2424f8206093a135c67313d228c41c587490e8609ac1df86c716c6183c12482f106ba203446e87088bd311d40818a250ce628743518bab110e24bc2c687391c02537c2f486af0d4627e42278b83040a0b1c12d923b25262562497c475020628745128bab110e1a8c4f48a31071616944c7895b124224bc77f824907820bc41ae880b101a27e443e87bb11ba113c64684fb09fa44cc8338b830c6e1e1410a8a70925f040c5188a250d4611d450e8bab110e1ff405786ad0ce627a44978c53191e270a629ca2525ba48ec3f588b9015e140c2d289f9089e36d45c182af18a607ec17f80d900e61524297492f8ebe503c4974c5393d2275c17583bf144a256c490923b25ba) (ReplayFast.packedGroup 6 0xfc079812513d628b450f89fb13b213941c280911b6a221c4468d170fe220cc4538d4928de170c3494091807e04944ec914101e6024432689eb05d60e141e089fb143e28b44c9895f124a1b5428186550cc21d0c3a586f106da4a7c29780bb06261fd43f78bdb14c238fca374125807e04941c889f313a2139481c89e2872304948a080910c9a03cc2f3803f1cd218ac1c889dd139213946cf8655195d367e1cd86d50a061d0c3a586f106da4a7c855852f1b3e235a1b6d34106d938fe2138da6872339a431585a52266235c46c88d110fa1ffc68b87bb1b760a8c40385cd285213ec27e83911b6a175c2ec903b1396114c5b9c3c127650e4646b887d169a18ac2e688d1100e1b5432a86570e861d2c37983bf07224e7c0f381ef16e532be6b78db48723235c43e8b4d03ba23646dd8d17105e18ac2d289cb09ca20c42278461059217740218e3e824b193401f80f3143627dc4ea89e707820e4417585a50a96049432a8db5110e223c59187f11012208462b87771cde42fc6a48d07273e13f4580c1e70fb504964ea914113ce0f04175898b12ae247436a87430e961bcc3788b010ffa205441691ff186226ac0cf81250086322c7fa8da696032c8ca0f464d81e619345168a1f13f628d4332c44f237d193601f8e6901e64ca4048864d143627cc51083bb07ae471c33286bf161d193673485a50c9a18ac5e48929132e276c4fe8071089e235c5c08d170f762c3c61984fb0cc253d2326ca2f13aa19341c88bd917d2238c09492488c9b28bc48e8957131619344fb4a67a78a27aa048c0f3202a03cc2f3803f1cd2450404889d114022f1c1a492e2812300fc079911b0122277c58089dc81231694657838b0c5639a4486897b128e27344f78a4d2552235c9b690c7012202640ac84270862299a88dcf4314093c062d289e72636270478089d49a23004443a43d3a05a3bac1e94949940a25244ef4bc79a222f1a757ca011c8325844f94d1198ca3d0c3158caf199f118c4ee4caf8c56169489988d711a221f4688927c98cb39044ef46659306253c48a942f11ca199493b4c53940a286c02b89f6953b28b432f8a348777286c32f8a208773333c4e841e18966194a075d015153a28bc5058a2101d627f20a6ca0b197e26c2053c9e7144627049768c52807f0784281914101e64e0c1a283bb0daa3abc01f852b04721bc43a3403f81e607849c183bb22820d14757803f266e0ee418e86d5043e140c1838573247609cc81586f1146e012c8c38caf07fe120422b814d0d9e0b9c210846518ca029c5168a27279a4b1475d4c65943627cc4d38a1924b2113c91640a79e321c146ed8c6511ae23449ff888710fa201c013945b28522b141c583c125520d7405381b92235053628191870da6505c20f952b0ae2087403d814c995f01d403c8077195d461e17e8e9b0da60754a95502b8daa47ba757c503230d00fe8a086d50a06164c1a280f3063a0ee4a098075117601e403b801d007e22ac01d834f198e139491d907f2a561954a0b874b0d9e4f621ddd38303c203cc1dd84c19e3240ac75792f124560c1435784c0a45728bc4fe93a90d5d0eee8a083450a0603cc1dd9187924e4eec05785690876194c294922a877745041a2850301e60c74a0983b921fe16e417e859303ee49bc375852b0ae648ec8c39425267a4f9c1dd43b9a7960bfc06c83b92475504e11b848108ad47be8f78f1aa7530c1432b8a28915b280c45689eea74f51fc4ef4c7398e628ba998ca2313824cc49d450e1a1c2175a9cbc10101714e0e07985e6a7030a44149832ca333466451a51ef8e864c7c61450d5943642be86a89e2a0ff41fc38241e181e6078480aca1f14123db62788a2d08ce27ea0f0c0f3228207840848eb593be27744f18b0188662c02084c3451d6a27cc50d8a01089e13c4272930111ae236c426882f17021de428b84610a76168405d804301da04240cf811d134d3d9600893809d6b0d142d28e4109e23d0c3158eb49e8727dc21990af19a9390650289ef09ca18ac227913311ae236443e882f1a2e36ec5a68461170620c40ee80431c8107860798f43120a25cc4f389b513be4c6449f89e31a9a0b547b6887d169a07847b24f6d85aa205c45388d7187232646f590ab21ea198c1cf8f1e9ecb16943828bfb1bda235c46c88dd085a0bd45c082a30eee1d8456a8c3914893d0e0798f4321aa286a7a1c0f30b4a51fc7a1862b2266235c2d294529e87270466094bc9ad30bc46f64a9d953a2f1e4f98a1b12c2280254ed4131792086667589f681e745040798bc1043228d44f685e3153a235c5994a9da8e6271a10cd1410bc608644f589fb089e287c2d28bc71389086607991411782178c0268219153a278c09a818b27052a762f185a51ad226d44ee844f153a2ee26b4c04d026a062c6b48f4313413a565af8c8e9ad30f1c2278d6913360bc48f7418b81be0d1c2a0818a9cb73d944434e19988e03d472d885e9ad3113c2d285fe972310cc5c882e719ee21e44248ac71ad214625c8c43306520c9c05d81dd1721086610c90051a59360e1e394769a5b277c5fccceb13b92f1e5ec8a9d9a3231c210cd1410bc626f44f19475260103ce8a094d30bc65234a6991411e32178c10c80f314523af44f689fd089e265c4b18929138e35ec54e82f1110e2a6421884270f722dac59184fd20ce))) (q (q (ReplayFast.packedGroup 6 0x2732566d10728d90536a3688d71cd21eea084c14d02122b349078adb1e62203e4078a011b6227ca798cf3113a9483e566814d08cd47be83689eea32b4c6ca26500993da26c4a2c8c549e63279c1758f3088cf282c5178a2128b2119c4fe4f5da65e282a0a6c109007e05346fec7531d0a47e20a6c1090ea600fc0a68e850ea61c641f3871d153e191c364850902ce1bec2b68dfd0692501403f84c5252d3a162bc857b14fe2a7c38d8bc78526215635e8e8509d1053608483911cd22b3401f8f5d174e0e443a98855026a05345e348558ea60f9c36485450df1053678c857b14fe2a7c16f871b0d6a0e0c32a814d133a13c442a414d829a49243924f5da63227b46d6899e959b04243a68f5d2012042401f86d50e9a1be47ae86fb19e23c6c16283bf0caa39a48ca83e302f2064c8f7857b1cee0e0c2a28349163e4114542920f13c64c64566520f9cd213c41658acd137946fe4e689a3204340845af91fea32b04243a6902b1ebb04241c8880d007e1b543a686f90df633c478d82c50caa0f8c0c98f5d09de15141a48f191cd252fa86ac7af02713d76862880d07ce15c42bc857b237e122c54f801b083e4ec464f4e198736083c16a81249b8b37148994ce993be282c4d194f913de26e413780f5089e3d7470c88010d7e512254bcce9152d320627e8c808683174c1a0506d8cbe4222811c11113892a864d489a11542266a7b6c1dd1a913d0e1a487009e0351dc4fd4dd792c227ea6cfccc5139535aea1889790c2534161a486fa999f23d45994cbf93da35aca364bc7941627344d183c720da408a4a6cdd728d908461e082111345252689988d1100e0e2c1e092a906ba02648ca43178b860c5a1dcc5a50ffa20043ff88211532239427d84fd29862e0c71180b68213042450f8a091b3e3db2084cd9f077204241a290d50b4a367c1dc8109068a4e9c4a4834719aa23743bb894d241e1dbc4d0494d87162532084c3b91b3e2f1c50d89e3021242ba5e3cd9f178e16942788f4308ce18ac6b489dc978f367c63293a69293353466748f591ba1ddc3b743b99b3e0ee41e9c3d311ea286c4f189d107160bac65f89a7069242ba47ac3d30b4a23d41a489491e0123d62d288f513aa25263158e691bd923d61cd870911ae213447a899f05d648b21e9c9df140227345028949149a0d2446e83c11a0a268a1dccd9f207a51b446b88dd109a2e043bb83b90d7e169495c89151436260c4f18fc5178e0f4c4de43b99b3e40f4a3688d7109a21f491686c30772279c4f189c9169a0c3428b43b985d60ee281eca01178e25226cfcd9f0ea200fc5e08f1924d627ac5048a1f09e20bc43dc8a99207a27ea935cd9f0ea23c6c36a8ab1007e1bec1df8655178249ac1a29284a53f0bc47cc8c8ea50b3c641f488d711a21ffc68b841b09e233dc1788c91136949ae6cf87511e362ac433d865517823c641f488d71cd20f8c93587bb032611942778570a4d7235c46c87bb112e13c45008ab3140549267c588e49e1b13c45ec8f0d11c53c167828bba9b3f367c4f58a09143e28d42d284f11e25367e9248d9f13d949268028d2ca07b13c42d287b9151e10cc6da92c70b8a195481e4ca98156059407242a783560f1c40b886f11ca32a41fd8f9d0b420f6c527838707120a9c26f8a76952f0b9c3618a97065142d685a89dea45b51b47c588d6a3bf33ac4fd4d9f9b3e28d28d7c9fd230f169491650b594123ec68028a0a9e1f3e9c5dc4d9f9442516459985a51e1d34b669689e2950b277c50085a5292d03a625980e88b132d8c2c480e989561af201fd141007e03a42818b5d0aea1bc42968be90a5605940578a53291503a68c3803f2282367c678874d1e360b141df86550daa03a42f18e6920560f8c6c08179031a064c8f7857b14fe39dc79e90b507062a141a491af13c628047d889a6a35f49244ef91af1346223c682c77720412a161c18273043e477c4a789f31402113c2728a851f5e02ec682804321c211843ae95091059477e1c191df249313c4566c5a508ce24244bb8a8528822b344cc8d96a3bf16944f78861235e113c870888f008620148ef952aa16b27dc5028a1b086642d46da522d8866423a915c9cd13a2015c4e540e981d2179a8f7c74d19e21c642fd856c959b079c7258acd1a912c7e4e089e71436275458f93fca38f274430c89d2a37f02d48df517b993226ca074d187007e45046cf8cf10e9a3c6c16286d5101a01348bd85790af60f8c6c0818d032646fc0748d050dee4f0a682cd050df946fe00c850b280a15c28c3c03f2282367c3a683912013480c8154eaf8af229fc58e82990e3538fe83488a30d2d367e71f91411d5e178c7348f312012278c4f98a2114020f5c6cf5009901e4022798ca05143616948c3480f8b4a197c8df91c71e6210cc40751c79892272a798cf3113b946fe8e391aea30f4bb4942508fa11e144a757ce3f1d5e52d288dc9b71f36272a701c9db13fa271ca2c8e029d5f04d46964e3f807e450456dce3f1d5e2b6c804c9fd28b2119c5054adb8cbe402456d89dca013197c2d28a4f11ca21f44178b811a2e02148d785d70bb22e348048f8c9c7f0e444f38a1b13ee16941c88a05198253b26cfc4f128ed32bea0794ae95b7471c6da48e1945e0c14998464d8c322b6a1c8c753163229fc936436da4d61c72092c8e121f5024654d8a8a807f) (ReplayFast.packedGroup 6 0x236c4268b810f761de459b8ccd195641e47c282f905ee3d642cd8a7103561e740654991a2862662407cd5919891a8e27882f119ee37d4468844f29ad05360a682f1101d053608486d50b1616340a68391120225bc49d8f8907a60efc7348c50829b1d44084858d0b161b540a68e1113221d4436a8e11137a1a8c4f949918ea21b54a6389910ce61d141f182b7057a53bc30b8d6893230fa446b87ff27ea2ffc620414d89e205344ec4211844627341088a0b17b2239485a839123de2812108c21114120e443a68a052406280c50089ef10c2113c47f421193222804108947f068631924c8c6d50ea23844a4b44439322319c238422384464e7c1118a0713d20bac4ad898f1242110a5d5cbab124532fe2f18f42929b253437c4bf9a5ae2392407c4f10f7a20843f088e3209e203a4a6c0bd0e01203e5ec89fc84473c5c4078222929333f48ff480f8b4a203c4f1492b997e27aa407c92b060e25242d28a21101e286a4a4c92b0b4a0c1c4a48f19296a178c6fe4949943e4014510492b9cc224ac2d28e41143524ae730858d0b16375c5fc86d50b4a3d941e98a1f060e0e2c2d885af0b4a1b0435f85a31e32253c4c1932d2072185c88b894d17be24ac24c89489baf1d4436a85a31e3219cc8fc863d27ba1d125b9cc2513611fd6008801516e50f4e3a8867b0e89088e11183d313ce277c4f18973120a24fc3c743d39e2e088c3fa83d298030b2c4db4be39bae28b2542c011002a004c45547f584320bac1e087f5129e24544c18c508feb3124484897712861e3a10cc2191435110e1e08c5087a728141e98a0b17b247bc47243d387a6282454281050e9a162c500886113de115c22788ff1406110c38c861714a605543fa4b73802622f23fac9ef089e251c486897b05d60f043fa94431b2e215c42f866116d620142e28427259d1fd61c282eb09f613f44a087f50fde2a64530880720d217743308b729283352418981e71e29110e2c6858b0af215ec2ac8a7f0886294ca13933d046e4c2247fc6570c321a4c83488a28fef195c50142239a5a3c5c75a83d3060e088c75281350bc61fdc60087531a0a1b245d38dfd12823a1440987190e3a0e1454f81670ade132c3448be311fe1aea600cf0d14691fde175900924922ee2111cf1707a61b5475a82eb0fee300468283d305d63ad42c5858d18020bac1c28dd9129e4adc4f98915130626f488b885710b6217c2278aff0fe22f6c54c8777062238b483d85dd1dd61e1400682231fea1e426ecc7511bb215e42bd8a7f19d613a454f89b7193e24c414987f50d722a649034dd9860e1c648fc8f9b0c2e21e488d84331e6d30069b989fa8fef1d442c6858b0daa3e443a882eb070a15146f985e3021e1fdc95b89a710ae1fc460047f7a07a1fdca7587ee8fef13c4345903d0fde1fdc5648b0d0ef214dc1ab84531f363bb46ec4f9b860e1c648fc86171f3649a281ec38505d63004498899a9f230bac4d78c1d070a3e4433d8d469d6b0f4c5048eb5141640f468c8bd8a07b0c1c50081350bc627bc6fe94d51b693ad62c6858b0daa1d4c486897b05d6280454289ef089e34144dc893117d61fd43f787f10c2e2a6483488150e32327c9038b831dd6156453f828d1d6a48f45014eb5a74e37d427e8669132934163a985e31a092a1618383c1237d0f4e54283d31d693ec67e2953487a74ea4542830707a640f2542ca851a592fe65fc89e2950b2a149d48fb0950b49f42c5858d27521d4436a86730e8a0f8c15b93b10bc62a129d8c6b517c61aea9d4c4f116a94e9e27d84511be949f617583e911ae23443ff8d170f7613c4403830712f624345018a0109f649f42278db5170619a45b94f1782123c5c9cfc5a514394e4e06485169ef318bc0f78ac49e2f042450384f113d22d54084830713f2281c5188f171456312450e4f178a9604244f48f17140e20347bc4949804a25226eac0231ba94cbe281932ea48f005c9234021810e00829c1c64529f54c762db931ca6db13cc2a953318d164ea2967c33b01f603e4967511d8b9a447284dc037213525261788948a58b021c962415f86ae057a66fc5cd19bd235660588d4a65f50442954e819d0201a284fc14b213d300e01c8c02a1171b0484552b185d64f22923d24702a52ede2298bb6919b1734466512b804a44aa7ebc2fb1fad008601092b0a5030bec940523580ce48d2917c20f245d434617d90d0998f00546634c6b8b1631aa8bfc74f22fd30d60338c34a65314a4a45519b8336466a98ec6cd278d4b0e2d692c281df004c0774c7985d231e25acc67f16b14b7696e91cea383066c8e0526f85fa49ba90fc503243d39e62dc8e78974f0d4c5d3529b8aea538a8d6c07f2359457e24a915ea32f14a48cb51078e824a6a7eec4151fb9007e14d801e842729d43c28a45042629c25aac2eb220e361a1e2c3c503462d52971c08701120ff2963c0c91f5d4b160d192228427198c10985d8a50b198c00685d8a4d71984522522da87a282278bc92112b6281c4eb8a3309e20bac1c283c717b2239447188e917021eec40487791f1a16bc2d893931eb23fec7e98f16a41f19ac10b931c9ef3042451285ad13ae0bac278938b0fde0e141898ddf1f0e03049e9898f12b6290c50e4f3189fa1b7c46087f1185a232c3bb8b6b070a0bac7bc923f03ce32043ce87e5296e03326d8ca091846)) (q (ReplayFast.packedGroup 6 0x444a49dc6d5127534ae60589ca927727545678751218a3e2422fc58d07c21d1a015c63109c600ac34941038daa2b3c3a890c51f021fd42c68f1a80d7040c035845f12de24ec48089cd13a24ae44ea89db09e23eec6cb8d2b10de3d647754d2b88a2114c480896f1702345c7c68a4916fd117e081806b202a117c51083bb1a5613c44c189151e850fc647288a710de167c39583f10d2d3cee43783571dd52cd659b8b071719117e2d2901509e2117c82c806b166a21bc79d865f222e31241ab89091dd53cee62489fc966b13c443e882f1702345c5c6808515aa47344fe8f8d170e3cec5bf445fa02a01ac081845f166a2702563d1ab158d2cd65178b3511ca48c43934b3583da16944c5891d10fa1ffc68b85c9298610b46ca445f820601ac80a91170b4a262c48e8a2f09e2087c874886f25da27dc29b84331eae215c42d8b6b15fe2f6c2e28ac7166a117c1419050a1d3262c48e84f11e871ffc5c0853708a63d0a80ac10300d628045058a050cbe16944bd890d17a223943ff8d17170e530c7a1c4511b2b0ba41e692ce80d701ac08186d902121d3480486172a72365450c8a1b0a3a27ca6cac06b0db204243a690092a72185c0818d95139a32f476489ca9b2b01ac36c81090e9a4024a9c86170206365480a886f114e3d0c62950c18cae42d61678694a0b300e401a803721d13d0e62491431212250c4fa86570d2a1a4c16982cf1e85405678c887d109a20bc5c084f12726171483c85c71f8a02145214d95940a280c32b8d95114e4eba804d52f0e31365668b8a031ac73a3c4f7406b82061b64084806b139a27444ec89d51792276c36a8d6316b23ee43538f889ac72754480893b12de274c9ea8cbd245209da035c10300d6358c504892512be264c54e8d95143d01ae081806b20293d0e88b8f1e925f3ee45ac8c1d0d4f0f84688406b8daa040c36c81090a9624bc3538a1b09e20e6c7338e971432292c6c888d700d60fd2733cfb91e2901ae50d8a191cce236446d8dbb112e1de48a1806a9e2b2aec6888f6516b32d64181814b231134460a48fd91e2d2aee1ef933907c20054688406b9702260c48a8f1915761eec03582ed1e851a9e081892f0db20424353862b1e2a47ea78bc07b0b1a40f42644f159702213443e84f127263f1483c8f168d4f1b5498d839b1e2a235c604870f1446185c7dc900920b2331c33f826716b2052c353505980f616340a484751fb2007481ec4871ac140261ef83e1198d3c561cd8957109a1fcc6668f150a2d24be500892f14092d6633f826716b216dc7fcc4870c293ee62c5805f090a19f455b931726ea15c46b881e11f370dd43084f918b4a175c79b84532a86208a7c0c3df2a8d3d0e29b8fe513313cde2d28b0f0bae3dec2288436925f0e6c2d2894712f62434526940711ae21f45a681e7125d365651684f10b4a28d488b8d9708a23652775c5a509e2365c229886f114e239481391831f021e4482c87849b2b169439188e510fa213486087bb1ef23bb48b54d639b2a50cc77583bb1ac62eea6caca0b12c6265ca2c8a21145e0e6c315870f11ae21f44268d9528462d3255dca1b14323a5c70d8abb1d753c5e1cd862b215654d446e877725c53c564c594151a9124be68b87ff05d230fc3dd84fb09fa26643b285d70cc21e52081c6d9021224bc3a981032271321624286751d0a2adc03c4b098fe62502497c92f0d162c244b78901139a27444ec8f0f13b52c264978b09190a287a6fec7ff170230fc87d833b286a14da642c5a5190a28d2584cb09125e37f47758bbb11ae2e0495b4f0d8e4e1c8c1df86551c613bae2788bbb11ae234446d884d170243045798779166e3f148c18eb5a58a166a584c92f16113a162db91d49bfb28842d28dfc9c8350541884dfda8b2375e5dd88d705d21eea497c6d902121b545678751218a24bc2c692f900221fd4009887519d62a12497c751159e3c6c1f08f89125e30726bccfc7149534b61748dda990b2824492895f13260f341748c5098db307400887f5002a004c43a881110ba3c3a584ca09141635e45dc492f8ea22b3c78d8bc126720f8478c80110fea00541748875116a13c464240a981f602a2108d433141507962d28210821304244f481e51466281c27883c728f10796084939f03c909fe13f89f8856b091c12182b50439110e0d58c7d18da2c22111c6190cae2a3c44b82a31f72110a0f2c1090446275c50389e9125e28c41b68a1d1456256c4c7892109e20bc43de87b9274e37d458687e10ef22a3c54c84531dda3e347ac80fb01f22924109881b0c5e198c56281e513310db63a78b1914fe0db4652492f821224bc5034adb835606a4065421185e249320a6c4bb1ba90426696814d0b4a1afc111810914424f8ca3b89f282134ae4084874d24063c62084c1090b1a162c10846a38b6216bc2d286bf07161c2446b88db109a2e043bc8ccd166e32ac82790791f1a166404b914b1e4108462d28a01143e260c48a8211053e3d92108c5b10d7e0e2c38488d711b621345c0877919563e3429b9143012e26620a6cd2d044608440a68dd715b61a8a6ebc4f113b639a47858ff8829b0534351874d1a02480c6eb4dd99ab2269a6ebc4f1043225844bb890913ea0bc46498821274e114c42b88871f1a35a65248a729ab3309467e8c7c952f2bfc5918a97104131962788b3311ae) (ReplayFast.packedGroup 6 0x306c4f9411585f60eac3a6871b0e3a38a453f8eaf051e30aca3e40fd81d601ac08a80fd01d63c6436c810900d60bec1d5926f0582243c1088617145e271c99891248583005c2bd8a7f03f251f2108c0fd00d61b6408483ab24de03ac22080171e320bec48786171c5251f40ee81cb1c8a0efc64d938481fb03ac03580fd022b4cdc08a91990e0a23445799389110904561088f19022a4e249ab4115868a13c44718a9725e103f607586d9021201ac17d83ab01fa33d41608115028651f43ba8e45077e110427584f108ce0c146e59477136d13ae5008a051416280c32689b8858303ac07e85bb0db2042403583ab1e320bec97a81dd03f629fc487930d0c2e3a9474993911c8a0c141df872b167a239443c8b810b8e4ada07ec6d9021201ac1d580eb05f603f4285814b18561b4c7eb90d105161c6c374832681fb1b64084806b075603ac17d80fd1eba04540a4814328fa07743ba81fd1c8a0a641df83eb121e1c6c03b85610abe0bec36986e9127a02ec1604441a28e2882160ccab16922124427844515e62a3c2108423270a2b9c510411585f63f5c1bf806700c61dd427540fd8db204241d582fb25ea07ec53f92291fae243c25884a7029212b407e856924fa3a8a07ec6d90212052428493650aca1102075c6d9021201ac17d80eb021603f436a8b5902061d445e086731d0a431473f858d1576004467588aa82170bec2dc826916d2469c33a801302920dfca68918a81fb01ac07583910db2042417d810b0d8e24bc0c88ea501d61b64084806b05f60e4408586c7022a24bc34580fd248206440a583eb00224dc486e837b098e007c17083830d721adc65186f30b1224f405d8b75195503f60c8814b0d9a0bec0bc80fd1cf6404c1c1918b0176124465182c10587113c5a4419182961b346e892c50ae1045608586cd0d8e01ac07583910db2042417d94cb125e052c08a8ea504ce15c423f8190822b1b64084806b05f603ac1c8810b0d8e24bc0a583450bc61bfc36682c307d60dec1c18ca30dda0ad408a804a8ddb1b342d18325017203b42788f8d10ae2a5c2c4d1df143d0b0e36c810900d60bec075839102161b1c497814b068a178c37f86cd01fa1512160c4f112b22d2465580390986212457f8ac910da2dcc1ab866f0f222104a60410b80d603ac1c886d902120bec5b48aad02160064285814b17c60b04369807d01fa22dc06a8d670dd20b0c3769531169e0b842c4919a9acf0bec5b48be300fa142c0a580fd116e035405d918f064e019c1c192cb0caa25645008a0b1b9626e25a4c4f11691358650f8a351b962712556c6d9021201ac0758b6905f60e441a294cb0216142c0a58be300fa03f455688b725ea02ec0b88383259619544ac8ca394162824636cd67177125666558849109a2bcc46b895897c7052c1f5801126e20dec00f92fa955b052c28582fb00fa03f445b8325185639ec8f648b78296142c05c8ec3213d03f606880fd0171042e36c810900d603ac5b482fb07221a2c497810b0d92121c45b8aad00fa13c4a2c8d61141239ec5dc83831acd2da633b8267234d2ab6243806b01d60e4436c810905f622dc03e90111ac239ec1c1918b190e12bc32a8237088a14dc42b8b81164623944acc70920a122de00a83eb12b20194a3d410b916e01dc03c810a925f1a2c7428c85116e01dc085c07518d903ae36c810900d60bec07586d516b23a14085892f1cce3ee41fa8f170022331c3fa846311550fd65ac801326723442085c74d240503ae36c810900d6042c36685b70b72078407542c382960bec8c5832308fe02e4761857085831dd40fe82971855078617d83ab03c254c473a807724d1078653f890f0c863a02085c6d9021201ac17d810b04d22ab40f0932303b60fd410d82c105862da21fac2110c2e1b6408482fb25ea0d141c1832b01760fd45f141e18db20424035810b155a09a40ee81f703f2542c0c8861703c2129c55b86551d4e15b40a4918d1c8e0e0c8cc870711ae234443e8af317a22b145104aad84d2005c17d83ab1c8a49bc1bf814314a651f49f4950a82171b64084806b05f6493496b810b064e0cb41a38ca906fe2d3c130826707d6328c03e807523361a1c06a8c8700d1042e8c583a708fe328c87f850b02962ab42b8810b29254b5e36c810905f64b5c0fe877505320a5c9f48378a5af1b6408482fb068a07ec65190ff0a16052c55694cf23da042c2cb94931cf64b1623f918a955b194c0f08aaca3db052c28582fb24f211d42b8836708fe47b208ac0d1022a02e2651c4870a12328c32981e10962473c808927d9d96165a651c509090e522499a943127be328a926c2fb0756480c926890b064e0d1c3748ca90da63a1459d850b26ca49a603a83eaa49b0bec92681fd05324fa473a524d87560bec1a281fb065229fca92890f1952190c7408b3b0a124d948cd83ea899316342645249945a27ec28e8a26915b28144568a08a48713c46705229a31601a40a18fd6a3f72a5c4714885946a28bc51489c726764cc49bb8885193147be5af833ea3ab15841be517d96b21d2c3a183e11f1245f424291d4a0172f6c8058794a3ab2adc30a9317248546fe86e826ca3132eec51a516b87920b3c1fd511b977628b2874c4e50f0e1a5a828cbd11469405622893a09e87413c4e54eab889e3aaa775c6d513562b3c3a890c508be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f3c6c88e691b3a02ec533839b22e1041e15b83df0daa140c38786d31d8a2d749a481072906414485b470f87be0adc7628b5d0b464d24a41870f18013b165ae86d50a063b12600cc0120a3029c32b9346858b1b5482882c48017002c94d50518a8235826c8c6f90a06411c84f852e858b364403d8655058a303c15c82bf22ee115c02586d50a061b4c173919b0e8e4d24828810705f60c048e180770c964e1c8cc80af254a108437b8567047a48dc1be5199a3364cdc78c804b0a0609040ee8201246e018c1be80e30ab614c421185cb11061fe4190c39b0621041e8cd804b0daa192c0838345197608f405781fb064248ec8b35051a16e0bec82850b7a692520c60090b7014d364603d8655058a303c15c82bf22ee466c32586d50e8e1b3c8cc804b08aa1c3c86c83790702159c6c88cbb24ba462a6c8c2b9058a364487580af22cd1c3e02586cf00f6140c0838345047a073c0fd8077236248ec38741079cd2041a8ccc4552331466e28185752a7e1c7400590eb0a61466636785a318024d2486c83790702192c82893870706462c2b384b50846318c32651778daa140c5cc8b5d1d8b33d43698cb105ce041ea4193490716470ca3688d711b223743ff8dbb0eee30c465183c11b9e4edc0838ec4a1ff140ca289166a16f16b49a34c01a9064d24053838b268e52a44538e1b1801186e30d84e51c65186e30d89bf00b226a26f1c44f1bc63b5284fc64b015d2cbe2c58b2e9adf35bc5875051a6924d1478c9387266e414482cc9bf0a3a26da828cc912386221c5b58d3480b3113c10780f500b231c281ec9df263227744f189e508664b22240c5710ad205a4240416d82da06ba811c01f0d6d407603d807506063f5a809c77506fd402642b85369faf46fc1c04fb993b647fc4d84f5d84c219043074e8b80ca3a2a32cc5a70cb23d727b6c25d06fd3d762f993a50e49380e17489d0954f169c70141158af2496c53f857b14a6098408a456d954e1b44968864308fe1c7ca59856c954f1b4ca108aa70c8a1c7a787c3e107be4ce400a8f65002230747f7801d0b4a18ac8924edb87ee0b247b6829c9c330f841ef83bf1f124ce400a8011183a3fbc70c801c9d5f113c8814caf995e26ba615cb3d18560c0403b4ea385d23c2a5ccc30317313a061e682e916e7083c5b94e7b93e6511c4de4c5998b22862728ce510e4d399e14c82009c5f1b248bc856a9b2301ec03f82bf181e0e041bc8edb0481363e05e89da9aeb2a4c1318259261a01da6b3c9e313da279c5e489ea9ac3448c68ec5e70df1343e3f78d48995f26ac5e489a699470ba48b84c9b93f6408c4d7447598a6052423a8fd900e9314e03d807d2079306e99b84eb14352ffe8ce89da97c70194031865296f724644a9898714ed2dd648a894f130629da5b9c65f02052da67688a00967b527c1bf4aad8d7a1acc15c82e0952f27cca788dcb136d26462bd8a9e931318844e949598602407249ec201056924be42384e6916f26844d48bff134d22b69fe89e6910b169456285c90c2e108c65740218042167a395c96d251d1c3e20f856e8de715c4717856a8ddb4eac7a8859e8777286c50c89a713e606ac27283ba8c9b288c4fa89a923e626fa2c4d3a31311159699890cc8abf471c4ea43bb8b3e2dec61e4203852e080a1c8c2b9048909de14d83bc844754e480442118e2a496c23f91bc822b47549fb41039a3a1c9207eca2107762f42075cc971879031642687bb0a260bd4179917680d735d419c40578db204240758057022a01ac50081031da2282a035c11500d6015c1c880eb1e321b6408480c50daa2b3c3a890c508be00440098c1d002a3d947f788b510ba20443108564818b0454035805707221a2c07586d902120bec2a5822309e23c6407e8347042209dc6f6870511ae234443e884d17022bcc6668eed195641e4216809b1772265c4e389b1018a337a13bc6211d7a24644c38f0e844728d480b8d608423490c4d3411580d6015c1c880eb024604545008a0b29aa280c7838a0882471b543a88e10822b01ac02b839101d60d1436c810905f6152c07ecf1901fa0454091870511ae21f44268cab0176363c195412389e2249451a895f144e2ee480b8bb715ba2394471884d1702224c77685370be611442388b9d1071045607e84f11e32045475e91fb177104562788925146a264c4af8a2717722b74312862311ca238c4748b810ef214dc7ac812281fb13c478c8a21143e0aac8fd8bd080af03ac78c86d9021201ac07e8115266e015c1088a05140626e432b91248423015c07586d9021201ac07e81150a9616242af93371e320bec10883470445084678c855f042213c413b8383064e0ca40ee80bb169a2c1c28b42779e32157c10882770e1e02ec46b832b10fa343a2c4d3371e32286c516898b123a288c4e085659812083c46b88db1bda345c3bc82f505e64b0c4c885dc8447084427890590aca195c3b88d9120fe236446d842d011613741118779228515962788ce1135108461088a268abf26f450f90b7143113ae4de8a1f2932286213bc4f10a2e21244268acb11ae1c3c51393771389084632b91251389015e02b806b01d61b6408480fd022a22b202bc6d9021201ac0758f1901fa045499b821105f6314c2788345166a416402b924912ee27d48d2865710da450c13b42c185ea1d92108ca1b143e) (q (ReplayFast.packedGroup 6 0x35343158ccf134d03ce07989dd1bc6267a079c0f31342203c89941ff9356333c4f340f391ea44ca005c0f30daa300455083d30016140c22f8b5912b207fc3a2805f0caa00448898a85002a06ac00e84e5211221bc2cf41ff8daa002c281895916b2117c6008aa107a60efc0ff874324f6195433e82e522262a147c480f523fe20044018a990fc238da0ffc58b238200448898a851bc60072079c6d518022a841e9800b0a062d745af80f31e361d0c1df867f07c6064c2b89379039a17ec30483b70dee0b2414e81dd06424c04a0f862b03fd0c8673488d711ba1fcc3bb83211a151bde37b881510322c8c6dd9301283e535c31588308def460468540f396ba1b546008aa10016162c2c680f30e8a195433f921b183a444c542876f2112205a079c6d518022a841df8b5d16be03cc0e6c9eb135e40844ec40f380161d042c683e31d861b54600931f12e20af415b804b039a2d7c1e980f31a62140c37b86171a9a4cb453786110d9e01dc2b380b901763b14315844313551bde0258b5f1cd2300400586d50a061bdc37d823d03ba080414c941d015e168c29880bb1d8a171c44187f90eee0c5468546f780962d7c600800b0a061bdc12081dd04020a64033941d14de10f42d18531017632ec76291330b8e52ac9a94d318a06156c45885250d9e16dc05c807681e72d7428189390c22185c079852f017634c44f58443135d34c60ff8cbb9cd2235c46e87f30eee34c468541cd8a0616e4a0686d3116203cc94381cd1f6614aa5afcb5d18020f4c00586d50a06164c1a28cbb0dfa00fc2c5858d08ae2d7c3a286550cfe30740088015150a3d94663801d0b4a2952600c3d300161b542818c0108be2d644ac8d4b0e8a017c32a80111fde005400e82d5150a113c2728e3e9a97352c0058c0104461b541e98dd30e8619f470c4dd38b1638626a5c6d50016140c600895916b2088c22f83d305f61b4c74f85a324ea352c3a2805f0caa30740088fef198e449400e4d4b96b2117c6e98d4b0e85374e32a867d1e1d352e1df858b222600447f781ab01ea007416a820f23de0fea600c6d518020f4c6a54d918df21bec6c0c5410695352e6a585411a39352e1a585e70df530065ae83d300161b54281859318021d1c3a2805f0b1a19fc60e80111fde005487b921a98034c7c22b83d300161b5428185e70df22d7c3a192dd0cfe4eec1f18d8104724f5c0c9852526392d7e28186d50b2616343a083e3057a2d7c6008cf5924e03cc3084c01846e4f2c03b4b5fa476156445885250c221b3c14c92a287a7002c36a8a6b218a19cc5e087450b1a0efc1e981230bc637cc9d8854105ba444c60e8dd31f1124ee1748b0287a71b5400586730e8a0efc5e0858d218a140c02683d3159e2a147f7844f041e1d8c7c490fb10022a645c18aba8ec73fbc17d86d30b46062c088911287a7002c36a86730e8a0efc8628a6b0a060f4c15e82b729de185c3208b63247603cc18e852b0a6202ec2a08ec50ec61694a6347639d8a16943b19133136a2774088899e8ec7235c74d887d133634d44ce41ffa2661d8a079c92723521852005c6d50a06002c03f858b218a3c6c3a19495077e195426685690ae248ec079837306d20dd499b864b0da607fc172893a95431504891493ba492470c1cd8a4b11ae23743f987771db50b961a291c883ff525432582e5053a073c0ff9275266e1c3e78c870f020f29544d5810714451c3e4fb9125136d041e28e8111138103ce005858b0daa4314815400b8daa041c07986850e861d142c680150022004c45a83e30e1e15048918bcf00163862387c0150022004c00e911301ea46d445540f3820e1b54281868b14d62a842a09123179e03cc22f893b107e00540098c1d1fde3d94174839b116a18846fd40f3954215046f98f190daa2f3c8918a6b020e0f4c07994c70caa1634387916f1f112a86535868b020e1b54550845f1dd600540088013183a2a1407a88b5102221740d5844f0b5a04447f7812312760ba458183cb0a7a39949d38df5170213f44378fe1016d2c0e19d8b5f2541044602c86c302212a8653581070daa140c1e98aa1024639a458187470b1a444c60e921b07822a345af8fcc96070f8c3a081930ae22c0c3794aa1820e0f4c32a8a6b2999122e178805887a71b5455887450b1a0f8a083c6d5053e041c5358e090cf60f4c15b93b10bc63c64a63848b0a822f3c997857309d20f9430b8f191b2251b2245c10714d61b54704867b07a60adc9d885e31e32531c1df807b0a06122c3698c0119ea185c8768d4b21fe02ec5504ec5934e110c4f14aa19d8a2a844cf4ec585ce3a6c89989b500b2277274dc8d711ba1ea43bb8fcd26a533d69d885030d7202bc274853109425022600ca6b1e32531c14f8e9a891729ac2f18f19298e0a7c67a82c51802122c74dc57309d20f9430b8f1907d2364646b88db10fa1ffc4178b811a2e1de473d8d911882171421385cd089e50a4a7f8b83181619a490584fd010a14f42cd876502fa1e526c8d4a911ad122e281852b0a62502437b841f00ee122c97e8e9a980333d45358f19298e30042b984e907ca185c78c946d11ae236c46e887d0ffe2e0468b87790eee310473d8d0b261634d47068ed51335300628185312812038c20f93ee8e1f3c64a5442c5a35202ba083c07b0daa0b143a283df12e22d7408385412246) (ReplayFast.packedGroup 6 0x450c0d48c0189be3d025f5d34f143d2e2e82a89b696bf4cdc5af89f91456417c5184b5f8db623045918705165f28b46a889fa963f18648694b098db622fc53088c116462dac5848b1f26b228de51b8c0913a52c7e492899312be27ec50f89d9138a43ec86585c9088e30fc105843114ed2c263848a1f13b2432c5484b038602158a533cc8120c929366ab852a946f302475f497189d21ada49bca25143a188451848ffa47615cc2ad825905b613a4811837c901f30747c4839b1db11dbe3b787d19456286c51189d5193a27023b7c8f511fe169c3e8880f05a6169c3b781eb114e482441889f891ff28946a889f491eb287440ccd5113e51f463e88027004a332c49047d18fa2203e4e18d51136d1f4616a876f10de229c1ab85990b36326441884bd09c6068c0d4894314ed1dbe43e8b5b0b8e1b740f689d68ec70f044cf472b83520fe2387c2fb12ca0e9c145837e8def06ac4d341ff83fe28b2115c391234501c69dc86930d2a45eca1d8db3208100ae2d38bea8043162c2c680148017002c3a680710056008436a850316b22564115845f18390086005874d00561d4451689fb09ca113c9e69249144e223468b861d0c3e16b432b8779114e43846de80208c97275430dc39b194513261cd8a4b05d22e2a22fc5030991029e43e8b4c805701c400587510e9a1b54281802b0a82029c5ac895904560e4422f8349234613ac264c58b0cfa121435685710b6e54b222fc00b0e9a01c436a802b053a1d44053850312b2117c30d8541020a0ba41cd874d0daa192c31584c91bf626da325cf15287626f402f820f077e0492264c4e5089e140c2d2862b0322295449b896b0991117e1158b590a06117c7c485b70b1619f4356461b8a06002c2a0874d00e21b544ac822b07222d6414e875125da286c4ea819113820d248d184eb0b1619f424286ad0ae2052c72a44eb8022005401d4391835e05ac0b7852c845701f478b41918b4a0ba463881ed1cb5029e2818541266e0a748e180a705d20e6c32593370a82140c0c883490dfe02bc29780bb17bd064699b8c1b1bf64162053c39b1436288c1748c631a722f7a015c07100161d443a686d50a06012c053821f00562d644ac821d03220e445ac822b1342272c0d580f505d22c0c1df805f1a222a12115c4e50456259c499899d134e113c2d2862b1ade13263308663221618ac2d284e5034606a43ca877f008e1184416882b105e2dac53088a71ef2323488e422b835603d4264862b1e2a2744701822b00bd13260d584e5221606ac27292b913a235bc079865516d61714211845f0b6e121c210917d099e115a22fcb590992227c7c4814b165d0e465ac89ab13aa06ac07a82e916060efc02f8d11058b004400a801c8323140c17d82e5068a1b4c91d928f0de20b1429540f389ca21b42d0402b80161d343a8933701e6470c1cd82e907220ba41cd81911212250c4bb89a113ea27cc0d580f50cae2c0c5ef802b1c7a38cc1e580c309ba1e1a0c8c39b09ca117c0c889a888bf195c71943919e32262c4ab891d135627dc50d8a231482318c6308bdf0862235c06190c70f760c863c2810d83ce3202079c00b0ea2029c03882fb068a043407942d9a34a221a086c2e524760d1417d874d0ea24cdc025850305b226844fa89f3035603d432b91a50f4e221c452810d14e61a5405d8205059214b4378824485b31d343a893370a3a26a43a88191889e14743768d8b1da903ce4d592ed1436288c07a91a510ae14f2053c07100161d440798191014e0b62115c3bf1605029e005874d0daa029c115899b137a26dc4d981ab01ea169431582e9160629541df8e4c84570b54190822b13962f844f94321933a2f844d3422b841e011411587d110663aaa053cb590b16163478a9113150a029c7f742d980161d340c8875101e61b5428191c31e324cdc190839b09d61b4c173839b05b237ec32b861b136d0646025807100161d3436a850305f61b4c1908b5912b23a7c26483910b16064403c43918daa1d8c542432180161d443a693370b4603cc16c86570e1d0b664d489f5022226fa079c9ab13ee286c4e080a78b4a0442038c0f3014e00fc36a85410dfe0d2400587510e9a0a746ce8a670a1e0414038425b8782486a119c72b181e0e42053c00b0ea21d3436a858b0b1a1ce439a80f3014e0a742a089d9145a307453383490dfe287c4fd84e5089e23fc5138939292215dc91d90f904b608cc8d1425b84b60b6416340719cd22c7ca42838b078242bc16585a50c56293447e89372552371446b809f10fa1eec03884050b89029e053832113ce27746a6905e8643150449c832108be140c30b8cc70c563064a068ee10b6e21d491d939c88bf24e428191332552236c09487790ade487c4588cc50b7216dc8d988ab07a7034c2974321853a39a42a081050a06143c4ab891d25da2c7c4ea8a1b0692169488193a70dfe13f40388617198e02bc770951480e30e2c0388bdf2552235c0ac8b08814f0a748e1839b014e4cdc19089e50a3a277214ec5410a06467c06f83472a360a72190c2f107160414287854b266e192c14e91c322664aa45ef88d7013205643ff80cd18f2425c3ce429d8a820d1c51b80af0dfd029e2a08503014e0d2437f864b015e28dc29791c30176328a079c00b0ea21d3407989eb135e06ac63e8fe7100503ce0ff80f303fe))) (q (q (ReplayFast.packedGroup 6 0x2a6438293cc80e3140c0468569124e002c03889550a0645cc0fa8fdb164d07d6281808d0ad2249c005807112aa140c8b9808d0ad208cc2b58149200e050c549802f07d2080c1df8373083212dc23b84c51fda01a413985ef05be07d435d87330a06459c29586d3201e075408c82408bdf3c6458444198026203a1f4c679240e004c7b28c1d07d2221a101c00b12aa140c04685690ad605248038143152600bc3a586c70d961b7c8b3852b1182403c08d8119083211dc2628fed00d20974651837904064ba220cc0131eca30741f4cc57116901c6038800b0a0602342b48927083101c60058503011a15a40388927107d01c60469495001608cc281856b0ad22a4c0a18149200e2c0c1f485ef0e660da4369871f0b4646a430b917322d24a6c2f285bb201e1b6c0ea811b0232231c9478a9900e21f4432b8b5e8bdf401c1bc925b08ee2a1400994a487d30dbc53e871e846708cc005802f12aa140c046856900fe37e403d856b22e60d3c16dc67b00fe0f7c0a18d750e961b2c1bc8277077a3a2c163c2db12e108ce00582330a0602342b4807f1bf21062119c07f0a0602342b48df900f615ac005916925360d3c05d816501560f7c6ba8e4501c6046c08c83df00f601fc78c85e50db6231c54c82c70caa08cc2eb80711cf63b3c5af42c78e961b2c72e876e811b162c2f7857309d248ec04689550016163401783e9260e27e45128a310cf60b6c39d844f0b5a4ec435b89e907161ce430b828f0e160b1c6f788d687d30234005802f0bde48ec139895511fe0a7c39d83e90db523fe2c6858b004200445428013183a113c45a88110062217465d473b8b1619ec1ef88fe8bdf1cec04689550016140c2f78a3113d20e2c4fc8c1b22e6108ca53489f9182231c45f8a9920d2177433481888e7f219c39f889e8bdf1cec0468955001616342c585ef053e00840088013243630747b286db116a0e2c76b45ef8a06327421192c10252296466389f31432278c227838b0db6230445f8b2310122b248349133181617bc3618360998f4df448c8953130e27d44f286db089e231c45f8bdb14c22b24834845d209212f477f4c9da2e632748b9831a993b3c64492899313f6289c50f89eb13b2113c36d88c1117e232c57790690eee28de334909a8e7702344aa800b0a061cec5188a2513f2287449b8c1b13f2113c2d6898f124245cc62b842310ae221c8db9049146d306e50e8937089e28942d68a31131e24844eb8d371496529c46b88d1084e2e0468b9069146f4c4429e473b811a162c005802f193a1cc439d93b112aa28dc2118c1b05ba4b6264eca3719e64b048de8c9c9977389c36f80fb117e2d6c83490650cd24b5264ec08d001600bc4aa850319760bec3698c9d236646a433d84a90d6e0b7460dc6db118e2f6c04288bf15922a644608f191cf6306c62b8b5e9977050c211808d001600bc4aa858d0b161b7c46088c7117e23245b58b2315322b243bc920706ae306c65d84e900d210f401082db0d6e185c016935a9977108c21d8e8b04c621d475988b498373c6449289fb144e287c2278e27161e4124a878b82946f002c2819173011a00bc4aa858d0b16459c295854901ba046c08c8a59183601a460d84e90dbe231c54c88c11646481c51b8ca385be091c14c86b698371b7c4638a9911822c8c0338e8b04c624f451b4b5f93ea511c4df42638602004c131933906f128de78c8a371cf52966492899313f6289c50f86db089e389c45f906915de2b24334930491eb41a452c4419a2e61b7c4638a99279a4c84174950c811b002c20c808d0b1a002c47a842325822d7c05a873118331c6438e953f1c5242325afcf1926d102d605a8f4b264e3ae247ac08d0016140c41fd173181e1b6c94988c715321cfc990408d8016023420cc57516bd02360058f1908321cc4046842318c24da2046c50322e6459c05d808d0f371c741c1876f981e1b6c46088c70fe22a6466993208833002c60c883f0d9e32743b78423083216ec131837907061e6c97294a70db65284460479b8016306441f86cf193a1dbc20c85bb04c60de41c181d523661244211858b0a06143c7228edd0e6a303c9ae86db0592231c45f88cb17b62b243bb92d3010a0ba43cd8a9107fa3fc405d8fe502ba14b42a48105019a1e8c3b581ef11ea286a3b7c83f193a0a7c0058c190a0645cc8b3852b0176152408d81190ede023699b8c1b0db6231c54c93cd011a4c823b7c76f181d32762c6858b0042004c2dd4c0f944a28ac50e861918351dbe8b986cf0bca1b6c46088c70fe22a6499082e906260c541c181dd0e3e0de430b81d9056a1dba41fc00b18323c6460786550e6a20fc2118c61266e306c36d88c1118e2dac6dd85c52772286c84389f298c33b7438e483f801630642819173107e4fb260cc58d0b1647041ef93391c020044a528a84981f002c78c8745181e108c9b48745181e4b040a18cf3237a108c00585030da62c0c52e8377004210ec30b864f052a0b1c1028c19183727e4512851d1455306678c86db1182231c5b58a990b8a286c5398a18981f002c3ad883f8b16115c00585030da645a494d883f0a922c0c06e80210842159c23d86b100d12ed65158a1d176a28c2038c7d100e21b745128a1d138643344eb40719182231c5b58dbb00e10fa646088c916461de4a6b83e906ae24944af859b0b32) (ReplayFast.packedGroup 6 0x444c06f832d03ba2d3478a445f8cfa121455b845e898b2a644fd84bd9b6a287a131c02100e2140c5288485090215cc74141d384c6074c36f88c1164651b459741d3804200fc03885030aea52542b591cf0ad20fa423f813d2836051c0348a530b721c7c7f9838305260a5c39789270da6459c29582e703a6038c08c909d04824112131c071004249ec20c82db04c6195433e86a728962a12131c00b00e2008493d84190eb6018c6aa8a7b0e921b1c13b829505320f8435682630bca13ac4b6824114c910662ba864527e10b6e00580710cfe008403d8b5907d21d6c25e87430e921b1c996861708321b6c4608b2322660b6a20cc07100f600845ac8b2f07d3140c2ba938d239e4eea190c5af274d0b6e36d88c90ef233144f342318d860d7a010c00b00e2162c16d8673005e0084700823113d22554518870b0b1a140c190917308460fa43af8927087a18442548562864327e422789e908ae275c190842313d227e401783e9083223649ed4419951e2f6c22e84d72512339a1f4c61726d61aac50e432185d627e4227898f12b6248411b8a1d0b4a37d426d861706424dac5478c8c8643185c5b1936b02aa2a3c2e381ef064100862c585ef084616343b786db118e00845ed8011150a004c042873e80430fa445f8a6111822c8c28180710b16163400582db12aa17bc21184190e761dbc339802f0e1600844ee91330c2e537c45582ff01b214b42a484c518810fa600588c90ef20d5c4638bdb11822c8c28180710b16163416d89550bde108c20c873b0ede19cc017870b00420fa430b94df00ee0bfc06c844f1c4e117407684d701721adc2b3948687d344cc48283e88edf01c400582db12aa162c339802f0e1617bc21180210a06121c3af856f0c2e04a436d88c116d600b450f92a913c500862c6858b16b20fd49b88021150a217439fc81107d110662f7842300e20b6c4aa841906361cee492899307d227ea20cc58d0b162d6401084188bdf01c42c582db0ce6002c017870b12aa115c2c68503046e45cc20c85ee8e1715dc91d85730ab22d8c274861105121ada2f7c457046e1b6c2f789fb150a2b4430b84dba9be136a2f7c6db118e2f6c04288c90ef222fc56488c10fe22c8c22b82370a062c9c568861729be136c90d80111f123d9496690671eae20440188c0b217e0c8226dc4db00ed158e15986b689b7140c526916688332d641fa8011150a3e2460e82e910ba2044018844f0dbe0e6c46088c7117e2d6c3f88a9915920c4460586bf1b36177414181b714cd0b6e005858b08ae01c428182db1242263c4fc8e0114562d6433f844f09ca27a426d845d084608dc20c8a31287e158c8b9923b0ab222c477081fb0b72007c69f88b88ac728c481c89d689b7113c4158acb159241a460590490a7a1984a7944198aea140c8b4929b046e50242a4847f01a6037403b8a5328310b6e16d8419097a2cbc36d88c116463544a3344c581be4dec97e843c883316342c5841900e112f64fd84779b82277220ccb5907ea00840088a851aa2007216dc0710a0615d416d87190e3a294c0b381710ade249c8b442db8aea3b0400580710a061cd416d841922e6108c49394092922152436d88c1117e2dac530847713e600b4442861703ba18343678073188111de36d88c717b6021456c83e8883301c416d858d0b16002c20c84770a9224e223bc0710016162c2c6873505b6106423f8487124e15d4281916901a6037452980690fd61cfa20cc575292215242878105083227dc4a189771396277454286db070a0bac14f88bf11920f147f88ac90ef23d647f280cd0f3a1e44330845320d110662ba8503281245a421186db118e2f6c04288c10fe239a457083e98db622fc56488c715322f6c2278e272092302c22e9069014603ec35f84bd23b50b6e39887350e7215d42c6850316b24dc44ac80210ac61b4c9688dc30c8618442b7836f0e3d097663e89aa83eb113c07a8c47216638dc35f86c309fa19842ee8a8d011b0f2c05b4071801601c40fa825d011a48ec1398307146227e4512898f12b60b6a046c08d0016140c2b4892722e50976005807104ba27a40fa8a25146216b44fc89d705d64f6c56688d709f61ffc4f489d705d6263c49083c12072136c967425d80e2002c0fa8a31144a27e44c7895b04ba48ec1398c1b060e0b6e50e844f1812235c46d887d1a2e1de46618db51706450c33586691cae1f04522425d86a601c400581f5271e00bc5128a310b5a27e44c7895b011a140c2b4856b152611940a4892722e6287449b89d705b6292c9838a4111ae236425b8fed0ffe345c44b81b5161e17dc3358253187e3dfa0fac071011a002ca4a874f181d01c60fa8fdb00e1096616f81fb048d01c6038857503ea27ec51385ad089e27ac4c98925113e1b6a119c31b124a264c4fd8a2713b227ac2d686df089e230446388cb15321ddc5d785dd0cd628da0fac00b00e215d42b9923b03ea00bc11983df07c2080c8c582fb0dbe3c6413988c1118e23245918a990ef209741f48f1913ea28642278b5f04b22bba1f4c70918121c141cf89f31eca189c8a18baf096e19ac5ba425d93f6287c2278c7115de271412cc20505be505c0fd82410686012a119c00b005e080c17d918b186a0de406f825905160a2412e804b237634ea101cc3b0dbd07d60388575266e1b6c46088c71646)) (q (ReplayFast.packedGroup 6 0xd741af8ee3037e3f4c3ed4183853e0b7436d88c1117e23245e58aff164629843bc803908a6114459b83571dfe2cdc4f389eb1eb233348a18599007e3c7c0c1906084d7053418b86a504d50c5e18b845f00160a7c0a68b5902121b6c45f8ac911921de41ab834d14c2230457f8b370072443222fc00b029a2d648498108869b4c6448285370a7203e407d89990b620bcc6594317829a2d640058109053e0b7650289df128e25ec48683c105e21b8c45f8a6115923b8c19d821501f203ec4cc90690a6e198427d8efe84d719fc3a78baa84732bfc59b84f1062d05360058057029908ce3518c6483073d648a18791073a1e120b1c7af0d8613f46408251030501c6345890d128e280c71d89df139a1b7c17588c11042280417583850dbe23043f88313185a232c3bb8b6b117e24c434180711e621f940b1420396462bfc62b91e5199a1c248a1803f073a2dd20d7ca0314124b6c500416383563e4a0a6c45f02c60db414f81af029a24844ad89f91462413c42b8b81164621bc3849143073a057a0a6c1af02c6002c22f836d0d161b7c27888c1117e232457f8b2315921de48849033281633343828599195600fc7068629029906be00581ae82c7002c10181090466080c22f802f0cf6162c3a793b105ba0adc93281628407117c11c826b08be080c11cc3df0472493a0d7ca07121a25ec5018e3b13de113c36f88c7117e2a645308ac920d2177460590490cd20fa20b1c00b08ee1204734834d02c631640d78a1d13a230bc4d341af8b4e13c46598c551359058e026800b0a8616342c591a3035e058c0b5806502de4a2c2b792191d3912064f489e513c627746d185a7197111de50389df140227345a589b888bf002c02b845e88c335644cd445f845e002c5038a2b0863289432b85ad0bf227e21fac3f508331b6c45f8ac911921de41ab903309e214e44608aff166e231c54c831687eb002c85343e989fa1b0c04692ce845f002c117434f9982279a18bcad5062d0c6e36d88c7153236ec4608b6b1406281450086192412313c32b8a731e6e326434a920b10520b4c3e3422f8db623243bc8357117e2b244638a9911822dac95b9109171a08bc27890331f1a2b54976831788a235a2163ca490a71098e4308a04847329fc2ad86b0845f358c50241d38c5627520a3c3df15d9043636d88c116462ddc48b40718b4e04349c5404383b21b4a01fc4990b31008651385a7143d002e005804300e200840a3880d146219cc18d89e9007e140c50e823900fa08bc0e98577247615cc4eb93db16c613a446b86b70fe60b7c49889c28473002c02180710042051c4068a310ce60c6c4f4803f0a0608e42bb923b0ae62d8c163848518d6098c30886c713ae092402f83bf25610b1e1639306847301c4010831b0471051e1a781790016010c4fc8a2b09ca0c6c4f4898f12b6248403885eb143a16940a3923b0aea09cc518862b17f62ed4382907f0862234446d86610cc6201c3bc8a450fae29d42d082f11b5e0e540ab8360828f002c0218a1d0b4a0d3c4fc8a2b09ca0c6c4f4802100e2140c8e78569277645cc22789d705d6051c32a85fb14aa36d43158887111a28c43f8883322d21c7c22e80bb07060c5a0a3c071008600848e7800b0a0615ac0a388b90b7215a423f813d00d2097c0c98749244e1d6a1a7c00b008628744fc8a2b0636008403883e9222228c218dc043004201c4005927b16b2117c20c82db8d4e4c1a0d3cf5d24f5011e4ee8db513c5010e01080710016011c339802f0086069c0e9c50300fa08bc2bb923b0ae62d8c3f584e90d6e0a24149829114de34fc03a41a78086011c0d380710ce6008411c857724762d8c0e982638fd6140c03f8485090201e43088ecd01b225e45f8422fa39e15a42b5847f027a2d8c7f940438086011c0d3831a83a7011c36d88c11646069c005802f00e200844068673047215dc91d8b630fd608bc03886730042074c3a586c7283908e628191cf27760d3a0e9c50325ba0adc9dd82390aee15cc5b18970808701c40108047101a27ec22786db118e2a6402180710042011c406800b005e287c5c1826300fa01c4010880d0ce6074c10789c484c7011c0d38071004220343398503032604f43a58b63257e1b1c3068561164d074e281857126f2400c32082df0d6d010e00580710042011c40686db11921de445f8a61118e2a645ed88c10fe2069c4f5802f143e20344fd844f12be264c34585eb0e4236d45c18205055e010c60e84b70ce222848a1806c808727ec4af8993124a276461681dd21960b74120804319163fd477f41a7801600bc03880210ce649ec22f80670c823d7427486b70d8e1b3c149829105be1d2c69d8a64808f0fd4023818988ee1b6c4638bdb010a22fc5648a99118235444ab891d13ce4bb450d8b830b4a0bc40c4820f042a20847fa8ed5190223ea023c00b00e200840e983f509b6098c16d8503183a24944c9895f13f628b40bc84e5089e1b6c46388c917b62a64262877928de1184330866308461e543c891730efe48ec2d08273143e16942708c710f0a069c02344db8a0615d48e793bb22e50fd60e982db004201c493d82fb00ce0e9c20c94692a620f8422f83f5002a0074038802124f60e9c03382fb28d20f8422f8a852a62005420c83f51022307436d88c1118e22fc5b58bdb15322984564808503ea) (ReplayFast.packedGroup 6 0x19f47c087f518a605247ec822300ea2a4c1088dd1022908e6017814d0016136c11c87f50d8e1b24242902f044508e60a6802f0016136c3a587430fea121455b931726ea15c43888f9a835f13143c240f194e21d943c287b3049a0e3409c8360800f002c0788a07000e06bc42b80a90a9628942d68a3109e2256c4908a1d0472302433588d711b221340628897199a20e48af8ab2835f28c459189370e0903c600380f1035e3c6436f88bf1592089413f86df11822bfc59b88c90ef222fc56488c715322c8c2788ad522aa333460282bf14323bb487a84331ba9058e8a48162857f2c8c57f88b3241e3024384802923ca0bcc4c1839d085109fe36f88bf1592089446088c715322dac78c84f11326289c50f80a922aa319c90782be82c72c8c57f84f11dda43d4216876b0f121e8c5ce833b151a03e406540f18016001c36d88c90ef222fc56488c7153223045918b6b0d164cdc78c80f109e22b5420c8a2707ce28648a1839f073a4fec1518b7a81e30c6c5014071a29e3cca035c28b04d9001e005806b0212001c9b08a2a800f0534017806b001604243458071096e281c2788a25131e256c49080f10ffa215c44388a522aa4ddc4e1800713ae0eac17d86571aa6483c725901502c626640aa809505ea4b849678e932a41001e512800b140e13c48aa814d005e1a2c03884b7131e256c49082e9000e214c3fc8f8702c7195c2a1920f1e3e2914349861d14e9001e25b84f127260ba48aa865709d6001a078c00b02122dac57f80f113ae002c50381631439001e32b92cf067200140039015042e10a468b88a70a85058e2d686190b8e077482e890a81e32bfc32b800b140e263c49080f110b6217c54c88051aa6483c7258c3f28a903c60058a0715fe12dc4ad827f041e4ddc54d84f12726195c53990fb1a2e229c27540718d0a136c983406b80d601c4511836d13a60ba40058a031e3232ca038c06b00e203c42d6800b0dbe23041a7836d1cd232ca038c06b01e21b7c4638a99241e4d8427886df117e2b248aa88c115fe2cdc4638a990b5a262c98982f505e62664038853a81e3002c2a5890d128e38ec502836d139a1b7c17488c1117e232c3f8880914c21ddc9b089df07823b8c647938b070a111c62d8975042e0b5c0b187e480d7002c1fa8a030dbe22fc564806b0153114c819406b8016280c36f88bf14c2231c54c80f1202a02a410b83c900d502a627888bf15924554460898712a624643ca8b9d015103c60058a0309e21b7c45f8ac922aa2304464866309e2261c48c8f1901e220822a1c2d30c3e1a52275d03b166e13c48aa83c9148a138430e8f2489c340ec59b86950d26452c3c344db82920f843a586c91c5e15e42b5431b8d16280418d865729cd089601c80350449131653880f90a710e1e17883c109e239b47e0838688630f044f24317807200d466c42c58356268214fc3e126720b12017c00b00ae00ba101ca99170500be14f800b005e080c0848a0716b208e65188a250b5a13c44c78921143a24dc6048ded11ae0bd41798b8122aa488a117cffb06b5080e101800b005e152c117831722a508be101800b005e08bca6e86db118216946be834e845f1b6c45f8a1f0b4a3a32101c02f045e08e45ac8f190d1613c414f800b0db6230446388bf11922bfc5918a9915921de4a148ad50406261ca308a27143210cc21a914321ea1db45bd884703524682101c4f10db622fc5648b591e32230456a88c90ef20a7c10184f10db622fc56488c715322b54a1488c116d62d6414f8993143e455463382bf8f220afc36d88c1143e2c8c2788db708664a3215fc6db11822bfc59b913b0f0a0a141408b14847300bc5ac822f0db62304591814d07be1d6c3a387490d96195415f837907064efc36d88c71532230459185ad0bae08e43848a2c847313c436d88bf159223044638a991b7640ec11c853887cf289c51190ab143108be0178b59035f002c0d74071866a1772017c14d00e219ec01783e680e3002c11781090db623243bc8357045e01c21a6caff166e13c44f185a5255e03c601482f3133203c2038c29f001601c408484f10db622fc564907911822bfc59b8a6106990e1e59b838714890d3629b910d069908be038822f14562d642184477a03e43a2117cb59045d0f9e3a7847722ae0adc35a899107cd126637188c7117e2a6453090151dfd12063a4874b0d8e1b24817431b9406281432b8a07128e25ec50086db0636186446388bf1f5636ec54c8a611f2101c6240800b140e0a7c16e814d00160db440680708903002c503814d07be11dc5028b591406195c47a83df08ee28144bd890d140e1b6c46388bf153229845648a73058f114422983e9058d11de33d874f0e910e1e8a4845e86b70e1c1fb827506b5014e3c587a30dbe23043f88aff00a6301421480cb036e30b222fd4b90f0e29d41c383f684d70e1c53a422d85aa08b20a6c00b00ae16342c5814d1c02060e00587f50dbe22fc564904f150902a627888c1117e208456485b1206602a47c6414d801605345ac810904d6060c2a583178bd60c5c345829f08be424c01c845308a21b6c46088bf11922bfc5308779166e0d5c77f445f927e25cc36f88c111922f2c57f877908a6113c66691430b321db401f892e862f28244ef838b07821b7c1789457118222fc4658b2310122984564877704f2)))) (q (q (q (ReplayFast.packedGroup 6 0x18e6002809b227d17c657f84f30a26127440f8433084a18e41f380cb0136026441085f126d90f9e57f8513093a3f141f38a708d0b0264851442188423aaa1eec4af0b0d0b46274806705c10b360318586854f36944d3426b9b1a269a105c38904d506964d78da5146906862ea81a1142e252c4888a0d12fe27844dd89f105e20a9c219884d0ffe20bc2898ee324960f747be8fb504163f7a0d0c4f303561754439892912c6265c4e389ed13fa08bc0228513109e214c57f87cf17b61eb43bb886d1efa069416682d10342300232cc2fb0ea644e41d5871b153e4f440b490128bf31c9c56f90328bef5164003858a8bdf0dfc1bc8193231917561e690e68b6b3af451a4591941a28543108a0e8b1b27ec2198a1e8b1713c471c456d974e3b8a2b3c5e315f913ae17484ea8ac74374634837a8ac32ee41e6933f11c9156e4ed90e3146913ae1c28f8f1861136e59e83ea898b3c641828cec89330c047b6448590fa00b2240cb5b27360ba45108a351a2e1fcc240839b06260c442d280bb03ba07b44e385e318661bfc24282050d9208fc29682df24750f4e2a0850707a5121683b8a16890311d451087f310fa0d244e381ed1a920e0c1cd8a3509021c6c557871d145e2f9c6d98645145112063f98a210692271c0f68d49073628d43e68753223e28ba23ac42916a5111e3168de8885308bc505884d0a26282c2798057142d07d668b8b810ffe07d2210c82b08332b243d5427b958a1a54905827b04424a521fad1270b6618e21f3d0bb05da18e41e1c5b510410e36877919f070f007c938436d8d9e1b4421043618b22001c2cb434f8966160a166c2cd0786416a1a6c1dd1ad6168c2e4431b942e0b7627c8ce0824f03841a385412472049a16dc9fd1362271c99986bf02210ace17082b3056e0de215fc20f1556324214fc4f3142d09fe36182f505e614ec8aa899884b70bec194918f01c20a6403442539f7226c43ff8817194d0946287805684731ffc8b742258e6a1cdc0ce422384a617da095c0070a96088c490895b131e28945198a2b26fe287432b8619295a16249108b390cb2238c473821705a612fc2048809112636ec55a8693092611c441e87df0eda0154154812b071238aa111c00717ea088c11280070db622fc57994ad141610645144225800e1d642ba82252a7e31848b480bb0f3508be50595031441089600387590aea3062111ca351462472c513421185ea29c20a6c6270c521e22084c4f10dbe230445f8b6b15fe1fc4564923f20523bb4054915514ed002e128835c800f002c02b800681df4f44a3e405f9e5e032a029c1490de5001e00580ef000e0422017caff0fe239042894007805e001c0a680ef00a619f498f805f0e921b1c3648c6b0eb50456725901519021312017c00b00a603bc017854b0229060e33194e682c70bc47794115a45a045427886df118222fc4658aff101229845648777166e0894054915505e20f0470994b922920cec10b8215148a03e43d8822f08510456482893f12e627ac90d89e30dbe05e446088bf119247745918ac90ef210d487a80a91b1204541e48a451eb229d208ac4f1120a24fc4b989eb13c61b7c46088bf1196301457f8a610eee058c6664053829a001c07780530cfa121498f848080a7014c00580ef022a0c5c32a86db11822bfc59b818309e222fc564915511961ddc12d418389e21b6c45f8ac922aa29844638a99119223044b989e30152405440d8183016e0bd46d3411580161b6c4638a990caa24344bd894713be28042d285d708a61262029c053022a002c0778007029a203401783e30db6232c3bb88c717b60c5c0bc83bf297208e41084115829a001c077880d00160452029c00b01de001c0a6880d0902121c017805302f2045436d8317118e232c3bb8bdb0446096e11c83c1297108e636d88bf159202a44608aff166e298446481831dc612642ea903284472034108c9e713c647344ee418387820f241a6411593be0f0437188bf14c23b8c10b82dc80a7096c90d87f50022004c17884f1003a2044018885d0db6230445f88cb15fe29845648777229231f4709833b0152455410b80f90932014c1c340ef800e00bc0a6800b01de045416d867d090a2adc98b93750ae235c40a1814b00d2060c45c4115844608449838c5307c2045426d41838b6e321a077c007029a08e407786c70d921cf40c1848527ca1852077c0ef000e05340c1867d090a355455b931718d615c4367814b1909060e11c83e1030508e600382390d8e1b24365827f0cfa3a24528801f190e51a213fc0ef029a001c23a8183805e060a11cc0ef029a001c3a591930e8d0846111867d04fe1d0a08ac1491fb2045403a86071731045608a856c81df001c077867d0caa08e401786db1182231c45f8a99159208441f0829e84230534111802f0e8e0a7c62981491fb201d42858210853f405457f8b3709e2004400a80131eca02a48aa885d0b4a519440d4211a8420844a9840ef829a001c07782238d921b2c11194210e6639d2077c14d09b6001c11c86db11822bfc4658777117e0c5c3a5874301de09fe2428ab7262e09fa077c14d244a0efc59b8ac909e220343818353005e2aec14f9339002200542d28eed0152455442e8cf722920ba43c38f8907ee03bc1d2871f04e629fa13fd37528421c441308610847300bc0a6800b0472) (ReplayFast.packedGroup 6 0x428c20381370f66209c3b290bb0871214e1f083df0205213e02b8847940a27bc41fc58b1a05204678d874509a64aec1b0480f999228ba06bc0d700e920361748d24900f473c54980748fef2ee44e38c8f13d91fd65c0884d0b1632aca2147eb958a28023efc26929c91f5e84a87048fa316bc7af45cd887a28ec03a450b936239444d74509853207f203cc5cd122901de285850900eb01d403c807702051f1e2a4853289431284306413d827a15ba3d8c58b04f61e6e1748f1d17711dce4ea89ab145a1dbe0d588ee8eb713cc6ed473f8e4e1cf656f8ee88007079c0018c17062205844ae473b903a2342351d23b2a7917fe01a80372421177e36586fc8b0b139483f452189f22c6a262cf3f137511263ff87bb0b4a421215dc7f7140909ee6ec89e282a34c7c3a284d30e8d03be5f3852124c5039603e8151272d013e1d582fb0bfe013c00b801901ca141c06c832911be1bd4033843d0a5d039607783bf0bfe041c3a9874d0bbe039212dc433134107865ab8516820f013c00c80170bfe1d3402b85030e7a2a4c8de93cb03c233ca077c04f002e0bec1d58b3b015630d446f408593520b74507404f8bfe1d4c3a685df05f60eac0278085065232a45a783bf00ae03962c580e519c226c2072c0e513fe2814729865f0025039601d89a7134a26ac5b285a50166197c19a8012810b17fc027805701ca243c30b87530e9a177c17d83ab060e0d1437480ef065a51f405d8ca900ca05540318b4f0d460efc36984ef0b0a4e2447288e710fa21343d4882f170236ec60f8b9b010a4654a218b651dda197c13d40ef85f60eac14c877503fa39141bf85ef089a006c0e7819300ca38a41f5861500fe1222027c0ef01ca243c262804f0bfe243c30b87530e9a177c12d864f09624a6c295844909de3ff478c8305020e2a5a12dca530c860384900404f8bfe1d4c02785df05f60eac37a86f1064e096c02581cb0eea190c13682bb048913162ff80ef01ca243c3a682fb075639141bf8193098a0ca412d9119094e140c2b48ea507d5193628e89fc898b0bec1bf81930dea0a3c28285032232410c299428f8a5614b4258868081df039448785ff05f60eac0338063051e096c22686f50dd2140c94d91b30da503962ff87530e9a177c17d83ab0e7a2bdc0728be705ca0984220864d01de28bc4fe86190a3903be262844f152d039607781cb05161bcc07288de8bff0eac38e873b0bfe1cf62ba80568e770eac38d871d09660bec00b86f31cee01a486880ab24691bce031817311bd17fe1d5871b0e3a12cc17d8af7051e2f9c03480ef02e6072c46f45df85f60eac1a39145064e0ca402b80db01a2113414580690bbe1c6c259871c8bbf0bec1d583470652036c8a2805701a2113419381cb05161d342ff807b04da294c2ef85b700d201f43a9847d1a5117fe17d814f167a0fac5a745df80f201dc03a8010889b0bec1d592611c89112617d83ab068a49bca0b832904b60364070864321a2053c03d819304da391220cc9dd1ab22682168c9f30c3227d2115ce591401064645f8a61041e231c54c85d90d820cf419c81850b5e177c8298ac90f9e36a407a80f9133229c483a8ff682230a54171410382064a640089307000e260436f88bf08322a12081c0111a1a4c1a018c20f0e4a040c47286c1237100563b985de80273d147744011950a004c0088015006200740888b47253104460098011002a00c400e84e5000e260467f87aa806300c4542403b81ea47c47c640319eca00c488981111b4a4a62018c111253200c400a8013002200ec2a081910ea630745dc82d10bc60d2437f86c904550b460088013002a00c4088929900763fbc0c591851f1106460088013002a00c42a0803b0b4a113c16886c9197e3fbc0c581911f110b460188541089e044494c83cd15422f3c7f78f89041e31c454d90fa82233d9400389810022004c00a80310daa113c27c87510b4a04444348aa10246444c7c48c4705d2312a088c01100260054018844f000e260427c803b043e04446389113110e062c41082e91f1100c600a80130022204401888bd10ea10cc16885e300ae3fbc2d2898109e617fc5f98ddd0a26461c31086350376212417a8acb103a31c422684491dee15322ffc0150026004443a82d10b4a178c7f788bd086622ec22785ff10ce089c32c8f8885a3004c00a8011117a21d421982d10ea24a64379870b89e6344c5dc42d1802a004c0088875117a0b4402b89810b4a00ec3858f89068a0ad40ee8ac70f551c2e02b8981002a004c0088875117a10cc2d284f305d2423a168c0150026004416886f380ae218a168c0150026004443a8fef117a10cc27982d10caa144c4248acb1a451ac61c28d148d5b018c13092268b6713ec2d988208d4f1a9c37e44bd8d5a23945c084bd28151ab65dc8a348d570d2489186a797621bfa25ec6bf146a2ee4474877911ca345c0d28541079a27ec2278c71019e27140768349097a441409044bd89f6345c3ff8993124a037c4ec8d950cda12f2352c0f91492177c2ee86631eed0b469d882d1252d1a8e367918b12ca1a041bf8b3d0c0239c231cc9b11ab227b22f8c46d0cd217ca1fac01f02ea16dc25784151d4201a21f3c97f000e265a185cb2315fe13cc38487050a260a140b0849d0f0a1dac02a87a3105222742f8863901960c2c1f383f51041)) (q (ReplayFast.packedGroup 6 0x3c64246c8210f721eec3d387fd10ae21b444b886517364c54a27888b0bea00d4748835717d90bfe3a2819b0e850a9e08183610cf62ac20d0c75302da0684344809301ca192431e801f153e185c9d8867b02062f9c915875305d20bfc1538a01115626e2153c7210bee0a9c78d83e109190a9e0cd82a709191a267438aa2891b3c6441087fd10ae413c62042ff97ce0efc49183c1207a0a9e0b4872906f6075c13641a181ca18f40b680930c922f9c53f86170b1606849158b6905d20f3478c8f2923ee423c21994f0849f27b417589da839f066c3a241a19442282c5538a2881271d4c072864917ce29fc31e801f153e191c30b804f1c222f340d0872102a217dc049848d05fa0bfc03a8f1905ce1b143de8805161a1f841278ccd0a6e108c222836c834306840e782e727a2077415382f113d90a9e78c8b69054e171c6ee88790866298462041a1853e2da427981a113490a7e14f8a0a839f3c6408b4093a7a21bcc0e7809282db039454f81730c922f9c53f801f0c2e1b2c36a858b046a1d4c34486bb0caa03943248be714fe18f436a8a9f02d2007c30b816d0b163c6401d8e690f761ef408e88e50fc21cb41eb92128d1303943248be714fe162c31e86d51e321b2c54f817302d2007c323861709d208d4344803b0fef047473482b88d13162c78c86d525ce45e47348eb705733c2c5dc4235809e23fc0748ce904f62fcc20c416d8b161b54365816d06f60dfc1df8249046a22d44ed42359e321b545dc88e511c61eec44982e913a63c0c2fa416d9e3239a408bc7bb0d8a239440287f681d30d1419440e592f21b54365897b0ea61c6438d817510aa019c55480e90af215f4255858b0d660ae44c8804f155a0d14380811d01ca05b40d9807d022e1a246b5832a823b27b45108a0b05e246ba072c6d50d961b2402787530baa195439688e5170221341a2804f0e3215f42bc858b15521c6c0ba8539181614dc07684451e12039405d8cab13dd039615c832b1ad607dc11a868900ea047407249918ea605d4556803b076921563a987190e3605d4034829310a91126734844890ab1d4c42a49798ea61c6438d817512f125ee3a987190e3605d4363897992f22f1c03449798ea605d4033857d09562ab401d8e11076925d64ce8d59139125c617d83ab12160dfc0558165089925b64e5907d1399257e4df8621137925762d888210382177212dc25b1345245e17e8916869f1c741a7871a92af325c62f4955a2c6153a4a9ca8b1375251e4cf89b5221e277249fc19b06c124e638c8f470e3524ce17e82ff00e924c6003858281ab035403a48118e9a2042269c4d306c124be1df8e7e925b33f46c6491785f60bfc90e841500e923fe1a3928291f730ac59e81d711eb0c0c03a48efa0be28d245ec6750cee040a45dc7891f5a43f245cc66129621a4a39fc9ab01ea1cfa45aca211156271a215c761085629d2455c2e91a6a2ef4545489f85f60dfa240c8d708eb120423a489d8692012c120487385e233ea3adc2e90eb5219e366860f099a184a253c60f0c2a129c244484f9d462ee2425c7430e8a38240cd8102907712bc297482d81ba05d4296482ba4b61d4c2be913888bb28bc4fe845d12c2282a22ec9fd145e13941a4854110961bfc510883b0b4a113c211845d105a20ac5b58ac91a4e39ac50b484b8a8227f42278a2f09ca1b1c364883b084611744158acb15923a3c7358a29142e15d482380dd14a6211e493948890774a6c4288a168bff16942168435004e345c2798b7f0cbe2e1c3dd94290e46070447188e7103e224c6dd90a30a9a40ec05284bf0eca1f6441c84730c322ce455a8bed157912e6437886d109a2c8c040892d0e110fbe4fb89fb179227ca01dc0570b0200ec3a68753009e0fbc4ea89db09723eec39144b991d21de46cf43ef87de015c2c0803b0e9a1d4c1a988470bd6162c4338943121227c444f89fc88730dfc1bc819307d50fbe02b858100761d343a983ef140a282c5dc88e90ef23dba1f7c057007616043a6858b07de24444bf8a17079a4d3457f8ccd1772239447487ff17021de429b8f850b3212ec6ca43ef80ae00ec2c087530e9a0fbc43688e317723ffa1f7c35300ae162c57f93931f8a333459b881f05d22084851854d080e1254087886f0ffe2e0461f85ff0a6e04dc21c844b1075043e8a18599026e12e441d403b90e60fbc2f1889d00ae1604027810f133a00ec4ed85451be5043e02b83530db20ba4425810f134a24cc427889f85d22ee438591170ac223944718ef9085a03e45c08b9e913b21cc02b8581009e0fbc2c583531a0a1b5444e89fd19d6288244ec875110b27c46758a0c90eb2ee447288e311d223ac42687f31702207c3bc8777214615341ab8f590b32166c2498f43079a0ba42b08ad318b63f2c77d487380ae160402783ef0b16178c4e688731a0a1b54a2191f1141521ce17489a31b5a213e2a2894c8f1f1f8477443ef909e015c2c0804f0b163404174887312ee250c48489f70f1e27f488b86d513e6218c3fe886d187e16641f7859a90c72bfc42e886319550fbe27184dd0f0e205444388a510c2060c1f78f1f0c5e350a439ca8912c2286a433c2e910d22b74433486992c228ba433c91912a6288c4c38a290f1f0ba45dc878f1df1218e30b8dab005d21863fe88571d624b3a42ecb6b15fe3ec221cc81f1042) (ReplayFast.packedGroup 6 0x54ca083c1070aea00ac22d8541077645a40718575002e0c0a071c0e321d64c9a1ddc45b0a821064015842321060eea22dc4190aea140c015852b084652b44728d1721064bda20cc1070aea140c00389db083214ac82392c1201e288420d8565138d106e015845c8833001c2a089b1268627f21f8ca23145227d47a8830521120fc2181c503000e052c1818a9322023a942cb91911fad0d2e4d4892d276d09ee1f0810284df167c6c58c2484530dfc59e826c841b00ac4ea89c114460ba4459820f26be16b43fe8887145e2a2c2ec874d1a8906864fa8dbd137d00c64d989db1f760f34018416d995e26c208bc6f922ea1bf2074c39b12d1039633e867f0205024e4ea896d13a101868388a0280b311b492b4045889e4394605402b80b200ac2f1804d04f6011202cc06101ca00ac2f18a0113de27fc4dc85a5089e31c40d0888c808b01143a99273008a013c030802b0bc628044f789b91346277c2d2848a808b0184114802b0bc6024c02c80e913de26e44d189cd213209bc2d2804505d21f2202cc02b0126169473482290bc601644db91151335016604985a51cd208a41078059134203d47cc833c80b3024c2d28e69022e01644ce411781261694734822903da045c77e899e822f083c02287c8812700ac2f189d1137a27cc8b689a680c300ac2f1809302da045c36a82290056178c3a98151054e0bfc32a80610866144c4248acb1b6905b6114802b0bc627cc4db85a502da4a7c4ee41e5878221ca0b6c02b0bc6024e32c8092822f00ac0b689fd0bc608a43a981e50cb2045a0f2c9f30b4a26dc48489dd17b223944748b811a2e1eec3bc820d05f20bdc75a416d84520394049804f03ca285c0b6947683cb024c1a5804f045210640f289ec8833143c606884915e62b245ec92128697013c01585e31442278c02e8e5e84530394114858a857327c427989ee856f28342798a008567268c27989a4845300ac2f1804d045209ee0c58092845300ac2f180e50d861afc27c89f1137601644d2422789f2285a101cc0b136d071e4008a990f9e1ff45b585a5041e31c40f6822908b62b9a08bc9f3139626dc4fe82e903da083c1e6903511561ff430b87f1184e1c6a049c0e50056178c04980e91cd2045c4f989f1188213e42d28f98822f024c07480e50056178c08b89e3141a397c40181a18fc21eaa08bc02b0bc6039404980e9022e113c2d28c71137626cc27c8eae822f221c3f8811709f2273c26289e0822f2a642d28e690f71024e01580e50bc6162c0498a0113de26e4a21820f089e080c42d40938ea600ac072858b012604142f18117128624244f989cb136e25dc17482270b4a2cc421a81ed1c5a3e1c18a886301821f2c45d41178056178c08b8915129e260c4e88e03137a4adc227885710b6217c5a48aff0fe22f6c54c8805019241ec71692151cf5045e072858b151101864f189f300c2397a072c75314d6015a049c02b0bc60d2c3a980e50dfa1b5416d809301d24f82049c58b0126045c1a9887513de268c4dc916d139903960728544822f106413d8e69022e26744d1899f0d62266a08bce6904f6169402c84611369039601585e301d203944f889bb18ba2692072c0e5022e047627c82b2822f13e42308efd046903a63a9882b155d039613d84f91419024e50689f11376273c4d2890313fd00ae08e8753022e03a4072809324da44e431e8617034217dc0e389db144228a44f6802b138d071e734875302a20a9c17f86551e321ee4410903d15321ff41e08e7b18823b2420d41a18ea6024c93680e901ca18f408e8721227252d473481a10572015c2c541a18342169c0e389e4849b238c5dc416d878e278208ec0e90ea6024c9368d91022f03a4072875301261c746fb926d227218f430b86c90daa045c29685310a820b6c2118bf91771045e7348f190daa015c2c5811681d3039431e8753012644e407486d524da39a4324871d1bee05b478c80570b1604720b6c6c90a5a14c437785410096410c00d893c81d31d4c07280930e3a37dc93691390c8e05b4277824d0ea6024c89c926d1a0a03a402b8638817302e403a416d81ca1d4c049913901d2175431e8d0524da39a478c82b30f761b1447288051f723d8c9db40e98ea63414049926d2272039438e8df70706191c31e8617000e054415380e905fe195434f804b1e32093427782b3078205b2159c9c913c63abc4ee424d8a62410c8d98dfe82db39a40b642359ab226720b6c7bb0d8a21cc40588950f5a1fe4402888b040a00dc1af835d17364edc7488241037e17cc12681dd08de11ac7028ddf12dd03a639085f7000e1d4c0a882a705fe195478c8e690919024e07286490ea62f9c0b6869f01261b543a2874305fe0adc1b082e100760542049c0e5153e05cc3248be714fe18f400f8235007603a40498d050c7103a601d858b0d9603a478c87f6823b1eec4728bb9023908d6072863d0c9229fc5f3858b02da2a7c0b9801f0c2e0acc04986cb04690ace1598f190b161a2433d89da8d133c642c58821110e371c33dc82110ae4adc3dc8a8f0cf642643f5467b8f722a3c84784331a6a26da159c2e7056639a20d0cfbf13a105b6072864917ce29fc0b680930342341401d867b0c73162c4ba87b10c7119ee072863d0c9229fc5f381a1007605b404987531cd2341430b87210d1217dc15382ff0caa))) (q (q (ReplayFast.packedGroup 6 0x21342ff85129017278c02b89e113be277421984f30a26212456492129003150437f47c98692279c3e4880b0daa1d3418589dd13be31244f147c993d61f2446b8cd48f9320043e4480b93da20044f0802b285a23945c087ab13b9200600380570fee24ac2a085752536249ca4847f787e2015a3f5c6c10ba60cf23e4cb8113ba1eac4f0451183ce144485d47b19e3228fa3d6d42b2939144635f86c30a2110ae7db85c70b8a079c215407185aa30e48a780710f22111c6f547738e9a39fa3a9c0d90da51cfe2d28044842750a4109446d804611b2352c0fb0d490fa627d83e88e5b1c849c4470197923e9a37ec5a511711bce01588108daf169489246bb800e5222351c5030d450c6e6d2831a8be30eec8a0459f8b5a17c22aec1452039141e03b9366817b140c05e40e781ce167a071c2fd01c5039e2ae807681b31414073407581b201d209fc13f00e905160a2807481a7034c03a40d181a201d20a5c14b00e902b6056807481cf141c03a40ab815601d204ac09500e9006600c80e682a700640a9414f8032053a07fc01901fd005e00b814e8d632a745e846af89f249143714689803a1dca33fc3c90f2919ee00e89aa8cd72dcc4dd4669879a28d232cc18d02ed193660589f0816302c407f464b81ba150408f46478a72302c07a89a08c7318e48f38c0a8c7333844d045df81761fd45df45cd971627722cbccb11d3e01d226bc31b1361131626a870509ae40da260c01d0e7e284222ecaf3285911369da93ea8473001c36b4219860223d2106c17317ce15d406c828b0899064646388bf03222a645308ac9245e31c407d86bf0d8243cc7e08e6d0f29007600e82191409049e42b87aa815f195473f401d8a82049c4ea801d041a284428180bd047202bc50d83bb0b4a349c529887d22de28b211cc541024e27541068a11000e48c422e8a2d0eae08e4380820f0692270222ec541041a284428180bd000e007482380b50aea294c0698e55108d0836106812713aa15044fb87ab10ae2e0459188e5177228bc4a6874d2235083609389d50a8227dc1068a2f0daa179c891874d0b2e28b21e9c5650e11083609383cd13aa0ba427c872711c63bbc50d40bd81ba15dc296401d8a821314516812713aa13044e082e9003a02f42f38700817b1d3422e401d898a28b4260812713aa150405e87fd0fe2007205ec9c1041e0ba487d9035246202f43a68d1c803b049c4ea84c113820ba42a0801d0a5e02ec18a81ed143500762a084c5145a4a6c09389d509820f4c17484ef0d921414106801d0b3e14cc05d80dd06260e0ca93459f8a0a15f45f38645267a097c4338488898b049c4ea89f7098a001c50885979776159646b8b810f55131626089c1024e27548f18a2e8983049c4ea854113ee130429780bb143615942628a2c8acb113c94d8a1109f2440a262c1270c9513061a4812713aa0ba42a084ef0d92140c37e8a111436169426284c1145913163a68a2f246202ca260c12713aa286c2d28dd6824f150406f84bd0982049c29786d10a0a038c00e4127897a130406f83470a82108c26286d10d960bf42ef919f15fa01d42578127065e0e0c38a83f5145a288c6318a1a824f07ec11d812700d1131606f83470a82020c87780e303f601d420b843b105a01a2260c541002e006428383d3233e12bc2e644bd809a062a246c92712a2410c306448b85d216947b344818fd23e4a11cc23921f510e603d843888db153c2a68159080629a2230cd1b17b1117651792312712346c545445b88820eb443f8be70e31110638e857f1ced0ee617481ed19ee343a185c5410df90b6e1cd82e91ae50b6657f830b195509fe5c9831083ab208c41487d514e2015455e85012035041e003805713fa041c36581d5009a0b6c121c1270a82037c6f841d5816a001c51a8a291442023416c8db4820f001c4fe8a290b5a02d451a8a210d5e001c4fe8057053a26c40468c5d138d02360038057020e15041dc89b1000e28a405a8a350a960f9c1558f190119041e05a800700ae12f408383f103aa199c20c41d580ae0fc400382ab1e32152c1f38a291362023660480f5145219a4335892911ae1ffc5c0827f29e21eec546833d216613f40464107800e02d402b83bb097a3c0c08383b909020752083c007020e1064514410780ae001c78182ab016a12f410f93310a96199c33586690c420f9c4b1824303aa26c41e588dd03560ba41cd806d0eee041c3f683fd03de0b5a1dcc00729e20aac78c86670cda113c4c3891908823b4c1e682e9274e0ee496744418cce015c1f884199b4a26a21f8c3450a060a742a080df233e1b2c9bd909106550eee00380b509810c961e68d78863f1d5c550424393b628d41cd825283ab276c2da8a4a820f292c1cd8d6c816b02d402b40e3868a28e205ac02b000e140c2ba8107016a4a6c8b4854128121194071871f0c2e0754514864d145d075618294ad11c623a44498779229a1bb2071c0b52536150402585750a06041c8b4940916ba1b9c37a86f10056001c389832501c64f2ca57831f08f61b4c03a81d5048631cc22088e10cca2a5a071c5750a06502480780e31c3a440490c432582e20a5c19283b4816b041c5ae9329208e1b9c2ba92c10a0600ac4939011016a15a2083c107000e00ac1f84107820e00ac50d8007145e52b418288e51a2e36d44fb43038a06) (ReplayFast.packedGroup 6 0x3d40d5893b13da0efc111864112b2098453782191279088e51a8a211252258c51485b5044503a6003848b05be00ac51a85e31002012c12c824701d2276a49ec14b21b924be10c837e8a0f01dc2838cf30add24b626e8598925740441b0856885ef16ac17b8cf692471374481c65b163d10f64fe8a331aa228ba1fac52d0a5e0fd421e48f7aa6e1c62116c7890efe08b209ec07702ea05c409e8487017123d6069852e915722ac4f648e1803616e426648d380ee052c2b795290855029e05383a290d3086436940a7814e235a245c9fd138e122c62e89b08917271c43484bd13b6122c0158a3505b62882245c869097a276c4e3854113fa28bc16a8a21041e122c2d284ef00891416282852d0a56037445dca5314b921a6505810513fa21a445cc9fd116b00ac51a868b1416265c494896300ae285c3d582d910ad122e10781ed09163cd2074c1dd01d122ce5d48a2e9157361c4ed487381a614b2414c28d0c211f9e0c980168b2f0bec2cb826914f21f7a266c60f0c261334244434b9d464e1215dc34b145228bc51a82bb11b236ec70d89fc857728a451782bb069728a404280b50b5a0d2a347c6190dad0d2e4fe82271b310aee3b88a34834340cc8408856810b20a432b81a1010a4cc20d0c8292662068436a834b0fce1d3437c854110e50686414865726621b541a588ab197a1a3c4d482bb10020d240d042bb9052195c4fa82bb105122ae41493310cae1b541a588ab13520d1c40082bb13e922ae08288292662195c042c00701091a3e4e98bbb11b623743bc8777073606ac34783fc8c53284416e867a8be3336c33d434b860a18a432a86d50be21d3417f8cf106c21dcc1df80b5263e013c65e88830cae283c174834b11562a2c4df8aa110e522ae2f886550c521dcc36a874d05fe33c41b0931f009e32f405a83bf1106195c50784f910061f8460589f4910719ec4418a10915319ec50889d5110725246c6487390e60aee4b082ba84870d1c12141a1937e0b545dd839b11b223746dd877707fa06a40d181a08be320a42f8933710e61f9c32b8a0f10eb159438248738cae27d2414c67b13ee0c145178007105228423f3ca2d0cae289a314d331145d189e26586148c432ae423945ed885a17222f0c0d5017110ae2158b3d0ad615bc26581028857052454a442191ee2d12085c50328f6042c23f863f0ae615bc3af814a8823272c4ce8c5d136500c63908030871f284433d88d313a906864df82d513ea068441886610cc618c43198b7a855f05c41be42a58cc649aa063c9a5018e27fa13dc67904f63c6a111c39b0b4e06ac5208a4b11ae236446e887d0fe6431c44b87770b8a42c40f38ca71f260ff43f287e7054a1f54538842b08060e3c11142ab93e626dc86b89ca83bf13e48e9408d811a220a0a6c39f165102360ef87030b6a023449b86db117e2bcc711870303be16d445f8af323063c644638a99108e2304591814d23ca18820efc703000e164404689371e322f5c0a6815f0db507062ee82af0bad033e1e68de4811b3c64381844f0382164400385b503be239468b8c7112be369404688731b6a033a0efc703000e2ee42da41c18e06113c78c8e971cd6023c42d8b8110ea2a644728c711772257c09185b482bf230445f88c916462b243bc8709050a207c27c85391b9a166c1ab88210a9e05f4050878506aa4a9a0a6c6350c4e2862047c4f9011e14da067c6d9020a260c48a894f1d2e1a2c38181c1029a0d2465f80cf0ea222a402b85b50b2210845dc414d92be083c38189370382260c48a894f14320aac3f8815f06920d1c9ac895f10ea380c4798313228e22cc0ef80bb0b6a13bc0038591056e3dac0a6852f0a5a05541ee415f8e0624dc0678057056e057a155c703126e0aac4718703126e070450c8e97116a32fc3a88c3d0b690aae44387fd1e323a5c1a48347195a21d432a82ab21f61d44497415f91063c6422784111e32178445480cf068e057a2f0c105130624544a78e970d161c0c287805705b216420e0cf191432189c3148983129e1c0c2a088a900ae220c278844f0b224adc4558b4910ae216c04d8aff103e2a64666854d08da17b40e085e0916b1c0c49b80cf00ae0adc78c895f041e0114441415f9c062082067c8b50daa0aac38185b5143218a448a894f17a223944748d170ef20f34441844f019e2d8407d821702be526a45ace970e060c2c40087510bc6451c2da43c385e60f0a310c621143218dc5bd46218c5218845ba48ab8b16423c3de84330fc24ada454ca030c422802441c9f50c4227ca43ac98913a121ce4d48621134d1fee1789158893716642cd849b0ff5218e04e904c90ab1b6c5928e6e908f19b4574482b8b2601d2408c54123f91f266af888288430b64471411d9b161eaa023c4211022001c4f0804702460472023c4211022278c4f387c9133e011c3a689eb0746236c3bc880b99922772023c8110daa10844ee87c9000e27849e784f9089e14ec42d8a99008e19543a1874502a224fa210c9b510221b5440589e3084200ac3a889eb105615045e782db139120ae408800713c227744cf88298356179e66e87aa884326d4408800713c21b5440589e713ba179c210874d13d6521425e894688431be42a08421133d0e1e2208387226920464ee89ed13c616944828973089e40fca7b88a913d917fe2798b4511ca)) (q (ReplayFast.packedGroup 6 0x29c365923b28be11fc493860929c201a418e80dd219e011c0fa8bd91396101622688e4834f110c21480570d921b1c0d384752476122c49585690c1a1a8c202898c89171b1c221842908ea4b2c02b923b0daa029c0d3804707ae088c3648f97124e5384707831d01ba1b9c37586b30c2e07341c58e5088eb1b2c36486c70c8223c43078f9705121ae437286b6834f015c36586c90d8e069c7ae88b12596050c2b7842b02e25382221c2230daa029c22189fb202e289c9b78c4d0bb60cdc2c444679b4a2682226cd1717021edc6da89a68887023436a84339bc2029a214c2230daa029c21483ee82db36940b644298daa029c9c4841b91ca23a45c08779198a1edc33d422380ae1b24363802b016a15d411186e72536249c35d856f0c8a0a3a202c01b20850fc643e8ae687cf3ef417043e5930a129447042e18d720f9417043dd9cfe0e040ca84d2876f0eac86f834e86af0bc44f443178b4a3c4a187c6150996129a181c08d17ed00e6a1c88c0806f0d741b1815b1ff500d6181894b09f200dc01a80390a7e216c54c8b83129d0c0e003896323e200d401c853c85830bcc16042e5988e269a12dc3e106f209841bd813b1c8e05142db83ff0576001c0bc8a530c1a1c6c32a872f05ca0c0c5f386d30db6230440f84ef06f604a412d854f13fd096e72386d30db622fc56488c115fe13bc1bc826106f604a4289851701760c3c4858317256e10cc12d8d8d13e10c5e05d937b03f90c3e36d88c115fe144c01388bf159229844638a99103e0c5c8518087139e392c7e282e901521d9433f8da6860704eca9342e587c20dec1bc82bb1c8e05142db813b14a6183438d874d0ce6098438f8a2b17ce2a9215dc26904c2051409d847d00d10a7e5c08e6a842328440158a1283eb011c52788e511c61ffc6c4844c823b20f423940cf918a399c30740898a6e215c5c08b2310de33141d189f2810f04741f38da512ce021c04485e712ed0226108898f03ea25ac4bf87f712de0f9c04489930736021c06740898422263c08e83e70056262c0448356823b25dc08e8356844f04fc034408990e236ec044408b810607dc06c40898112022c739421191860d5a0fac35710de1f347ad410b8e121c141cf86350f19041e43c88d10b8e1c1c0ee838325e9029e510810b020e0aec0fa848b043e169405389fd0422016c281929b124e15a42b794911d4e050c55b88bb029508462278a2f09ca258c4cb8a17044e0a7c3d58d97034606ac42d86630cc2402a053c107145e1694085850f1252258c51a862b05ca285c11388ef014e1f5c6ed8bfb080625f40dd821110450b960838a2f146a18ac2d2810b03ea016c281852b08461714440883317de27f2085c467020f041c02b84d7020a22e4083c48b03ea00ac51a810b1452041c1a486a70d921b2c4fe844f04b2276c1cd82e500b614ac2118c6314410b960478a1684b30d2406f90ef233e0fc4129c52f105a0f72083c10b0916094c1a2810709ad094e0fa810b09ae016c181410b8216135c08582530056285c24581f5146a0d2435386c90a5a14bc25789fd0b0e113c416808f0282276a129c02b146a02ec26b80df0c36276a085c48b03ea016c281852d0176042c4f6949108fe121c05e89b1035613ac4ed80e100d207a61a285b4817b00ac1f880bd01a60edc5b1806905be536a085c1f500b6140c296848b0056042c4d88349017a1a9c5b186c70d961d7c0f4891b01a60044134814926820e02085c05b03ea140c29680bb091600ac51a82530d8e320c3d387f121c6276c07082e5021649ec88392ca84a7122c0fa81050176016c0158a350ace25644ed900f100e0e6c2b7855b090e1fc44348815196e370a111c45b16b907d6129854103ea088c4ed41f584a615044d881ab13fa07d40158259053f285c3d58d8b1165096612981f500560aec1c386f10dce150402585030b26013c51085a500b627b4245834513620ad42218c7d03ba02ec3fe916716d6390a0fac2530a8226c40d589fd1252265c12c8a2f03ea21bc4594259946a122c2f182530a82012c1a2825913fa26c40d585e7142e140c02d8107199e27b493c810b1d4a2d42129c29f04a610a4437429f8a8a10a446b91890836122a129c9fd04a6041466288b50cf5094e4fe89b100ae122c4ed83451416285c14f880f0056288460685a5109a2e4446b94fc844726c44fe822310d6204c3f787a504a606ac4798a35005622ca129c9b1060e122c10f8963132e06ac6418c451fc20c3c12983fd07920f2c03687ed19920b5a122c4870431088e56487b681d3256c4908a46818710147d4405b800e2884245805b145e015c2818575146a18ac06183f10a82276c074887d005a108c2a3852e81d3001c510805b145e122c02b80c307e2276c2ba90db1469030e003805b00ae15d491d854b07ce288451789b1146a06ac31582730916087c4b180f5199e27b417289db14961324885893b11ae236406184dd09c60f2c43e87ff1b76447202dc057000e28842d2848b24760b7c2b98503005628d42f189fd01d21b1c36582230b6a276c02d854108ea235c60488ab14523d7413086550bde2c3c1fa888701761fc42ad405b9362012c07a8245040a016c61945b58bc60fc402582588447122c1a28d8e81d3001c245923b0a0600ac51a868b043e152c1f380e906920d144d889db199e) (ReplayFast.packedGroup 6 0x9849fb829b226d1576003855d0d6a023430246b58cd22d0c51a46058aba2c445dc8c7a8abb28cc518893726fe34dc7284239811a1c1209eca3314b62882029c0530aba08e2029c149027a2fa42ba821926f24374003855d0eaa014c13084390526007c0cb85030ae2256436980b90c0a034c8a086b502da10f22aec149027a2fa42ba9379000e086486e805304c210e41c181970a0602f405389590172034c63681a4827b014c10c85030336066486c813d2021014e10c814900fa140c029819b070215740ec86d5017a1b4a36ac503043201f4029819b02920e042ae81d904721b4a09ec14906f6437423f8fd9027a01a2136c01b00f6140c91d826d202214c489b847b24b631a22e7c6632169145610280b7012a09a497f44c180ee052c2b7442b8a0610aa1c6c1a90346435414842539c961aec5c24223917e2b244638a9903eb42b429d41418daa029c05e82230282285433484f91e01050636a80a7177223944718b81164605040fa825317760d063d589ca84a707d405e8bbb139d07d60fa8541044602f436586c904a5050636a80a71772238c59188e5109a07d405e90051bc21c245dd8383073a0e7c1a089cf13fe0d1c82e814086831b5405e88e316461c241c180470b16207c472884d03ea0414365854f0a9a04a424b837b167a0fac0bc8341026e1ecc3da87a10886032c0138514868302f42c588e305ea03e41a0882083eb07d436a80bd014e269427c83cd28ee119a129d0f101be094c44d434189f21b54053834110ae238c2e7853e868313e436a80a70d962c8c40f87090a9e0e0c094916506f623941df87ff17020d0202ac81f16461dc438287090a9e1534319863102b6102425f80550239088e11182f1008e013c17486d5014e00ac7dd872311ca2e043618d2a844700ac36a80bd014e1b6439688e51702088c2c587bb071a14e4540823f01ea26741e685b10f4d08fe36c80a70e5a23945c0858b0a722a043dd88e90ef20074a218cc51396169411f438d8056013c36a80a7017a1754260872d11d21de44728b81109a16c42d785a5140224544b08f8d204e333407c8794844700ac36a80a70e5a088c4728b8100561ffc0278047071a097468b86d5014e197c8358466871b1b2c3648541068e226c87887150719088e01586d5014e0f3436a80bd014e1cb4472878b11d61ddc5c086d5014e1b64695822315021582111c7bb0ffe1fcc1118b810ffe16c42d7854501f20d061a0853e844747fc287833b01f21e7462d872b019a088c18a48b3881e22c62da87b484472a2c111478b8e5a23a43bc88e50ffe22ac27c84fb12222844496878a8e570e6439548ab89f2273a085c21f268a197c08548918a8a0a42444c4c9052122064de8e8113a11ede27c884e867b0ba419e89a1134e266c22785a51f850cf617480f5110216943628821100a215c19e87b7041e26da440c9bd22da27ca2ecc5a501650b0647286c11111042e107872311ca2e0468b85d90d7e191a01ac0350581021e043810a81d3021c0744871810e44b2116c0870459126e01a808709350a9601a80870549075601a808703a90166043803500b101c6043803500e11eb604380350f5911b601a808708d9064601a808703210b6601a808705b1082e043820a888f021c223485d806a021c42e4003810e000a430c08710c11a9604380350d4920ce01a808721f903c6043803501e1204e043929487d3021c1f442c7810e0b1a08ac035022906be01a8087035d117e01a845e805f021c01a802e821300d4043810889c300d42704477806a021c23b480f806a32023d3c0871bf91e9601a89408427021c1094795806a3c823c8c0871ed11e3601a8f3a8f17021c6ca40c5806a03123c3c035010e1e1a34cc087006a1a623c4c087006a50523c2c087006a54d23b6c03522550f56043803507a91dae01a80871c091da601a91268ecf00d404392768ecb021c01a8c508e03021c38043a5810e0e923b0c087006a295a3aec035010e2242377c0351ed51bae01a808716f11ba601a808714851b9e04380351ea51b96043803519bd1af604390628d77021c4cc46b7806a3ed2359c0351ee11a8e01a80871f410f66043803507b119fe01a8f1e8ceb00d43b44009806a00222dac0350ecd159e01a87608ab7021c01a8f4c826700d404381328a8f00d43b24545806a29c2275c035010e291226bc035010e1e52264c087006a1e42245c035010e1db223ac035010e1e2a036c035010e01b2221c0870ed510a6043878c80ab021c02a431d810e1e2216fc08714e90a460438784847f00d477c4237810e2652111c0350eb9086e0438a48816f021c05b41f58daa07a66d280a6834f36944ce418b826a011a05ec0570daa1b2c36486c70852110c0d3867508ae07d4033864109d202f449593f70c264cf40238d6b03a20a3414481e9009a04d40c5832d232e08dc03a41e98bc61af4374823e817b10a422181a7117a195411186d5014e1b2c30480bd02920e041bf83bf070647d450f89fb0e46073668c8db4817b110c0d38609124e121c214867503ea019c27486410cee195411180570daa029c364804707ae293c4718b23052214bc0f48135017a51b40e641e980ae1b2c363807503f2076c0f4821a85231b5436586e70dd61bbc35e82df05220a4c193813483eb10a422181a7117a195411180570daa))))) (q (q (q (ReplayFast.packedGroup 6 0x213460689090e0111865dc88e511c623a4426877915a6166c0d582d8885f2e24022442589e62bfc591881f085e144c384842502c20c743428546856726844d189a70566461a161c16b0365024e4e98bb3012507a6471881f11ca213428b81590a9d0696711918309d501be161806f00ae07a4504858d0e1628d2037c06f03490c7e5b784c92945071e230840c80df01bc16188ef0bc6050418f406f897a271410782c3146a287c4ec806f038e27ea3e9d2e7094d069616181a48df31224308466b8b4a20843dc8c930f7a430c44388a5112e10043f18e4b0a8607521a4c88d111e1f843e9877711aa30e433542c3800e011427c88310ea2050443b82c30246287ca05936f0b4a1bec42f8d970692201432a8d4727d50b0e43b8007008a13e4a05885710b62f6c54c8c9b0fe22bfc418875102821be44fd89c526de001c02284f9124a2f344ec85411412422c4ae8e2d0fa20b0c83d87ec90ef27ec003804509f220c42f189c5143e083c39f483193f628b40038851008920361778cf68fdb0304064889084f7050413d47a78282301a3bfd20f0d751a3e2778c108857326457289b6848b140c2ba952702861e4c122842a8cc715fc54f44638afa2f9c2ba925b248e1262220c57d17ce15d412f88e0845b1b34296421188521fb20eac6571d7641c47bd869503aa25f2079cf27008b084450780451422283407989bb010a1a3a108c045142203cc4dd82d503d2084450a874d141a08b41c3845b0882273c0238383209508b60228a1101e626ec16a81e9042228543a684630e361c741a7864502e608b44e7804f1d32011c1a383c1134a3a5482d422d842228540f4874d08c60d3c0aa871b0c2e27fc0228a1101e626ec16a8a0d028224440f6877f072e198c43e87cd0fe641bc7ca880d0459198e1088a1503d21d34231834f028228340228a1101e626ec16a871b0c2e07b43bf839702aa244440b88a7187232646f586630cfd1dfe8638817114e350a231c383008a284407989bb05aa084450a8463139e013c476804688c728341088a150b4a0e0c0228a1101e626ec0f682d505d20afc5b883bf0f150b0638d8e29069d08460228a11141a084423189fe842303cc4dd8a0d008a28445f089cf097a03cc4dd8a0d008a28445f089cf05aa084431589a50efe1954160883113e10b0616a862b028222944578b230eee3b7c383905b008e0e0c1df82fb1c620de474f807505811dfe16a81412522326471a8047115e0e0c17d87771d3e416c1df837b06f2391c05582c184c2237a108c0451422283431580f31376021485c8c98808b03cc4dd8a0d0056285402289cf10ee03cc4dd8045139e28340f6802b142a0ba447987ef14c21e9a022c9f1141a16940f4875101e626ec0a08c5d008a2f3c4d241e98db20b041088a1503d21dfc4e748778b22435a3bfca0d01e60b6c4dd41e9910a27fc07981e9097a2692160c0a701e60b023b7c72723060f44264466b8efe135a079c141110a27fc0798aa1134a27c43b78a11141a19940538a11199221dc3bb886f1a2e28346da866b0caa021450a877308820efc5ea476f828222144ff80f31542269446189cf00561dbc50a40f39186273c44289ff01e600ac2f18751142a029c1cd8bbb11ba1ddc4779401134923be0a08349100103ce5068a1101e628543a680a70cca27c2079ca11141a18ac46189cf1496235c591887d1a2e3de44f88a11141a24442d280f3191a36d40d181a905be0a92461c8c3028222144ff834511de178c3a8880106362692477ca1113e2230c5068665014e1d348888a149187050444289ff13e228347088a110b4a19ac50a8387141e021430c8a548cd728348888a1088c718ac23189f08583197c4dd83cd041e19ac160872491773a3c4f8427b959e09ec3a14045841e317402289a50a82162a03fc36d043101ee03f807b06c122e62868592876705cc1d98328916b1b0c0facacb159207d2441cccf134120de268845690530bec55b918b11bd1e9e1078141151640d41df8907014d11ee23d84728f2b20d4148478b8caa197c3b980a68eab20a4906409181224dda355c1410de61d34015855918520bfa23bc1a9034611da333c0df17ce1c5432440ef81de0362166c067059919261a192b28c0b01d4296426f89ca09ba2aecf55017109ae1358a0c8ab305041b08103277a3c6a294c9d50782220a137c1ab04dd141e368808a88f720dc275426d914e21bc5d48121106104ae06e81768243068c3c3411f939e39144f040bd9252199c48c40538a06001c03d814900a6006c30280bd05f63f5c0cd8be926f215c42ba8573083e1c3c36980df0282069404683031bc228ca05ec60500a6006c0a48503017a1c0c2ba80b520222fa4283847b025609b492d86490e3d02f630280530036052403d8503000e157405e878b0336063c0cc8fd705ce15643aa88e31646047c283852a823f08e40d286ab0a52047c090834900991566029801b0c0a052403d878b03363f5c367855d00fa140c2a085592022148c9b145598c0a014c03e85030ab237e4298826d00c647f23c5c1490c0a157400380bd00a6006c03e85030ae237e420f875305ce1aac003823911a22bcc36a4755800e1b565dc80a68d57029c4ec81a50cd2287c393854111ca14bc3f980bb062a1aac865455d8aba1816029850318a6121c2db90112476) (q (ReplayFast.packedGroup 6 0x4a1435d84ef1019045622d83870575038607080e79c8e3f640ca8167002d0386070865513c2039c50885950e6a04540eb8a14822b011450989110dbe230446388bf16462a6456481150d79039e339858e81c316e400d8e3101c20994073860d099612242528045142a284c36489e10dbe039c460860d1fd6132c4e78fdd22e509964f0858f0e62075e1c3850c81c316e400d830f03ae072c71889e101c2132c306858f0e8a039c3698a530e26497c28640e78c2e27840228a1322b62852070c58f1c6227842dc801b061e075c132810305e206540c781cb0e8a0384306848900ca129407386d324ca549c2778a11070638746ac82cb0b1b269404189ba81cf27840228a13142a1b7c4608feb139e164c2778eef141903860228a130c2e03845fb8a1481c3075c12f85b90da6039c3218a530e2603840bb455b886a00b20c2c1851f1914360bd89ce8a1354645ee413987820e1417488c1117e1fc44048a611f0e31e470a8313001e0d7c0608181027220843d984f50a8d0386340817101c21f7c15d44d99592412422790690a7a198435242bb939e05ec4f0422784ce098415d810308f246b411344ad8f2a11c2250c4ad094111d60fb89ba85430f6c110cb950f5906e690582f3067105ee1e08385008a284c07988cb0eee0fe417588c10fe20c4c0ae8221205a0fdc62d8c2d101224441ae8d07037205ec04c82a10fb604e43d987b50f86110c23a81f309b2240a110c221142112e665989fe85af2784110c04514260e141e082f10d16244436f88c1117e232c3f88a6115921ddc6168e1518b60fdc0db8221001a0b5c3f2880f0c9912662d8854688db10b42e0803519ed10be0228d7d142510ae45f8ac91f82387c8694425941a001c510441f91ae23443ff8af30e4e3ee21f3c0d90c090f76029875f0432052c1c0910104ce040a122c45b0aea091410c88d2876f197427542458aea0914389875e868b178c477432b8d7e168c591881f23b10c8693982e113d238742bf866317ce0a4c1468321065628942d68345074f35fc8bf4345a4e6275c17580071426244c32a852113f10cae3399217244d0c865f3828d0cc615fc93982e10706001c98f83210ce61d54913841f17c90c8651283bf064216b44eb89e905d6001c50989210f76156a190c00709f2284a170d253249d0a9e1f083df020619e431e82e11546132c153861085c318f4363860f054f0d9c38d427ba4da001c1d582fb193e0d3c38b83b727a20d0c3ba4251a0e6281a119c9bb000e271a114c7050e124794142849d10e105fe1fb817f07f907662728ee4839f23243bc88bf15e653a20cdcd930f3e29b20bec1a91ab904461348e471d16238206ac5471071025e04b833a811f033c3068111048d02260428d770471015623289848087023c0218047060e08ca021c04304a2001c314850f04a2001c02284f3011201542124089808603541288353000e0114279808913e618ac21540d58086023c12882fb000e01142798345097217c4662892d2286022448489f308a20e8c3158e07006a236415184d6818b1d440a08151039e0a9a021c251011e048c0038045018a3c6406a8043008d035604684f305e237d41908cf70f7a113c43c88490fc21f8c4f989b727f632ac7f2901b0dc9010e06282510ea2023c003850f02820bec13d8e0901aa0f743a284d3032a3f5c286804281ab09443a8827b011e0bec0918007018a023478c850f008a13cc0a087030e82212c26380d5036a143436981d902fa0f9c32890ed09221f9c1bf83830e1a235c468887d109a2e043fa87bb103a144c95b820305ea3e0c236417d80c60e9c3f3849881ab09443a8827b02821d0442584c7011e0bec0628123000e0354033817d017625949c085090d7105f628787f511ae08e206ac2510ea209ec0a087411096131c0cd808f05f603140468123000e143c38182e121da05f405d80d50fea1b4c46b85bb0e1a053c1c1822882fb07f404782fb011a237c1958383068e1c3446d877919b622da06ac0070a1e02ec05687f5029e235c6378228818b09440478751000e143c0a08bc10ce61d140cd82a70996031430b864116c618fc06a88b9131a177c41440d58b7216dc06a8829263d03165e084c7099605043a886730e8a048c3088d7f05120b82047c251000e0114279808f02fa240495c89d1074618ac70388d711b223443eb8b81018a0a8c45a84bf22aa135a0bec4f31776235c46888db109a2e0440e8779166e145c6668fc51dd2153c2cd8f850b1a05f43dd8b5502b20bb4458408f900a04141288007008a20c41288007008a13cc5dd839b085e023c46b88d111b635744268b81103a1de40d18ccd0a9a153c2cc8e0d007e12fc2c684e716aa21043d78158906324044e587ab12c20b6442b4805a4860944003804509e626741748f05134d1c2e17488210dab215c323442b84a2001c02284f30e0a1f5c46b88d911a2236c204884d1b7620743bc85170a2610ac2a78f590132125404285eb021d10966ad8cc480ab3314437886d109a345c3fa8b23166e1c1402a828512ba1092342d033166e300c2cc458da0662cdc2cc85a51805074e38287091776074c9ac41a58cda06920acc09902b204da128c6d504a201144718b23047217ac3848705050a23a43bc881f09e615342a7849702b616344f98915198a21c22c6c0a711ca) (ReplayFast.packedGroup 6 0x12dc03889ba801f01145098a17000a273c9568a110dba22fc5308911001e185c30c8a0f0106028c4f082fb121e2f9c1308e7512e20efc0fd895281471b74460882111961ddc4648779117e29844048b6b0782385444580a3017e172406180f70d220fea07bc62d0c5e06a41c6844706c606fc2a240bf8dba22fc530888b014603b470a83c111961ddc4648779118220240ee81b701ee0ffc2a28447017e06a48b540f7926601d41968fa5017102fe05184fb101e03ec2b3844709d613749fc400f808a284c50b8005139e4ab450886dd11822084465877711921de445f8a6116d6143c4888b150b8a0774061800f13c20f04445879f0372028c2a287bf104607c495a809d807e10da007c04514261b744648b6703b6242a002c265142a01145098a171222003c2d68005017e284436e86570c3e186430e88c7117e36ec54c8a611aa60ba4852840b241e4ddc72580f70146027461b8ff107960e641f6867f0d2d03de2a287bf052207cc1cc8a9081ab035423840bf82f6278417480f6800b0ba42d68045142605ec4f0891101ee284436e90a50cae147c05f88c1118e138c26e8005013a224c6dd8ff11d76150c1cc84ac81ef01145099255097102fe2d686dd0cae147c46088c709c613744498a991d7617d46a98a73081211c40df80d4801f099450a8045142605ec4f08a171222283c14182a714221b7446088c7117e232c3f88dbb14c21ddc2e7800f077e0f7c1f0872b130212dc1748c3721f6316c10a80bf01ee0fa441040f78b5e17442a2869309c60a4205fc6dd117e028c07b8cf70cfe1744869400f942e01145098265142a283c14186dd11921de44608b6b1222003c05f8397073228342d285c50b8e0c2441080c309fa16942e381e70b8a151401f8290817f0ba405f804514261b744608b6b03920b244ff41c9808a284c0bd89e1040a031c84e8fa31419031e22d8711174609845f340bf808a284c0bd89e1054e284436e88c71b76173c54c89110caa19f407286930d2a097c0bc825b09c613743c383ff09d60b9c1cc8ff1017e392c2b3400f942e0114509817b13c2099450a8a0f054e284414186dd118e36ec2e78a9911821fc45b589110706496c248800f0caa039464c8ae50d261a540bc84dd05a61e1c27587c1104a2a441748e4b03e63e1c2d285c5018610da007c045142605ec4f08e31075e496c43f8383142e0a9c36e88c90ef223045b582d70e2a003c2d186cd0b6e283404a85c50846031c99589fe818f3d643c2400f808a284c0bd89e11c6212441c18a110dba231c6dd85cf117e2b2454c88c10fe22bfc4888a790c1a0924133836b06de11e423e84a3020602540bc80c70da613bc102842b0a6e27fc35d845127260bb42d8800f0392078c10940c7808a284c36482e91fe2427405d855d018d0b5e3a28aa915050a9e339874f0c7a0a9a141c265050627c2153cc9f054e1d1492d83af0d8e2aa471042cb8fd614ea164c0451de2284a141c617142a01145098a170dbe231c4648dbb0ef20a0c1c18c9f142213942d083f31a9e40c2141c04514261b7c4638bdb141e285450b82c90506137c24e90568593011450986df11961ddc46487790c2e1cac0d483bf07fa0b241658ba914210b2e339874f0e8a1d2435c86c71afe12842744283808a284c36f88bf1592231c54c88c10fe224443269049089e1afc36184fd0bba0c44007828311210aee177854684cb01146118a1284bf391c10c837b06f205141338980840b020c06c40e1808a284c0708a150dbe23045918083047103860228a130106283c0708b2b142d076e05d80df19062692070c0f301c228444638a99010622ec50741d78afe118a070d2ad0e9e273c55782e105ad020e12f81d7010603842dc801b040a27840bd89cf03b60e1a12fc04514261a3c4f8423794a61c4c92f420590d21ccc22d41db8e66164a041c04514261b7c50a8a0d117e298446080e1077e16940ed89e11fd6273c17e82f10a6a0cec4dd8e9103ee020a0edc8c11646075c07085b904d24ce433e925083af285c07083bf022b2d0407940e1808a284c4888a0d022a285436e88c1118e22fc5918a9915e6038450b8b9503ae278485e83db20ce1eb20ebca171a5e38c2070c0e10d9601145098a0d022a285436e88c7153223045b585a5003624440eb8e310caa0394339881b0bae40540bc8a1108a6304c28a41d781c2011450986cb141a1b7445f8a610b4a27840bd8535139e26ec0fb808318fa2692070ca0d022a285407081d70e9619cc2178a1083af01145098a0d022a285436e88bf15e623045918911142e50ac5ca87271e1a1a644f0411581e622fc57981d7022a285c2dc81db142218f497941db968a285a0ebc115049209a412f89e117ce285c022817b139e44d43ac863d0e3e0e0c1e3804514261b74460880924cd04560228a1303ae273c17e86db117e298413289e1022a072c6478c7d0b1904560eb89cf04ca278450680e1022a011450986db117e29842d285b9003624440ed872f094e12dc1788e1507d233da0edc04514261b6c45f8ac9118e2a6417e85a50b7224442c9874b09de19540728ad5147e405440d817905f2081411b847503b509961348e4483af04543a78a11141a16940228a130b7206d4488817b0dbe278446388bf11960c047188e4715321ddc32a80e50e5e0e0c5c281790da6))) (q (q (ReplayFast.packedGroup 6 0x184412f827789123f74252853084bf4b9c2658ab082ff029c0bf8bfe80cb09141ba814112b2140c1b98e9f0b721f9c03284cd03260b84253830f25ce2f0419d8be2848b050412282c904be25642dc82690fbe09dc470809b265a219c99c8e8b00561a1a13bc25f0fbe21fc30b838304d216e400d82c9048a0efc13b8309267219f41878bc117c50c260378e51014d0a0e134801f07c9097e0a082831d3e0dc41b285b701b20b241228005077e0c24015845b06764b9c18c825f0e224d5212fc1410676029c39388e3103e23943f98e9f05ce16dc1a9952702ee04ac05d81a706260c5414083590c2a195412f435988ca0d3e27c854c863306341c8854103610c260a082831d3e0dc42db806f06121854309865505c2185c1f08d65014d0c260a082831d3e0dc42db80d90592091400283bf08fa105424182bd1c2e029c03783530a82107c38286170c1e069c32a91c504bd0af61f083df00210a0e06c82c9048a0efc0a0821910d20af4305837f06120a0c74583e10912132c5e0831886130e0c06c845b0676496c38a80a709460994393853111ca02ec0d387f319a50af60a080d910d208641648245077e0af41f0833b06121d4418cc06f063202ec069861b115633844ce431980de168c06c80b901da1a24080854111ea108c1b04309848a0af419d83e107be040c18c814101b221a42d1821905921d0c263834f06fe0984300835906be02e418481010a8246cc47a436197f6373c4e8435f80de00140a080bb01a6149408b86890c3621444e5435980de03640a08265020202e405d80d700d212d42118527022e1a245fd8e0326b245c44e8434f857a0cec1f083190432036416483670c2209dc00f80d704ca040405c433b8e9a116a15ec31902820364434821925ce0a0c9c18be7057a040c0cb931d01ae294ca9383670c210af615e8b3d10fe1842141c2c9048a0efc0378283014e107c5dd81a68507086406c80d304ca02e416681970506136a18cc14101b221a410c83bf0caa181c170837f07c23aa41c180a7005647d4037430981b204042a0883b04c90b261228005009e05041df82c90d9a13bc06c87df07060ea42cb865505c20f84053872511c62c8c40f82fd253a261217ecb8f00dd0b260a082fb1d3e25647e7882b0172065c16482e105fa09841b388de85fb227c308923323150b86072918c8593182c44f918b094a128c298424580a6001c1df92e707d646341228be900a60d82122c007014e05042818959048a01bc91d94d911f60e0c7e38708850705d41de411184ee0442132c0d90a8221ca12fc4f90e4623a43f1854d0a9e1de447287a900262e6c2cd859902ae3bec24987af05210816037802b014e4bac21092ee83e7135408141f191ae2e0477441ed9cfa0d3a0f1c38f1409076e2ff89bc839316dc300813f06fd06e62c59442836f068c1e883f8834b008c0128318830b14ac408853082ff0ba4059411f808e27a208ac0a71465044e237846b1121033636f80250d1607bc0f381ed117e0d644658777117e2bcc46087f109e61bbc27f85010fd2159c2da87a3022627b41c28f93062606ac0d480cc8227069439140f787320c4a079c2df1085030e2df831c813716e465a4097893a1e42041c09b012d001600283cd022900160028a0c808b0bc41e088c1117e232c4048a610eee222c1ae835f07f20fdc13a809f071900160228a13000a030a007c6bf0b822f72002c0451426003c00289cf142e020c07986db1b36230446388cb142a36ec3bb80f713c20bec1d58113068626ec08f8a1102f71d3c13d411f92220b5464c8deb1e720ff40bf82b1077e06a408f867f049207ac3cc4113808a284c4ff86db11822bfc19483270176077458a86bf0a2d03de041800f13fe011450980f30db6232c3bb88bf14c223044048b6b12220bc41e0888b07f20fdc1af835d037206a404f82750fb6319c1c640f38b4a003c2c5800f008a284c4ff86db11921de44608005139e285c488882105e200a417989e101e63d6407040f38c2e18dc3178a1514220eac64f40e1906636da051c1a3030a0fe2041c00f13fe011450986df11822bfc5b58005010628541c18a1701c2028c77686bf13e2305430b862d193e2842070c8c115fe27fc0b08f728147003c4ff804514261b7c4608005020a24447058aff16d6144c28d86bf09ee032c3d1844305020a142e54083820a011450989ff12221b7c1ce839f11822bfc59187050c6a0c743d08e0b0a26544428d400f808a284c00289cf0092003c50a808301461b744608b6b01c2037c07983830716278417d832d03ba07f457382cd18ed03ce0228a130092003c5948a1481c326940228b771425028e024800f142a01145098005139e03cc4608b230146278417d8709070602fc061cb77134902fe06f937a814711a407940838092003c0418591142a01145fb8a128093038406c400f8b4a01145098a17000a273c36e88c916ce003c17382f305e20bd44f08049077e0ccc051890b186a07745f38c751629028e05d80df18fe2692024c9cf0756011450986dd11961ddc4648b6711822dac48880a3162a17140ee879f121634ec05d80df043e26940f881ab02261efc3e285450f06109c02440a38756011450992ad14221b744658777118e2a646dd89110c2e18bc30c890f141e2f9c12d818304c2051c4b8898103f6) (ReplayFast.packedGroup 6 0x18c03f805309a6201a03fc06f0282053c0ca87050e8e234459680a680c7012c03786f50de2091c38282ab089a235a00fc03d0bf6185c009837705f619540328793011e04ec2a080e5117a029c39188e71b760f342338ae51151004e0a08959007a01940808e9f05f6004c2fe837d0536007c43f8063087601a4329820102e219dc34e869f0d3614b410e86fb113a3602031c5310a5605c440840138282019401e81011d3e2564009807f019e14bc29880630162116a067c43b019e01a2031c14101da3a7c01e85230b0e11f403140d78a5a14bc21d858680ff05044ac8065007a0404076800500263a7c17d82e707fe195405d91fd0a82035c037811704c218240348491087601fc222812b0ce6007430d8d8513a104ae2228655014e13e403786d90e4623944718d6529362e043dd881f050a4d6429f854f0b562a0407c815b1121045e2db837d0c262b0c20a852a81db091453740d788b61414058c7151c922f9a009c14100ca00f40808e9f05f616dc4ac801302e205cc06e816b06fa0f7438f80b10c12035c21180ed0caa029c2c7819d117a1c8c20283ee81af0504032803d02023a7c031c83700fd004e0a08065007a040400984150c121ca4298401380c60504032803d02023a7c17d85b712b2184ca18824506d6001400985410096045c07286730cfa115c1b688c50a4605dc0c780d70e8d045e0a08065007a04042db80130a8202c44ac8613048a3a7c1b594310caa029c2c7811702ee067c5be41178a4605bc03f819d09a20042009c14112b2019401e81010b6e184c12280631d3e0bec32a8e0f0a5a108c5f3816f002603b4053858f033a22f4391841b07dd03b608b806e8027050474f82fb00de001401e80ed0026045e33986890256045c46b412b99de1c1208bc87d03a6236c3bc8de7198a27ca009c6550026029a080c2191a6621a2067c6cf043210549fb408f80c61ca4147403d832600f41bb836b04320bec367814100ca38c4122826704c20364047860d147a11f424180cf00d200447078541016204042c7819d02de05ac2984101800a012c543875101af1bd437882e3048e104427c833c811f023c06b8456811f064c13380d70022180c30b803d06ee0dac10c82fb0d9e05040328e31048a098406c836d087601a4047806f091a0404291816f025602c408b819d0ea2163a095c141068a013432581990e9610ca080c101035a04aa080c1410162040408b852d0ea205ac2c7819c8203149c0bb819f1fd21c12047c03d0432064c301826106da10ec034842304ce035c008861706ee0dac17d86cf02820194718824501b200ac3b9845b018e029c2c781010162012c0ce816b0a5a1bd4378808f268a2204396848511c904062a0850481af035c30b803d0432064c13080651c6203640a081010826133c298874b17ce029c6f0806e8203064c301803d06ee0dac10c86cf02820194718824506da10ec0808703091a07443a88a8683a3185c2c784c4820301bc01587730b1e4e5206bc1930c0605040328e31048a001406b802b0ee6190c2c780a7272a1114396829f11c9035e0c986030c2e00f410c82fb0d9e05040328e31048a036403780d712a23b2c3a582c9014d035e03786170d9e001471080dd01ae05041b68527022e1d44354858f09a9035e22291e71cd500f60a080651c62036474f875305320dec0f8810107ce14ac8d98e8b02820194718875303e23a7c13281930202010406c852d007a035c29591b309520a64305824504ce1dcc2c781b309aa0674008410180ca38c40a08e9f03e2099414c837b03261d4c0e885a3048a0014133804b020200ac027877308b63b1c46280a70dea08f4396803111ca0ba483b4101828201947188e9f0532036408082af017104060a080651c62064c12280051d3e07c413280ed020206643a580a70e7a2ee20f8c06505320dec1c181411c62036474f8193048a00141308be700de0c2405c80ed03e21c22187c4f9189614e2184c19302820194718826117ce0a6406c8e9f055f20ac2b14299832605040328e310ea6074430585a301b23a7c122800504ce098409f80ab06de051403488df0206231415784af095614bc2a08298855f05040328e310ea6036474f80ab0326098409f806906de237c4628267028a040c0e8860b0b4609140028265045a14c425482998096010426a858f1cfe1d4437a82e3047a104427c870a848b099c130805324f648ec08184cb220213041bb8e84832701947188141032609143678ff90431091674f814b0701064e0328e310282064c1228e9f01560e02122c2450326019471880d90d9e0bec10c8615082a14ac2a091fd201e0aba122c19300ca1ca412f824514a6161a122ce311746183c8c5925b0d9e16dc0558562832709140c9825f89661294308419380ca09143948192848b019471880d90531064e0328e3101b20504034819310d2489c7ae89510b0e14c20c9c06500d238c406c86cf1cea161c14c4065828209141b9837503263a7c03280d9029602ac09f82e10532097c19d8a530afa4b9c37c425f848a0dd403280d902820dcc74f80ab0ea6064c1708299027e052c12f858708f248cc308429999ea14c212fc24506ea05041b98e9f00ca03640a580ab027e064c170825f00de1d4c1b482bd014e09dc3088617246601a414c832d05930c945ff425f96c6)) (q (ReplayFast.packedGroup 6 0xba450080111406243402b80051e320d4c0428a0504c608ac34988a7114a21f468b87bb11263d847bc881b1c96140403086750fba0aa2029c04300de00440158085009e015c00284f3014e3c641e6834b012501263b88a04806318644df401f81ea0c3a00cc5990b36139416240138e9a029c008802b010a02d45e888e5034e0ba45c0800504d613e46c687bb0b4e26a2008c01100de010c009890d00ae00141a9858b003227341748bbb0736186c46b88d104fe1ffc3dd881d187e06f42a7854d013222cc0ac40198026015c2c5801100de010c00c83830e12235c5c094428033004c008806f0086015c2c58ce113460d1c0a088b905f623fc19480bb01a216dc7e78417083a00643fa88d680330064008806f0026015c2c087050c2e4fdc30680690cfa19cc22a84b48033004403780430026243402b80050bd60d4c0a080a71bc22ee447288e317022c8c40f870917760e0c1ce839f139a0bec2c588b90a9e153418d8129092e268c1bd8b3d05220d1c1f587af106a0ca40bc80d1026e0ffc07c8473097e14fa008c013009e00ac008803b11ee1d34053872d00ae162c00283530db22394474884d0ef2078c6cf801585d22ee42b0884f1a3e23944718a8103861fcc40f854f0a9a027c0c0840f0a8e1ecc0ac80f7026d004600980570022013c01580151e79005e4d982d5291e1b5c15f88870b864aaa00ac02b05d2005c3a6871b12720e0c248802b05d2162c00b874d002a280401889b8802f0014053801f0fa2238c396401580560064174858b000a0054053801f03b6197c2d78d20802b00641748017122a26f4a1d820f1f5e049406083bf07960f24057801508a61aec1a49052802f05042d28017007b0ba49638faf005e1ff440a8857114a3f5461f8ad709921e1c2238d42806316941dc4019803a2ff200bc027004a2bea008c013002223dc01d802b009e005c43f8a530032015c01e81ed02821b4c2778031057a12dc1df88a902aa185c00285eb06a6016c1ff804900a6169417a87bb0f72430c43282a30a9e1534098849508f5016e009802b009e004447b801710fe294c00c8141007a1b4c01d805703da13bc01882bd096e0efc45481550c2e00142f58353012a014e02485a500a621f43dd8079005a2b1417482f3213226cc467883280a7169440b886510de229c2a7854d00a60ba44e689011366173c03881eb290201562018495021d014e2d28cf7218621e42018495158a1b9484c86e9136501265008e03122a27444de8a8b0ece1d94430880310de2bfc3f086848063015c1df8005014e1c9c471803105d21f4400f403d802600f4529801111ee05a443f85fd06fa012410c83ff05ce015c027802b003d012633e82bc807b08641ff82e714a6004447b81690026005c43f8019009e00ac02b801f150e33c41b886270579004600980570056013c3a6801104320ffc173801e80231d3443f80110bfa17ba008c01710fe294c00c874d009e00ac009805700224b9c01e813f06f5006636781c880231c44529887f002e004c0a0801904ce004409d8049043221a41bd80ad0cb101263a6804f0056015c01ec3ff014e001400f82e91c0627342ff89d4803f162c053823f0e5a23943d487ff17022e6c81a8539176e086a00cc01300ae00143a680a70e22294c43f804f00560504253861508ca1074369801906fa04a42c58555103e093200cc2e700ae0dcc00f818d02ee08fc00c401f85ce08fc0d8801902ed005e0098057003616e4134801710fe294c72387df02d204ec47b874d05c21f4a00bc01300ae001413483e50e321d34053898508ca05044ac8867013613bc2dc802b1e1a238c40f855502524d2c7ec401380ca00f432a801309de140c02480d91c8e3f640b38129002e0cec52980a7130a2f44232901911c5005e032801301b2140c00f80130a06012403280d91fb2391c094838301ce13bc01e86550282005c3a380a70e46238c591881f05fa01542aa401780ca004c06c8e4700de140c0248fd902520e0c27780170c2e1c1c468881d0a9d005e032801301b201bc28180491fb204a4277898508ca15544328b81002e1504323401780ca004c06c8fd90252140c02484ef130a11942aa87e311b621945c08e4702ce005c03e8fdd050600f40a085330646037c37f86a1289a0e8c135401f9fb2391c0b38110802700f432a806502822564009801f043221a409f814b028a181c072837900a60e0c053805b0afa526c037405ba4b6161a029c03d02822564009801f028a039405388bd04ca014c027816c80a705044ac801f04ca004c0558869045a012c0a5803d028a03942988423000a029c03282190c0e0de445e85a30caa48dc029845b0dea1bc45e882b511ca042c9a2882f17de26da029c0a7079a05fa00fc01300ca050474f85b706ee007c309841500a61ca480640538026050474f83770b6e007c309841508fa11944ac80ed05f604a40c28005007a19542c3833b014e15448b18722803f004c0a08e9f06ee00f432a80650c2e007c39484b314a601bc2c38d6500b5007e0a08e9f05f6004c00f85310a560594408401f8c2e050474f82fb12b210ec733801f14a62d8c034829500a614b405d806305f6004c094806f0eae001c002870511a220742a7861b1155018e0a08e9f05f635848fe405382823a7c17d801312b200f432a80650a82) (ReplayFast.packedGroup 6 0xac03780090022011c0038005002e150444184f9089e00c411a4017805601bc003800500120044a358df30bc6005c046870d11ae13e42244015805601bc0218009139a0044023802b00de3fac42b8060801300440238009005601bc024804300ae27bc599856500090026004804900ae005441f801c8013002400a801d0092015c002804d1e320214008804713de24244fa82b905a2014c35584b70eba21ac451884922863d6427040538092015c15c80091e3200440238f13014d0136042806f266e010c2c289ee809300541a38141048620042a080df053a013411d80e3009201c419780d9126620b406b40158012018c037802b002a014a031c011008e002404688831e32113c38182f107820e2c6678df50a16017627c801f800e0012004c009003e015c0088047000a0bc416e82b2803f007c004802b070e1d34029c011008e029c2ea84670e4e23943ff825d0cbe113200fc009003e005c0378007000a0044029804680b721442f381ab0cf5007e02d80090282029c00f8e1102d9016e008804700de016c053800900ba23a43bc88e310122c8c47287ff078e220c17891d11eae419c13c88f905be2e04227844d0a7a19b433780fb09d501760088bd9008d007e00480a70022175402e801e80b701bc0048011008e001c002875100a7220c42881fe807b08940724009802205041a38009007a090c400854101be0c2c3a6804d0476038c19780d925fa0fd201ec009007a001c2c5802b003a0044023800510a224244f985a500a6365c2298451286e0bc4443830f0436206a029c0090e9a0504015801d002219543c587a705fe01ec1f1403d8022011c003800500de010c4f78565166500ee0d481208013004402380a70bd600ec3fb80051772239447188e711d22e0468b881f1b761de401e802b003a01240278f1309fe140427982b9056e243432f81831c9640fc7bd8133001204742a8404f998a16944f940498282037c55080e30cce036444d403d8fee05041a3806f0d4e010c2a081b88077004402380a700764014037403b80221754053802b003a2e5c3934031800e001427c8011008e00ac0378feb2011007e008804705e22a2c24f840c802b00440a08014802f00445e0867301890056379931f0d55004e0e5806a8023004400f8057002e00c4021806f0056013c01d80150c2e157c38c82e90e9a08fc0094015803e015c018804300de013c2c580150b4a012401e8027087e2402024c0110062010c037802b010a005476489f4807b0044018804300de00ac042801f00ae18a402780050b1600542d283530282014c37986ab0e9a0efc25b82c124b6124401e82e9245500f664987bb218620843dc8401112a229c44382a3156a150c5398e4b05521f7433a806d085203e409681a3030d00c600f8057000a162c00a8011121a280c01e802b009e021450289cd04560ba4018866a807b007c0088a03121a015c002858b002a1694037808d007a021450280490062310c3eb866b17f6022446c88d1102a229423782f30662225c40e913103a900f6008801500de023400f8a03002e169401e80a729aa3c1a01ec06f00ae162c0918d2d1399005e00f805b13de018c00f8057000a162c00880150b4a0504021806f0056013c3a680850c520b041c1925b09222cd401e801680c7007c02b80050b16004400a85a5014e0f3476887270166010c472820517020cd429c405b803e015c0028011006200ac031806e8063007c02b80150c52312402d401f8022005400f802b00de02342d28031068a0194227807d014e0f342c4841880fb00ac0378007000a13e438281f511a1019600f8031068a00ac0378011011a1b640328115000e001427c863880cb007c1a284668063007c015806f002202340188433005601bc008808d000e001427c82ab188612f436a4031803e00ac03780110062001c0028063824e02346214031889e005400885a5014e0f345dc858911ca345c5af401f802a004401883bb0c52007c00280850a1e169427c806300de019417d81071592191c2a0807181160962032c4f90e0a235c46c88d110fa345c84487bb1b76225c40e8b8d005a405472582e923c207544e94063809e005400883bb000a13e4314801f010a143c2d28a5513ea272c4848062803f005400883bb000a169499b804f0abe0ba4032801f0cf5019600a8011266e013c2af82e90776001404285a50c3214844fa40318022021400a85a500ca4cdc05a804f000a157c27c82e91a4200c44e04065802a004404285a500ca270433d8557192203d400380050f1e2232032c50f002200542d286d7137e23f452a806500de2f2411984f90746310c3eb866b11b22344452846f17f60bcc44b881d23c20752032c011002a169436b8a5511fa26fc28780b5009e00144d984f900c70ba433540158db2005408a8007000a0044031802b00de023443a89f280c71b6400a811500c601940378011010a3c640468a1b14aa27ca032c007000a00440a0804f0de61d341df88a91432380c27c8091137a2a844f9826f134d018e36c8015022a00440a08063008601bc02786f3077e3c6448a8e030ec9018e02d802b00de010c50040158db20d4c008806300de02d400284f9002a013c008802b2649018e6f080110119018602180570371016e0088a05045602144f7805b139a1614027806e80b7)))) (q (q (q (ReplayFast.packedGroup 6 0x11dc16f83b682a313940a88aea813b0a94412809d1a9e00b20afc33702ab1b7446088210a0213cc3e888cb0eee23243bc88bf14c22dac19c82150a8a208c0328ac50b9218b4223843703522ea2032c339042a1e7c032414b8dba2304591814a82a7014c00f8ce31395054601d85a0829f3d54081414b800e08e2024c6bf00910426174810880030bb400041498d8222d20a2c44f0321050e2a585828283152c0a9413f8a96053a09ec54b091d04ee2a58488826f152c2c740058ade0012099c56b000904c60a58004825b15cc002412b8aee0012093c57b000904960a180048247052400241218aea001208ec5790009045e2438004822311fc002407780ee0012087c503000903c617580f08007197c3c640018002000a017c02f160904363578062821713cc0f4402380461fb2083c02710650096012881280cf019c38741018d9e245a07bc30103ad03b62b4800481d315c400240e7860a01ac036802b187a4e9455a40e3870a3dd2004c0091fc5035e0048320819f002412840c5801204f205ac0090f8d02ce0048350816300241ab40af801203a2056c009204902ae0048936814f00249bf409f801234da04dc00922e5026600493ac812b00249a84093801234ea048c009273101fe00489c280fb0024490407180121d62036c009144901ae0048a2a80c70024518405d801227e202bc0090a9101560048a0680a700244eb404f801226b201fc0090bc900ae0048a1c803700245188a07000e045449085eb0d1613c40449005023e006c0028c6d073a00ac2488291176e1dbc47288e30e0221345918229199900ae00489211a6e0e74a3d83bf0e4e17e447288e9109a1de4666803f0b32116425d80f28037001c08a868b08c1001e031801b00561c842fb8007000a1a2c5e986af009e398403e8a00809f2ddc023c2d9162500ae00485e91439006e02980630ce6013c2db860d08ca011c00485b70c1a120c232801b000e00145188a1d008601742d284f910ca1f8c01588530f76236c173915c809f002402980630ce6013c03594c5000e00142f586db118223245b5881f00da1de45d083530136025402b8a1f2196166c2d284f90a9a153c2e481a900a9015e4608b230e0a1c245dd93592572015a035c009043e013c003800500c61a2c0388a3100d62872038c6db117e2b240278007000a018c3578c230681013e003800500c6014c339868b1266013c038807f017e0e0c59486ae80ff001c002867300c6014c345804f00fe01c2047c6bb016e0f2419f407f80fe4c0a045c4730aa501fe27c8b7711f2269c2d2807d8db60214460815f188501c60048933146201c416e89ac80e3002405f89f907060f4a027c009000e00142878071146228744e1800909f21694490807f012a01f404d8857009e27a203fc4f9010a52ec04482910f5e01fc2288e6b10ae2e04591881f10de2ccc2a79143026d01fe18e882709f21bac2a382090e7e10dc03f8ae723562b5a044c39f02f9021631a8c430fae21b47e8407f8dd60c7407988270b3210dc1f8886e80fb3ba427c80a11fa61ef43f1854e809b1144026901480e31b6c4608b6b174223243bc88bf1592231c54c87cf103e001c0028071143e27142cd84f91cd62b5477491430b3206a42a6854f08a2027c24986e680e30024499800716520e0c038810d013601d41a840719266037c64a87750c1e184436685b904ee07f423c82cd215101be10a8e4b15de130c338406b9a6e2c8440a80091a6e1c2446b87f313ae169449082e91a921eec0f381ef00d61bbc0d4848080db1fc4a388bea80bb002451889e900861cec599405380ba185c0318007000a01b45fb89eb09f2014a036c009146228741ab85a509f2376a032c8210fa22a2c28085452251017602e8b6302aa185c0318007000a2fdc4928a1f1f5613e42d286db044629b451f88bf1192232c22881bb05ea2b243bc87770a8a3ba401f833303360a4202ec009143a01742d2806480d7002427f850109e61b0c4908d3713ae0b6c47987a503ce07bc0d586ef0901019600480631462185c0038ddb000a1c14468881d0a9e029402188db0ef2235c43e8a1d06a62d8c0aa85eb00aa1712031c63d193e1d3c8fc80630c7a0a9c339800702ea0ed4149828d074e489c2db8be52479018e31e874f054e19cc58c871b226a2c7416b84a524190186232855080b716941748a3e80af18d40af405382c6287a027c81f0a9e2c8c195870906aa2082026c1c10ce101262d485ab035d011e00380050db6230440f834e8087001c1a780048063060c129402b8c1e089c306401d8012297c51840178dba045200ac009087900462d287648013004402383c1002a1ffc77186d9002e0454003800509f2002473488590ba61eea00ac6d9002e0454008801d008e0e140038005002a002429488d70e1201bc3a6814102a2156417f8655078213e44378e69009e365c410830f08a62a0443040178022011c1e0930f003a004402383c1002a0e145ec88eb0eee1fcc0d2802b1bbe07bc3ff8c3f001239a481a800d002e19ec395867f1dc900ae00a8011008e286c5ec88e520da27ca00ec00913a2002436c802b022a00744e5402b801200544ea86651395007600a800700b6001200bc3c7157d0056015806f002a005c053801d068a002400880471f92069a00ec017001200440c54017802a) (ReplayFast.packedGroup 6 0x249c002403b924e46cc309401980c2006402292ad0dc6231c54c88bf075600ec1e080b6807700641c18061163a15f401d8045255a1b8c465877707f20fdc1d5807b0c8622fc564801f09220ec40d481a31cd64bb479c82cf05a601cc5ba844b13e501ce00f86e3117e2b2477484f911961ddc4638a9911822dac06f80730136141c5e184d90b9901ce211892702020d340398202816f24144f384d913b901ee37188bf159223045b5801f00f6496405b8431189e108c04d84ef22b20ccc774407b8dc6232c3bb83f911921de44638dbb16b6124403d801f09f20bc43d8407b834624144f389e513c62774491816502d501263d589fc808b006458e806109220ec41d583830baa01141c3807100f61b7c46088bf119620245798ac90eee1c9c1fb8929144227b4178835d09f2035c51f8275009101ee321857d021e0444076800500f6065445e927e808b00641d585d500c201145a181d2808b006458e806109220eac1c186df117e2bcc5dc8929008a27b201dc019075606d4956806107062c7401d80b70ec61b8c46487790782202a01dc491225e1b8c4648b671736232c3bb88c715320fdc1fc81ab00761bdc0dc89a0816f0f044f340b58b4a024e17883c102a901d60028cf30265012e05b8338807f066454f871e807b06f4487401980c202d45f3804b255a006406f81bb0dc622fc4648a610ef200f417d8074807b018405a804b255a2f9c00c86e311921de445f8a6101be06ec03a80b517ce006464a828b03ba012c01f80610c8a1b8c4648779117e29844638a991182207c06f81bb04e6048412d8e75028e019c0728103077e04a43568611096e168c2328e7b162a332c013803d0672085c24d403d8d86154a00cc019016a012c2bf81b3007e2f9c322838701de048405f80b31266050402b80ff0a5e00f451e40198032012e05a8be7007e0e1c139857d0afe048403080710096037c04985d50dc6230445f88c9103e2bcc56487790e4e24a44fe8a2113da13e41788f5720360124791409385f639d4130806708724b9c09f813b0381012e05a803f070e01c403081c90baa1b7c45f88c915e61de43939000807f02d40e892ad007e037c5f381bb0afa13b42bf812100c21b8c45f88c914c22b243bc804b00eb298c456404b85f6019c61a923510a60f8439b8739027e04f426a84451cd500fe01f80b503a24ab45f3812100c20c1c05f80b305ce3c6437188c916ce2e6c45f8a6116ee267c4d389ab1c2a057c445403f83a2006603080b5255a1b8c4648779117e2984025803f0032071a01fd2ad0afe2f9c09082fb01ee051c1068075012600fc10e82410512227c72283e1027d074605a8be7024201840da80df0dc6230445f881f15e607442ea872703a728a451089ed09f21fea0e8c067039b04a45d241c39eae05bc2cd40b3865a07e405940bf8afa2f9c07b80be836b018436f812f917e2bcc5dc9512816702cc19640bf85f62594059c1fb016502d605f801f016a1c7c30b838700c21b8c45f8ac9036a026c11b81dd14da04ba0dac71f0c2e018405f86e311822dac45f8ac9003e108c016812f8f5627ca05fc0b50e3e0e1c31e8070816b02fc0e1871f0c2e4ab400f80610dc6231c54c80b501be04bc04d86d10a0e073464a412f8dc622fc5648a610c2e12c432784f90376310445692b5040502d630b86e311922d9c45f8ac9016a02ec60f812f0846026c2778646825f1b8c464877911822dac75686ec817f0bec0e1871f0c2e4ab403086e3118e2a640da80bf025e07360ee8f19162a39ea0dac6e311922d9c4608b6b0c2e007c05a80bb183e06d478c9205013506d637188c116d601e4465877711921de445f8ac905f613bc06c81b51dd21bb42d38ead162a28fc7c281dd0142151404987bf043e0ccc3cf88cc838f09744f341c380c21c7438f8617038e288451485a727822c5421181dd0385071e6868060838701c404d925f153d018603081c3070e01c400f818b80d6214402e40b5816a410c20b80570a5901860e183870bd64ab431e8115014e073406f818b02422f9c38a8667177201fc47288e30ffe207c0308c8f023d018617d826100ce17bc09480612479062e487871f0162047c1c18bd9038e239447188e911d603e43ff8b8110121de43bb83391c560d741fc83f7037e06a413a818b0fb5073695681150397369402741c98c7a11041c3871517ce0beca658093041a02ca0e1c17d022a02ac03692ad00d6147402e417d82fa00aa0e0c8bd247906f638e8a9f00e106ee1d88648837316943308ae883632b2453082c6827b129409e41af8222184a098c125035e39e409841af822e16dc30641ad8d9e16dc098837e834f18347ae811100d10696031805d20be01aa0d0c11101d9067e85f8e6f0f590666038871c832705bc2d04191803e063e27c87bd0fc206363d5805c8317017403e90491eae1daa055c0ab0055061e5798b3f0edd061636189550e4505fe08e80688027227c59e801281c70f5c0718bb8815702ac0bf418181da500c002417f822a05f60ba805c82ef334c029417580da00240e68c3c82df06a40d18888825f0eac17d8c9481af207c404901b025e08c2055c16f0156185c3a7817500aa2abc06b8ca482eb33ac02e417388a210b40d0416f80da01ac30c802a82db3504672416b89ca4fe4136865b15c9059630f861d0352)) (q (ReplayFast.packedGroup 6 0x43818d0d1252282c51086df118222fc4658aff14c21ddc2d280c70baa27b40cd856d191e085406d813901aa3bb401240db83520e241fc4025804a1e4453640d58b4a1acc3b6889914da332c21a863a818f24a405289db05d21b7c45f8a611faa0422057c5a50dbe22fc57988c1172a144451f86b709d500d636187810069029631e803f0756243c44f8127023a517204ec11500120272051c4f315fe037201ec0a30002015401e81150056000c055868b09e601b403e8009187a2b745f9818511ca238c474810b014a213444987791dda144c2cf90712286166421680f3038a092c05740b3908a139a01ec0a3007a00042788054807b028c08a8009015a00f402981151d46027201ec0a3022a02ac03680ad001204540158003000202746e588e511c601fc3dd889305ce02c483883ab01b609241bf8125195200f4059817e814301f47a480eb187a2edc05088e511c621345c088931dda40cc83885f308a2071406a40a38db600046868a0b1442230457f80a3181a27f2051c8c90ef223040008d0d1416288451489291eb2028c4ed8b6b018e1a0c57f85a70a2203c2051cd0d014628a2054c5a7286d028e46080011416288446487791eb222fc2d389290bee208466880a1014627b407382f7034603bc07040a38002282c849845119a2028445f8ac9015223045b58a2118ce0c1c46487791eb2232c3bb88c715321f3c49480030e060d4c07b89b101b6271c78880a30dcd03de45f8ac90002335c50540f18d66208417781070a320c3496f40db85f60eac1a1937b25020c9c06d811d2a3d03be465877711822dac3128c451589039e2d388c11042231c54c88bf029200a41e1877e81bb207c28b81592145028e1d280a2818f319c063407b8c4a1e7c2e34071823a0682001c0e700561694077800100aa01ac03e807b00e2005427885ff1b2e03742288053222e000c43e884d1ef23bb418e80191b9103be073806b0cbe0052076d53b2725039e00a8b6d002a197c00a80011cc601ec36e88bf15e601c450d876117b2279c47b8127023a496c73b40dda26a049c08e8b1d1ced03667ac9027052101ee03d8015000200ac03685ad015601ac61e85db01ce2ce484188e311d206fc169877900aa13c44ab8f591042028408340d787561c6a01ec3ab0079034e216876b2145033617781071a7a1722063c683052102fe279939280b713cc02d40bd87f609f41fc40b989d6132416f84470ab501061d582fb12160c9c1a18040813b029c392409b89e61b74465877711822bfc024820b08be0fe40ae8c04809313cc776404190f632a4868401985da0aea000c0410002012400c802b0b4a054c08f82eb032102460d4886280eb060c54d8fd480e7166c2cc892d09c605ba030c6df117e2b2429b845111961ddc464877911822dac04e91e903462eb202bc6df11823c6477a40498002495400f818b00830004024804113e5012600c8001007700ec0a9404199c6007a01dc01f09f2016a000c0190002043c01d804113b6045412789ed1442012400a404189de010402e8d83023d010608786df117e2bcc56480730e4d00ee00084ef00763cac08a403b9a1a000402e84ef1b4203643918f0d0011000600c8091000200ec02089db022a093c4f68a2100931b7c1c288c1019a2512020c03b0002006402080530056047c17583c70bb1010604880410c7a00ec000801901361b7c46088bf11921fc45798ac90ef22b8c391872728c64f8c1588f572a2e033418883150706058438f8be71f3a073c13988888077000400c8121007601044ed81151252093c4f68a2914421b7c1c285a7078a2304464909d147e2dac3f888090b661de421184fd185a17140f386231eb203c201dc1210002024400c91f90c7a1c7c1c18e1d00c20ed4560828d052e00ec298852b0176060402b81170232046c06985b914f21a8412381351b46047c65089c8808305f49f980018002048402080491e5a0452024c12100320124029802b0b4a1eda024cbe7075a2c4439187270caa0efc063404180022f9c1398121003201044ed8115125228a451086df0b4e13e479188c111920bb4177881f0ef22e942a6859b02ae044a020c17d00022c44393872305621b7c464877917ce09cca7880bd172a070a000c0910032000431e871f0706496c1d780050082017408a80530056012405d853108461eac2d2818f10ae0c345854049803205dc68487ee8083001409b86df117e2b2402486df117e2bcc3938723077e195471880b7043201d4296853100ae249c2548cf504ce0dbc02080b909aa053a03ace3101a601d205bc5b708fa183203ac0570586403c8fe90a10a56067449384a919ea099c02081f2800b0444002803f8262048c45e40018002017408a81750055000600c86df118222fc4648b6b15921de468689db125228a451089fd0b4e1a0c0008f571dd213e47919049014242ec2a38f59063900066868a290032276c36f88c116d628844fe8683125223243bc88bf15921fc42878075007e0e0c92d849119a602ec2968057020a00048248f591fca224203ac12500ea14c429580dd00ad024605b8015017e024400a40b780e2005422d80b700e2116c03d40bf80ba01ac0ec811e816f0174035802b1b7e01b204dcee71391024636e845d117d01ee57a809080e739ac227946280c305c40b380458a62) (ReplayFast.packedGroup 6 0x42017c05509e60ba401280750b4a01f45b58aff019e00bc42e8f791f8a144c1c28447020e1ba43ea821504ae1e5a012c0c907322c12011c6df11822bfc05f8b6b004642ec51f82ef020e1422009c00b00060004009800702a6007c36f8bc5118222fc4648a610ef2009427980311c06286c8a1892d1faa3e7c26b87d109322082018c05b004b1b7c4608e6122a1008e36086df11821fc457f8049123e42ec2d4800f8046003c18a401380060004390800b02a617dc02b401183de0e5c6a4400b8016000c00f800100aa13cc670807d00560094008807f0026001c03585a5041e05cc0198031016100ce10784f300fa01d4019862f00e621bc42687cd0a26170c890403380ea0b5427986d70cc20d240b985a509e601f47c58765104233dc187908f10de0f2c3e5887901f210d47ac86e680630bd417980310a8a18bc3bd80d9006605b2009c00b002201fc0158003003e000402a84f300fa01b40568013023e02c40f287bd0f72423c10387e3050e10d406940138006007c005806d015a02ac008807f00560094000805509e63384027807d002601ac04c842d0062208467b87bd061e21b445288790fc603ec7ac90c11e2201642a6403185aa0bd417985670a8a1df4019803103ba07ac48580d901760782018c7c90b8d0046005802b0006007c000805509e63384027807d006a00c408f80b107820042018c3430006007c00083ab05f600c412d952326f60c9c30b80e50766050c0fb80b701a100d6005802b0b4a000c00f800100aa13cc670804f00fa02ac018811f01620f043b2403180160d0c0158003003e000402a84f307560bec9bd83270176077428b8b0715890096005800119d60152009c003000205ea005c0030016001c00f8001002600c448a8a1b140249644f186db09e60bc446088bf11922c5c4108aff14c21de40418513228624b401240318026000c00580010062000c00f84f3000e1b6c46088c90ef2450c2f58037125a169401a403782c6279a01ac4f315fe144c216851715a6012440f882105e200d43d9883902b2022a018c007060e007c4868a05016a277a009c0030016001c00988191435009636084070095004e0098003003e13cc18386db118222fc4648aff0ef2145c05d890b03ba13cc28b8ad3009236e45368ac909e6363473585991eb22b547f281b10196296c3d1868d0165004e001800b0e4200042fb80070db623243bc88bf1592231c54c8a05121a007c8aa8cc51dd203e403080308017000c00f8001006e1d3c009800b13c60094500400b800600dc3a78013003e00040058a0313ca009636d84f30071002e183800b0006007c01286db1182007c27980a8804b13cc2d389050dbe230446480251809004e93683ab05f6035c54f93d102d2004a005c003003e169c3a783070002243436f88c1117e232c5b5880915921ddc01e89df07820bc406d882100f6010430b86230e360c741c1800b0ddd010636f88c10b4e232c3bb88bf14c2019458a403d8002000c3a7801f04f636344d140378006007c00080371402286436d84f31182207c01e893513c500f600f84f3180a02ec1d582fb1216073400940378002000c00f8307006e1b6c4648779117e29844638dbb11822bfc01e84f315a6017c1a982f7125a0104218914305e2026c2de913d09d501062798db7085a24b430c915905f2151c020405f8002000c00f8307006e1b6c4608aff007a2b4c02484f311921de445f8a61118e36ec40f805f13ca2c5c8a183ab05f602ec6db892d121610b400981290aa611cc41e8839091600d42de913c80bf0004001801f060e00dc36d88c115fe00f456984f311921de44638dbb16d622fc9048619189e248c2368041a182450c26b403d8002000c00f8307006e1b6c4648779118e2a644868a030b4e482449181dd007a024c4ef403d800208ac486800305f600f448793d1126212440a889ee807b00045018e290082511201bc91d140a288c36f84f30b4e2c5c46088c9004b2bfc1e180290ef2144c21685b50b361e8c56d4003804a000c01e80010e06017c01b8071022a015401584f3062d01c66868a0b144213cc0b1405f80be045402a802b00a613cc3cd405f8bd61a2c6868929141628844ed801709e62c5c17488c1019203040178db70dd20e5c21a879105221da458a4037804a00041838037022a0154053811f09e62ee41d582fb11c623a440f87790a9e336c0948b3b167a0fac0bc88e50ffe213447184f30216145c051808300bd00de01b8025000600f431e80010756243c17d8d0d141613cc5bb8c05136202ec485937b0eea0dfc2f7816904be050a01bc5d5168627b2012c0250056000402a8115007a17ac053803700a60ba4038811f070a1c9c07188e511c623ac3f988090eee16946a48f8718b638ac0148b0080e3000c01e863d01aa00f4001863d007e496c3ef807700e202945a88267035a4cb2052d25b06fa0984063871e80e318f401f925b00e203a41308117125d00de0128115000600f4052811f0056169405880a70002015403e85eb0e4e3c4c47288e311d223ac27a84f70ffe20243bc87770ada10347ea8f59042a151c3d987d9006e3fec1ad8254803303b42d286df117e2bcc4608b6b172a144405784d70d4600640f785ec81ab04740888005130a01da038c0710266031e0938068804b00f42f580030d16))) (q (q (ReplayFast.packedGroup 6 0x247450d86370b4a1b6c27c88c1118e22fc4108b23153229845648ad703be021c450804d01ea0bcc17a808f0291002e36e812f000b001400680128007000c005810f00890016002801f1a1a0052006c0050dbe22fc01088c90ef22b24460881f16462dac012800d06a61c145d280310e1213e40ad87b5050a153424b84428043007c68480148007019c001401981be000a002c005000e007c00c804b0092008436f84f91182231c45f882107862a6456482f51cd645543bf40198296001200bc03d00a21c9a002c0050db623045b58ba11a1a271c0a289fc800b015c001800506861a2c082800d05f600645948017070643bc5054019800a00643458105002e00ba00cc0030686003417d8c2121dd005e2798026800b015c08280050052005c4608b29073e0062014c303001a00a40018011005900a600186db117e2bcc006801105f601dc610889f167a2d3c1df8b5107d61c9407481970caa00a2002c0030686003417d850721de0e0c8c58005011a366a017c6db11822dac5d088bf15e6231c54c8b23140227bc73090f5108e388c04487ac8053182c08b86030052069a016c2690fbe16e48c5863f035d0096012891c804f36dc013804680531784001401980322dac5d08b2315fe28841178a0b0b4a00bc014851b27f6030a012caf100f1008e37088c1117e20845308ac905950036006801f00260624011800d00b2007a011c14b001900760278b6c801b003401c8ee70079003601186dd1182231c45f8b5b16d62a645798ba1001a00944f689b513c62e547c18e231c4a1eb2006c6dd11822dac5d088bf14c2231c54c8b23003a003421289c71af61694178803520ce3e0c6488a8b05be130c1ea400d8dba23045b58ba1117e298457988c71532003464489bc801b2c8c85e800c803b1b744608b6b174222fc57988c7153227b44da89e31f060072011c21f1b82008a012c6dd117e2bcc0128bd91441009636e88c116d62e8445f8a61118e2a645918b2907260e5401280150b4a0bc43458035181200dc410831d08521bbc450806e8047016c48289ed13c61a2c0194019860e000a009cce30075003659190670541002e095812d00d1000e009802b001a007c020801900d60e8c46d877911ae21f4468862b00a601f4005850f013e431c0f3802d00da0ba40118ead17be140427f85450f3a208c048859d09c6000a016c06b0bd601041d188db0ef2234440e88d91b76235c68b887d0c5600b437e8043198a1254201862112f900660098041001a00ac0058007015a08e446b88dd0eee21f400380ab00a634d400f804105d2376c27f85010d1601f42878019158a079c37785450fd21e7404f8bdf01223e4a006c0130082027c08a8053005601f42d28bb911ca238c4758d1716461ddca61805f036e13ac1e7866f001a488202fd0bf22c239bc16f40018002069202dc0011acd006e000801a80b30004086405780021ad2028c0010cd100860008020809f000480b404b80022492024c001144d01060008062807f00044d7403d800228d201dc00113f500e600089ea80633ba42cd8efb1749004e00091d70076000400986dd11822dac5d088bf15e6231c54c8bff002a2e5471186b11646067a009c0010dba23045b58b231742004c7278a348027000436e88bf15e6231c54c88c116462dac2d2801313b200bc00ece230061004e36e88bf15e6231c54c82ad172a2b2446087f116d61a2c6118e2309d6007461e84fb09fa004c2b340379cda085c06240358c6a2fda002c12d0c7e001200ec5a5104242ec1778001146a249400e91eb0d7500ce36e88bf15e6231c54c82ad118250ac2d28b6b164600bc4658777006201441e89457042202f2018c14d044100be31b87070502171a012c6dd117e2bcc4608025072a2ca2012cb23217a2e54a1583d90e4d004e00085a5124a0bb40f38c17123e0c4456285c902c2025a005c0010016004c015809500d6000403180550b4a18ac0298bfb0e0a235c43e884d169a1e2400f808100a9008e0568cf880330e840f790c6802700040058013139a280450492bd1409004e00091d70016004c0a986dd11822c8c5dd80010dba23045b5801f09e628b47bc8022802700045ff86dd16b645bc007c00104e1002e000800b00c6014c02a801b015602b4007875b003d003e000800b00c6014c5dd88d115e6006c04e400b800236c400080250016308c50f400b8002009436f88c11646002c00f800709e608e40108ef480171b7c46087f116462bfc012800b00021b7c45f8af311821fc457f8925146a460c7118018801742fc0098ae1001e002a009c6df11821b043618012801f1afc2d585a91dda003a012c00102a6276448089d113b62fdc36f81cf0c6e230446388bf11922c8c54c8af30ef21c247ce839f0f59004e5b58aff1646144441090bf1cde0332008c12516c600fa005c6e11182144436d88c1164642fc5b5885527f60a443598a3f05de041ca648cca8007139421b4001802600ac00080550006002c0a9801f005e1a2c00380ab00da00c43fe886d09e62fcc2d2807d05d23f543dc86c5004a423c44b87f9086a167c00880f3032500c60098003005e001c036800b02a6007c00082e9019d00be009802b0006007c000800b02a601ac02a84f300fa0ba403a8025005e21b48a1892d099200c414880b9160e0122018cf7915f2) (ReplayFast.packedGroup 3 0x3c03680ab0012001402a84f10b4a0282007c0050035000e0028115001e072c002802b0032000c02e801102e9003e002800b023e401408a400d800a01f2005c041000b002c006800f0dba22fc564801f000a363401f400d8016003402480130016001401f804b09f203d43708023118e22fc179814905ea2a6456481df0efd004e005800d003e007401e400d80161b7445f8af3000e005a005cbf7000a002c31886330c56269c48a86db118e22fc4658a9915e629845648777001a007c27c81df15ae0b9407a87eb08a2008c17982f504261aec16790c8801b18ac34580fc801702342f5800500161c8400f80071356)) (q (ReplayFast.packedGroup 2 0x1e001800500d5000e002800b0006001c055801f1886215c0c64003800600140158005022a1a2c005800d09f202145db808900120f3c337918323ea51dc474839d01e63d3a004c00b09f22edc04280091886215c43688e30f56450c18f85988013002c006863709360a440c3886a8007001408a802b0006) (ReplayFast.packedGroup 0 0x3800300160014015862b0001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464319 : (runProg 6 (evenMask 217) (s2464319,get4 s2464319 0) p2464319).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h27 h28 h32 h43 h44 h46 h47 h48 h51 h52 h58 h59 h61 h64 h91 h100 h114 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u107 := (R u43 Z2170 43)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2464319 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3577,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z896 u114 114),(R Z4116 u114 114),(R Z896 u114 114),(R Z896 u114 114)⟩,(R u1 Z1644 1),Z2733⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3782,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1074 6),Z1889,(R Z2853 u115 115)⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3907,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,(R u121 Z1260 121),(R u57 Z2083 57),(R Z3104 u122 122)⟩,⟨⟨(R u7 Z697 7),Z3998,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1480 u125 125),(R Z2376 u112 112),Z3355⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3627,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z952,(R Z4152 u114 114),Z952,Z952⟩,Z1687,Z2758⟩,⟨⟨(R u1 Z382 1),Z3824,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1113 7),(R u70 Z1935 70),Z2890⟩,⟨⟨Z576,Z3933,Z576,Z576⟩,Z1303,Z2150,Z3211⟩,⟨⟨(R u48 Z746 48),(R Z4020 u100 100),(R u48 Z746 48),(R u48 Z746 48)⟩,Z1499,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3415⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3689,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1000,(R Z1744 u114 114),Z2783⟩,⟨⟨Z431,Z3859,Z431,Z431⟩,(R u71 Z1153 71),(R u7 Z1974 7),(R u57 Z2927 57)⟩,⟨⟨Z613,Z3952,Z613,Z613⟩,(R (R u27 Z1348 27) u59 59),Z2265,Z3257⟩,⟨⟨(R u1 Z806 1),Z4044,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 (R u27 Z1535 27) 32),Z2551,Z3489⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3733,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1039,(R (R Z1824 u44 44) u52 52),(R u51 Z2812 51)⟩,⟨⟨Z466,Z3881,Z466,Z466⟩,(R Z1210 u96 96),Z2023,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u6 Z650 6),Z3976,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1453 u61 61),Z2311,Z3319⟩,⟨⟨Z849,Z4081,Z849,Z849⟩,Z1576,(R (R u51 Z2620 51) u59 59),Z3528⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3591,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u51 Z902 51),Z4121,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u1 Z1653 1),Z2742⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3787,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1086 70),(R Z1900 u69 69),(R Z2858 u115 115)⟩,⟨⟨Z529,(R Z3915 u100 100),Z529,Z529⟩,Z1274,(R u121 Z2107 121),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z714 71),Z4006,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1484 32),(R Z2381 u112 112),Z3375⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3641,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z975 u28 28) u52 52),Z4161,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1698,Z2762⟩,⟨⟨(R u65 Z396 65),Z3829,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1122 7),(R u70 Z1944 70),Z2899⟩,⟨⟨Z580,Z3937,Z580,Z580⟩,(R Z1318 u122 122),Z2161,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4027,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1513,(R u57 Z2496 57),Z3434⟩⟩,⟨⟨⟨Z163,Z3707,Z163,Z163⟩,Z1004,(R u51 Z1749 51),Z2794⟩,⟨⟨Z440,Z3863,Z440,Z440⟩,Z1163,(R u71 Z1994 71),(R u121 Z2937 121)⟩,⟨⟨Z622,Z3958,Z622,Z622⟩,Z1421,(R (R (R Z2274 u100 100) u107 107) u112 112),(R Z3261 u125 125)⟩,⟨⟨Z814,Z4049,Z814,Z814⟩,(R u32 (R u27 Z1539 27) 32),(R (R Z2565 u52 52) u58 58),Z3508⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3756,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1048,Z1857,(R u51 Z2818 51)⟩,⟨⟨Z472,Z3885,Z472,Z472⟩,(R u57 (R u27 Z1220 27) 57),(R (R Z2059 u100 100) u112 112),Z3085⟩,⟨⟨(R u70 Z668 70),Z3980,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1457,(R Z2323 u125 125),Z3325⟩,⟨⟨Z856,Z4087,Z856,Z856⟩,(R Z1584 u96 96),(R (R (R Z2697 u100 100) u114 114) u115 115),Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z909 27),Z4136,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1661,(R Z2750 u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3801,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1095 70),Z1905,Z2875⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3921,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R (R Z1291 u28 28) u58 58),Z2126,Z3198⟩,⟨⟨(R u71 Z723 71),Z4010,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1488,(R (R Z2430 u107 107) u112 112),Z3382⟩⟩,⟨⟨⟨Z88,Z3656,Z88,Z88⟩,⟨Z986,Z4165,Z986,Z986⟩,Z1705,Z2767⟩,⟨⟨(R u65 Z408 65),Z3833,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1130 7),(R u70 Z1950 70),Z2904⟩,⟨⟨Z593,Z3942,Z593,Z593⟩,(R u27 Z1333 27),(R Z2168 u122 122),Z3243⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4031,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1525,(R u57 (R u51 Z2503 51) 57),Z3443⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3713,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1022,(R u51 (R u43 Z1760 43) 51),(R Z2804 u114 114)⟩,⟨⟨Z450,Z3873,Z450,Z450⟩,(R u32 Z1174 32),(R u71 Z2003 71),(R u121 Z2944 121)⟩,⟨⟨(R Z630 u69 69),(R Z3966 u114 114),(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1426 u91 91) u96 96),(R (R (R Z2300 u46 46) u47 47) u61 61),Z3295⟩,⟨⟨(R u65 Z830 65),(R Z4056 u114 114),(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1544 32),(R u51 Z2607 51),Z3514⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3761,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1056 u69 69),(R Z1874 u5 5),Z2830⟩,⟨⟨(R u27 Z480 27),Z3898,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u57 (R u27 Z1229 27) 57),(R u57 (R u43 Z2067 43) 57),Z3095⟩,⟨⟨(R u70 Z676 70),Z3984,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1465,(R Z2328 u125 125),Z3333⟩,⟨⟨Z866,(R Z4104 u100 100),Z866,Z866⟩,(R u32 Z1595 32),Z2706,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3617,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z925,(R Z4148 u114 114),Z925,Z925⟩,(R u65 Z1676 65),Z2754⟩,⟨⟨(R u1 Z373 1),Z3810,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1102 70),(R u6 Z1918 6),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z568,Z3929,Z568,Z568⟩,(R (R Z1295 u28 28) u58 58),(R (R Z2141 u44 44) u58 58),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u71 Z730 71),Z4014,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1493 32),(R (R u48 (R (R (R Z2456 u44 44) u46 46) u47 47) 48) u64 64),Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3665,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z992,Z1716,Z2776⟩,⟨⟨Z417,Z3840,Z417,Z417⟩,(R u71 Z1146 71),(R u7 Z1962 7),Z2909⟩,⟨⟨(R Z602 u5 5),Z3946,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R (R (R (R u43 Z2193 43) u44 44) u47 47) u59 59),Z3247⟩,⟨⟨(R u1 Z798 1),Z4037,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1530 u96 96),(R u121 Z2532 121),Z3479⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3719,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1032,Z1800,Z2808⟩,⟨⟨Z457,Z3877,Z457,Z457⟩,Z1190,Z2014,Z3052⟩,⟨⟨(R u6 Z638 6),Z3972,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1445,Z2304,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨(R u65 Z837 65),Z4061,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1549,(R (R (R u51 Z2616 51) u52 52) u59 59),Z3521⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3775,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1067 6),Z1881,Z2840⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3903,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,(R u57 Z1235 57),(R u57 (R u43 Z2076 43) 57),(R Z3099 u122 122)⟩,⟨⟨Z686,(R Z3992 u100 100),Z686,Z686⟩,(R Z1476 u125 125),Z2363,Z3341⟩,⟨⟨Z876,(R Z4110 u100 100),Z876,Z876⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2727,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3578,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z897 u114 114),Z4118,(R Z897 u114 114),(R Z897 u114 114)⟩,(R u1 Z1647 1),Z2736⟩,⟨⟨Z315,Z3783,Z315,Z315⟩,(R u6 Z1076 6),Z1890,(R Z2854 u115 115)⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3908,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,(R u121 Z1261 121),(R u121 Z2096 121),Z3158⟩,⟨⟨(R u7 Z700 7),(R Z4001 u114 114),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1481,(R Z2377 u112 112),Z3357⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3632,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z954,Z4158,Z954,Z954⟩,Z1693,Z2759⟩,⟨⟨(R u1 Z383 1),Z3826,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1116 7),(R u70 Z1938 70),Z2896⟩,⟨⟨Z577,Z3934,Z577,Z577⟩,Z1307,Z2154,(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4021,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1500,Z2488,Z3417⟩⟩,⟨⟨⟨Z141,Z3690,Z141,Z141⟩,Z1001,(R (R Z1745 u100 100) u114 114),Z2787⟩,⟨⟨Z433,Z3860,Z433,Z433⟩,(R u71 Z1155 71),(R u7 Z1977 7),(R u57 Z2928 57)⟩,⟨⟨Z616,(R Z3955 u100 100),Z616,Z616⟩,Z1415,(R (R (R Z2270 u100 100) u107 107) u112 112),(R Z3258 u125 125)⟩,⟨⟨(R u1 Z808 1),Z4045,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1536 32),Z2560,Z3491⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3735,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1041,(R (R Z1825 u44 44) u52 52),(R u51 Z2813 51)⟩,⟨⟨Z468,Z3882,Z468,Z468⟩,(R Z1213 u96 96),(R u48 Z2025 48),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u70 Z661 70),Z3977,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1454 u61 61),Z2313,Z3320⟩,⟨⟨Z850,(R Z4083 u114 114),Z850,Z850⟩,(R (R Z1581 u91 91) u96 96),Z2691,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z903 27),Z4122,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u1 Z1655 1),Z2745⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3789,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1089 70),(R Z1901 u69 69),Z2859⟩,⟨⟨Z532,(R Z3916 u100 100),Z532,Z532⟩,Z1275,(R u121 Z2109 121),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨(R u71 Z717 71),Z4007,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1485 32),Z2422,Z3376⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3652,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z976 u28 28) u52 52),Z4162,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1699,Z2764⟩,⟨⟨(R u65 Z399 65),Z3830,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1126 7),(R u70 Z1946 70),Z2900⟩,⟨⟨Z583,Z3938,Z583,Z583⟩,(R Z1319 u122 122),(R Z2164 u122 122),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4028,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1514,(R u57 Z2497 57),Z3437⟩⟩,⟨⟨⟨Z164,Z3708,Z164,Z164⟩,Z1008,(R u43 Z1751 43),(R Z2800 u114 114)⟩,⟨⟨Z442,Z3864,Z442,Z442⟩,Z1164,(R u71 Z1999 71),(R u121 Z2938 121)⟩,⟨⟨Z625,Z3961,Z625,Z625⟩,(R (R Z1422 u91 91) u96 96),Z2276,(R Z3263 u125 125)⟩,⟨⟨(R u65 Z824 65),(R Z4051 u100 100),(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 (R u27 Z1540 27) 32),(R Z2566 u58 58),Z3509⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3758,(R u7 Z297 7),(R u7 Z297 7)⟩,(R Z1051 u69 69),Z1860,(R u51 Z2819 51)⟩,⟨⟨Z473,Z3886,Z473,Z473⟩,(R u57 Z1223 57),(R (R Z2062 u100 100) u112 112),Z3086⟩,⟨⟨(R u70 Z670 70),Z3981,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1459,(R Z2325 u125 125),Z3327⟩,⟨⟨Z858,Z4088,Z858,Z858⟩,(R (R Z1585 u91 91) u96 96),Z2700,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u51 Z911 51),Z4137,(R u51 Z911 51),(R u51 Z911 51)⟩,(R u65 Z1670 65),(R Z2751 u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3803,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1097 70),(R u6 Z1909 6),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3922,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R (R Z1292 u28 28) u58 58),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3199⟩,⟨⟨(R u71 Z726 71),Z4011,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1490,(R (R Z2431 u107 107) u112 112),Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3658,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z987,Z4166,Z987,Z987⟩,Z1707,Z2768⟩,⟨⟨(R u65 Z409 65),Z3835,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u71 Z1139 71),(R u70 Z1951 70),Z2906⟩,⟨⟨Z596,Z3943,Z596,Z596⟩,(R u27 Z1334 27),(R Z2169 u122 122),Z3244⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z4032,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1526,(R u57 Z2505 57),Z3445⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3715,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1025 u5 5),(R u51 (R u43 Z1763 43) 51),(R Z2805 u114 114)⟩,⟨⟨Z451,Z3874,Z451,Z451⟩,(R u32 Z1178 32),(R u71 Z2004 71),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R Z631 u69 69),Z3969,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1428,(R (R Z2301 u46 46) u61 61),Z3301⟩,⟨⟨(R u65 Z832 65),Z4058,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u27 Z1545 27),(R u51 Z2610 51),Z3515⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3762,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1057,(R Z1875 u5 5),Z2834⟩,⟨⟨(R u43 Z481 43),Z3900,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u57 (R u27 Z1231 27) 57),(R u57 Z2070 57),Z3096⟩,⟨⟨(R u70 Z677 70),Z3987,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1466,Z2360,Z3335⟩,⟨⟨Z868,(R (R Z4106 u100 100) u114 114),Z868,Z868⟩,(R u32 Z1601 32),(R Z2721 u61 61),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3619,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z949 u91 91) u115 115),(R Z4149 u114 114),(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,(R u65 Z1682 65),Z2755⟩,⟨⟨(R u1 Z376 1),Z3811,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1103 70),(R u6 Z1921 6),Z2886⟩,⟨⟨Z569,Z3930,Z569,Z569⟩,Z1296,(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u71 Z732 71),Z4015,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1494 32),(R (R u48 (R (R (R Z2458 u44 44) u46 46) u47 47) 48) u64 64),Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3666,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z993,Z1724,Z2777⟩,⟨⟨Z421,Z3841,Z421,Z421⟩,(R u71 Z1148 71),(R u7 Z1965 7),Z2910⟩,⟨⟨Z609,Z3947,Z609,Z609⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3254⟩,⟨⟨(R u1 Z800 1),Z4039,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1531 u96 96),(R (R Z2537 u114 114) u115 115),Z3483⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3721,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1034,Z1803,Z2809⟩,⟨⟨Z459,Z3878,Z459,Z459⟩,Z1193,(R u48 Z2016 48),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z641 6),Z3973,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1449,Z2306,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨Z840,Z4062,Z840,Z840⟩,Z1550,(R (R u51 Z2617 51) u52 52),Z3522⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3776,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1069 6),Z1883,Z2841⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3904,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,(R u121 Z1249 121),(R u57 (R u43 Z2078 43) 57),(R Z3100 u122 122)⟩,⟨⟨(R u7 Z688 7),Z3993,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1477 u125 125),Z2365,Z3351⟩,⟨⟨Z882,(R Z4111 u100 100),Z882,Z882⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2729,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3579,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z898,Z4119,Z898,Z898⟩,(R u1 Z1649 1),Z2738⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3784,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1077 6),Z1892,(R Z2855 u115 115)⟩,⟨⟨Z527,Z3911,Z527,Z527⟩,(R Z1263 u91 91),(R u121 Z2098 121),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z703 7),(R Z4002 u114 114),(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1482 32),(R Z2378 u112 112),Z3372⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3633,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z957,Z4159,Z957,Z957⟩,Z1695,Z2760⟩,⟨⟨(R u1 Z385 1),Z3827,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1118 7),(R u70 Z1940 70),Z2897⟩,⟨⟨Z578,Z3935,Z578,Z578⟩,Z1312,Z2156,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u32 Z751 32),Z4023,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1506,(R u57 (R u51 Z2490 51) 57),Z3432⟩⟩,⟨⟨⟨Z161,Z3692,Z161,Z161⟩,Z1002,Z1746,Z2788⟩,⟨⟨Z434,Z3861,Z434,Z434⟩,(R u71 Z1156 71),(R u71 Z1988 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z618,(R Z3956 u100 100),Z618,Z618⟩,Z1416,(R (R (R Z2271 u100 100) u107 107) u112 112),(R Z3259 u125 125)⟩,⟨⟨(R u1 Z809 1),Z4046,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1537 32),(R (R Z2562 u52 52) u58 58),Z3495⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3737,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1043,Z1852,Z2814⟩,⟨⟨Z469,Z3883,Z469,Z469⟩,(R Z1214 u96 96),(R u48 Z2028 48),Z3083⟩,⟨⟨(R u70 Z664 70),Z3978,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1455,Z2315,Z3321⟩,⟨⟨Z852,Z4085,Z852,Z852⟩,(R (R Z1582 u91 91) u96 96),(R (R (R Z2694 u100 100) u114 114) u115 115),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u51 Z905 51),(R Z4133 u114 114),(R u51 Z905 51),(R u51 Z905 51)⟩,(R u1 Z1656 1),(R Z2747 u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3791,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1091 70),(R Z1902 u69 69),Z2862⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3917,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1277,(R Z2112 u107 107),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨(R u71 Z720 71),Z4008,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1486,Z2424,Z3378⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3653,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z977 u28 28) u52 52),Z4163,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1701,Z2765⟩,⟨⟨(R u65 Z403 65),Z3831,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u7 Z1127 7),(R u70 Z1947 70),Z2902⟩,⟨⟨Z587,Z3940,Z587,Z587⟩,(R Z1320 u122 122),(R Z2166 u122 122),(R (R (R Z3237 u47 47) u59 59) u61 61)⟩,⟨⟨Z766,Z4029,Z766,Z766⟩,Z1516,(R u57 (R u51 Z2499 51) 57),Z3439⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3710,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1013,(R u51 Z1752 51),(R Z2801 u114 114)⟩,⟨⟨Z443,Z3866,Z443,Z443⟩,(R u32 Z1168 32),(R u71 Z2000 71),(R u121 Z2942 121)⟩,⟨⟨(R Z627 u69 69),Z3962,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1423 u91 91) u96 96),(R (R (R Z2297 u46 46) u47 47) u61 61),Z3291⟩,⟨⟨(R u65 Z826 65),Z4052,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 (R u27 Z1541 27) 32),(R (R Z2567 u52 52) u58 58),Z3510⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3759,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1053 u69 69),Z1866,(R u51 Z2823 51)⟩,⟨⟨Z474,Z3896,Z474,Z474⟩,(R u57 Z1225 57),(R (R Z2063 u100 100) u112 112),Z3087⟩,⟨⟨(R u70 Z673 70),Z3982,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1460,(R Z2326 u125 125),Z3328⟩,⟨⟨Z860,Z4089,Z860,Z860⟩,(R u32 Z1589 32),Z2703,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u51 (R u27 Z913 27) 51),Z4138,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,(R u65 Z1673 65),(R Z2752 u125 125)⟩,⟨⟨Z368,Z3805,Z368,Z368⟩,(R u70 Z1099 70),(R u6 Z1912 6),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z562,(R Z3925 u114 114),Z562,Z562⟩,(R (R Z1293 u28 28) u58 58),(R (R Z2139 u44 44) u46 46),Z3200⟩,⟨⟨(R u71 Z727 71),Z4012,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1491,(R Z2432 u112 112),Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3661,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z989,Z4167,Z989,Z989⟩,Z1710,Z2770⟩,⟨⟨(R u65 Z411 65),Z3837,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1142 71),Z1952,Z2907⟩,⟨⟨Z599,Z3944,Z599,Z599⟩,(R u27 Z1336 27),(R u43 Z2185 43),Z3245⟩,⟨⟨Z792,Z4034,Z792,Z792⟩,(R Z1528 u96 96),(R u57 Z2506 57),Z3446⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3716,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1027 u5 5),(R (R (R Z1796 u100 100) u107 107) u115 115),Z2806⟩,⟨⟨Z453,Z3875,Z453,Z453⟩,(R u32 Z1181 32),Z2005,(R u121 Z3026 121)⟩,⟨⟨Z633,Z3970,Z633,Z633⟩,Z1434,(R (R Z2302 u47 47) u61 61),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u65 Z834 65),Z4059,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u27 Z1546 27),(R u51 Z2613 51),Z3517⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3763,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1060 6),(R Z1876 u5 5),Z2835⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3901,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,(R u57 (R u27 Z1232 27) 57),(R u57 Z2072 57),Z3097⟩,⟨⟨(R u70 Z679 70),Z3988,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1468,Z2361,Z3337⟩,⟨⟨Z872,(R Z4108 u100 100),Z872,Z872⟩,(R u32 (R Z1608 u28 28) 32),(R Z2722 u61 61),Z3568⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3620,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z950 u91 91) u115 115),(R Z4150 u114 114),(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,(R u65 Z1684 65),Z2756⟩,⟨⟨(R u1 Z377 1),Z3817,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1105,(R u6 Z1924 6),Z2887⟩,⟨⟨Z574,Z3931,Z574,Z574⟩,Z1298,Z2144,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z735,Z4016,Z735,Z735⟩,(R u32 Z1496 32),(R (R u48 (R (R Z2459 u46 46) u47 47) 48) u64 64),Z3412⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3670,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z998,(R (R Z1742 u100 100) u114 114),Z2781⟩,⟨⟨Z424,Z3854,Z424,Z424⟩,(R u71 Z1150 71),(R u7 Z1968 7),Z2911⟩,⟨⟨Z610,Z3948,Z610,Z610⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R (R (R u43 Z2195 43) u44 44) u47 47) u59 59),Z3255⟩,⟨⟨(R u1 Z802 1),(R Z4041 u114 114),(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1533 u96 96),Z2547,Z3486⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3722,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1035,(R (R Z1820 u44 44) u52 52),Z2810⟩,⟨⟨Z460,Z3879,Z460,Z460⟩,Z1196,(R u48 Z2019 48),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z644 6),Z3974,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1450 u61 61),Z2307,Z3317⟩,⟨⟨Z845,(R Z4078 u100 100),Z845,Z845⟩,(R u27 Z1553 27),(R (R (R u51 Z2618 51) u52 52) u59 59),Z3524⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3778,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1071 6),Z1884,Z2846⟩,⟨⟨Z501,Z3905,Z501,Z501⟩,(R u121 Z1251 121),(R u57 (R u43 Z2080 43) 57),(R Z3101 u122 122)⟩,⟨⟨(R u7 Z691 7),Z3994,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1478 u125 125),Z2372,Z3352⟩,⟨⟨(R Z894 u114 114),(R Z4112 u100 100),(R Z894 u114 114),(R Z894 u114 114)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2730,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3589,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z900 27),Z4120,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u1 Z1650 1),Z2739⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3786,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1079,Z1895,(R Z2857 u115 115)⟩,⟨⟨Z528,Z3912,Z528,Z528⟩,Z1269,(R u121 Z2100 121),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z709 u47 47),Z4005,(R Z709 u47 47),(R Z709 u47 47)⟩,(R u32 Z1483 32),(R Z2379 u112 112),Z3373⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3635,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R (R Z973 u28 28) u52 52),Z4160,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1696,Z2761⟩,⟨⟨(R u1 Z386 1),Z3828,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1120 7),(R u70 Z1941 70),Z2898⟩,⟨⟨Z579,Z3936,Z579,Z579⟩,(R Z1317 u122 122),Z2158,(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩,⟨⟨(R u48 Z752 48),(R Z4025 u114 114),(R u48 Z752 48),(R u48 Z752 48)⟩,Z1512,(R u57 Z2493 57),Z3433⟩⟩,⟨⟨⟨Z162,Z3696,Z162,Z162⟩,Z1003,(R u43 Z1748 43),Z2793⟩,⟨⟨Z437,Z3862,Z437,Z437⟩,Z1158,(R u71 Z1993 71),(R u121 Z2936 121)⟩,⟨⟨Z619,Z3957,Z619,Z619⟩,Z1417,(R (R Z2272 u107 107) u112 112),(R Z3260 u125 125)⟩,⟨⟨(R u1 Z811 1),Z4047,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1538 32),(R (R Z2563 u52 52) u58 58),Z3496⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3739,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1045,Z1853,(R u51 Z2817 51)⟩,⟨⟨Z471,Z3884,Z471,Z471⟩,Z1216,Z2034,Z3084⟩,⟨⟨(R u70 Z667 70),Z3979,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1456,Z2317,Z3323⟩,⟨⟨Z854,Z4086,Z854,Z854⟩,(R (R Z1583 u91 91) u96 96),(R (R (R Z2696 u100 100) u114 114) u115 115),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3602,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u51 (R u27 Z907 27) 51),Z4135,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,(R u1 Z1659 1),(R Z2748 u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3792,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1093 70),(R Z1903 u69 69),Z2869⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3918,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1286,Z2117,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u71 Z721 71),Z4009,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1487,(R (R Z2429 u107 107) u112 112),Z3380⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3654,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z981,Z4164,Z981,Z981⟩,Z1704,Z2766⟩,⟨⟨(R u65 Z405 65),Z3832,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1129 7),(R u70 Z1949 70),Z2903⟩,⟨⟨Z590,Z3941,Z590,Z590⟩,(R Z1321 u122 122),(R Z2167 u122 122),Z3242⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4030,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1517,(R u57 (R u51 Z2502 51) 57),Z3441⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3712,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1017,(R u51 (R u43 Z1754 43) 51),(R Z2802 u114 114)⟩,⟨⟨Z446,Z3868,Z446,Z446⟩,(R u32 Z1172 32),(R u71 Z2002 71),(R u121 Z2943 121)⟩,⟨⟨(R Z628 u69 69),(R Z3965 u114 114),(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1424 u91 91) u96 96),(R (R (R Z2299 u46 46) u47 47) u61 61),Z3292⟩,⟨⟨(R u65 Z828 65),Z4054,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1543 32),(R u51 Z2606 51),Z3512⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3760,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1055 u69 69),Z1869,(R u51 Z2824 51)⟩,⟨⟨(R u27 Z477 27),Z3897,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u57 Z1226 57),Z2064,Z3088⟩,⟨⟨(R u70 Z674 70),Z3983,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1462,(R Z2327 u125 125),Z3331⟩,⟨⟨Z863,(R Z4102 u100 100),Z863,Z863⟩,(R u32 Z1590 32),Z2704,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3616,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u51 (R u27 Z916 27) 51),Z4139,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,(R u65 Z1675 65),Z2753⟩,⟨⟨(R u1 Z370 1),Z3806,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1100 70),(R u6 Z1915 6),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z566,(R Z3926 u114 114),Z566,Z566⟩,(R Z1294 u58 58),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3204⟩,⟨⟨(R u71 Z729 71),Z4013,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1492 32),(R (R Z2433 u107 107) u112 112),Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3663,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z990,Z1715,Z2771⟩,⟨⟨(R u65 Z412 65),Z3839,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u71 Z1144 71),Z1958,Z2908⟩,⟨⟨(R Z601 u5 5),Z3945,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1339 27),(R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59),Z3246⟩,⟨⟨(R u1 Z795 1),(R Z4036 u100 100),(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1529 u96 96),(R u121 Z2531 121),Z3463⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3718,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1028 u5 5),(R (R (R Z1797 u100 100) u107 107) u115 115),(R u51 Z2807 51)⟩,⟨⟨Z454,Z3876,Z454,Z454⟩,Z1186,Z2011,(R (R (R Z3050 u91 91) u107 107) u115 115)⟩,⟨⟨(R u6 Z635 6),Z3971,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1440,Z2303,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R u65 Z835 65),Z4060,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u27 Z1547 27),(R (R (R u51 Z2615 51) u52 52) u59 59),Z3519⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3764,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1063 6),Z1880,Z2836⟩,⟨⟨(R u27 Z486 27),Z3902,(R u27 Z486 27),(R u27 Z486 27)⟩,(R u57 Z1234 57),(R u57 Z2074 57),Z3098⟩,⟨⟨Z682,(R Z3991 u100 100),Z682,Z682⟩,Z1471,Z2362,Z3339⟩,⟨⟨Z873,(R Z4109 u100 100),Z873,Z873⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R Z2725 u61 61),Z3569⟩⟩⟩,⟨⟨⟨⟨Z35,Z3623,Z35,Z35⟩,⟨Z951,(R Z4151 u114 114),Z951,Z951⟩,(R u65 Z1685 65),Z2757⟩,⟨⟨(R u1 Z379 1),Z3823,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1110,(R Z1926 u46 46),Z2889⟩,⟨⟨Z575,Z3932,Z575,Z575⟩,Z1301,Z2147,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z739,Z4018,Z739,Z739⟩,(R u32 Z1497 32),(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3413⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3672,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z999,(R (R Z1743 u100 100) u114 114),Z2782⟩,⟨⟨Z427,Z3858,Z427,Z427⟩,(R u71 Z1152 71),(R u7 Z1971 7),(R u57 Z2926 57)⟩,⟨⟨Z612,Z3951,Z612,Z612⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R (R u43 Z2196 43) u47 47) u59 59),Z3256⟩,⟨⟨(R u1 Z804 1),Z4043,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1534,Z2548,Z3488⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3724,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1037,(R (R Z1823 u44 44) u52 52),(R u51 Z2811 51)⟩,⟨⟨Z463,Z3880,Z463,Z463⟩,Z1202,(R u48 Z2022 48),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z647 6),Z3975,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1451 u61 61),Z2309,Z3318⟩,⟨⟨Z847,Z4079,Z847,Z847⟩,Z1575,(R (R (R u51 Z2619 51) u52 52) u59 59),Z3525⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3780,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1073 6),Z1886,Z2847⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3906,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,(R u121 Z1252 121),(R u57 Z2081 57),(R Z3102 u122 122)⟩,⟨⟨(R u7 Z694 7),Z3997,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1479 u125 125),Z2374,Z3353⟩,⟨⟨(R Z895 u114 114),Z4114,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1640,Z2732,Z3575⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464319 ok2464319)
