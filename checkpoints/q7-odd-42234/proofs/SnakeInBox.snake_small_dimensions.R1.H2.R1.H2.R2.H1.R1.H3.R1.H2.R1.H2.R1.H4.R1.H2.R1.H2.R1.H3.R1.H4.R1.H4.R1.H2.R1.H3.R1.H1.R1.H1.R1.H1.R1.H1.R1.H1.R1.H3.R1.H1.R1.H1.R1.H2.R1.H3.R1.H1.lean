import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3277077) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 1786001) (lf 15235113123) (lf 15235113123)) (lf 103916399665325) (lf 8523604055)) (node (node (lf 647175) (lf 3277119) (lf 647175) (lf 647175)) (node (lf 8560118009301034123400) (lf 15704342600) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15235375299) (lf 131407277777063)) (node (node (lf 7822230220957683957892) (lf 3539303) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12819226791) (lf 1053962173398221003) (lf 8523735143)) (node (node (lf 4093911069) (lf 14228168788) (lf 4093911069) (lf 4093911069)) (lf 1396149973103820822) (lf 119311307415701) (lf 139104127525053))) (node (node (node (lf 873787397950718084) (lf 3244321) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 774711505958748292) (lf 10201137176) (lf 774711505958748292) (lf 774711505958748292)) (lf 8523341883) (lf 1144036915530023070)) (node (node (lf 139273) (lf 3424585) (lf 139273) (lf 139273)) (node (lf 129204361715875) (lf 136353804124246) (lf 129204361715875) (lf 129204361715875)) (lf 112163408068740) (lf 61030076801067)) (node (node (lf 963857191810515078) (lf 3359091) (lf 963857191810515078) (lf 963857191810515078)) (lf 3959857203) (lf 15906611405) (lf 140203773485231)) (node (node (lf 1302559) (lf 17046741118) (lf 1302559) (lf 1302559)) (lf 12416622745) (lf 119311441649815) (lf 140203773386943))) (node (node (node (lf 1237127) (lf 3506473) (lf 1237127) (lf 1237127)) (node (lf 127005338427555) (lf 11275108392) (lf 127005338427555) (lf 127005338427555)) (lf 17248542905) (lf 6778806307)) (node (node (lf 10134659219) (lf 3473749) (lf 10134659219) (lf 10134659219)) (node (lf 7315234853) (lf 138553901154406) (lf 7315234853) (lf 7315234853)) (lf 118211393151171) (lf 1062978719843958954)) (node (node (lf 119307280490633) (lf 3375485) (lf 119307280490633) (lf 119307280490633)) (lf 33538661834773) (lf 16040714443) (lf 202317387923504)) (node (node (lf 12819095707) (lf 14228185172) (lf 12819095707) (lf 12819095707)) (lf 11584834534455803985946) (lf 122610379350219) (lf 3260675))) (node (node (node (lf 9887797121271134814212) (lf 3473717) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10920724719606218129416) (lf 139650057355316) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1153024871049330848) (lf 59930162274341)) (node (node (lf 46732801187861) (lf 3473761) (lf 46732801187861) (lf 46732801187861)) (lf 4228259887) (lf 1663051) (lf 8389500973)) (node (node (lf 120407060603027) (lf 1106053) (lf 120407060603027) (lf 120407060603027)) (lf 103916265447573) (lf 5704933395) (lf 136904835801273)) (node (node (lf 2617548835) (lf 17046757502) (lf 2617548835) (lf 2617548835)) (lf 855786745484361882) (lf 68725718556701) (lf 3195149)))) (node (node (node (node (lf 548883) (lf 3375385) (lf 548883) (lf 548883)) (node (lf 55528357404707) (lf 15436226662) (lf 55528357404707) (lf 55528357404707)) (lf 139100906021021) (lf 69825364418639)) (node (node (lf 9961593105864873607174) (lf 3178821) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831877675) (lf 117661971955796) (lf 58827831877675) (lf 58827831877675)) (lf 55530236715075) (lf 1071984270166999206)) (node (node (lf 2080579607) (lf 3457387) (lf 2080579607) (lf 2080579607)) (lf 1450033) (lf 5436448837) (lf 8523735087)) (node (node (lf 6241624093) (lf 1785989) (lf 6241624093) (lf 6241624093)) (lf 1515577) (lf 118761551593620) (lf 1153060608667254972))) (node (node (node (lf 303109) (lf 3178789) (lf 303109) (lf 303109)) (node (lf 2751782947) (lf 10201366552) (lf 2751782947) (lf 2751782947)) (lf 8523341855) (lf 6376005665)) (node (node (lf 1187977) (lf 3162443) (lf 1187977) (lf 1187977)) (node (lf 1053937981860438178) (lf 15436824678) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1630279) (lf 131407546245347)) (node (node (lf 31338296188951) (lf 3506547) (lf 31338296188951) (lf 31338296188951)) (lf 417827) (lf 5436465223) (lf 1144045712696983726)) (node (node (lf 6375612447) (lf 1187975) (lf 6375612447) (lf 6375612447)) (lf 136901614280857) (lf 118761685827734) (lf 1153061708313116862))) (node (node (node (lf 40134926082057) (lf 3244331) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663461) (lf 138549740404776) (lf 26940786663461) (lf 26940786663461)) (lf 17248526521) (lf 7181459523)) (node (node (lf 12013723795) (lf 3408215) (lf 12013723795) (lf 12013723795)) (node (lf 12684992683) (lf 139653681234026) (lf 12684992683) (lf 12684992683)) (lf 963883583311200390) (lf 8389501035)) (node (node (lf 7969714099905612644488) (lf 3473789) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339638464533) (lf 8781650092566125297862) (lf 203416228479026)) (node (node (lf 14966841503) (lf 1785991) (lf 14966841503) (lf 14966841503)) (lf 105016045559963) (lf 122060556427466) (lf 3326211))) (node (node (node (lf 1286277) (lf 3408183) (lf 1286277) (lf 1286277)) (node (lf 101716705222823) (lf 14631256122) (lf 101716705222823) (lf 101716705222823)) (lf 5570601027) (lf 13134568224772871192612)) (node (node (lf 86321931657363) (lf 3309923) (lf 86321931657363) (lf 86321931657363)) (lf 7449468971) (lf 1486246156383649867) (lf 139104127639757)) (node (node (lf 120409073901723) (lf 1187973) (lf 120409073901723) (lf 120409073901723)) (lf 846777897163571364) (lf 1744981) (lf 136904768684216)) (node (node (lf 2886000675) (lf 11275477032) (lf 2886000675) (lf 2886000675)) (lf 68723570860085) (lf 121510733455517) (lf 3326221)))) (node (node (node (node (lf 1335429) (lf 3490073) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 16644186232) (lf 55528894308389) (lf 55528894308389)) (lf 16980091053) (lf 122610245099679)) (node (node (lf 1302663) (lf 3342661) (lf 1302663) (lf 1302663)) (node (lf 10994736874783114616866) (lf 128657088397396) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 46734412161093) (lf 136904835915945)) (node (node (lf 84023517438318590189256710) (lf 3285391) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11215841098488869093392) (lf 7315497029) (lf 69826438324271)) (node (node (lf 14832345243) (lf 15436128358) (lf 14832345243) (lf 14832345243)) (lf 3825541145) (lf 52232641470487) (lf 69826438225983))) (node (node (node (lf 1351813) (lf 3162407) (lf 1351813) (lf 1351813)) (node (lf 6912548903) (lf 138548666662936) (lf 6912548903) (lf 6912548903)) (lf 17114325179) (lf 193520355475488)) (node (node (lf 1204243) (lf 3342667) (lf 1204243) (lf 1204243)) (node (lf 3288703019) (lf 17047437438) (lf 3288703019) (lf 3288703019)) (lf 56630151028807) (lf 130307900137643)) (node (node (lf 10330428896601853558792) (lf 3408249) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12550840499) (lf 6375989323) (lf 7449976913)) (node (node (lf 4228112407) (lf 11275395112) (lf 4228112407) (lf 4228112407)) (lf 136901614182553) (lf 119311441764505) (lf 17249067257))) (node (node (node (lf 684626317392527492) (lf 3178801) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26940786663433) (lf 116560312827956) (lf 26940786663433) (lf 26940786663433)) (lf 17248493745) (lf 15504007363)) (node (node (lf 29138736029715) (lf 3539287) (lf 29138736029715) (lf 29138736029715)) (lf 15906250925) (lf 44535120453701) (lf 59930565189709)) (node (node (lf 7969822190145161560200) (lf 3383707) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11363446580124630417428) (lf 5436448841) (lf 3080313)) (node (node (lf 2214846489) (lf 15436144742) (lf 2214846489) (lf 2214846489)) (lf 105015911276715) (lf 122060489179290) (lf 3482023))) (node (node (node (lf 1679517) (lf 3522871) (lf 1679517) (lf 1679517)) (node (lf 97318121808009) (lf 136351925076026) (lf 97318121808009) (lf 97318121808009)) (lf 6644359235) (lf 1612349146651181126)) (node (node (lf 117110136283283) (lf 3457381) (lf 117110136283283) (lf 117110136283283)) (lf 91277957943850287122169894) (lf 129206375243971) (lf 130307833036972)) (node (node (lf 981886983952629915) (lf 11275378728) (lf 981886983952629915) (lf 981886983952629915)) (lf 846777897163456660) (lf 51132995510293) (lf 208915598770268)) (node (node (lf 11208532131) (lf 12483436602) (lf 11208532131) (lf 11208532131)) (lf 68723570810909) (lf 139103053717661) (lf 3260687)))) (node (node (node (node (lf 1597575) (lf 3244315) (lf 1597575) (lf 1597575)) (node (lf 95119098552483) (lf 17046839422) (lf 95119098552483) (lf 95119098552483)) (lf 9298010295745849426076) (lf 140202699579551)) (node (node (lf 1695903) (lf 3293511) (lf 1695903) (lf 1695903)) (node (lf 102815948431523) (lf 14631485526) (lf 102815948431523) (lf 102815948431523)) (lf 97926090784102505085681668) (lf 16644907176)) (node (node (lf 118208171532435) (lf 3441009) (lf 118208171532435) (lf 118208171532435)) (lf 11879686313) (lf 14832738507) (lf 140203773485287)) (node (node (lf 12684861589) (lf 16644087928) (lf 12684861589) (lf 12684861589)) (lf 66524279119913) (lf 1540282755446358038) (lf 1720444884026638398))) (node (node (node (lf 188423) (lf 3375401) (lf 188423) (lf 188423)) (node (lf 6912598055) (lf 11274879016) (lf 6912598055) (lf 6912598055)) (lf 140200551866527) (lf 1859683)) (node (node (lf 1812127763) (lf 3227987) (lf 1812127763) (lf 1812127763)) (node (lf 3288703013) (lf 16912449636) (lf 3288703013) (lf 3288703013)) (lf 56630687948871) (lf 129207851638955)) (node (node (lf 101715094462613) (lf 3506553) (lf 101715094462613) (lf 101715094462613)) (lf 12550824083) (lf 7449862223) (lf 202317522370608)) (node (node (lf 10805829783) (lf 12483354682) (lf 10805829783) (lf 10805829783)) (lf 34638710399003) (lf 119311374647448) (lf 3187075))) (node (node (node (lf 630801) (lf 3326257) (lf 630801) (lf 630801)) (node (lf 31338833158153) (lf 126455917625396) (lf 31338833158153) (lf 31338833158153)) (lf 1153025970829459632) (lf 1053968771877191842)) (node (node (lf 46732801122323) (lf 3318163) (lf 46732801122323) (lf 46732801122323)) (lf 8707709976289488486564) (lf 12101424440460528091144) (lf 8389501029)) (node (node (lf 1270031589472165906) (lf 3506559) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 101716973740197) (lf 14027440272) (lf 25233924152)) (node (node (lf 10805829785) (lf 16644104312) (lf 10805829785) (lf 10805829785)) (lf 855787295844221098) (lf 6241820701) (lf 3178761))) (node (node (node (lf 385041) (lf 3522875) (lf 385041) (lf 385041)) (node (lf 6789194545579406164104) (lf 14362001480) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13624713411) (lf 131407277777123)) (node (node (lf 117110136348821) (lf 3408231) (lf 117110136348821) (lf 117110136348821)) (lf 16040468655) (lf 129207314800843) (lf 7449960551)) (node (node (lf 1946378261) (lf 12483338298) (lf 1946378261) (lf 1946378261)) (lf 4228276247) (lf 12544200348022960848916) (lf 1711436585126035516)) (node (node (lf 11476983971) (lf 14228267092) (lf 11476983971) (lf 11476983971)) (lf 12685107381) (lf 1135028616763637916) (lf 3522835))))) (node (node (node (node (node (lf 155655) (lf 3211543) (lf 155655) (lf 155655)) (node (lf 1351717) (lf 819217) (lf 1351717) (lf 1351717)) (lf 103916399665309) (lf 6376054815)) (node (node (lf 385055) (lf 3350935) (lf 385055) (lf 385055)) (node (lf 8560118009301034107016) (lf 16643981384) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1017924579749298371) (lf 128108608413863)) (node (node (lf 7822230220957885309060) (lf 3359083) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 16040452263) (lf 1679437) (lf 7449927759)) (node (node (lf 6241394717) (lf 14362001413) (lf 6241394717) (lf 6241394717)) (lf 1396146674166186006) (lf 121510330671253) (lf 140754468831452))) (node (node (node (lf 1089541) (lf 3277089) (lf 1089541) (lf 1089541)) (node (lf 810740302977712260) (lf 116558433779736) (lf 810740302977712260) (lf 810740302977712260)) (lf 69823216705583) (lf 1144036915261587614)) (node (node (lf 270353) (lf 3457353) (lf 270353) (lf 270353)) (node (lf 129205167055019) (lf 138552827412566) (lf 129205167055019) (lf 129205167055019)) (lf 116561454579844) (lf 13355938164705535475786)) (node (node (lf 1253401) (lf 3391859) (lf 1253401) (lf 1253401)) (lf 3557187619) (lf 8707854109071898132676) (lf 140203773452495)) (node (node (lf 2214846491) (lf 139271) (lf 2214846491) (lf 2214846491)) (lf 16711622837) (lf 122060287959238) (lf 140754603065566))) (node (node (node (lf 1368199) (lf 3522857) (lf 1368199) (lf 1368199)) (node (lf 783718705347707014) (lf 126455112319016) (lf 783718705347707014) (lf 783718705347707014)) (lf 12819243169) (lf 7181492323)) (node (node (lf 10403094675) (lf 3490133) (lf 10403094675) (lf 10403094675)) (node (lf 7315365933) (lf 139653412798566) (lf 7315365933) (lf 7315365933)) (lf 127007486173379) (lf 1071985919098699946)) (node (node (lf 119309428007061) (lf 3391869) (lf 119309428007061) (lf 119309428007061)) (lf 29140480991253) (lf 14966972615) (lf 811091)) (node (node (lf 14966579355) (lf 14362001415) (lf 14966579355) (lf 14966579355)) (lf 11584825526706189451290) (lf 122610379350171) (lf 3285391))) (node (node (node (lf 1286289) (lf 3506485) (lf 1286289) (lf 1286289)) (node (lf 97318121824421) (lf 12482838586) (lf 97318121824421) (lf 97318121824421)) (lf 1597507) (lf 1603340847750594628)) (node (node (lf 83417800140907063963435012) (lf 3490145) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7449485359) (lf 58829174317131) (lf 68726792429645)) (node (node (lf 120409073885339) (lf 139269) (lf 120409073885339) (lf 120409073885339)) (lf 101716973625493) (lf 5839151171) (lf 140754200363224)) (node (node (lf 2885984291) (lf 10200743953) (lf 2885984291) (lf 2885984291)) (lf 1548349) (lf 12839492372788570325020) (lf 3244301)))) (node (node (node (node (lf 548899) (lf 3408153) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 15704342545) (lf 55528894275619) (lf 55528894275619)) (lf 12685058221) (lf 69825364418591)) (node (node (lf 1302673) (lf 3195205) (lf 1302673) (lf 1302673)) (node (lf 58827831894059) (lf 14631469140) (lf 58827831894059) (lf 58827831894059)) (lf 46734412128323) (lf 1044962122311188646)) (node (node (lf 5838675991) (lf 3309933) (lf 5838675991) (lf 5838675991)) (lf 3288719405) (lf 6241787981) (lf 69826438324327)) (node (node (lf 10805813403) (lf 819205) (lf 10805813403) (lf 10805813403)) (lf 3825639465) (lf 120960574849172) (lf 139104060407996))) (node (node (node (lf 565253) (lf 3195173) (lf 565253) (lf 565253)) (node (lf 56627600613411) (lf 126454038577176) (lf 56627600613411) (lf 56627600613411)) (lf 11732696719070832476190) (lf 6241787937)) (node (node (lf 1319057) (lf 3195211) (lf 1319057) (lf 1319057)) (node (lf 1053944578930204834) (lf 15705260138) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 47833655337027) (lf 131407546245323)) (node (node (lf 18143619751945) (lf 3539315) (lf 18143619751945) (lf 18143619751945)) (lf 417811) (lf 6376005711) (lf 1076488969238724782)) (node (node (lf 2080595991) (lf 10200743943) (lf 2080595991) (lf 2080595991)) (lf 12416524441) (lf 999917878962077846) (lf 140203706269886))) (node (node (node (lf 79790579942186610048679940) (lf 3260715) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31338833174565) (lf 139649252048936) (lf 31338833174565) (lf 31338833174565)) (lf 12685025441) (lf 7181459491)) (node (node (lf 12013756563) (lf 3424599) (lf 12013756563) (lf 12013756563)) (node (lf 15906218155) (lf 138555109113976) (lf 15906218155) (lf 15906218155)) (lf 1035941177349128326) (lf 7315742797)) (node (node (lf 7969822190145161576596) (lf 3506557) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 33538661720085) (lf 5436465225) (lf 1859763)) (node (node (lf 8191210140627843104918) (lf 819207) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399648939) (lf 122060556427418) (lf 3350935))) (node (node (node (lf 1417349) (lf 3424567) (lf 1417349) (lf 1417349)) (node (lf 128104984289447) (lf 12483067962) (lf 128104984289447) (lf 128104984289447)) (lf 6644342851) (lf 1603340847750348836)) (node (node (lf 99516071190675) (lf 3375461) (lf 99516071190675) (lf 99516071190675)) (lf 4228243495) (lf 120410416455883) (lf 139104127639725)) (node (node (lf 120409073868947) (lf 10200743941) (lf 120409073868947) (lf 120409073868947)) (lf 846777897163571348) (lf 51132995625029) (lf 1153058409375531192)) (node (node (lf 3422871587) (lf 12080021521) (lf 3422871587) (lf 3422871587)) (lf 68723570860077) (lf 139103053766861) (lf 3162383)))) (node (node (node (node (lf 1597573) (lf 3522841) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 16912449553) (lf 55528894341157) (lf 55528894341157)) (lf 16980091037) (lf 140202699612367)) (node (node (lf 1433735) (lf 3162439) (lf 1433735) (lf 1433735)) (node (lf 10994736881380318609451) (lf 136353669906516) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 55530505183301) (lf 16644907238)) (node (node (lf 87421443301523) (lf 3342703) (lf 87421443301523) (lf 87421443301523)) (lf 97318524526761) (lf 7315628109) (lf 69826438291535)) (node (node (lf 10805813397) (lf 15704342533) (lf 10805813397) (lf 10805813397)) (lf 8120639529) (lf 47834326425623) (lf 210015244632158))) (node (node (node (lf 1613957) (lf 3211559) (lf 1613957) (lf 1613957)) (node (lf 3154436131) (lf 139648178307096) (lf 3154436131) (lf 3154436131)) (lf 17114325167) (lf 1585318752055590944)) (node (node (lf 1543675923) (lf 3457357) (lf 1543675923) (lf 1543675923)) (node (lf 3020251173) (lf 15435874404) (lf 3020251173) (lf 3020251173)) (lf 56630687899719) (lf 131407411962059)) (node (node (lf 10330428900450345598984) (lf 3424633) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12148170915) (lf 7449731147) (lf 7449976881)) (node (node (lf 6375596055) (lf 12080021511) (lf 6375596055) (lf 6375596055)) (lf 1116994424494424216) (lf 136903762043033) (lf 17249050873))) (node (node (node (lf 756683911430455428) (lf 3211569) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 31338833174537) (lf 117659824472116) (lf 31338833174537) (lf 31338833174537)) (lf 17248493729) (lf 15504007331)) (node (node (lf 46730922074131) (lf 3178845) (lf 46730922074131) (lf 46730922074131)) (lf 12684992677) (lf 44535120437257) (lf 59930565189677)) (node (node (lf 1269787) (lf 3408255) (lf 1269787) (lf 1269787)) (lf 11363464594523139899412) (lf 5436448841) (lf 25233924152)) (node (node (lf 2214830105) (lf 15704342535) (lf 2214830105) (lf 2214830105)) (lf 105015911276699) (lf 1810525) (lf 3514795))) (node (node (node (lf 1679533) (lf 3359035) (lf 1679533) (lf 1679533)) (node (lf 128104984289445) (lf 138550948364346) (lf 128104984289445) (lf 128104984289445)) (lf 5570650179) (lf 1612349146651181094)) (node (node (lf 99516339658901) (lf 3506533) (lf 99516339658901) (lf 99516339658901)) (lf 11879702699) (lf 129207314784459) (lf 1135037413930401964)) (node (node (lf 981886983952621714) (lf 12080021509) (lf 981886983952621714) (lf 981886983952621714)) (lf 4228325399) (lf 1531274456545771588) (lf 208915598770236)) (node (node (lf 11476967587) (lf 589841) (lf 11476967587) (lf 11476967587)) (lf 11658617006051033448476) (lf 1135028616763703500) (lf 3293455)))) (node (node (node (node (lf 1335443) (lf 3277083) (lf 1335443) (lf 1335443)) (node (lf 99517145063587) (lf 92369177608216) (lf 99517145063587) (lf 99517145063587)) (lf 1564735) (lf 1144036915530088654)) (node (node (lf 1695919) (lf 3342663) (lf 1695919) (lf 1695919)) (node (lf 129204227498147) (lf 14362116182) (lf 129204227498147) (lf 129204227498147)) (lf 97926681079912863791333380) (lf 1925227)) (node (node (lf 711652314142883974) (lf 3457393) (lf 711652314142883974) (lf 711652314142883974)) (lf 797232803100295312) (lf 15906480331) (lf 131407411994831)) (node (node (lf 14832345237) (lf 16912449541) (lf 14832345237) (lf 14832345237)) (lf 66524279119897) (lf 1540278906820018198) (lf 1720444884026638398))) (node (node (node (lf 319495) (lf 3408169) (lf 319495) (lf 319495)) (node (lf 88859811084653856798556166) (lf 116559507521576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1144019321196232862) (lf 6913040483)) (node (node (lf 5570224147) (lf 3375445) (lf 5570224147) (lf 5570224147)) (node (lf 4094042157) (lf 17046683748) (lf 4094042157) (lf 4094042157)) (lf 98530627489893313900199942) (lf 1071986469458690250)) (node (node (lf 119309428007063) (lf 3539321) (lf 119309428007063) (lf 119309428007063)) (lf 837768498751226002) (lf 14966989007) (lf 1657385143260282928)) (node (node (lf 12819112095) (lf 589831) (lf 12819112095) (lf 12819112095)) (lf 33539064487979) (lf 1117012018962530456) (lf 3195139))) (node (node (node (lf 368645) (lf 3375413) (lf 368645) (lf 368645)) (node (lf 10920724719606218145828) (lf 128654940913716) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1153025970829459616) (lf 59930162520133)) (node (node (lf 29139004497941) (lf 3375457) (lf 29139004497941) (lf 29139004497941)) (lf 1433647) (lf 1477220814650114056) (lf 7315693645)) (node (node (lf 102815008792731) (lf 3539327) (lf 102815008792731) (lf 102815008792731)) (lf 101716973740181) (lf 14027423888) (lf 141303956185305)) (node (node (lf 10805813401) (lf 16912449543) (lf 10805813401) (lf 10805813401)) (lf 855787295844221082) (lf 8389369933) (lf 3211529))) (node (node (node (lf 647185) (lf 3178813) (lf 647185) (lf 647185)) (node (lf 8560118009301034123428) (lf 1785928) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 15235326147) (lf 128108608643271)) (node (node (lf 6641530511650192507012) (lf 3424615) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11745452199) (lf 129207314768067) (lf 8523735147)) (node (node (lf 4093878299) (lf 589829) (lf 4093878299) (lf 4093878299)) (lf 3422871575) (lf 1531274456545656852) (lf 1711436585126035516)) (node (node (lf 12013854883) (lf 14362001425) (lf 12013854883) (lf 12013854883)) (lf 12685107373) (lf 1135028616360984732) (lf 3178773))))) (node (node (node (node (node (lf 548871) (lf 3227927) (lf 548871) (lf 548871)) (node (lf 29139809902627) (lf 1187940) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021045) (lf 8523604047)) (node (node (lf 647199) (lf 3547567) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 16912449608) (lf 1400875) (lf 1400875)) (lf 1613893) (lf 131407143297191)) (node (node (lf 1237015) (lf 3391851) (lf 1237015) (lf 1237015)) (lf 16040583343) (lf 5167996997) (lf 7449927727)) (node (node (lf 4093878293) (lf 14362386518) (lf 4093878293) (lf 4093878293)) (lf 1396149973103722518) (lf 120960776315076) (lf 140754468831420))) (node (node (node (lf 73733) (lf 3457315) (lf 73733) (lf 73733)) (node (lf 810742502000967812) (lf 117657945423896) (lf 810742502000967812) (lf 810742502000967812)) (lf 69823216705567) (lf 6376104017)) (node (node (lf 401425) (lf 3490121) (lf 401425) (lf 401425)) (node (lf 129205167022243) (lf 139652339056726) (lf 129205167022243) (lf 129205167022243)) (lf 954875284410613892) (lf 13355938164705535475754)) (node (node (lf 18143619768341) (lf 3424627) (lf 18143619768341) (lf 18143619768341)) (lf 3557187603) (lf 1695823) (lf 140203773452463)) (node (node (lf 2214846487) (lf 1187847) (lf 2214846487) (lf 2214846487)) (lf 101716973658265) (lf 999917878962077846) (lf 140754603065534))) (node (node (node (lf 1630343) (lf 3162411) (lf 1630343) (lf 1630343)) (node (lf 1035923583015338118) (lf 128654135607336) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 17248542897) (lf 6913024067)) (node (node (lf 12013707411) (lf 3539285) (lf 12013707411) (lf 12013707411)) (node (lf 11879686315) (lf 136355146301546) (lf 11879686315) (lf 11879686315)) (lf 127008023044291) (lf 1941613)) (node (node (lf 119307817394313) (lf 3416479) (lf 119307817394313) (lf 119307817394313)) (lf 33538930286629) (lf 16040714439) (lf 811059)) (node (node (lf 12819095703) (lf 14362402902) (lf 12819095703) (lf 12819095703)) (lf 11584834533905444192282) (lf 121510733373595) (lf 3293443))) (node (node (node (lf 1417361) (lf 3522869) (lf 1417361) (lf 1417361)) (node (lf 101716168335525) (lf 116560715481146) (lf 101716168335525) (lf 101716168335525)) (lf 4765294659) (lf 1603340847750594596)) (node (node (lf 83418980732527781374738436) (lf 3514795) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3154468903) (lf 58829174300739) (lf 68726792429613)) (node (node (lf 102815008776339) (lf 1187845) (lf 102815008776339) (lf 102815008776339)) (lf 103915996881045) (lf 5839151123) (lf 140754200363192)) (node (node (lf 3422855203) (lf 10201735192) (lf 3422855203) (lf 3422855203)) (lf 33539064504365) (lf 121510733455565) (lf 3260685)))) (node (node (node (node (lf 9518817198302440767492) (lf 3424537) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078370853) (lf 15704662122) (lf 29140078370853) (lf 29140078370853)) (lf 12685058205) (lf 122610245099727)) (node (node (lf 1433745) (lf 3227973) (lf 1433745) (lf 1433745)) (node (lf 58827831861283) (lf 14227898452) (lf 58827831861283) (lf 58827831861283)) (lf 55530505150531) (lf 1071984270166769830)) (node (node (lf 5838659603) (lf 3162479) (lf 5838659603) (lf 5838659603)) (lf 3288719401) (lf 7315529805) (lf 61030076833839)) (node (node (lf 10537361557) (lf 1089636) (lf 10537361557) (lf 10537361557)) (lf 3825639449) (lf 1761367) (lf 1153060608667254972))) (node (node (node (lf 1122437) (lf 3227941) (lf 1122437) (lf 1122437)) (node (lf 3154452519) (lf 128653061865496) (lf 3154452519) (lf 3154452519)) (lf 12819325103) (lf 193520355475536)) (node (node (lf 1450129) (lf 3244363) (lf 1450129) (lf 1450129)) (node (lf 1053944579064422562) (lf 16644784248) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56629748359235) (lf 131407546245291)) (node (node (lf 31338296188937) (lf 3252619) (lf 31338296188937) (lf 31338296188937)) (lf 3959840803) (lf 7449747535) (lf 1144045712696787118)) (node (node (lf 4228112411) (lf 10201653272) (lf 4228112411) (lf 4228112411)) (lf 16711622825) (lf 122060220711062) (lf 141304359002361))) (node (node (node (lf 79791760533807327459983364) (lf 3309867) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 22542605918217) (lf 102266661453876) (lf 22542605918217) (lf 22542605918217)) (lf 17248526513) (lf 106993846205060452603936802)) (node (node (lf 801725406134829203) (lf 3473751) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11879686309) (lf 139654620758136) (lf 11879686309) (lf 11879686309)) (lf 1035945575395639430) (lf 7315742765)) (node (node (lf 7969822186296669536392) (lf 3539325) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11363464596172608782372) (lf 5436465225) (lf 1851570)) (node (node (lf 1318945) (lf 1106020) (lf 1318945) (lf 1318945)) (lf 103916399648923) (lf 999920078253801626) (lf 3416479))) (node (node (node (lf 1679493) (lf 3473719) (lf 1679493) (lf 1679493)) (node (lf 128105521160359) (lf 126456320278586) (lf 128105521160359) (lf 128105521160359)) (lf 5033746499) (lf 1892455)) (node (node (lf 117108257235091) (lf 3391845) (lf 117108257235091) (lf 117108257235091)) (lf 7449468967) (lf 129206509478091) (lf 138554371817676)) (node (node (lf 837756402579759250) (lf 10201636888) (lf 837756402579759250) (lf 837756402579759250)) (lf 828761849185206420) (lf 51132995624981) (lf 2072701)) (node (node (lf 6644129827) (lf 12080783412) (lf 6644129827) (lf 6644129827)) (lf 68723570860061) (lf 139103053766813) (lf 3211535)))) (node (node (node (node (lf 1204359) (lf 3162395) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 16912621692) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100905971885) (lf 140202699612319)) (node (node (lf 1695879) (lf 3211591) (lf 1695879) (lf 1695879)) (node (lf 102816082665643) (lf 138552693194836) (lf 102816082665643) (lf 102816082665643)) (lf 55531042054213) (lf 15638249640)) (node (node (lf 118207768879251) (lf 3375473) (lf 118207768879251) (lf 118207768879251)) (lf 11879702701) (lf 100344827939109294114947140) (lf 69826438291503)) (node (node (lf 12684894365) (lf 15704563818) (lf 12684894365) (lf 12684894365)) (lf 8120639513) (lf 52232641372183) (lf 210015244632126))) (node (node (node (lf 1105927) (lf 3227943) (lf 1105927) (lf 1105927)) (node (lf 56628003266595) (lf 98967321215016) (lf 56628003266595) (lf 56628003266595)) (lf 17114325151) (lf 193520355377184)) (node (node (lf 1812111379) (lf 3162451) (lf 1812111379) (lf 1812111379)) (node (lf 4094009387) (lf 15704342628) (lf 4094009387) (lf 4094009387)) (lf 47834057990211) (lf 131407411962027)) (node (node (lf 10330428900450345582600) (lf 3449251) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12148170899) (lf 6375989319) (lf 7449747505)) (node (node (lf 6375858207) (lf 12080701492) (lf 6375858207) (lf 6375858207)) (lf 1531963) (lf 136903762026649) (lf 141304291885304))) (node (node (node (lf 237585) (lf 3244337) (lf 237585) (lf 237585)) (node (lf 31339370061861) (lf 14631206964) (lf 31339370061861) (lf 31339370061861)) (lf 17248428193) (lf 15772442819)) (node (node (lf 29139004465171) (lf 3195229) (lf 29139004465171) (lf 29139004465171)) (lf 15906218149) (lf 1477224663142154308) (lf 68726792478797)) (node (node (lf 32437539397651) (lf 3441023) (lf 32437539397651) (lf 32437539397651)) (lf 11363464596172608667668) (lf 663629) (lf 25233924152)) (node (node (lf 10625473221738958618640) (lf 15704580202) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 105015911211163) (lf 6241820749) (lf 3547567))) (node (node (node (lf 918828892453732484) (lf 3391803) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104447385737) (lf 139650460008506) (lf 128104447385737) (lf 128104447385737)) (lf 97322144410151951708749891) (lf 1612345298024710182)) (node (node (lf 117108525703317) (lf 3539301) (lf 117108525703317) (lf 117108525703317)) (lf 11879702695) (lf 120410416439491) (lf 138554371571884)) (node (node (lf 1286173) (lf 12080685108) (lf 1286173) (lf 1286173)) (lf 3825524759) (lf 1531274456545771540) (lf 208915598639164)) (node (node (lf 12013838499) (lf 1187912) (lf 12013838499) (lf 12013838499)) (lf 11658900734477227884572) (lf 995415378645057692) (lf 3326223)))) (node (node (node (node (lf 1597587) (lf 3178785) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 98966247473176) (lf 99517413499043) (lf 99517413499043)) (lf 4228341807) (lf 1004422578034032798)) (node (node (lf 927837191354318982) (lf 3375433) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167038635) (lf 126458199326806) (lf 129205167038635) (lf 129205167038635)) (lf 97926681115943859833552900) (lf 59930565173291)) (node (node (lf 963853893275631750) (lf 3482023) (lf 963853893275631750) (lf 963853893275631750)) (lf 1466419) (lf 14832738501) (lf 131407411994799)) (node (node (lf 14832607389) (lf 16912523388) (lf 14832607389) (lf 14832607389)) (lf 66524279021593) (lf 1540282755446259734) (lf 141304358887647))) (node (node (node (lf 581639) (lf 3424553) (lf 581639) (lf 581639)) (node (lf 127004935774371) (lf 117659019165736) (lf 127004935774371) (lf 127004935774371)) (lf 12819341497) (lf 7181475939)) (node (node (lf 5570256915) (lf 3391829) (lf 5570256915) (lf 5570256915)) (node (lf 7315267629) (lf 128658296356966) (lf 7315267629) (lf 7315267629)) (lf 98531217785703672605851654) (lf 1071986469458690218)) (node (node (lf 88520954912905) (lf 3187075) (lf 88520954912905) (lf 88520954912905)) (lf 1482805) (lf 13893198023) (lf 1657385143260282928)) (node (node (lf 14966595743) (lf 1105992) (lf 14966595743) (lf 14966595743)) (lf 11584834534455804051498) (lf 136354006220952) (lf 3219847))) (node (node (node (lf 368669) (lf 3391797) (lf 368669) (lf 368669)) (node (lf 10920724715757726105608) (lf 136351522422836) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1153025970829394080) (lf 59930162520101)) (node (node (lf 46731190542357) (lf 3408225) (lf 46731190542357) (lf 46731190542357)) (lf 3288719403) (lf 1477224663142154248) (lf 7315693613)) (node (node (lf 120407194837147) (lf 1105925) (lf 120407194837147) (lf 120407194837147)) (lf 103915996995733) (lf 5839167571) (lf 141303956185273)) (node (node (lf 725166411895472272) (lf 16912539772) (lf 725166411895472272) (lf 725166411895472272)) (lf 855787295844155546) (lf 8389369885) (lf 3227913))) (node (node (node (lf 253959) (lf 3277117) (lf 253959) (lf 253959)) (node (lf 8560081976655523119240) (lf 819272) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13624729795) (lf 128108608643239)) (node (node (lf 7822122132367603810436) (lf 3457383) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819226795) (lf 981897982156300482) (lf 7449960527)) (node (node (lf 6241361947) (lf 1089608) (lf 6241361947) (lf 6241361947)) (lf 4228177943) (lf 121510599237829) (lf 141304224653533)) (node (node (lf 15235080355) (lf 14362484822) (lf 15235080355) (lf 15235080355)) (lf 12685107357) (lf 1826911) (lf 3195157))))) (node (node (node (node (node (lf 286739) (lf 3277079) (lf 286739) (lf 286739)) (node (lf 55528088969251) (lf 15435874321) (lf 55528088969251) (lf 55528088969251)) (lf 139100906021037) (lf 8523603999)) (node (node (lf 647215) (lf 3490115) (lf 647215) (lf 647215)) (node (lf 32438613270563) (lf 17046683720) (lf 32438613270563) (lf 32438613270563)) (lf 46734143692867) (lf 1071984270166999238)) (node (node (lf 1677910035) (lf 3441003) (lf 1677910035) (lf 1677910035)) (lf 8781505959783715651750) (lf 6241755211) (lf 8523735119)) (node (node (lf 6241361941) (lf 1785861) (lf 6241361941) (lf 6241361941)) (lf 1396149972701069334) (lf 120960776315028) (lf 140754468700348))) (node (node (node (lf 172037) (lf 3522851) (lf 172037) (lf 172037)) (node (lf 1368103) (lf 14630977560) (lf 1368103) (lf 1368103)) (lf 8523341871) (lf 6376103969)) (node (node (lf 663569) (lf 3539273) (lf 663569) (lf 663569)) (node (lf 837765199746654370) (lf 1785956) (lf 837765199746654370) (lf 837765199746654370)) (lf 116561924366468) (lf 13355929156955920744490)) (node (node (lf 18143619768329) (lf 3473779) (lf 18143619768329) (lf 18143619768329)) (lf 483379) (lf 5436465227) (lf 1144045712696983758)) (node (node (lf 4228128799) (lf 1105937) (lf 4228128799) (lf 4228128799)) (lf 136901614280873) (lf 122060287959190) (lf 140754602934462))) (node (node (node (lf 1122313) (lf 3195179) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 136350717116456) (lf 1384489) (lf 1384489)) (lf 17248542881) (lf 6913024035)) (node (node (lf 10403111059) (lf 3359063) (lf 10403111059) (lf 10403111059)) (node (lf 11611234469) (lf 138554169589866) (lf 11611234469) (lf 11611234469)) (lf 127008023109831) (lf 7315742821)) (node (node (lf 6789122479188201341064) (lf 3441021) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538930286613) (lf 16040845519) (lf 679987)) (node (node (lf 14966579351) (lf 1785863) (lf 14966579351) (lf 14966579351)) (lf 105016045559979) (lf 122610245001371) (lf 3318163))) (node (node (node (lf 1679505) (lf 3359031) (lf 1679505) (lf 1679505)) (node (lf 128104447402149) (lf 117660227125306) (lf 128104447402149) (lf 128104447402149)) (lf 5033730115) (lf 1603336999258325028)) (node (node (lf 83418980840616371454885892) (lf 3195235) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 4228243499) (lf 1486230763086635074) (lf 110016824868412175078228012)) (node (node (lf 120407194820755) (lf 1089553) (lf 120407194820755) (lf 120407194820755)) (lf 6936804533563976614036) (lf 12470386349580669698066) (lf 140754200232120)) (node (node (lf 6644080675) (lf 11274616849) (lf 6644080675) (lf 6644080675)) (lf 33539064504349) (lf 139103053766869) (lf 3293453)))) (node (node (node (node (lf 1204357) (lf 3473689) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 16643981329) (lf 55528357437477) (lf 55528357437477)) (lf 16980091061) (lf 140202699612375)) (node (node (lf 1695889) (lf 3293509) (lf 1695889) (lf 1695889)) (node (lf 10994520702001000833058) (lf 126458065109076) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55531042021443) (lf 1071983720075411622)) (node (node (lf 5838725143) (lf 3211631) (lf 5838725143) (lf 5838725143)) (lf 3288703017) (lf 6241755205) (lf 69826438324303)) (node (node (lf 12684861595) (lf 15435874309) (lf 12684861595) (lf 12684861595)) (lf 8120639541) (lf 52232641470535) (lf 2089087))) (node (node (node (lf 1220741) (lf 3309861) (lf 1220741) (lf 1220741)) (node (lf 56628003282983) (lf 136349643374616) (lf 56628003282983) (lf 56628003282983)) (lf 12819325087) (lf 1585318752055590944)) (node (node (lf 1712273) (lf 3293515) (lf 1712273) (lf 1712273)) (node (lf 1417261) (lf 16913219708) (lf 1417261) (lf 1417261)) (lf 47834058006599) (lf 130307900334283)) (node (node (lf 10330428900450345598996) (lf 3375481) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 3959840787) (lf 5302214727) (lf 1144045712428351662)) (node (node (lf 6375596059) (lf 11274616839) (lf 6375596059) (lf 6375596059)) (lf 16711622809) (lf 136903762043093) (lf 17249067261))) (node (node (node (lf 79791760605864921497911300) (lf 3359023) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339370061863) (lf 12080185396) (lf 31339370061863) (lf 31339370061863)) (lf 17248526497) (lf 15772475619)) (node (node (lf 1220629) (lf 3490135) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 139654889193596) (lf 12685025453) (lf 12685025453)) (lf 1035945575865442438) (lf 68726792478821)) (node (node (lf 7969822190145161576584) (lf 3359103) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11363464596172608782356) (lf 663631) (lf 2039929)) (node (node (lf 2214846493) (lf 15435874311) (lf 2214846493) (lf 2214846493)) (lf 103916399583387) (lf 120960977551514) (lf 3449251))) (node (node (node (lf 1417373) (lf 3506487) (lf 1417373) (lf 1417373)) (node (lf 128104447402121) (lf 128655343566906) (lf 128104447402121) (lf 128104447402121)) (lf 5570617411) (lf 61029808136231)) (node (node (lf 99516339626131) (lf 3424613) (lf 99516339626131) (lf 99516339626131)) (lf 7449600047) (lf 120410282221763) (lf 138554371817644)) (node (node (lf 981871590655615122) (lf 11274616837) (lf 981871590655615122) (lf 981871590655615122)) (lf 846776247694688404) (lf 46734814781461) (lf 68726792364093)) (node (node (lf 87650737709102135901454371) (lf 12482723857) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570810925) (lf 139103053717709) (lf 3244303)))) (node (node (node (node (lf 1335431) (lf 3195163) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 17046683665) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100905971869) (lf 140202699579599)) (node (node (lf 1433759) (lf 3227975) (lf 1433759) (lf 1433759)) (node (lf 129204361732267) (lf 139652204838996) (lf 129204361732267) (lf 129204361732267)) (lf 55531042086981) (lf 136355080093864)) (node (node (lf 118208171548823) (lf 3408241) (lf 118208171548823) (lf 118208171548823)) (lf 11879702697) (lf 13758980293) (lf 110621361574202983892762670)) (node (node (lf 14832378013) (lf 16643981317) (lf 14832378013) (lf 14832378013)) (lf 31339638497305) (lf 1540282755446358086) (lf 210015244501054))) (node (node (node (lf 73735) (lf 3309863) (lf 73735) (lf 73735)) (node (lf 6912532515) (lf 102265856147496) (lf 6912532515) (lf 6912532515)) (lf 140200551866543) (lf 193520221159456)) (node (node (lf 5570207763) (lf 3195219) (lf 5570207763) (lf 5570207763)) (node (lf 7315234859) (lf 16643981412) (lf 7315234859) (lf 7315234859)) (lf 56630687883331) (lf 131407411765419)) (node (node (lf 88520954929301) (lf 3473785) (lf 88520954929301) (lf 88520954929301)) (lf 12550824099) (lf 7449731143) (lf 202317522370640)) (node (node (lf 10805829787) (lf 12482723847) (lf 10805829787) (lf 10805829787)) (lf 34638710399019) (lf 136354006221012) (lf 3162371))) (node (node (node (lf 368657) (lf 3309873) (lf 368657) (lf 368657)) (node (lf 26940786647049) (lf 12080414772) (lf 26940786647049) (lf 26940786647049)) (lf 855787295642878112) (lf 15772442787)) (node (node (lf 46731190509587) (lf 3277149) (lf 46731190509587) (lf 46731190509587)) (lf 15906349229) (lf 12101424440460528091144) (lf 68726792478765)) (node (node (lf 10404224882845128286226) (lf 3473791) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103916265447603) (lf 663625) (lf 25233924152)) (node (node (lf 10805829789) (lf 16643981319) (lf 10805829789) (lf 10805829789)) (lf 102816351084699) (lf 8389369941) (lf 3383707))) (node (node (node (lf 253969) (lf 3440955) (lf 253969) (lf 253969)) (node (lf 128105521225897) (lf 14227767368) (lf 128105521225897) (lf 128105521225897)) (lf 13356277955) (lf 1612349146650951718)) (node (node (lf 117110136316053) (lf 3359079) (lf 117110136316053) (lf 117110136316053)) (lf 12819243183) (lf 129206509461699) (lf 1957999)) (node (node (lf 2214830107) (lf 12482723845) (lf 2214830107) (lf 2214830107)) (lf 4228276263) (lf 1531270608053633044) (lf 1711436585126035516)) (node (node (lf 15235063971) (lf 14227767313) (lf 15235063971) (lf 15235063971)) (lf 11658900734476825231388) (lf 1135028616763703452) (lf 3391763)))) (node (node (node (node (lf 1597603) (lf 3211553) (lf 1597603) (lf 1597603)) (node (lf 99517413531813) (lf 102264782405656) (lf 99517413531813) (lf 99517413531813)) (lf 4228341791) (lf 1144036915530088606)) (node (node (lf 1187857) (lf 3408201) (lf 1187857) (lf 1187857)) (node (lf 102816082649251) (lf 128657222615126) (lf 102816082649251) (lf 102816082649251)) (lf 117111747289283) (lf 59930564976683)) (node (node (lf 963857191877664902) (lf 3506545) (lf 963857191877664902) (lf 963857191877664902)) (lf 434227) (lf 15906480325) (lf 140203773485263)) (node (node (lf 8117414157133615939732) (lf 17046683653) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12416622761) (lf 122610110881991) (lf 141304358756543))) (node (node (node (lf 1122439) (lf 3457321) (lf 1122439) (lf 1122439)) (node (lf 127005338443943) (lf 14631108648) (lf 127005338443943) (lf 127005338443943)) (lf 17248542909) (lf 6778806339)) (node (node (lf 82814444134824463330082835) (lf 3424597) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094009381) (lf 136354877866086) (lf 4094009381) (lf 4094009381)) (lf 98531217821735768159698950) (lf 1071986469458493610)) (node (node (lf 119307817394325) (lf 3219847) (lf 119307817394325) (lf 119307817394325)) (lf 33538661834789) (lf 14966972619) (lf 202317522141232)) (node (node (lf 10671579287) (lf 14227767303) (lf 10671579287) (lf 10671579287)) (lf 11584834534455804051482) (lf 136354006204568) (lf 3227907))) (node (node (node (lf 630829) (lf 3424565) (lf 630829) (lf 630829)) (node (lf 10920724719606218145800) (lf 138550545711156) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1153025970560958624) (lf 55531981545509)) (node (node (lf 46732801155093) (lf 3440993) (lf 46732801155093) (lf 46732801155093)) (lf 3288719399) (lf 1477224663142137864) (lf 8389501005)) (node (node (lf 102814874558611) (lf 1089543) (lf 102814874558611) (lf 102814874558611)) (lf 99517816152213) (lf 5704933443) (lf 141303956054201)) (node (node (lf 1335331) (lf 17046683655) (lf 1335331) (lf 1335331)) (lf 846779546229620890) (lf 68725718556749) (lf 3178765))) (node (node (node (lf 385031) (lf 3309885) (lf 385031) (lf 385031)) (node (lf 8560118005452542083208) (lf 15435874376) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 15235342531) (lf 131407277777095)) (node (node (lf 7822230218758660702340) (lf 3506535) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16040452267) (lf 1053955576194228418) (lf 7449960495)) (node (node (lf 2214830101) (lf 14227767301) (lf 2214830101) (lf 2214830101)) (lf 1396149973103820838) (lf 121510599237781) (lf 141304224522429)) (node (node (lf 12013887651) (lf 1785873) (lf 12013887651) (lf 12013887651)) (lf 16980091067) (lf 6376054863) (lf 3227925))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x31244504b91930631ec5c885af190325fc4bd8c81005600a4013857b0ba6175c4cd87870f060f8c20786c512e60d542bb886113161d0c3e888f10cd1320e3a38576990322f43e68bf1913e30da5c9c85f077e1f3c43b4b9198f6260c0828bf1133e2e441be8b92983f18ac26f4b93805600a401285a90ece25ec25483ad12de2e4c12e4bf1930e183c2d34b91987e25cc18f802b004e009460f8b9112fe216c42e88630fae1f343e9894f1016230c5f8813498fb11dc2654c7b930604140158027004a31f42d7897f12f61ecc63d899a98fb31f44c181050056009c3d9899b18fe25fc2eb857b117e1f3c4a387710db2262a63fc7b1133e2574015802516d616a42fe84a90a8625ec2ab84d7113a22843eb87cf129e237c31685d30b0a11dc265895d004610843c989770df62c5c58f899298fb260c082802b004e00943d987b11336267c63b85af12fe25ec63dc5d70aae15ec45e87cd113e237426b862d095231e62fe85ac98ef00ac013802512f6155c63b897f0bae15ec45e87cd113e237426b862d095217f42d54c778aae00ac0128b6b0b5217f425484d7182e227263ac31f06a131ce2ab8c718bfa18d2637c4050f1531b60b583e09087103c3c347d58faa210a635c7130f2520f649a883c98d31e5c633cbb511d5319662f877498c72f3c5b94c61881e0da25d3c02b00522e9a62fcadb10bd31763808c5b8c7619c262cc63b0ce9315e31d87010ce531563008796907730c441d4c538e461e8a628c793189f2ed446d4c4d86020272625c8bf0c6e31263e788de988f12a43384c4592721d52621c6050c6a31062968792987f0e8c3b34c3d928a217261dcba30f2530e64bd8c37805600945d84b918052009c5c88766983f00a40138b6b0bfa1d9c1d18c1f12e530d61d18bf69867227c618c94511d930be49c8c2d91ca20425c1cb830f2930ae380879498531f3c4994815927a2052613c7cf12661d4a612c5d307c61e1a611c33107b5205e49f881698431b645b84c1f86a2307660b885a98371d545db87969833165c29b8792982f1f5c4a78796982b10141ed4c118056009c6084c13926e2cfc3394c118aba15da607c86104ba20fe3e8883e981b1834605c4f90ba130263488c07875a1d92602c5d70af5300e38387929803205c49f880297ff17f43c94bfd92622fee4a2894297f316bc3b44bf78b5e1d9a5f2c8670fae2f925fac3a30ec92fce57c885a97e315ec313879697df10c45744bed91da19cc5f5c7cd11f12fa62fe85a697cf2e2c12e4be5907209725f1c6110b592e765ce886697c32dfc1a648658faa21925efc8bd0f9a2f76498875497b7104403a4bd98eae24c45ebc94510ba0d425e9c69112f6262c4c7863b17a52f563e988c297a700ac01480250aae137c44f87cd11da199a5e8c7b30ecd2f3e2bb8bcd91e224744604bcb86a22f2646188e510c52f1e44f8bc5928a22f25e1c5570e02137c3ca8bb511392f061d38768977f0d443338bbd965e21825ddc7010eb22ee63ca8bb7925e2ed64a8894e975b18ec5d64bb3805600944bd8757126e1f444518bb18aae137a5d7cb75125d2eb601580290cce2d1c3ab4bab926624d448c4ba98c1e16b25d3c63b0ccd2e96451891d126d2e8e5ce894e974324b441a4b9f877a21ce3eb887297172e2c41f4b9d8fae2e6e497875697331ebc3c14b9786422e56014802706a12e4e26d8b8d10812e1e0448b870fd92e461d1835112e52e3e3838794971b1f4c4524b8b8fa224dc3ac4b898972165c29c8670970f1ef440b8158970b232c5c1c93512a9225e4968896970312cc26d4b7f8eae2d165a2885c96fb103c2304b7b881e1e12425c91110952de619083e906992dde18f838b04620d4433a885b16eb254447b4b73892a199a5b8c63b0cc92dbe0ce85f90a3214843604b6d8dbe1b840304b518a322d425b5c5af0b4d2da6092838096cf119c28284e709362d96454893d11112d6e2a28b5a96c71c942a2809c96c30a943614b5f8c7a1b1c3524b5d8c7a1b3c351490392a2240a5adc30501392d66329802096af058c0b5816916ae008414c829f00ea13ac04e4b5782c605a427784f500ea0a5404e4b558a360b2c03a4b538a36173a5a8c51b0f052d3e1e685ca969b0a541ee4b4b8ae612a424284829693194c3a64b4791da2d164a289309687043c0868b3c968321b459fc91d11f92cf611b823915c72b8c0064b3b819e15d259cc4390c321eaa59bc3db0392172a59ac16b0b952cce21783da966324dc3318b2f8fa223c2596c10b07012cae118837e965316642ba8b1b9636231a593c5210d752c96356879d0f092c8e30a861301392c863e6885d069d2c7e327874c963b1eec0064b1b8fae22ea57fc00d04262bfa58cc5eb00e92c5e19b833900412c5635e86c305ae146c03a4b138fda2c460308b0f8f7a1f82586c6f90ce52c2e3db800c9613195427d86c0960f1b0c582c6550cae0082581c0e11603003457fc0610f6e24f43ef4afd8eae0dfc57dc92f15f325444334af78f5a1e8a57ac7d715e724bc3a84af191ee19c2577c6eb0dd201d2576c4f915d7184c2e44ae986620fe41ed4ae788421e52572c4f509052b8e04487bb127e1fb2570c7bd15bf1fb40444add8ee22b6e3e7894695b324844a8892e95af11ec23c86ba95ab086c1b64ad381ee1622568c02f018606340b6808b00e9) (ReplayFast.packedGroup 6 0x198410189a512ca02b4054809f04f20a0c34185ad13ea17f424985570c6a18b43a08737034a060c15c82e30dfa2c4a0f2c75112721f4c40889330f9e246449787d710ce1984123890511da18f44d289651a7627d4682855713f21d042d882b913ca0e541c1831f03c934ee3308247040626944b280ad0152027c11381e104f20e244fa8d050926155c4fc87410e6e16c415c82e313ca08ec41887b90fbe20a4030821501b6074c0974b1d8e9e282410180ad01522c741138279075616f258ec9fd0ea224bc3eb88c710ce19843a78943040602ac0548d3b020a042c4f28b1d07120e3c0a389ed01ee16da58ec9fd0406250c3308751125e1f5c43388c71a76042c4f281050e9e217469e837f075635023dec7bd091e2c7239ac6f70e6a31c43d54b13962602226a0c41b015a02ac0548147019e16dc07b89ed069e34fe1f184569a7b080c193831f13e227b41d28c949a7727f469d89e51a7a16642fe8601143234fc1c483a507060c7c4f64d3f815a02a413c82830d0219f43d5874d08360c741c34d3d815a02ac3a38383070e0e241c7841b13da115c1f1840f0ee6285269dc74f024616f269cc49513e933fe085859a83cb0794193832b042a20a43dc87b7108a003423386a319fe1a9a69bc7fb01cd34d608583828f8f283431e86c70df21f1a699c7a30f0634c62f3861c9a57322c26a47c7848e23b410189a512ca02b4054809f0cc634c45088751125e24cc49c87d70f9e1f4c47b8919102219cc33887370e72089c0f084650a12134429482b904f234ac1c489ed042a0e94414882b105e27943dc87bd0f8e347c3db87db111e0034027849901a604c2698c9f5092a27e42d789fd1a5f12cc696c55715e31cdc48a895115e134ae12388bd10ba26944b280ad0152027c3a8892f12661f5c3e788f7123219cc33887370e72089c232850909a209e41c48d2b0f7a1eec3f0888b001a018424c832501ae15841a781890ae934ae16f809f10a60c42694c31f0701349e2ae89fc9a4b27e42f38a009a47036c1a74af595ea23da690c9a512ca027c1bf838503ca0cac0848ae29a3f26944b2809f020e042459e4d1d844e19ca68dc6c71a0934663078a009a2f17f42e54d158c7a1d5c49789310fae1f34490885d11da1d241a7834d0ac2157c2b780e10416084c00686630f6e1b443dc8d138fbe0182688c3890ead343e1c787549a1b34144fa4d0b99e61dd256ecadd12653426218845c9a0f037c2ba4d05892a198a681c495198e198a570cae10fc134061cd875499ff0ba41474cfd88360f62585c7b9161533ee259859699f32b7445f4cf78ea2037c67ac93917aa15d2679cc27128d33c606f834e99df198c56e88ee99db1b24675c77119d332fc4a14ce7892a198c672cbcd0ae5338e5de8664915324f44544ce188f2145c2524cdf8eea250466ec7d7129e2b9a66dc0c902352f6e2098bda99b31e8c3d3843516b5335e28e84a499ab104c3c34cd38f061e142088b1899a30e5c0248134999f2a942d78a96999b17442e485ad018e17b40b64b198bda2c62665c40f06d533262d885a8998f2d1c3a84c99871e3262660ccc112fd331618c8282998333046084cc38aee330645e8cbf8f9a32f6498875099771e5c65cc955196f30a43a84cb5923a228a5dccbb90ea132ce45187d1126e1d42658c2270d1d32ae2108c54970300ac0128b8099432f144984c8d87521d9a5f6c3a90ec92f5e327868697a7265c5e98bd717d9321e5e2857a97db04a44b58c87005600942da85b312fe25ec4c18c8d18212f5e5e9899717ae32843d8899f07162fb44b74ca1871204a44b587b30f62266c4cf8cab13061804650876899570e246554caf8ee232b65da8940995704a44b58c4b8b661da25ebc99717a60e244b98bd70f62267c3ad8389025225ac082896512ba008c5f68c4a97af04a44b587690b66260c3d987b11336267c3008ca097a7265c5e9897317ae25ea5f8c7d7129e31525ebc029004e0c7c5eb8bf0995325444754ca78c023154640cb850b2d232e49a88ca97a72f4c61f812912d616d46404ca59636165a63bc951118d2f4e63b812912d60ea4082896512ba008c3d987b11336267c3008ca10ed22f4c625c97b00a6053c0a681cd01ee312c4bf4ca18b6a25fc4bd8c110bae31fe2ab88bf189218b263bc983025225ac1d485b30ece04143d987b11336267c63b8c7f12fe325c45e87cd17e225ea5f6c6911942262c4c7837d0c761c045f68ba699472dd44754ca18d22262c4c78ba70e0223c43ca87d112ad22063f889111101327e3218c9d896619c264dc5e70f1532660148027063e2f62620c52b18812ece1988b1e825304a44cb83951765325e01580271809325619883f906d11fd63b687b48f9702243e587f48253042c0944c9387d20efa648c5570c69323e6338792991723dc644c951113932163a586bc9723263c5d3898a8253260c0828b91025232144bd802b004a322c4b9839712de30246444c8b990e25ec2d7897f0056009c0128c8b0af6323645e87cd113e2ec2645c5d30bae210c4cd4c89931e262c2ab8ba71866137a643c3890ecd321664285af12fe25ec625c02b004e1ecc4cd85d70aae312c2bd4bc3805600945e14c858056009c3d9899b190a25fc2eb857b117a1f3446e8be90c613216015802516d616a42fe84a912f6155c26d863518f7)) (q (ReplayFast.packedGroup 6 0x36546cd80cf011e022c033806312d21e1c2e9857f13f203f400e80c309fe17443118d99142234f43348bcd0af5366e6cc87b3142136666638d979b2a07945068d838c7a19926a9c4ff0ba135265068d490d9e28542078d5314220f8c06781e51b0535266a98a1107c6033c0f28d491b0727b41cd8b7f06a935261f18a0d0c7a199447787cf128e35226a9c123019e0794506863d011e019c03189691b0627f42d78d3d13f203f400e80c309fe365433488f10fa223042bd85d31aa536563638a0c9b0728343638d829b1f006c00e86590e99360e1f18d8302460794506863d1b1e361c6c9c94f0fae364647586649b1f0f8c6c1858d00ce01942dc857f0de21e0a6c6c6f90ce1362e11889e89b131c2c3384d878f5a28646c2c6fb1afd360e0f28a0d0c7a28543678d4d1b03251c3e788ef0cc935fe30087929afb1f5c4908d4684b32b6c6a641e5997e28440f283ad074627a410889ec83cb28340f287cd197e284448b82590eca1ec450c8d4f8d8e1bec39b855713e9096650682030c7a07943e688f9197e28446a789e9042227b464a89f1122e227c43480ad01561d6c230845f081e106c50a86cf13ea0c9c12c837f049234da12cc259072227942da89f9176312545d84d7b84aa1ce26b9c327070135be11886729aab092439c4d4f815a02a413c8283044e1a445868a0895b72b6c4774d458aae1cda69bc5570e8132fe65f81e49a1b12cc33a4811883610843e3c45d0ef30ffc4f843618e1619ca0f2ca0d0c7a23b44a181e513d208444f68d0d1a9e1f1c1f18361081e285436786631ade1de23e3c1e513d2353c10889ed0f8e0e844f247c78f8e28446aa81e513d2353c1c4875712721f4c408892f0fae219c6868569042227b410389230406283431e89a512ca35ec1b7831d1a8a158c2b2810b070600346b9824d0f6e04cc3dc817f1a6d35ee3e38a111aaa07944f48d4f07121d5c49c87d31022033c0858d729af3124c3314d778ac62c2a6bac50b0f8701843f287c311ae178a6b9c389026201244fa4d4f9a1a1f1c5088d550b1a07944f4821113da080c6a589e5073a1d5c49789390fae1f4c43388111a9e0da41b8831d019e042c1c1824d0261359e20789ec9a9f0f8c0f289e9042227b44a18d49881e35226a5c0ab0152022c4d480f706da051c19a81209a93353c5064d0d9aaa07944f4821113da248c4768203141a18f44fc855d1a8a34346b383689a1b283445e892303ca27a41078207042227b46aa88ed13f218f42ae8d450406023c033806312d2343450a8d4913ca352c2e98d7306de03f400e80c309fe354e2e78a009a97355c6a98575091e352a6b9ca0d11da07944f4821113da359e6868d63881e2852686c9f90c7a34326a4c1431a920dba6aac1e513d208444f689fd1aaa0e844fe8d550f8e07944f48207041e08444a188ed0406283431e8d6313f2359c50a8d0d8d9e34326b8c5d70ee135a62e9878a9acf23b43e381e513d2080c4a18211041e081c4fe8d551ac627e44f688bd13ca28344fa84951aa6174c207806700ca356a6b1c9e513fa27a450889ed1a2224bc3eb88f713ea01245068d691ace16042bf8b1d092612246b14d67941a18f41b78d67142a1b3c3b886631adf174c6b6c4850b15359e506863d1ace12142be86631ad71b143c54d67811e019c2c58d670bce14026b4c3e3081e353a6b3c9a912d21d2c19983350042120c25484c51412359611886749ac70e244d28965013e162c067875912721f4c40881351ac6074c5804d638712041c0984d5583ca27a43e38a11040e083c4a188ed141a18f44d28965013e355450a86cf0cc612146b189e5073a35744fa8049092612246a187590ee2018449c85d30fbe1f4c2c587b91022033c3db8131020e00326b1c5b11abb27d468289f89aab07944f4821113da081c10788ed117a080c50689a512ca027c6aa89e50b6227d44fc84951aae3574067857b0aee35862ec8d5f8abe15845804d5d881e0dc257dc75715f60e026aac1e513d208444f682031aaa103c033806506e215fc6adc6f10f153556091821113da080c2078d549ab30ccc19a80209aaf18f436884970cc53556031896906d20dc419a80fc9aa718f4331857b0ae61b446a947c791da283431e87c70e69354e2af8d4a9aa3219c4a888089a9f28546a6c6cf0ee51f1e3e389f49a9726944b2809f01a603745804d438bba1dc23e3c1e513d212544fc85b513ca012424484931a7a198410889ed040e083c4a189230406283431e85570f8e35141d18d4306d228546a4c40513e2351e19387489a8b0c743a44d438e921dcc18e83e306d135063d687828f8f16d44f289fd134a259404f87470aca00343db87b90fbe01840e98391021604cc404880d0fae1f3c4338919070609243a041e5840602b405487c7141207945088691075a0a0a69ec5af13ea12544fc4d3b86fe2e0c43541e583ca28344768b1c9a431bdc3434b1d8c7a1cd6363866283cb1f1c50686611412091c476863d134a25943a889330f9e237c48c8b1d03ca34ec1c489f51a0a12242ab89f90e821cdc2d887350dfe27940f0823b020e003441987bb927e1eea39ac2b90ea224cc3e7891911be24bc3eb88670cc218f44d28965013e341424984890aae27e439b85b10dfa1bec37f89e514323484084841b01121fac3dc87df00c2074c39a4d3b820a) (ReplayFast.packedGroup 6 0x386422084490ea60234032892f12621f5c3e6894f12861e4c3cb87710dee108436289f107b60f743a583370d760aa270cc11f1c2e34643e38a15143217f42e98755015a02ac49789310fae1f344a789430f2e1dd469fc41b1a7d385e05580a907120e3c1ca89ed13ca16c470ac0f702a1384e65687749c231dc4707ccad0f25383656e87529c171c04704ccb90f25381e05680ab00ca018c3c987971b6e1bdc380841b141a282422b864f0d861064702c3cb0e99380e5068b1f141138065fd88dc9bff23b45b84dfd8d2227a26fdc6f90c8619c26fcc08b1352019c4b4811b003a030425085889b7712a46dd4df3819e37ca6fbc6f70f4937d6078836e9be712142c44ded84222dc2654cca910cd047e0338063023e37b430785f49be31ad41f04def8b6632326f6c5bb0f8f174c3e34deb997236da3e3ca190bfa1f1a6f4c6c50cc5379e58b874c8f8f1f1c5088de593ea378e6eb8de198921d423e3c0ad015627d46eb88db0fae253c3cb841b08421ecc3e34ddf8f26253c3eb88db1bbb375c4fa4ddb81be0d426ecc63b1add375e2ab862c9bab08c43a4867317d72fac4914dc586fe33d64aa8ce5926a21aa631c955169724d447d4921892a339433547b999ea1d5a3dbc0ad01560e245be45bb80ce018c2fd411f811e022c311806700c6047c2fd43d182fe18c208fc08b011e18742e089f913fa047c2fe85d3135225a4631874b07a228442dd87b90f6e0cd4010812112421d5405680ab01520e240a3835d0f5e11823dbc9ed024628443a585fd0ba626a44b4838f0eaa248458b87b69243157449789310fae1f3446388bd1696165a3dbca1113da0e3c2ae85fd0ba6023403289f1054e1d5449787b70fae23dc4908dc5141a281436186f70e32282431d82370ce537163258d468f73047c2dd812313f228444fe85fd0ba6077c19989ed071e1d543dbc9ed0aba26944b2809f125e24c449987d70f9a1f3c46388bd11be16642cb85731b5202cc087846501c200343db87b9103a075431843d193f202ac054808b1352018c4b488c307a2006c19981010242051c2dc43d18f5a1d944fe85d3140a1f441e887191b8a28221e8c74b011a01943d286c307a20a9a6e9c4b30aae165c46387d711b618b2461c3af0b711f4e4618d370fa6247a6e8c8cf1b9f23944374c638116023c30e85c3023e17f46318a0913f227f42fe85d3140a371658d89f49b731f5c49087489b67006c00e865898c71ebc3a6863913f227f42ae8b1f16b228146a480cd020a318c33c87a5086227c42cc8d471a2b23244a2892298c7281450687af13f227f44d28965013e019c03286f10f0a0f8c20783ff13da27c41908c6314220e3c68a4c6398c61d9406f8dc49637157425984950b2e2c6c2b94b59935225a43288b58823f27e44fe8db91422047c2ae85fd0ba6373c4f283950eaa36cc4974dcf815602a40a781490712033c6e6c755194236a26e5c7550c62312662489329b73023c045806700c636e431187ad0bf536e66dc87669b930f8c3ba4dc787f210ea6dcc9fd13f217f42e98db91b8b0ebc4f24ca5994a36a26dcc3a3165227b2688c3a313d92ca62ae80df1b7236a208fc10513f227f42ae85fd0ba602ac054811f13da2ca450885991b8a231c06780df0fae27944978d10965327e42e985fd023e27b408289fd0aba371c4f280df1651371e05580a9011626a409080c1075e054208fc0ab0152022c4d48dc71b92284408f83a902a1372608289fd0aba02ac054808b1352166446387d7125e047c688cd1102a1371e08289fd019e37162ae8b289b8731dc4974db99b6622ea6d3cdb9069d0f1e04680650f4a1e8c3c287831b4e0f1c15381ff1b8308043a64da7811e019c35f86bd0b82120427e4d25896627d23efca19141a07946d347d193ea283431e81e51a4a2854367866511e21f4446087df13f2157424a8d438bae15ca3efc75b141a18f40f28a150d9e199447787cf128e23b43e6891711ba16d44f28d431a9a1dc42ed87de9a4b0794506863d1a4a36526dfc55d0ae534963ad806500ce1bc43c18d250ba623c43e888c10aba34e42b94dbd83ee1d326ddc6f70ce12fce5f983809b7331dc42d4db78df61e4a6dac6f70f25318e50681e518c628646d3c6011a65361e2f385c89a6718f43638c8f8df6323c3324c6393ea28340f2863d0d8e364c50681e518c627e431e806700ca1b1c2ab86f10cca23b43e68917141a1b1c2da89e50b1a023c0458da70e6e361c37b8d329b671f5c4638db1821616626d6c5fd0dee1e8a631c63d18c535260f28a0d0c7a033c6a489e51b5a27e46d885b313fa27d4631c55d092a318a6d8ca11141a07946a489e51b5a27e431e89f51b5f331c5b94dad8c7a16d45088d9f8ea224c43e688ed1b2b1b1c3324d4983ca36546a48d9f1b4e28426d5c3a70ec936a62ae85749b4f283431e81e5142a199447688ef0f9a1f3c46e8917128e35343b881890bb627d43ef85570e6e1bec6d2c7b11431368e0d986348fbf28344d28965013e155c69b873705c60aec37b86fd0df6018450c87df0f721e8c3f585fd0112074431a4da180c2139c45487de9b3f283431e8d99998e19926a4cd990f5e35226cdc759168e19926a4c1231a9236646cd87870afe16fa6cec55d15b31d2456c87569b37019c03287ad0de21e126ccca01141a18f40f281231a92))) (q (q (ReplayFast.packedGroup 6 0x388420d84211d3e27c2710ce210b453a7e72083e10e9a1ae42e84e21942a3a7c71087949d3f1c0474d8a09098a3a1274ec6d91a623172748c9351141391620d8e449cd306043184e518c861c2c6b74e3f928e33941c04e1d81e20daa3e3c7c713f921c644288709c071d3435d86bd09f607fc7344ccd967e19c265fc11b188f00740638d5291db1d444988945128638723e3ca010f8e179c50a85d31c2e38fa3e3ce030ea224c44a288ed1d22311c50085bb1ca21d44497895110ce1d2c08f808d011625a44d48b050f8e10ec0b583ff0ba21ae41ef47c79352193c32a811f011e1f1c26585ac8f8f047c3e34c479c0628042dd8e510ea224cc49a8955126e247447e8931128a23b474c8639023e022c74e8a190f56379437b8a05197e193c3598a09188e333274ec7951d371c0437d8a090c9e283274cc74b1402023403289691352106c74c8a19084227c41ff83db07b205ac1008b0505513a6620d811f1d271ebc3d34e519d261d3408f8a010b5a04142dd8e03015a02ac04589a9063a336c09d8751126224bc4a2895111da219c728833113da0e3c1c0841b07fe115a6f2c11f1bca1e9a728c5ad020a03244d4808b19b604ec7288ccd09f63a42728c31d12d226a458b802113e20ccc4f6838f0702108472887af14313a5e04580631d2b032c0b64e93895227e43a88937123a228c4fa855709aa12545024e91997e2812747c01d098a046c2d64e898e321e8a740c63b0db23412724c6f70e6d380e7018a15023e174c7408e4914121d442d184c5126224bc4a289511286219c7238a0d0c9e3a241c78e8513d93a3624a857a9d13391c506864f020a25a44d4877507c63a144f68e3b063e27c41c08b1708360f6474482a5022a0082742c969135235643a64e499d0204147018a15023e174c2d18e8514323a3c3a9892f1d1a254437b88670f561e8c20d8381064e39244f84e8f80c6019c70b85fa9d1b12a449b891d11fa19c431d8a049d17336c3a64e85895202b405587010ea224c449b8933128a247449a894311fa25543ba86770f2a2b9c1f18231083627c44f48e891d070eac22b4e81823e169a701c11f0b4e3a0c50c811f0ea224cc49a892f12a2219c4aa8931128a22f405680ab011a022c4b489a90b46380c1c48393072a0e3c4f489e513da103c08a845708763254198821b0e9a11fc0104e03820a3a041c0831d0f2a2eec37d8e029d03041450085e713f202b405585d3083610844f883ff08ae3a2408a8e851d020e0a744c08b13523a1e08d8cdb018e0f6a742c969135204541d589e9046228242628b591bcd3a0e08f8751125e254443385a70f8f04143e34e8192d226a418e8747063e0c9c2ba89ed13e2033c202874d06de11fc0fb80208f8f1ebc3d387b7083610c43e34c6598ca0d4273fc21106a139f62cb86711cf72cfc4664e79976e1e4a408c0ad0156204273bcc630f2539d66e187589ce71bec7128db69ce3255c39f8e6f923a246a736c4b31cd7155c26a4e69962e0a9a650c751194215ca733c3350e9939962598c5a9b2f1c646cb4e638d8e360a730c7010966397e64087929cbb37441c04b7d815a02ac1d18b7c9cb72be445d4cbf941a1b1c65f8d829cb30df433b4e5787022d0c1bf47b7871e1edc4f64e558fde0222729cc4f0c61394605680ab0836117a727c9391c9b18dc471c8e511c5392e04589a901ee03c408d4e4988623792723c6c90ee1390600e816b1aa537963d88de49c7b12143314e078ba62b726f2ce3d023e0234045806500c61eac72083d907b6381c0b7801b1bca1d32703c16b1c0e1d32720ca110f5e3902722c1050701390e27d8b0907ae1742720ca15066227b41c785d31c7f38d45024e3d87f227b43d88a110efe28541f185d3071e342a70ac6d90cc5381e047808d135225a45ac8b050e55379635a82a898cb08444f447d7815602a41d485b51c291f3e632834c8f9b231c3eb89410ee9047e7038de51422047c50a85fd0ba61f3c21889f10f9a38ec3ba89ed07c637761d1879e8f9b250c3e688dd1bb91f3e7038de514221ec405680ab08be11741c483a3075a0f8c4f689e9063e38f44a387cf10be0d341088a049c7b0f8c08f8a150ba61dd23cfc0ad0156115c3cf84609bcb17f42e98de49c770fa43ba4e39820a033270cc7cd12861dc26b9cc7711b534c647b87d712821dc23e3cd7313e1047e3e3811f011e022c6984e078f8e2e6e047808b0c451f1e08f8e071c321f1c5fb8a108f8f381c68c87c7142a286408f85fd0ba6385c5cd4e199c0e34643e38a15143217f42e983891c322e6c5084e378e021e4a71ac7531c671b6456e4b9b815a02ac5cd87d7129e1e5c20d845d07c6342a70cca051c6238646884e31929e1f5c4a08e2f8db21dc2716c63b1ac938ae5ba89409c531d143394e27811626a409c80c10235386618f8389015a02ac3cb841b08ba0eb41f189e90eea08444a688650699381e68c87c70bfa174c047808b0c4217042e18e191c0e2842712c7371c47253c70fc9511229381e50c8a151c0e1d741d68e1f1c43253c3eb89411c3b38743b84e1f811a26a43c987971b6e1bdc3808421141a28244f8864f0d122d841214e079432285470e877112821f5c4a787971c0e106c2108ae913e1387636c8a049c371cbc35d4e199a32023c04586210b8617043e38a151432047c2fe85d31c2e) (ReplayFast.packedGroup 6 0x1f844158b6d042e036c1a84e878e021b6439c877306120f8c22c444f8372113c7434f098bfa168a783cee50f4d3c1630787aa9e071bdc7754f01836e062c0ee4ef79dee19c277fc3e30ee53bf636c87729df71cdc70fce1f11ed3be63068a8a9def1d0c2cd4ef58e723bce3b98ef197f6245a777c3e107b2063c58a4eed85ea0bec22b83fd16293ba61c4838f14a20fe422b4ee7947608fc5478759126e247447e891b05f60c0c1138ee9152e1c047734ee9947608fc5478759125e25444638867126e247447e88a305f60c0c16d822713ee25fc4df8ee90e063bb454484b30cea13743a187450b3633fc1bf81b10096022475787d89ddb0c0c1808eeb9dca1eaa774c8fd12363b9e39b86730d8a18e432186bd15213b963078a8a8ddf1b1435e46ed8dda01cc3774ee3862202247578850912724f44494ee18492199276fc6650cd618fc24c4edd864e10841df4edb80e201bc3784ed98bce1e1c76bc5cb0b920b5c0c78b5100e93b5625987511b861672734c94711be177473487749da710a430587969da338945734b83970623ea767c5f10bde01d2766c5ff0c6a14a42cb4ecb8aae1be436487369d931d4c5d786749d8f0db41b4819901f9339e31d8ce69247248c3a44ec589a218b2626c04318993b0e24a8a7a9d8300bc01985889d7f272404e4ebd8b5e161a75dc3ff0f0d3ae61088ead1bd93ade4ec809c9d6b07142d64eb38c7618f455e4d47831e173a68acd471a2a36c2758c83b04b92fae19084b30e922fac3384eaf927a1faa756cbbd06993aae23c84fe994719c465186629d531d2468a85969d4b00bc019858a9d433a2c50a86b3140a174c36c8a1519d6284274cc4310f55243649e890c9d1728142dd8a010bce27e42ae86b31422174c69c8ca09bff25146ff4e5b86420d323dbc7af0f6d38862b98bcd0ccd38661e9816c9b0339ec2cb46b38b7628046c085e713f215743598a090ba627d42ab84b3140a380e24a84d5178e15ca6fcc6dd0cc937960928da89bbf32bc6bf4dcf941a369636787709b031acc504811f1b9e1c046d28d809b9f16ec3598a0913ea12cc5028a150db21acc504863b0ba634c669886709b031bdc38087a31431230e3b188c30ec935664b489a91ab1353e38c8e9e960b1b6458248bf926a22fa65fc3d70e992c1624a87c799f215ca359ca050f8e285436c806500ce1bd44fa86b30c9e280404689691352174c2ab8e030dee22f639b8e19122d1f1e4fa8a050d6616ec500811f0ba6179c4fc855d092a15cc45e894511ba1f1c3d68e888f8f28643008dd68d6716ec50085d3141a1acc3e38691140a27a44fa863d0d8e2c142f389f90aba339a644cbcd0cc52c16363863d142a16ec2e98771128e25244a18935123a2514477880d1142246c46e86630cca121424a821113f227b43eb858913ca155c6eb8d37019e012412a81310b2a13723e3c6b30ec6283435987c70b76174c3d88a150d9228643008921995e36da3e3c5bb0ba61d8c3d68a190df618046ef46b38b7628042e98a050d66179c3e389f88d671acc2e98a05142a283436381e50c721f466c087708d671acc3d887d08d671acc506811f0fa21e8c50a85d3140a391c56d8d9691e324d447747d18b761f7c50246b38b7628042f389f90d661574506808d011e1f443d68a190e5a180437d86870f2612a464047d18b7628042f386b30eca163446147c78aba28340f286c7124227d2359c7d1140916ee08f808b135227f43e38a110d6616cc64485ad1d1627f408f87c71422280464486b3197e047c50089fd0b761f1c5088c890b5a1d2c31c81050d6627d42d989e50bce27e44b489a90ba62c140608a051a7a3a644788b730406353c4f6831f01be0e341c08e5b0af5353e2dd8ccd881e0dba478c8eb11e2254448e8867118215ec2b980df0e8e27b41c08389199532fe2d685b3011626a40478067197d32264fe87c714221acc4fa89a9011e12a4644863908fe132c3278a0d140a155c69e86c709aa30cc3314c89895228044fe811f011a25a44d4808f0e9a32242e88e9707a60f5c58b8de5098a2824666872f0d8533365068a190e16190c33888f712a224546a78a049913047c50089fd0b761f1c508874d0d6602b4055808d011601944b489a9011e019c23e84ff09962c5c4f88c891c061e043be8e8908761172644c9f50aae26a4047847d0996019c27f84a90dee1c6450c8a0515ce34f44a78c8909a9311e49a880c8d67047c50089fd0f8e28442dd85a30952169c2f386b313f12dde6668956914b0e046e788a48d67022c4d4808f00ce1ecc5be876713da0ebc1d689e50236336c4f480df188e1d3431c864f140a28241088b768b7716ec3e38a1113fa018c03385af0bf516ee50a89fd0f8e284408f806500c6174c2d381050b761acc4f68df91c4227c420c8e3b128e24d44358ea114323a9420d8ea78f621e9a752c31f07020e24751c7b10ecd3a864f88e3b128e24d4435831f015a02ac046808b0f1e108421d83810712115a710ca01023e27f42d385a3015a02ac4b489a9162e11f423b85d10b120f341e98e2708ad37e608f89fd0b4e16ec2d189a9011e37e408a874d16b211fc2654df99bf2169a359ca010b761f1c508811f13fa169c04589a9011e019c2e987d70236336c0638e2114321d3462385d10d663a7e3d887a29c43169c063808f00ce)) (q (ReplayFast.packedGroup 6 0x82c11d442b889e2a4c53b87f50756288c1cf8a511a0224bc4a888c710ce24cc49a88df063e0e241da89f7137e2a5c2ab85ab1512042c1c0838305d623f430185ff085523f631a859d03a212bc21545ab94ee155c3fa83ab089e16fc3d78a951526288c1cf8a511a0224dc48e88fd123624c44a2885d063e0e2412389f712fe3bac7818ee50e7e1cdc3d582bd0d922a4438c8a8f0b563c5c11c8f0a962f061c1a74b159b621d1c1c147f5962a2a5c2278a9314ee1fd45448751126624d446f8937123a246c3da85570c020ffc70247f5962a2a5c642844f152629dc3fa8a9507fe155c3a889371266247449a891b11be35a44e089f913021bdc38086fb151e2a44327868716ae1a2426384c5039a3cc4776809d162e2c8a642c44f152629dc58a8a970fea2a541ff85570ea224dc499891d126a246c46f8c851ad31cdc39f86c50612115c0e68d690c6d32162278a9314ee1d44499893511be24dc48e891b0aae0ffc6428a890c0238166f186350ba6073422b83091ad61d02642c701151e1bec548864f0dee113c5498a770ea224cc49a88df126e247448d8557138227e44c08b57039a115c184831704d61d0434786c5098e1314642809d162e3812591cb2307b52d5e4e089f9130218d431b85fd0ba62a2c2e485cb09f62d5c58b8eee8feb2c5422787f48fcf018446c87e69dcf1d0c3314e87996e2462702c3db054a2c8e0b28020962b113c5498a770f5e2a543a88937125e24744a8891b11fa231c58a8a891646155c4fb897f137e1bdc39b86c915221c6454784b30cee19c477b87430c8a165c2ff8b429647113c5498a770ea224cc49a88df126225144a18557048e27044fc87ab0bfa18d40e68a8b16460c5c22b8ee907c63b9c18382a31bcf2a44696c6c90ee52c562278a9314ee1d4449b891d1236155c77287ab0dee3d5a4a7c5bf0b4d23de2ab8e251afd1fae48d891d11c1113e22787eb180d113e4c089f9075a1fac4a78a95089e2a2453b8691151a2a3c2598b15152e317447c88f7128a25444a189151d0d2c56259863b130227e44a78a950db21e9437b8d2c8fd7113c5448a770f621ecc54b8a950aae1fac6bf8957123a246c7ab47eb8f622a5c2278a890c0229dc1d682470dee1c2438087070df62a3c54886910c9e1a1c34484a9044e08fc11e880d14a237445118b150fd5374618f810b071a0e0c6e8859c962b27e44c083fd1c0a2c52450cbfb11911fae2ab89c113ee25fc4df89f913021fac58b802107b605ac54547eb824612a432784c308fa027435d81a103b21b1404484570fd60c2449e87410fb22464025893511421372406c3310e99113e1d6844f0eca27e44c08a771bce113c7838a97075a253c54a8a8d1e12288c3488f0f151e20345284f118952168a406c5571019253e1ff87850f0e116422d82d10a42065c03a480d871a18ec36c87371232245c48a8935128a2544477880d11f6250c4a7866518ae1dcc3b887950f260d2c313837d025d3c3e1d683f9192a09cc22c4f09875a16cc3b34f07889e3c1a779cef30e6d113e6f383ad14ee1ec43d98a97152a155c7a98a511e1216cc3ad8a23071a3d2c2278a8e9e133c243b48691151d21ae6568e46889f27044fc898100a2294418f844f07f611341408283047a0892227c9c113f226040288a770aae113c184831706321cfc48c8915126a2544435894f0f2617f4787874b162e131434585ad044e04141c14f0f9e5e1d32227c2811e1e115c11f874b162e113c26286870b5a06f47884f4b94a229dc2ab89c113f2260478485b30eb6288c0288f4b1eaf1cdc7aac6d915193d2e18f89f712fe26fc48c8917122a24d44a2895110be21ac47d8943129e1e543c984270852181404487ed127e3d2c3f0822704fe080c1a8834d01b60fbc5b680610bb61dc2784ca8d0db21cdc48c8915126a254447d894f1e113d4e3d98a95075a0cc464a8a8d04061b6439b8919126a23bc3328f518c721d326f3cde70dee1e9454b870118122a3a6f3c6f7138226043d88a970e021bec5478a910d22193c34384c51bcd3cbe32786531e5d3d3e31d8a8c9e1331742548f090f25223e232888e9e9b1f6c3ddc7bb0019223e39c87370622142442b849911b2223a7a5c3830cee04142548c790f253c2e7858311127e214a2d5c92f12a2219c49b891d11fa0e0c33b8105095216aa785c6e11e152c3e1888061161e214a642cc8507b13d2603084990fc62236496888c9df32a2c4e089f913021b143638a911e920a8c14e8ef9163217245ab85ca9e930f645848b169dd70e241d68a93073e29443a9892f12a2219c49b891d123624c44a28943063e091c4fb897f0f5e2a5436c8eeb0dee1dcc39c873707e20fbc2aa8f4780c21f8449f885306223d1617082df06fd3d0e3808d7e9e830f8c067834e911724fc4454f3f8d8a1b6479eca951e770ffc3c24f3986721d3279bc6c715213cd6061818d02013cce0e684569e6307ec0fc83d89e5f0aa41ec4f2d8dee3cae25486869e53388c39c4f278ba618c2792c10b14453c8e5c28db09e4332b43b94f1f928a250c3b94f1d858e0f6278dc7190f553c6654986011c112f5e37b86fb17ae2a4278bc2370c8e19ca440c7030e0a10ae044888108553c5638587929df327044fc8ef9013a18445454f13854a0f62788c54701393c3e1ed8f0108ad3c3619883d89e17) (ReplayFast.packedGroup 6 0x19322b3c8b70acd1fde45a85668fe722e42b345159166145223ac88708e90bc642782f083df20940f747f1904e07ba05fc7f7017d1fa63fc80be81131fcc04447e58fe20222030c7e900c11f8e3f180608f931f94030400d8f9200323e2c7c500191f063e0800c8f7f1efc0064b618cae2d82440c70111011f4636c87d0994718ec6514b4380722d0a59ec03b1679363e0658d8e9d1f00647474cd9808a3362755c63b1d910f1e3d683c6993f1be464f4c15866230525b1c04516c5044601c811083ab028c0ea40e5804e0392073c02701cd0c460528310842b00a410a42178052085a11dc03b047512ee01e84ba897f00f425f44bd807a12f224dc02b09352d9e0158b66893300ac24c449d80561272026c0250099012e012804a809f009402740e3804e038a670c7b31e75336e1d18c9496fb1ecc5be4c7d808a31f266bc03319ad15660208cda815f02bc2ac44c9808a1322266c0450999133e02284ce8997011426544a38066128a029c03f00a5156e057855a81f700bc07d40ff805e03fa07ec02f01f904060178100863702b418d4051807e01420eec0ab03b92d6e0228b5a8237010408d411d80820472121c043048504860208120820700bc081424580860912252c0330949128601984a0894f00cc253422580620892110c0310441088e0188222960f02ac780491b805e3cd247dc5171d5523be0198ce0911f131c347412b911e2a4c0958431152e106c5dc812b08622a5c4e089f9085a10bc04e86f70df623ea447c8ef111e302247dca911972106c4e0898118aa2c1c54448ef951e29dc4478a8d1e7e18ec0958431152e1c0420d879512aa255c49a891d11de23ec48d866318ba3be6268873697af089c57e493389f21722447cbd7152604ac2188a9708361d44499893512aa223c5dc4eed89f2193c38d86ba911f223c0958431152e1bec548864f138227e4216842f013a106c7768c5515113bb637d8a910dee2a2c60684f907aa1b0a5ebc12b08622a5c3d98a95111e1a444e089f9085a10bc04e841b151a1b6453b855717ae38943ca4bd78dee1bec5eb8a910a7a150c32786c30d760f5414e86f50a421734545488f8256223c5498a8f08622a5c4e089f9085a10bc04e841b13021d44499893512aa1e5462a86f70e162a245488b07951613e460683d502d62c1a4a1c4f90a91223e547812b08622a5c20d824713ee25fc3d98a950e021e544aa895312ae24d44a2891d11de23ec4a1891b111e2a32638c38d1659223e3808c570c761b645b88c5d04721cdc3318773057e155c4474c4f989e18d2484c91d12112db6227875496af109c3ca4905844e12a434548c7974635fa433c6b10b9d217e49a885e90bb251448247ed8316116a3f0c6011ba11e2647e870f01121fb449f87e1118e1b5c36a8060889f3c7c498426983860f6a095c44f152629dc3c483ab14460e7c5288d01125e25444338937123a246c498894510ba0e24095824704d22db2570caef0f0909de14e83d884d3113c5498a770f120eac511839f14a23404499893511be31c409586f70e021bec5478a910c9e2b8454a8b5704ee09a43444b5787fe11740e6855716ad2b86638844f15261e241d58a23073e29446808933126a25544988945128627dc4bf89bf11471c1c38488a30fea2b844634eeb830e1dd2757ceaf01111e262278a9314ee1d44497895110ce24cc49a895511be24dc48e891b126225144a18c71025627dc4bf89bf0aae3bac528831f071e1e2439b873f06123d1422c845f07fe073454a86350c0a228a3c4c44f152629dc3a88937123a246c2ab8eeb14a224cc49a895511be24c44a2894318e204ac4fb897f137e27e44c086f70e121c0438386fb151e2a443278eed06120c643a086c50d76228c54a83ff0f12116c0cb8519163217d2451c7f511fa228a776c45f039a2d5a775cc71025627044fc898107f2116422d8309062e0c6439f874115d21bdc38086fb0d8a06dc0c58a8f1522027403a864f09da1aea774c2cb055131c62278a9314ee2a5c63883ab14460e7c5288d01125e25444338937123a246c498894510ba0e240958df7048e2db2772c4b31ded2db618f8a2313ee25fc2ab87370e7e1b1415e8f450622214c49f87e11e7a036c5b64c7194ee113c549812b1dca0ffc54a8f5514ee113c5498ee914a20e3c3a98933126a237c49b891d123604ac2ab8d370e6e0c2437b845f0f5207346384ee9889e2a4c0958a7707f23b9622c845b061207342ab8751126e24cc48e89351236237c39f86350dee38162fe87a89ad3115c642c1cd0c6d2c8e26e84df08ca127247ec5dd07e21dd2463c7730ee20fc41f785db00c120d617782ed06fd1fd6214842b8c0e1e5a095c44f15261fd41c483ab073e288c528831f1a0224bc4a88867118e10ac0958a8902160e0c113883491472b845b6483582163c6430086f70e021bec2ce8a8f152212a43f7c64f0d1d04ae215844f14ee1fd41d58a23073e2944224812a81b7036c1f8834e82571e3c5498d01125e25444338933126a237c49b891d1146246c498894510ba1ed42ab812b0e6e3be454645ab884e2c4a095c557063e0e244fb89bf0dee1c2438087070df62a3c548864f16ae074404487ef125a20d409586890d0e089c2548383024e1372095ca8f063e0e2412389bf04da1a3c54684a909ba049c095838306a2)))) (q (q (q (ReplayFast.packedGroup 6 0x40360ea8636a01708bc1158ae2a01316c42c2500792aa401661490038ea22ab2800c5510c593ffe1f2820d06993ff6316855714f53fee2ab8a809ff322a46894fb58aba25544ac88bf11963ed44134ff78e0231446eb4ff59cc22a127f9c4b31cf93fc621083809fdf190c38588851fdb254c3c94feb8a8a13227f4c845161619241484fe787323f963aa892f1fc72ed47a54fa19f422a9a7ebc30d0e7d3e8630d83b51fae3e827f0c66515be1b445884fdf884a108c5894fdd87321d4a7edcbf1125d3f664cc8a111f8e2b127ebcf8b153215a45588987138e262451f8a0114aa2abc10883211f8e2aac31e8f4b12aa217c67288270ac61594210838b06fe0e0472d83510452042c1f380e51fab1f044004fb1864e3ec27e9c389069d3f462da8fba9f9f1ffc3f14fcd934228647e38ac89f97155c26e4fc9814e028c31a4fc79f6e17c42f78fb995de3eae5ed87849f433e8420d8fb91f5629a275fca011d7d3eae7d58fc7154d3ed647185971f6a18b27e3ca8b153229542ae8fc5930e271c4ff8a3f155a08441cc87551f3e24c27d5cfab154d3efe24d800d11213ed623885290aea15cc06c84d10a123ed27d5ca8b1532106c2ae8987138e27fc51f8a55155e08441908af71f8236e43a488eb1176216c7df8573091e0e2c7d582291f8721c41bf4fc18c7618f4554871915553efe2e987830f0e1b141f186690ae20d4a7dccfb914d13ef619088849f732a2c7c58fb915313eee1d787669f7315745588aa7130e271c4ff8a3f14aa1e5c108895307163e7a7d0c7a714d229547d08a8a9f6f1e0c3c3841315dd3e867d08aa69f6b126c44488931616191c25e4fb3900a39527d8c88512a53ebe5a884830a3e14743c14fad8d8a1e0a7d5c32106a2396c07080d907c60f943df87870fc6174c7cd4fa58c8218fc31d803d0ae636a424a80d91f493ea60ea8fa78f92208a7d2c4bd1f47003444d4fa19f162ac451f8a990716157410889ff138e261c7cf89531e953e7e1908bc5187a22141a88e5b0c7e190407080d907ca2c2c6898f9d8baa3e6e24b85729f331efc4564f978c7622127cac81d03a93e4e3188c430baa2c4a7c8cc291f1f1d4c7c6c393071e28d27c5cab10c022a627c4c32706fd3e1e14b86be9f0b185c30c80189ddf0a947774f83932e275c5078a2f0c6218b40e981d11f0315542a78b129eff16640858a2c9efb03e4206836a9ef7042c2ce4f79872a0e4c50d4f77873a01241304f75837a07727b9c2410d1d3dc604d853f1edf1b0c49a82a69edb150c29f84829ed7011402085a88a7714ec05743618c860d827b0cf611ed32b243678aba9ecf2b245618f658df21a8a7b1c1c302d93d865648f5715753d7e6a48a049ebb3acc7adc6cf0cc53d6648e88d91eaf18f43314f53812e18827a5c4210f2d3cfe2ab804909b93cf621083bc9c5b2aec5258e2d15853cee2a3872f1e6b025c3114f2f806200bc1b64f1f8cae187e199874c8c37187c04c861a9e33025404886229e1f19543a64f0b838e0482783c6510d0d3c0e199874d03ee0da2780c36b06e20ccc11040538152014a146c05302a107be193863d0452081c146838303de21b2764c6c90db22ad24f0c00f00220cea4eec6d9154d27660858a2693ab007c0ff84fd0d8527462c4819b0b09264608f85e5132127361f48a54939311e424f89a692c3006c19a8960938b38ec3b886d914ad270634c8688937b0fa436c899d1373317c3b949b580e205b24d8c031005e0dc24d6c04500861a3a4d4c5930705269e35d89350de926761088b78932317042f4893500e92586078895d86da0dac169822092a30694757494589f613cc2e0893f8942161249ec4fb090524d635d82cb0d8524b61078b70925718cc3f58740804326140104929930224a2493c99d124d24964cc892492472684491491d932a2472488c97d122123a64ba88e891cf25b447348e59322239246cc98d11b123564b888d4919f25e446748b9931222e204ec969013922de4b488b6916b259c45a403f805a00fa01ac95f0069220e011888280a700b40294051805a0142026c0a10099012e050804a809f0284027404d806e0132025c0370095013e01b804e813b258404e40198032027200bc0170139005600a809c80432714010492993820082493c9dd004124964ec802092472784010491d93aa0082488c9bd004123a64da802091cf26b401048e593a2008246cc9cd004123564d88020919f26e401048b99392008245bc9a9004122d64d380208127024c010409181220082022c0450041010e0218020807f00fc0104035806a0082441c95d0041025604a802080830104010406191060182006c8830019216644188588113236404447c591b21f12457c8d9115d226646c88988fcb24443f247c992221f223e0c9110f811fce49687f28f7f24b43df482d925a20b2402c92d10091ffe49687fe8fbb24b43ee464d927e19322b3c93f0acd22ce49f88d4915724fc4554847927e211a415c93f10551ff649f87fc8fef24f43fb4845927a2112418c93d1061209e49a8826910b251449140bf928a02fa43ac94510e90bc64a882f08fe322143f847e9910a1fa243cc88510f1204e442881288eb239423a488791ca233a28ac91d0a2907be48e81ee8e9324ac3a4484f92521d22413c9250e91209649387488c9b239c32647f991d2) (ReplayFast.packedGroup 6 0x2c6406f8fe9930a3eec4b6407d8af20c843c9895512a623c442f8b951ffe410c03b807d1fd2396c1a883e301be1e1c3c285d30d8a41147da8a291f762a6a822c6650e863e7a7f4c4250f26020c03e807712aa217c7ff8b6906422e544ac88e312a621d410290450f0e0f8c1a783bf077a03640d186310baa15b46898fe9104d4116108879312b2238c2e98dd714f9410e2bc879312aa217c82183e31cb608442088a050422255442f8b6906422e544ab8e6f208a08444c65045a0822c643c150438af21e4c4aa885f16d20c845ca87870f0a174c822835101be1b144ac88e312aa23c4821866b092e3f247d48630a08b255442f8b6906422e54108904392ae39bc820c6c51396280c81ec7390e6e0c347c0502184923e22699c55f0c92209a2bcc9e912e234cc2fe8601147a3b5c2e985eb0af20e243b385b3143628e406f8fe717b629043c284950aae1b142bd87371cde23022bccfe70af1404e2d985a70b46045c08a816d0ba214f423e84ff1ed62bbc32b829b0d7915e6573897113d234cc2fe8ed716320abc52085eb17b61e143758a450c7a1b144aa88f110be19945b485789a6734cc7f3c97113d21bec7f34f3d8aba1662699c79312ae39bc4a9887512e227a41908d33055e0f9458c87831e7a1b1415887389db3084c5204d338f2625644718d330bb2375c51c4d3392e227a476c8a411a663f9e5688a449db315e43c94b6986420f9c070834e8af3255c7378955064222fc4d7897112de27a44f38a4104163ee468987e3204a209c31f863d0cbe1efc52280d91f6e174c2bc428d8da20a345b48ed9159d3f8600c801500853b6666e8fe09a2f0d3c0bc83be8acf159c4424cdd8c0a181c5248acb07321d4c4988c3d206e24bc57c8c311336284c4ed83211572084481f83e719ba1bdc3c88d171db22b1c560864f06fe089c4e04fe195963f9c5244c1d8092137a5b4cb6914962a5c56685e707321e1c1f1903f15752da65b48c1d15253ee636d85550e6d3b66108863b1bda1c548104d178c7a1c447f04c1d94760e644c089f9183a17f43a98ed712622c6461884110f0a2a3436286eb0422345a5b4c5e71d4a2da476c839914223f6476b85fd20262ada76ccb690bce1e1c3c183e31d4a3ee481e85fd1db2284481f8a04a07b2da42f3878707c640f481f85e71d4a28147e38db7156940fe1088b7f1cb540f66db8fd8a0771b14242866a9f8b08443354fb98bce1e1c1f1895510be309c72d8fab84222ada5b4c5e70f0e1e0c75283b513d2256e76b841317b62d4428f85cf1f8a162a146c6d112b62a545248acf07160a342fe86070c0a180455185af16d604145b48ab90716266c50989db064208447e88a3108422b9c1c08869187a37cc1a8863f0c8203443dd8d758e122b7a5b4c32112aa33947f8428d957229241c58a49152a3eac5518cab14922a54108832112aa256442f8ce511c6396c1a883e707ca35d421080cf142a07345b48a310b6a0ebc1464d759336284c3188d750c692da61908b689f57084419085af1fa21d9c51883891e961084542895512b2155c42f8ce511c618d45b4835092b70ed44ad8a191a8e2a5a4adc95b147630743008a891f723eac5464b8785d22e1a7dcc389072e1d9c2d98a229f5727e44c08c1d0bfa3b5c2f685eb1f7225547d58aef1f422a427d5c98113f23eaa76bc7871dae1e0a7dcc211130227e4478885f1cb60f8c3c287870d8a17b45778d179b062a4260eca8d130227e41088d3315222b467db85eb0bda3ee24adc321076a179c3c3878305ae351c033895b1d7a30745688d16973714fc47d495b8bce1e1c1f189fd1736172c408815318aa256c1df4d478bce1e1c3c182d71d4a3b646a3819900ea2d442e78fc581863d8a6a3c2d70bce3a942c5851f094201d423c8d46983b0b5c1f18ea50b5e3af42c28767019e066428f838900ea0d3c4088c1c8da31b4452a4fa18df62b9a4adc87912b51b463688ab0931308447cf46d18da23e8451f8fc5131140e62ec85d5162140de1cc8fff86423ffa7e2ca3f15163f1455350359b6e2aaa7e2c3990eaa24c461e8c310e9e0c841088fc520670d44818c7430ade199a5dfc7430cc9262655789891e962a2c5568bbf154d40be3808ae6a05708141068d5ea04f32d44074bbf864208445df902b1796409a815cbbf0c4e409c10889ff138e261c1cb80df1f3e202c6688a7a977f0c845df902704220e5c06f835110c62f54761857a977f1d0c108856d0ad640ac51385b30ece0e245df502d977a0d42815c211072e2efa1dcc3b9069d2f2e1cb80df1796341a4c4caad1516262455350298ba6375a812c55f0ac22c2a500c5d520012626500898912aa22fc81287430c7a2aac7db85d31a0e409e5138fbb8b663eea812c21112aa23c45b98a7aa04717f40828b6a8da31b4452a501f8d8a34da368c6d1203d40863338adf0a222c4280fc98914022abc7e38aaaa03b012472a84dd09be225c80dc465097d1b463688a3e9ce71b1c2ab8e728da32ac47d083210da22a9c556863d042216bc3b383891be6245c53d86c72033155c37d8736a02f16bc3b15015940e273c5895013842234ca368c3210ad216341cc8aa7130e27fc31e82110ea624c46188c3d110a1994333834d06a202dc36886d308d20f9c3fb8d12a02308446f9cc31187a199c6f98350a01f1d4c66eccdd125d)) (q (ReplayFast.packedGroup 6 0x297a83bc49509b541b63a8892f176a1e544f6897520da1c445688a5aa0db1d444978bb50f2e181c498885d186241b283ac63b16e541ce52f842508461d44498892f186221745da906ca0e33abc56f903920e241a43dc507181ba034c837cd1309161eea836c9ed12ea295c4f589b319a62b443628a5b0c7a1bec58e8d570d4636dc247853120cb139c4558ade8f7b33446dc8667065a1ef2668c6410c7e1eea4c4c9ed12ea295c6698ad10d8a360c52d428d8c023cf203ec28d00fa292456789891462037c1cb899b1426276c1909065069e216c4318873176a2f546688205041a3d2c303860520d62b7c21183bd05d21e52835d0391a0e41a62af85610f75334606f8321072e41941a78863185a216c5da88731426276c21083bf077a1e5c3ca81af05d2181456f881720d233445425069835e074c31381590ac22f2a833c863185a2f544308cb5165e037c024849520ba307e60f8cd0a0cb3e4c8324f239e463152832c39701be0c841a8886317aa216c5da8af907ca0f9c4cd8a1313b610843cb87950c0e18141c0837f106a041c1148eaf15be39543df8d132072122a830c1cd0612118282fc1f9054d2626524838b1311414642d8c3d176a3154551904d8b662fa24c4ca4913123e4e1088ab893133e4c4c48e5a9f2729247c98acb10b62ed47dd901399562a8a4c4ca491f2626245654be990d2254c1c08797020a2fa24c4c3e507ce266c50989db06423eec55186010aba10843cb895512a633944658827131216642cb8fb508e21754689837f045204345854f939336284c4ed81230cd2108483146698eaa24c461e8fff16d224e4471892f176a081476c9051084a108c3c88f9280fb0a34368832100fa292c3348acd20260e5c5198fbb209a413e2ae8aa4a027292c3348acd20262a942ae8321209b292c50c89a119aa334c55d86c515de0844564863d1b2336e46c85013864228644d08cd51f76334c55d8a330d8a2bbc10880df15920d4431e8ce28cd3285c4ef899f073215be3aa8931209a2aea03ec07d0ade19a47c68a468cd30e2c2b7c07d064219a4827856f0eaa24c449b892f127230f441f8bb511c62e545b48fff06a2037c82f8a031396418c21284231f2618148304f93a02607547c9506386421d544988c3d06a2037c7ff8b69172a24e4471892f176a24dc41f87950f2e181c302905b20c33abc56f881d1a2640e40ea85550c6d417e1908c3d172a415c82680370076097282bc0a1014a09822b7c4210add415614383c28adf413c82a87970f2a31542fe86050c0e415c55b856f10c22cbc4318bd51506417624a85730e862dca2b7ca0f13ae0c841a880d901be15bc4348fb2a0b70b8c176825a8adf2adc50789d7142226644cb8c310ade262282bca0f13ae265c19085d30bb217542e5815320ae216c43983bf078a0f9482cc2e91625415e50789d7132e3ffc6bad0391ae9415655b8a0f13ae28444cc8997064225544a988f110be26242b78350a09f0c840148211040a083455b8755126224bc49c8bc5187a2ed44718b691406272c8288ed90f2210942118f932026075406f8fe7188231ac387862d0baa40ac3f387f9910a15dc23587f89fcf1d544988bc5209d3b663aa892f176a1e5c30286070f2a24c461e8b6910ea2f14102802906423b6443a8bc5041a081410880290642175481c902b0fce2b7c44287110e2a0ba43fc846b077a0d2c2bb4ed9a08e3b642af85731f3f11ac4424ed98f821efc40d8e5502b24152334c32113ce27a44b78971135e291c5208755126230c461e8ed906a23e7c2b7c7430ade19a43628cd29db329044d7896f13ce3b641058fe720a1415617483c4a0a73abc56f8d132072125c2bd50518eaa24c461e8b69125e2ed45e287930f2a181c3028423209f3abc72a8adf1a2640e424590470f7d413661e8c31064208448198f9ea08f158406c87b88917157c2458572a0870c844eb8a0f2086216c57c887307023ecc05c83bea0870c845b4834f01b2275c5078fb3208621a27d9c381106a3ecc088504390ea0efc5c383bca027207440f8eaf207215e6620862c80fb15e41c5807c90231cdc2ab8a7c80fb15e41da807d208e20442fe86070c0a18043c8904320261acc74d85cb1d2e1d32809c321076a404c3c383e31cb6216c439904ca027411436285d3202626147dd904f12d9404e2e990450d8a3354809904f81be2f2c1a8874319c5404e57786f70df62a7c2f58b1915de404c516504386421e143c1904307c610442e986b310b62c6457c88730046257c4b383bf077a0ba43f28e55100e0e041bf80b9022208a43df855f17952046827904520a21acc40887870f2e0f8c4aa885f1cb541468278f4b0d8a3354190895512a62564478885f11c62e5433287430c7a3f247cf895f15de274a827c78507c6396c7f1885aa09b0efc0a985caa097193c35e5049892a19aa823c211208a1e143c184110d66263458c5045931a281466a8aef20831bec55a407d8af201f4303904715ce0c844aa895710be39bc5ca8b691ffe396c1f187852082255442f8e5b07c61e1436287870d6623c42f683211ffe2da45ca89571cde254c332863d2092257c4b39044a0931b1457789d3141640f2823cae70af20834108802900fa1804303832112aa255c42f8e6f16d241048214cd58bda3352821c7850f060f8c20886b3069e) (ReplayFast.packedGroup 6 0x174c54b8a1713be267c588869f14662dfc6678a8700922fcc61382eb21030b8412f4c2795be307e2a584af09b92fce0d881a702652dfe2e985870b0a033c2428a870092307a34fca1713be16d42c28485150e107c7dd8aa5083a2b7c257854b09a9135e2e98a1713be267c1908e5b1ffe0d3c10287e7019e213475e85870b162a942da848514662a1c06880492102158c255869f16fe0f0c43b8e911196135c312859696ff06b483f469f85ce0a4434e869f08ea213a238ccf307d238ec47e87730ba6176c5bf83e9152e0c846138877142e277c4cf8e5b1ffe0d3c10287e30fce033c3ff884d0b1612143aa8a87126224dc65a8bf301ca420402484db08e211bc4424bf3816a02dc1e1888505ce1a725c3cb7f069d0016235807d0842001451d8b8707122fcc3cb895518521d44523909d071a286a84ec5b50ecd416600b88d497e70e243008a3d1f1a2fdc5234b8792de279c19083e91a2e2e1c3cb895512a6217c5fd88751cb60d3c71d83bf077a0acc0f180b50bb61f8c3f387c9105a213440d821702b235340418290970f345c4d789e706420fa4303860517e6251c4a0885f10e62ed41a783bf077a1e5405a8b8697e7180451e86050c0e17f468b89af12de279c19083e91c761dcc2e985db0c4a1fcc3aa8a470b5e3af42c285a3019e1214254834f1472218465a84d48fe70c84498892f187a21d45da8e5b077a1e541609058800b0e2c00246a1802e2492002d0a506420fa468b9087173e251c4a0885f10e62ed45ca8e5b1ffe0d3c4ce83bf077a31543ca8797040a02d4174860702b2206440d87ff1096039414886a1104e1fcc0028a0321452e7e68b832107d238ec3b985db173e000c3cb895512a6256442f887511c62e5472d83bf077a08147e48b218fce429a001ce3b0ba61d3c19083e90c022fcc00189fb0b5e3af45f480cf16412fce5e98bf31729000e30383e90ee62e7c71d85db1a2e0c8485087c9000600e440d838102b221a443a83be9a2f0c841f48d16a10f0c841f49087128e250442f8c2910e62ed45ca8e5b1ffe0d3c1df83bd18aa1e543cb8205016a0ba430381591032206c3ff884b01ca0a4435088270fe600148518d01141d421e19083e91c761dcc2e985db173e421c84e90a8a14f41fc42690a6a13b427464c8996a1531e5c4aa895310be21d45ca8e5b077e0ef4689820520fe2114853c0830d920a4284ed09d21421d544eb50a5a13e41361c5832107d2413468bc8fd128e250442f88731a2d41364fb897f06420fa4826879712aa254c42f8ce517f621d41c08e3b077e06ac2ed907ea09b26fc4fb897f0642180485090a315122fec8268a2281b723f462f80daa1471814303832107d242844a3894110be21cc5da834f077e0ef43ca80d1170d4286302860706420fa471d87730bb62e7c5888adf0e121e544aa895310be21d483f83be973f0c845cf4fcf9f9e039284fc9f712fe2a4c1cc8753213b0c841f48931125e2fec61e8875176a38ec47e83bf0f2e176c303907ea137252c4718630a003176c800509995b61dca84bc0b30aca1662846cb11211a2b7a84ac0cf0b0d424e40f8adf03aa42462a58634a11f16bc2da8a24a11b18142bc8c412117176c7d486348d3b1a741484129804e00940948130a1131c3c148508786420fa450789f70142029c3aa8931126e30f465a834f019e162c242908589be27ca841c863185a04c24adc423084a256a840ce5b1ffe0814580495b8eaa24c461e8fff16222b7c302895aa0ff0c847ff834f0f9202d440d815892b7255446f881f12b62b7a83ecb7f206d256e62081d50c6911ae03e895b14960e2c2354ecd83aa3b32235c5d71c76251c614885f117e285c4ef899f06420fa43aa8e5b16d23ffc1a78acd040a036406f8a331f762a942ae8dbf104e11ac5858d1309222a1a4adc07d0842256a837c321128e250442f882710e60efc1de81ed0d420a4402e820d02b203641a94b9f9ffe0adc5cf885a92b70c841f485d71c7625044398bb5077e0ef43ca879705d2256c368506d8d420a424adc5d71c7625045da87970c0a181c3ca83e9064221cc1de82e9077e252c471894710be22fc5fd8c972042256c4f389af0fca2b7c40d815901c20d4c2ba81e320d1256e1c5895a931303841a9495b917e40843cb86070f2a0ba462a885f0642396c5b48fff069e081406f895b209a2622368c6050c0e175c71d894718521b447c78a468da3175c71d894710be22fc19083e9192e1b441cc89d7141e2b7c40b902102b203841a98575040a41a2810c56101b215d2368c5d71c76251c45f8c971296238c4a08bb51852217c19083e90eaa396c5b48fff069e275c507820501b21b4260cc609183135ee29b8596990318246408c6a9313270c4fd86d092b7278c4d586d18c5215e630285788c533abc8378ade80fb0ed4368807d14c225d44f68a5f0c5229442f3878312b61e1a314ca5f146a41b452e84210c5227b44ba8cd315a21b1452d86fb0f2a25544ab88f11cde35ec4c446298c521e5c4aa895711e233947379020a0f718f452d502193da25d46698ad113121b1452d86fb20421ce283cc70114b141ce37d8a5a8c5327b44ba85fd0c02294c76b8b19055e181c4f589b312e6334c5688fbb0d8a296c50e86fb0f2a25544ab88f1188e39bc4c48737207a1ce412b862901ba04d2836d07320da))) (q (q (ReplayFast.packedGroup 6 0x174c190807f132e275c2e5815300fa1e543848adf20720f945c98ffe9aeb181430385fd0ba60c846ba89f7137e2a4c1cc8c271fba24c449785cb10ea2be40a9842115ce3e2441a83c50df608a456f8847052135d631286010bfa0c846ba80a1141e27ec1cc8fdd084224dc4978cb515f20e0408290bd0b5935d630086050c0e3e0c4cb89d708420e2c573904307ca35d285ec4a920a713744f950279e960c8430386050c02409c4f3896f135e291c51d8f8d0eaa10845739047126224bc5e28c3d15f23ecc7c4883501be341c56f835103c241a2813c6050c0e0c84813839720a627dc4df8a931a02309c2108ae7126224bc61e887515f2348c1c08f89106a041c1148adf102e211c37d815905220f12829c3970c0a181c19080df217201fc565899713ae10848298ae680ff181430390ad084601fa813c6010c0a181c190902713ee26fc54990bb873210845738753126224bc61e8af91f660e047c48835000e002405980bb04622b7c1a888850df608443265027a04e1804302860706423e0c4cb89d708420e2c573904307ce0f943848eaf1f0220740ea90558c6e237c45f8ce520423eca7c1c3211fba24bc57c84210cd22f2e01c803b070d19a61cc8fdd126230f45cb8668850f0e5c3cb8423084a1e4c19080df217241544cb89d70e0e42cc40b8f8307ca08347ff8bcb10b615848348873050e0f0c02e81589f07275c4cb839701be42e40918f8311be22fc42f906b215708141a85055872e037c85c8d01215a24e447185789a470c841f38d22a0a71c2482988bf10be40847ff8b6906a2081431450538bfa0e5c06f90b900fe265c4cc8a1113ae21dc303860515be415437b83210e021bec55f8ac50c9e414c0ba83e715de42ac1de505393ae0e5c06f90b915be21dc4cb83211db20d444318bd520a62ada76cc847102e0c841088205052241a483583c5117605646dc80090c9901fe06f83970c0a181c1908d01215a24c403f8c3d1db20d4285cc0a70146028431b8135188e237a82ac321055e0f941068b191796172c834815320a942b606f839706423404613893112722f1461e8c2d172e0d441029071007200dc09850ab850a1af283ec797084a0e646138f951fba24c449c8c3d11c62e5c318862d20c7075440f85551621409e05380a3141e403631b8c491fb919a61cc866920c53e561cc8755168a2da2613c39920f913967c0900c80fb1e445734005800a01f45308f9514a227ac4d98973146a42ac613895512a633945fd887510ba42b42ed85dd064e108485b8b111a262054422902707220e047c48109020e1a7c114822d077e0f145858adf0ede0a44324870f09ca1a8a85bc3eb0ee60adc1de50b58d3e3b727ebc7091fad42ce212842315bd42b65fd89c4a04f3f4450e4fa78c6218b40ea850d1f4d309e002807d14c23e5452890ab184e3d2c2e985fd0c02189c3128a530b5e2dac75e85a30ece161408280cf09520e2409c8485143a293c097902709a9309e7ca8a51184e251c67290ad1e9542c6372892ca15b17f43008a530b5e2dac3b3810507123fc61938ff0984f3d2c6138ae6a1570014855895518521d4452e50ab800a297403e8a61215642b47a550af8f2e108c21287750ee218b42bc83eb0a1a2c4a856ca35073a1d5449b883f126221d45fd89eb136625cc3038605215e176c2ee84210f2a42b456f881716220fac3b982b7077a0f041978158a15b0e7485650af8c0a181c51a839d0eaa24dc65a883f12622fec4f589b312e61dd43b883eb07da10843ca90ad15be2c442868511183a293a856c2e305da097c0248a4ea157287452e8f9514a23d2c852c5fd0c02294c2d88f8d064e10843aa892f15f242861c081050b4d2bf61188afc9f2b28d47ca8391214a29742eb89eb12e62874855895512a6256445f88cb17f6238c3ba877107d60fb47dd8a530c02157485050aba14a108450e8a5d18aa3eec5294c278eea1dc41f583ed184d42967c68f958bae27ac4d98973146a3e5452e8421214a251c4a08bfb117e33945da8c550f2a1e5c5c78a530c0e429c50e832707023e2441a810704522b7c72a90690f7e293c2438572a14f16cc1938be8a14b28d47ca8a5d0842175c4f589b312e61dd43b883eb07da4294853879712aa256445f8ce511c618c4316850d1a260c9c1c08f89024a08a48128574a15327b400a8019002e23a2853ca351f2a297485285d70eea0fb41f58771084227ac4d989730c0e18141938c270f2a255445f8ce507023e240838229045a18a2613c6050c0e27ac4d98973184d429650e85d70eea0fb41f58771084227ac4b98fbb14a618042ae8c5512aa256445f88cb11c642866df85990c6214443e48823034a07527cac5d713d626cc4b98755126224bc49c8bfb176a238c3ba87710af20fac1f68f950f2a1e5c3038c278e12309a84ec5791d5e423440e850d20193e564f589b312e610942118c2795be1b7c5884bf38bae2a2a5bfcfc90af218c4757817f1f2921864a38c2909af1d54556446b8e022a3a002c00514960e2c0028a4b142e267c190807d07d211ac68b84d710b6219457c8873129a0efc1de8e3b0ee60adc2ed87c910360e0434fc1ab01720562238ccf31c7511ae2358005149601f4238894710be135e4ce8aba88e32a5c5258471159a0fa471d88fd0ee6176c26b886110c620fc65a8c2d0dc2) (ReplayFast.packedGroup 6 0x2dac2fe8a85050e375a3fcc99b1426276c37b87090e0e1bec3808ac71582193c1c08105021604245518adf0b5e2dac5888503128a269a3f9c99b1426276c190879718aa1e545c78607154616bc3f98a3107162fa482888751ffe1c2437d8adf1572211c1088df306a219046688291016a0f123f9cc55154616bc3cb85fd0b462dac19083970952041454280490aae229426e46d180121ecc00246299ec6173a143cfff06422e541438f952079139629e84fe80ff2c5c2e4400980121394523838b07d20c8403f84211526175c71d894110e62ed41df83bd0f2a18a43cb407f80fe291a314c2e90da113961c78ba3001213944d7896f13ce10843cb8b8f0c0e1d4c68b83e912622fec71d87730bb61fca272c00908e21394210909e88e3175c23844e5801201fe2108d170ad210848434009801232e4523838b00fd09362ec80e11b5101fe004807f1972291c5498955049a283c4eb899709b31814303885f16d23ffc67288bf064210841bf8229045a2b7c81c90210c5109365238a93064209345498a4712aa217c5b48fff141e265c4ac88e319ca0c845418dd70aae40e431a881f03aa10941f3c1a5070109364aa885f01be3eac1a8407f801225547488321076a09342fe807f148e2b2c55684210bce13942e5812300fa162c2428a830aae307203fc00912aa30a43fc800912aa30a4680824d0c0217f442f8321076a0f9c7c68a1b147e28f42d8807e849b093426c8aac9f232b147c1c63d156d39fe318862d034a418a43bc0cf1cfd1fe67ee8a4889b3093451f83e79f060022126c00912aa30a41268a491fba2b2a126c569001225547488ce510be0c842f38cb9148e265c4eb8a0f1f2228bc210838b07020dfc082822d1506155c1f38aa10b6233242c385850952033c24284d9049a0d421f3c95510be0e2c7ff895911c6255c737810f07ce3e9c43b87070ff140362ab8dd7030618d27d3d03d1f4e3e5628987c287cf2564471895510be0c841f3828707a20d3a7c8c0091972283c4eb8997148e15a44ac88e312aa3a44672885f06420e5c6918fff08420e041bf8109045a3e04541862d183a143c3e14f8392aa30a47ee4cdd8aa61b2c39b4c278cae1d325cbc399207e3f141f18d6a801300247a54b178386173a4adc1d50ff31f94411407d831a030c07d400980fa17f40048acb155a266450885e70b92172c21087950df62b1427984fb17b61e2c57784a1031a162a272caad0c022a842fe8a2f071616c403f8c3d17d1002666e800907361d544988c3d1a462e5c49b8e6f10ea181430385fd00fa0c8427289e7135e28fc2f385cb02a628e43fc8795078a0efc15a82e907c62b7c044878b1622215c362855106221d023fcc9af13ce181430384230f22022442b864d8aae1cdc39f82bd06211396004839b0eaa24c461e8d23172e24e46168937196a20fc30086050c0e01f461384210f2a13944e389ff0e021c247c08e55112e29ec2b3c04909ba406c26f44e5873621d42fe83210bce172c0a983c5077e139405180a1026a0d2c82b44e585d2180430286070ad21bec0408adf108e0a44003800b03da159a040c03d006e3f2c4dd407f8bce3a942c285870b961724067818d018605b423c8517069e026404583e309fe2bbc3c5400980fa00143da807f0ba618043028607064202047c589c713fe28fc51385b107323f742c38931125e108457380cf187a2be47d9838106fe0d4441a8007001202ec118821115be221437d864c8103174c300832109ca0e647ee80811262278c4fd8c3d0b62161c06783510cd3084450144e58bfa172c0a985c91d4a18041da89e91f1a28f450d87550b6224c42c2858710ea3b7423c851701ea03b41f1816d0f16026457784fe81030c841cc8fdd125e2be404083991fba24c461e828710ea309c2fe85d30b96054c30286070ad20c842108795078a0ba456f87fd108e1bec1488007040a03941a8428786422c5a03fc6010c0a181c190828700fe271c85d8a3e80ff18042fe832100fe29245188aa307323f742d8892f15f21084850407f850e17f42f385cb02a601fa143c0a7014640344f3407f8c0a181c190807f12de26bc7c68755126224bc49c887515f2238c57388351dba1f941f383e509c901fe19083991fba24bc57c807f010300e401d838280ff0e647ee8931187a2e5c49c88e310ea309c3028607064210843ca83bf078a0f9c17487e509c901f603e807f147e19a45458287155a17642ea80808cd32a2c3cb86690bb217544c389c713fe2ab41cc8fdd1852256a334caad1fba41f449c88e31f9101fe3038605130e271c4ff8a3f15162ab403f8c271fba3e543348939084642cc47187e52072139641184e480fb409c03e8f4a8103037c1cb8797084610943c983211a02309c4988939178a30f44718b9706a23f241088205215a1f9c0408c6b0e1e40ac3fc4b1787ce2c5a43bc1d51f0218d203ec5d3064217f403e8a471476172c0a989af12de279c302860708421e546ba8f9110ed35d61e283bf056a0ba45c9d03915bd01f631286050c0e17f42e983211aea0e5c03e897f13ee26fc5498c271fba24c449b85cb186230f443a8e6f02a6348c5c98795078a1bec3848adf108e2c44148850f040a07b43338a8c97271e4485987370a262c4203ec3970c4e037c03e80a1141e04d46178fdc80fb0e5c30286070bfa)) (q (ReplayFast.packedGroup 6 0x10848528eaf0f96428c44d8947129225045fd8ce51d2239bc5da87950dee1bec3808a5b14b2193c2b38a1d214e16cc2d185a7064e13142638105022e04541c390a911d2093c15086ef0e814296384830d1ce1428e837909f1a2642862ed86df0ee1427e2ee83ed0ee9094e5f481df1fbe298451a8a4f0aae014c850879712aa254c4ab89591d222fec43a8e6f11c641bc129873f0e6e25cc4f586df0db2427c1868557136640346eb863516221dbc84981a31db9094e3cb895317f641bc4ac88e312aa3a446728a4f0aae27ac4d989730e121bec380870714b6296485187f3143a16cc4f589b30c5a18d42e985dd0bae256c52881a50b0a0c9c1c08387090a094c26f47f38aae375c80086350bba1fca851c64f0aae27ac4d98973201a375c80086351a26175c0e68eaf14a206840e88a1d0e9a0ebc2da814f01920482850c1df0842298284fc557009230746eb84dd08ca17742eb849d111a1f8a843c30f0e8141f646f8e692002344a837c3eb20c71b843b94de5919622fc6f28f3c9aab315c36c8d5516e1410e70087709fbf2fa43b687b500093d561f587729e231b5c3b94be983be001452f87b317d139c6738879497d3077c52f8a611eaa2fa48214d75864e0e047d98561016602e46ba87b897d329745288a350ea224bc5da8af9126e32d44988875178a27ac4d9897317d217f430386050c02294c78884210f2a3e344f589b312e60c9c1c08fb30ac202cc05c8d750ae93c462ab8123009216fc78884dc97d3155c3a8893911c624bc5da8937107e39bc5008dd70f2e1e4c2ec8be90e0e3f7c1878f7705821d0281fc2311f1140ae323822b0ce53d560ef8a5d1f1a077c52e8a3520861d4449c88e3125e2ed457c8937196a24c443a8a6113d626cc2ab902b1eaa378c2bc903ea057155c5308123183a12147a585fd205541562c2905188f2413628b84a0a087077c5274f5583be1d4449c88e3125e2ed450e89b314c23d545f4503f8c6e17f43038a550bce172c0a9832715ce20d476e818112b540ae52a85e72037172c7ffc07d0b153d560ef90a514c12fa63cb87930c6a10942118707030613620efc0031496077c1c58be898bf38043194be9949626f455d4bcb9c0218da5cbd09b1c75077e0018005159e1ecc0ef456f962e13520efc0031496285c4ef899f159a0e640ef856f152d262631681a90c6d228e2aa85110e6d1a762ab8a86850f12ac4254205869e07b6067858a83bf000c5678003159a292c1cc8753126230f46188321157608441a880cf1562179c6b68b96835f179c2c340db8a1e3f12004c1ed0d39000e19082870eda0fa400189e7135e002451d85d71c76251c4a088bf10e62ed421083bf077a1e5c5c78795035e0ba42fe8adf102e28fc0a98a3b0b96174428c85fb02ea40840ac400980060a1c0048421135e25bc4f3832101b61e5c62a8b8f0f2a17f43038a3d0e121bec38085af0b462dac72a8a45148613140828ba10c9e1d3406488d503be08ec1c388a317f621a206dc3e912a62fec3b986d91481000e1438009000610841f4832101b6317c30386050c0241342eb8e3b128e25045fd8ce5176a1e545e5820513c627ec2d9838b17d10816190894110e60ef417483bf128e217c80d80890fca2b7c426881b20de15848348159040a262262fc3e90f2e254c5fd8e3b0ee62c862eb8f5481b70fa41908b210f2e036c2eb8d17173f317c71d40db872e2e7c19080db12fe26fc8514b21872e2e7c19080db07d225544a9885f17f621d480d8b791ffe38ec3b983bf077a08142ed8b209a2f0e5c6784c0198be0d3a5cfc9f70bae037c85c4b778e2612c45bb8c6a9097158c2cb400380120a1c5cf86010c0e0fa4190884b08420e2c0018d17128e250442f8ce510e60d3c1c083bf016a0444600869ea04f0c3c3708738a037009c01483529f571b7c39b484b8c0e0fa4190839701b6108400189471282217c439834f16f23ffc1df83bd01a208140ac881b10962ed43ca87090df60a427d3c0a50e7d3e5671d8e010c592e7e00482871e96254c5fd842107162e7a76cc0a71f012c5e63b889c89b33f244ad8634890f16744668cb501010a1e0048005050e1ecc52442878012001414387b3152a2abc4cd8a1313b6121c4aa8b170716136258bc95911c6255c737895310ea25544658ce51336284c4ed83211db228c41d78f95150a155c6eb8a010e7e18d42ec830d061e2c448498425034a2c5a7caca311336284c4ed83210dee1c1c38486fb0e022b1c560864f0842014c54285571bae280431a85d9039a256c0d281a31e7a0efc1e28aa307ca0a142d987e70d86053c42684fb022a0a440ef89269f2715742cb4ed992aa217c190839701be3e4c1a846d18aae1c0439b44879336284c4ed83211e96181c3028601090e28c4210838b15ce41443848fff16d22b7c7c0903912b64152243c6010c0a181c4cd8a1313b610843ca87090df61c0456f87cb11362a142ab8487113e30f443a86d0890f01242434b1787160e02452d069110921de2ab873e890f307426e8487097d1b4606f839706422da47ff8ed906a10a1e14386d1155d1fe631d88268fe70744589428780120c8421086d10fe625544ab895910be339473788e3050e28c42da83af07160e040828053029a21dc55c42879426276c2b48321072e348c7ff87f90702041408581091546) (ReplayFast.packedGroup 6 0x4c008800f0ece369c4b6838b12e243dc34891511341369e4c680130022003c1cb89710f621a446d389a0980b0d5c0098011001e30123e9c3570026004400787d307121da4602c5b3071a239a3e9c98d06ae44ac4c0897d092a1f4c4318bd522c230128b2c357225630144c051638e8615da8b0c357225645844c047d386ae44ac4c087d322c3037c4b6915f8b6645761d787688fa726341ab912b1302125418e802d00620d441088971075a0a0c18485d70af61b643e949b993720d3a8adc495122145663489151931a369e6aa88e495e3172c0a98edc8b57157406f8da71b610d5e4c2800f0022004c578892706ae16ac2e99151130225f48abd1551319374e2ae8dd2a2ab157424a8c7f0ae5454e24a82111c4145462d5800f0022004c578914f924e45362f388b8a297185445c513b8c2622e21abc5fd0c0226843d687a7086227841ab913a95e316ac2e9898512fa263457885fd0c02268436c85570ee225247378e9f8e6e1bdc74f4e1988623a9a578c9850b56174c034806d0eda17e42fd8ec10026003c00885b511ce2bc44be898d1c322394259863b005a00c47bd88cd167e19d4113823112e2450e1d6827e9c3325f44c28e191342450c37b8d7f229325644718dd6a28726143a580690026004400786890d0e089c25484c90132150c29e85d102da0cc46e888e89c3325f43a580690026003c8a1868709920264309853d0f5638642e851438e323b248a34af192fa26343ad8af10db2451c009806d0bfa18044d087a30f4e1c64391872522852bc64c6897d0026004400788e5096618ec36c85571aaa26848a385fd0f461bdc5785147a086375a8a2c4330f49450e27f809d0382174289cc49716ff123c58045ab9d4a26040078011002644e449385d7130a257c2d587b113422dfc8a0c771227f1b644c64b7f8c02175c2ae89471282252c45f88cb176a238c6d48db11da635fc3848b7e8b5726147528981001e00440099139124e175c2d583e312fa450489f8946a283175c3ba513f8aba22fc2b9913d892a2632785cdb9128116ae2eb8985005e00b40098011001e44ec474833b0b56268421887a70f4a17f47858547165225b41d7814708b2076417c809ca2770e8c4d845ab930a18042eb8011001e0cf419d8b2912da0ebc2d58121037210bc22d45ab8c02175c2ae896712be00bc0168023075e051c0e6897d0c62237c46e88db117e232c5fd8bb50ae6165c3ba877111fa31543fa8491095e0b0c2d551398f6644bc3c351378b9622e289ac71b1edd44ce29f85cea2530be422f435793c20d5c89451318662233a897c011001e44b620783ff067544ae2d78ec0a253278420789b09b07084c6c15127846219141c1810d0f7d449607b836aa247166c73d86749917322c26e5121896e12e4571511f882a105c03a511d880e102476780750a3e1e0a88dc1630b9d44664a38772a22f23c433151158bfe3dea889c10b146544461ed82c907c1443e18f863b1bda08c44758b7515f219cc1c1837f0362220271fc10b1c7d443639b8bab0ea5442e61183df05fa3ba2884c63921ca198a883cc31122d430e31e90c31cc54416478885f220719943a2834ca1ff141424c50fda186198a57fc20b15fd3be61f786e50ee53a7632083231109355636c863b0e0235543ca90fd1df219c46518e9d11f22d2c015850f18622fec48c8b710ee63e9c39c8189057e1f9c42b887f062237b421083f29df31c046aa87950f2618ec36c803d1df214d487f8919122e23c45a58bfb16e2198c5d38c570ee2119488288950976163c88151058a1e078444587bb09321584881c377104d43c601e90f0a1ff1c046aa87930a6a3be401e879521fa06d431d86d91f4e1cdc3e5889b21fe198c59789490c4a1dc287fc53508ca180425d4d558e0218ec36c895512a6255c4788b4b17f639bc5b88663174e315c6aa87710ee63e9c39c82bf0a1e0b7c0c48b0e9df31c0431d86d921fe1e4c4aa895711e239bc77c8662a1ff12cc25487010bfa43fc7d389fb123223c46148e8113ee1d4450791018b5e168a87fc7010db2351401e87010c761b6448c8917122a23c45fd8bb516e2198c5d387710ee61e5415f8493031243f4878cb1121e143f638086d905d60b8462b8e1f0e7143ee1d08c94a1f3185c39187aaa1ef1ec47dd50f5837e046a879c6510ca62472878c53521df06d456f50ed87020bac1c144ab8ac612ac2cd50eb81a20c941a74b0d8c862c327b7c74b1edd43a600b80190081439e2d4854318f943962428584a10b029c0509084a1c7033c5c350e18ac6221284ad09506a12d1606f8d01168a0d3a86fc1e305660a4272fc707095e397a86ed0c11291420e0f3821697a7157473a8598972b009c0128bd3172a420c4b550db8db21d0286cc6d90e6d435e43c894ca1ab2f5442750d388ee1282868d0cf15bd1ef608387bca19f33446dc50cd88fa14f426450cb8aba36c2731c2111cc52f265e48576a1931e4c6db87011579431e58e90c598ce36da861cb2f104943067378736a17f00dc01d89cb042209727d3c0a71f4d42f621190bb8e121e5285cc495163919a63349056a167245c39b50ad807a00e42cd50a78df61e52852c7d900993f7e24b86db1f892fa625986ef8ce2094e3a18596849f3f7c5f481df14c227ac4d98973146a094c2fe86070c0a18045298a4f0aae))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26824f0d13f0f5e27843d349b19e4e45bc49c89b1030206244719178936344fc0088013001e44bc18e8f2722de24e46168931187a44c48b98981230a0d3c4ba89b1073e0e8446a88e7026a01244be518581c203748c251319e4e45bc57d893110ea30f40bf817700260044007831d069e25d41df9130a32306240c28da8a2e7459489f4afb95f6268489f88c508363a4a57dc0130022003c89f8427084210a4467833111d244dc793916f126230f4618892f12ce257c8b9870715be3abc4c69141063a259c4af802315f6334436e86db1b72344c83480e104160d428b9d1910ba63c9c8b7893911c624bc5da89371cde24c461e8bc518620c744b3895f004626342bc8fb915be3abc57d86dd22e603846895191a27e44bc793916f125e2ed44988c3112ce257c752878b13021b144c68afb15be463e38386050f2536d62ab891095f7450418e895f00464652462c0130022003c793916f125e2ed489f874b0bfa2bec4d08db7123a23148c7877d232236d435d518fa27e0044009800f225e17f4793916f125e2ed457d89a1126230c48a0831d12ce257c0118ea513021e2c362898d231e109c2108429119e0cc447487930e0e2b7c8caccd11b7219941059068a31f17f4793916f125e2ed457d8797134123162fe8f2722de24bc5da8afb13421e5c0098011001e3c9c8b7892f15f62684462898d0d8a24c46189141063a259c4af8023084e108421488cf066223a48c7870715be39546688db90cca198c234820b0f7d463e57d89a10bfa3c9c73c916e918b231489f4afb9e4e2bec362918ea323004c0369190a327051c4b651918a7e170427e518fa27e44bc3d787849e4f44fc0098011001e04b44928389071e25d489789b095f7463c79387a1227e27848978afb13613c9e8c7916f1272238c49b8e6f0bfa44fc3d286f70e720c2489791910f0e07347935191a27e44bc22e518f8f5e44fe0098011001e44fc493518d8dee0c1a72fc6091cbd462e11f9189862e0c1a89fd13f00260044007812d124a44ac675518787d22db28bcc97d0aae18da8a0c0130022003c096892522820e241c7897513620f8c8978927227e453e6748772a283004c008800f2282263448880130022003c096892522de24c45e2914f1302158424a8ca10aee174c2eb80d9124e210c4ba514f80260044007812d124a00cc017858b0ba6459471a8926a283453c4c09179134245040098011001e175c8c35141802600440079179134245048c3c7af124d453e0098011001e00cc017858b0ba6453c8a0d16f12622fec8a05181962206cc56f51798f1e004c008800f025a24943da912f22f20e241c789b112e945e6096878f0f6a004c008800f006600bc8bc812d22de24c45e2878f0f6a44bc2b091870aee46044c6518781b2034c8c2c97512da460e1d089b0a303004c008800f22b545fe56f917d884e20d43ca516d92ce257c011879105de39a48b68630a2f70a8c35e5179917224a48bbc5e70b15452e8a587a695f7004c008800f0f461e940e4841b13c210cc1d0809d11ce185c57d8984a2eb2fec32d87708ae315c41a8465b978a221432d8572a2e70d44330857aa2e3074c31b516f80260044007812d0eaa24928b6c1a7162544de4948033005e44da4f0c43113c145ae1088d9aa2d307240e183dca2cf07140a35165806600bc0098011001e44de8a6858aa257174c75285d71301369e2e888b895f7004c008800f025a249418e810b072a2bea1abc0130022003c8a5412d825a25d46d389b107c60d5c895898112d2004c008800f081e249c2eb87751296238c89b89a121ee1ec44be8dd70bfa33643d385ad086a156289bc12d12ea0cc44bc800f0022004c6d389b1081e249c1f18357225626042eb8775128221cc5da806d00d217ec7a58edd0bfa054c89b5067892a155c5738ed112aa1b744788b4b104e199c78b8eada04a20a410a4da7825a0e8c4ba47d38c7e1904585412d801e004400987d3124e1ecc0964c058422419c1a8412d86ae04b43b18013001e00442d988e70eca44ac4c0898d0712037c3e9892712fa12546028da7075a25c26d3c97d063a2f261088bc8825b26344be800f0022004c3e9892706ae44ac4c0858d063a259c4af8023092a3fa406f8da7072e25c434888e50c7604b42e985d90baa1e0c3c386c507c6198c47988f517aa21942bb83530ac2157c57f412d8aae15ec4608bc5196a237426f812d0c6d369e4be8357225626042c68fe901be1254007801100261f4c493831d180a2f2410889710d22239431d86630d8a23125e4c49516e60d443a18bc8980b0c7447988f517aa21941a78c250af52f2e1d88766918b44bc3c247d38026004400789111b4e30143e983572256260418e802f005a2634756875d0bae231406f896d02a2073436c855717961dc2756c357225626044c684951b4e30143e9858d063a004c008800f0ece3ab47f483ad01be235446282110ede40b43354ead86ae44ac4c0898d092a30143e9831d0026004400786d922ca1a4446a82111d5a3f128b2c0130022003c1ab912b1302263424a87d311ca1a5474083b111e6239c5ea80df22c945862ac85a89b4f30143e983572256260418e80130022003c2d9897d11ce037c2eb898d118b004c008800f092a15ec46088c5165e21941a8821112e21a4474088e4980b30141c487d306ae) (ReplayFast.packedGroup 6 0x112e18480130022003c122864f0e361aec3628db50e8101b6008800f000a0ffc096806b00d200b4036803104f20a0c113837f08360f6c1ec816f05f60aa404e824509f21c6c341897d0ab631cc2a44179925e2be41d5800507fe0e3c18f874f025a01ac0168011006204141c083830836089c1ec827f04f20bcc154812d0e9a193c3494005835625e40bc8005089625b44d080130022003c49289271e5e23a41c784e30842259c4af80230eaa24c44978875176a2be462a842b0f2a2e3c6ba44e38022003c0098f2f11d20e3c4d08421064e00bc016892900060eac5ce8381020a05342d887551fb62612225c0130022003c4939137001e004400989271e5e004c008800f124a23a44d0898d01be0e54210832712ce257c0118d01126224bc61e8bb515f20d447a58795171e0e041bf81e1036620d40838adf19a22292002c1ab1342003c008801302f2249c79788e90f6625e419389691172351c4c08005071a0e2c7f489710c02157460488e512fa12cc754863b131900160078011002605e449387b3035626844b488b91a8e260479788e912f21084193800501be3fa42ae824f18aa30244aa898d0ff223921b3c7870ba618048ab4357805e00b400783af1f760544172c14d03b20482002c7b30022003c0098f2f11d222e419389a105ca25b47f4855d12fa00144348bc5187a15d4612834e800b26841d787b31e5e1084193802d00620e041bf8105044e26541ab844b04f200121abc6010f661e1c3c285d31b5222ec5da879b22aa4112172c7b30022003c0098f2f11d21084193812d06ae0d3c1f187870f0a174c36282e51a0e22ec7a88db885cb0c9c1a783e506a22da44be82e510d22f141b342e58ac2157c193896712be008c1c0837f0212078483490250f821f14689881b109a12442a8869f0af622ec46088730a2a0f1417290df09c62b7a1abc7b308420c9c096885b10c62ed457c887317aa0e041bf8109020e25f43a686391b720d5c1f187870ba60d9e89e857a86af157c4b3895f00460efc1de81e905ca41a43e087c515be206c42686050d3e1e6c02e908885d3177c3b84179835626844bc8421064e259c4af80130022003c1ab88e907d2077c8958e3b19be251c4a0885f19ca2ed443987f518aa2e3c1df83bd00420ba456f881706ce26641d68179071a25b42d991590ed105e61a7838102f21a7a1b3cf2713c10d5e0d589a112f21084193812d12ce257c01780130022008c007803106ce0db41b7892507120f8c3aa8931125e2fec43a8bb515f21dd484f90b7077a1fd45c7837f0bb6344c1728eae8357004c008800f035633cc1ab45338a6611c623384e686af06ac0078011002644c4493835722762494793914b225e23a43a9893117f611c4467875312622fec09680130022003c8958e47123a263436c877b11720f8c30a861307b20a8c04e514b86ae1e928a0c871070544ee3d887a4a26306ac1ab8011001e004c3d787a519e710cc21a913b013906ae1ab81ab0f452786679847083570044007801313c223a43d889251e4e1d4c498892f17f630f443a8af903561eaa83fc10f0b3111c60098011001e11c471d89290ba63a920d5c0130022003c3d78927063e259c01680230062106c2188441088a0dfc1c08979044e0fa471d909f04f20efc2ed88d5035641fa4f0c12d005e00c41b6836f225e10f43d4435793c20d5c898513fa27e1d5a898c0130022003c21a9131229544fe4978af9070544c6897897487e71f2443e83f2a25f04b4017803106da11241b74afb899616b21abc9e106ae2bec0098011001e24941c7875712620c7c096874d0c72221257dc4350026004400787b122952656017802d075e051a1b3c12d005e00c46d343578026004400789e1086a0d5c3d387b1124a1ebc4938099005e00b403688b906ce1c644ca84ff0d92174457d8771036e06fc4a38c290eaa0e241ca919286cf004c008800f13c210d41ab86f703421e9c04b88e5048a26343a3874312be004c0088023001e1ebc3d88927124a1b64609897106ce23a41c787531c6a44344988937125e17745fd8e6f15f23be439c8f451db10d9e096802f005a00c41cf8367089a09e24f0c9e10e4a004c39080110cb204b43a64c1384620e4c609875293c3004c008800f013a151c2a087230e3e27844724fcb87fe0f62797c12d005e00c46664f27825a0e241c78f2f12e9369e1d1836c9b4736e457949e1932a004c008800f13c21ebc4938afb1c8e25247378ecb12212786034800f13c1336621887a693c31e9c4f0843102d92fc61fc83d895f7004c008800f0ba6172445c49e1802600440078da693630e2413c48c58df2190c6ea442b884a10aa403c39b168904b618e80130022003c793916f125e2be457d838112d244fc462810513c200842d68807134204b40d284a913620dfc5da8937196a2e3c5f881271f9625f2403c7af19b104b618e8f2722de24bc57c8afb070224e44718bb5025a25f45c785571b46201a096c123118a0c740098011001e04b4793916f125e2be457d8381020a278401085a7227e45942df4807863a3c9c8b7892f15f22bec1c089e1126e39bc8a0896712be04447d9880712fa1f942ab8f450e7d2fc64b6896712be00bc01681cd12b6051c11683ab12e12786462913f225e0c74793916f125e2be457d8381021625b48c189e117e2)) (q (ReplayFast.packedGroup 6 0x1bc416a827906e2235406781dd027e03dc61f8f6b1252249401083931b9926c6002840f116e43bc570891d213a106c01a88b511060e241d1839f0742249446a88e70f0a1b144d888d9124610c446783270c7a1d4c4988937125e30c44428e6f15f2199433184691f120e041248207045a042405d87390f7e1bf472a512b881e065c3c3509d881e116422e83a1213a43be66a88b8a13b001404881dca113065c0ee5063832205ba5f0c38f063e2f82822c52b21dd26c6793852120c61d2c19888cf08424114002878f123a010c049803f012a22dc03a88d90e5a0b54168863d0df626b43ca88e512aa304c61488d513621d4a831c0050f021484793891d0d8a22dc01a88b5208a01d446c82d50c7a1bec1b483890ea64434498892f186221745da8f5916be1a8c6db8795188214241738467036a4192822c5ed11713d4638c868e9e4f001445b8aef082e1bac3628f510f0e1ebc793501f8dee1c044d688e49ea3001445b86eb1ea13fa61b5836f074e08827edc7011eef155c7684f51963222e2793c005082e248c04880931e4e24941d187b30f0e065c0cd845b06d63cbe198843a9e4f1d440028043008a24c44978c31176a3c9c4678ae70dee1c043f788e49e4f105c1988f27073e08841b7819b031a1e1c2208c149e4f0cc446c8c951efa080c494915b0cd533f600280931dd233f43ca4ec1878a3a960f4823a9b8718043164aff892e123c57f4db58bce1e2c7a0858a99ef166c29a8598925b2dc44968cf69aeb08bc82d86729aa3083c67bc207160133ce105832306a12e7e085812e973b037c5ce4b79973e2de2671c64f0e3a45ea5e7c7190f492e7624a8bcf1739322630885a698e730c45b9499580922652602c60918d52f263da845a973b08445e4874516e5278638587949343122431f86669333089c13f4995895a136a4c6c7b10ec926162eb8dbe93031ecc3b2497d8b9225e62a386ba92e31c7c30987aa92db069c0d4879683d707ac0f0834c92d30cac2b0888492cf12548b18d0492bf10141b748a5891e15ca1b3c5d71c750d5e2d88588835720b410b412d8a6a19c2034c67b0e9900ce5d0823a80630a8c21b83e0805f043c1c0402d8c1212bc2cb40238c7e1efa009c5fd0f4500460a881b90241003e3488768800b001400780110026008c493806913321ecc670803119b623a40d589a1006600bc016835711ce16241c686c5063e04b40098011001e260406f87670e9a0eb431c88d5131a08446718350805b0ffc3d987870ba63384008800f002600c466d88e9025a00b40108fe90b5e26044be80df06ce1d32387c0df18090d9e31c86c5131a1254644857a805b0ffc3d987870ba6004400780130062336c474802d12da16d44c0836712f900b60098011001e25a489b40238022003c009800500d226640d589a10e1e24a47528011001e004c0188cdb11d23b042da88e7071a16bc4c28601021625f418f85d312e200b446a802311be251c4aa90010af21dd462a8d7f07de45b2011c0490c02042c4b3895f0046311c6728e91119604c4271838321da307c2cc84ab016e08a4571402d805a00c41d6827f044e22946eb4971825a004c008800f0eb61d3431c897912e230248a84979931a08443e84975826235441c149698c022ca2387c70f131922961c18af911b51c3e3878b2f12921b646b8470f92fa125436c86630e86175c5824069800a04b4017803100d225d41fc836e8aa31bec5af406d84861a3a034c005035626840098011001e01a446a806d1319055e3878eae80db0ed4036815711a621ec40e8211071e0c7c3a98931126e24bc49c8c31187a20fc5da8af911c60d441a6818507ea017c15d82c304c245ac7e2863f0ff215447bb849509a607542f186368aa322243ec804d01be12620abc00f0022004c4938211071e0c7c4af80230ea624c461e8351069a055c8b586410c7e2c2c06c913682af06144b3802305860fd443f86db0fcd01b6108838f063e0ed44b380230ea624c4497893b18622fec61e8bb515f23be41a8834d07e21f1468988150ff201b406881570aa21d0c36c916a8ff310a41c081b30f2d1f163718fc50f83143c3b8406d842201b41c7875312622fec77c8023063e30f41a683f112ce1dc437187e30ffe24bc5da83511272238c57c895f0f82039405990ed21391f0661890310cb501b61c78211063e1d4c4988c3d069a0fc41a88bfb1df224e4471892f15f22ed4618896712be008c3b7916b1f8a190431f850f161602cc876908c80d301a4895806c8aa30c7c4af8023110a3a7431f8b0b020e03443f4451587de418a271c429089704241c044438926142c26a42f18eaa02766e1859a80db01a41c78e35131901a61238005035626840098011001e249c03488e7001e00440098927076a44dc1c787531272238c6168931187a2f14497831f12ce008c06f8b4506a20afc036809d0bb21754035409d976a1fd415f8579013a1f6443d817903a60fd20bcc637026a155c027409d95f2259c4af8023204a3abc0f081e3084e3d1441a82f080db037c4b3802319ee15dc0c4850f00d70fd43e4887c80d30e3c3a98011001e0eac00283ff071e0c7c3a7812d00d601a4017802d006224dc49789391cde2be44718179028e07340ec806d0612110c18b83db07b20aa404e816f09f2112c13f86930c9e1c6c4be901f0d75) (ReplayFast.packedGroup 6 0xcf4688863900ca3d7c3278657141208944fa8d270b5e16d44fe89e50966155c33a84dd044e01248ab89e89a4f018c19e89f5019e27e408184950b66349c2bb4d118d66019c6888e9b93f247642c24d11940a344431c91dd13ea12543318b2f1292478c504864f141a475c74d8a190f5a28548f2c5d71c8d478e31c91d123ae285438087ad1431478674d8792a3bb281468886d923b9477e0b585cea3bb1ecc50a51db969635ba8e9cecb0bae245c5fd8e469a231acc032806723a628543c186f10caa344449f89f89a23281435991d3142a1e0c3628d1114323a6c31c89f523af155c24a8737220e198a8e9cd1114323a6c50286b30c72019c36c8d551412193c3288a0d094227d42c2855713f21cdc8838d1aa3a3175c24a8cee9a231d9c6888a0523a6474450a87670712475c1d689e8a3b311ec25051d7937a47564f88d09815a02ac68451d3a3a228543b38763134a027c046808b00ca018c04791d30f4a19e45048a050db20e8c8548419075a0ed47a889e8a3a710f43b351d18d661e1c3b3878300ca019c37886a9087a1e928e7c47b2295473644288691659472e22f84310831356e03286530c9e02341548ea116b20f8c03391cb1ab628528e5c74b07c60234045808f07d227c41ef816b1d7d3cc67988242a38f16348e28389015602a4046808b011e15742eb87b9019e052408281210b32031c2fe91c2a38b02ac054808b238942ae19190aa98cb109c384879886e72ed4601402da38e041405580a9011a022c0478a050c021d44498892f187a2ed43cb802d0e8e0dcc08589e5029e05241d083ab019e3194854402d940a1d444978bb50c0227d48e38c770f2e1e4c17781b1134a027c01690cf95be26944b2810d06f2433a8e4c2270d15471e0338a051d4218043a88e79126224bc37b8c3118ee166479e874313f21bec5068585090a12846f48ad6a38b053c0a880c10241470e2e58ebea383172475f51bf81ee161a8dec6670e8a0d428ddcd55142946e62098aee9e1b101478651b78d8e1a8a4d4c7471351413656b904ca36b066c66b91b3803a03f28d8c2a50d8146be198836908071004201807492271f2c48951ad85460f6418286bca1770b8485d51ab8d222f028d4c7710eea1b7c1f68d128ddf2dd463b86eea34f0c1421d80990e59469630881670b95468e2d78584a34314840ce8074a33f0cc4892519d95de105c3c3519b847e1a226bcc6e31af1466630c9197886a1e9a8cac7af228b1c948a251938f6230228c2c33306623dbc28d86f4a30700ac014866aa2f725a419487bea2f31d4c5a38b1c99631084573837f0dee32c28b9c0f101f205ba899d1330b9545be4f2801700320054473516d8aaa17546e15165949e294c2598e7d0df2296a8b1d03f06fe0e04118810b145540fe54e903f14cd456e03280670de21a44046824503f6309a8acc5cf1d7d455e05680a904fa1d8413c515187c6106c05680a907fe10f44f8831f1cb60dfc1018211223b089c13c89e8909711944254005800a447288fc005223d43a600290e895c300145704fc7800a3f1a76bc0051dad2b460028ad099a700146694fe1800a3f827dbc0051f6d3bbe0028eee812700140494f19800a3c624c8c005132102460028090808300140204095800a0252021c00500853dae0028f6a808b001402249ad800a26b2767c0051d9d3b1e0028ec697b700145ed4b19800a2c625aac00516a901d6002807495df001457751378c7636e208fc47d08ee007408f808b011e17f426289f50c3a173c74b83cd07ae0f4c89b8a15229b1ebc3c351378e9644dc36286c10d92283289bc331015a02ac03191470bae27e42c5858501f644b60a18456a21f06740c883dc9ea30e2c8874f498e963d426c6cbfb110a1dc447e84690bb6175c7a44451a29a45443c38d8d000a45348a88787225a452c2c58043008a1d2c89b868b11ca2364362803f0ea224c46188b710406455c07c88e91bda235413e845104fd455e0028043008a1d2c89b868b11ca1d4449b8e6f122244b436288b715de44f448e5151800a4534896914b0b16244402180450e9644dc34588e522a2010445b819906ba2bbc07d891d199216d4010892522ab2bd464f5137a2a2453489691550b6a1d6c8a587870b16066489b5155800a249489686c50e96010c0228751126e39bc48886930aae39243475151a29a44b42c2914b8a3e12826c6c7b3124934ae32184b31a56363289ec6f91a8944de1ae80faa2630014898512da29a44b43c551318b5e3daa897c18f02d943be65c8ae6a03f0b1c1534cfd800a407a4d8c00513621ebc3d98925124633f44678041008a1d444978bb519563d2c63c802099fb43bc4d887af12461ecc492840f066232541b58cb9000a0cc404888b719fa1e2c0cd9131123a44bc20d87950e022c7c472512f800a0cc460a83d9225e05ba898c005116e1bec3ca841b11720f64897c2c7163133f61988f2719fa1bec48e50ef800a26c43d789230f662494207809307120e842208759125e2ed489788cf066243bc1ec878b1e4e3ba2877c0050662305404888b721de06440b783d916320b1c1b7512f800a010c022842115ce2eec37b86fb11ca1fbc48e50ef8336453407e49b19362103c42187851e4e0b4484ec5210de126c62078787000a103c4d884610ba622dc8778ae10122010c01f87850a42))) (q (q (ReplayFast.packedGroup 6 0x389c7258769044a3a0634891e69ceb03143a64e33819e0d3c07b89ec9c2b1cbc35e4dcf8f2e06c42cc4db58bc21dd2248c5df092215ca6bdc55d194135d659e86749acf12546504d63819e051a688c70916ad340e370877305761ce2641c5391af5306663b8bb51831246e08085cb0e9a0cc474b452b8a5614e439b46af89f61722221c04f02690bc62ae8c770b322ed44d2809f0f261e5c38487070362433a0a4c68f0d0e09b434c41019a22284417889f9140a27d40808a090c9e283431c86c71a0504060a48a151d16110c50c8779140a344450881010ea224c46188b7103ca110c50c8a051a2228443a8892f15f224c461e8149142a3a2c046808b011e1edc3d787830f0e210c35486af2151110e6888a110ea224bc5da891b23c104062218a051a22284433682f113f2052450a8e8b0c7202ac0548063011e1d444988c3113ea2d6468284950b521b143c1878b190604546b1810108920542641c3e31a22284417889f90ea224c45e28149142a27946b38b4587362d1406f8c829ac705246b14d39821207440994d2583a218c248dc5fd088628146888a110cda0bc44fc8639011e1d444988c3113ea2dcc5ac891b0b452d6623f84ca9237110c33682f1140a344404781e50b7e195c32a8e15116d110e5028d1114220bc44fc8639134a027c4b289fd0aba1d444988937125e30c45e28cb5167e31dc5c489f516e6341424a84b319f60b046df85770ce219d42cd8443030e0bb48c048ed8ea22d1c33342f180ce476417847798d8a2e62357d1510f490bc6045808d011e3afc0a48a151d16162c50285851a92195c32a88b701da27946888a11011e023404580f121520e6c3a88931187a030c2e786af1b6a1e2c1908778829328146888a110292174c149ce330ea108ae0b583de8293019c1158e9b1a2228440a488ed0bae15a45028cb7128e0234045808f0ee23afc36785cb141a0a4c48d414984563444508874b0c72161c4fc85d7029227941788389073627b41b5836d07c6080c50287750526251c50688f10fe31b3c33242f18456161c4fc85d71a22284417889fd0aba1d544988bc50ae627e469c8a0485e334445088bdd11da08ac2d1847f0b4e161c4fc85d7011a022c0478bfb1a4a22dc06391c2829323b4055822b0b0e27e42eb8d11142202a40a88149071204143f88b5914121d544988bfb05e227f42d1847f116e349632b8dcf14090bc66888a110aba349417847f184563444508811513fa39d48e3422b91da3444508808d0116023c50291590c9e195c32a88b70ea202c44988c3d04560e246ba90a91d0227e43f889fd1c2a279406f8ebf166a27c419083e9069d385608a8afa96ff1b8c3b847f19a2228443a88931178a30f45fd8ef916fe03844d2809f12ca385457f87f09c2b30c431c8e1496ff15744d2809f12ca33cc6d485770bc2177c5bf4e81811e023404591590cae3a0432a88b711da47726bad1590527195432b88b7140a3444508875112620a4c1158bfb0e9601941cf822106de0f8c77e47f19a2228443a88931186218e43f8422b940a34445088751126230c432a8657116e1d2c31c822b05260db41018667090a162c4fc87f196e627d2149c8ed011a022c04780c3238508ae5028d111422193c5048751126e2cfc41f8931187a30c449d86550cae22dc058869b0c7202340458065011e42a411291e30dc61b948f489e90732267410886671aea1fc411584651ac908ae4b2809f0fc62694149822b0f7d1fc661e8bfb07e23bac1aa4293934a027c4b287e31a261efc422832305261fc28f4c0ad015202348f3c24504f1478e6888a110c9e28243a88937167e24c45fd8c310caa195c45b80b111da18e44d280ad0152027c046808b12ca023c3b88d990cc637b4109820b090a143c4f48279044e19d42328b0b1a2617844fc91dd9d7e162c06185caa2b328146888a110c7228340f286cf1b313fce3a88a1091db344450888ed143217f465c91e095bb1d442eb8adc9ebf16146cac58b1a3303b42de48ed9d0234445088d190b0a27e42eb88ec9a33346468889f51ebe24642db85bd0b1603b45ac8a091d9636545064f5f9a2232dc5084cef8db233ba740c47b00ce12826a0c5d70f8f1b243e34d119a222812693c55d1fe5344668886b300ce349c4f691d91a8227e42c58f5f01e2365632b8655116d35066a08a150db227d431c91d09a83349c5be89ec9a4f34443598639015a02a4032833d1a4e365432786571a82282411285af1a7a27d44fc86630cce3a043628211142a27a43c1875f0eb60a0a6caca0d03ca36526a0c9fd1412349c19e8d110c72269404f806512ca019c32b8655044a22dc05889f523b212cc6a09159142a1b646bc8c210cc637b4109820b091227a43df91570fc6089c2ee83f10cea38ac3bd51598d66356e3d987829a830cf468886b30c720234045808f0d8a1abc331849513f216d42c5807d22b1349e4fa80670d66344469391dd13f223cc5c68bd500ca12546ad89e50b6627f46df85570bae135450a84b31412193c3ef86f11a81356e03386b31a22349c8ee89f9092a23d443288f3171a2f5419e80df0aee15ec3a385570bae307450a89e923c6193c6ad81e506a5478e359806500ce28248f38a0d0de21b1c8f18782a3cf344404680650cae08941229156a3bb47642c54d2791e62e345ea88eb16ea) (ReplayFast.packedGroup 6 0x30c43ef8a11134a027c4b2838f0fea16ec1d589e904220d4407080d9206222146688803103e04440ea90ed18862b7a2ddc7df1422023c046808b06b642a41c7831f1b1624bc57c8931187a02b405580a90b76080c10889e904f2089c1bf83830836041422b8f41028d0bc64fc86011b160bc4497402d811e0234045835b21521f7c508838f0059305e0fa8224805b00b46c5892f15f224c461e808f011a022c1ad90a90fbe284405680ab01520c7c2dd8203042227a413c822706fe0e0c20d810508ae051c1f18e328b770c7c05680ab01522f841a883e3019e115c7228146805b00b42d889fd0c021f7c5088d8b125e31dc4fa82870ad2048c49c88e315f224c461e808f011a022c1ad90a9134a027c4b283ab13d2084418f8be106a2061484b80e50ff61ff4585822906fe109c2149092805b362c4978af9126230f4047808d01160d6c85487df142200b44fe85bb1c2e0c7c60b83ab13d2084484a4c17815a02ac054814f02a204147198d3f07010d6e3ef8a11197a305c1ad8a15141a1b3c31e8f2f13f23f8c2e98c310fbe28446cc866303ca439260bcfe30fbe28441ad8a150f1e1ed436c8751182e3a1449783890dee2ed488686250f253a16045808d011e3f8c75f85d30202018c74286c30b9e3a6c00e880d02d93a16045808d011e3afc08084fb1d093f8e5fd835b1c5e2852797c7df14220d6c50a8e758bae0a4a6c5c7df1fe51ef6674877486b73a2c207878b0fbe28441ad89f90156103c0568d8b08ae0e243aa892f176a24c45e2839f13d239d44f289a5013e018c4b287bd1e5e083c103902d06de03f406183db13e22b9c2158fe2a05b1d544978af9176a24c45e289a5013e259418e833109c627c45738fe3a17a1c1c8384f2f8d8a1f7c508835b13f202ac20780ad1b16115c1c48755126230c482489f48f7b1b143ef8a1106b627e4055840f015a362c22b83890eaa24bc57c8bb5126230c41cf8e7513ca269404f806512ca080c1ac82211b3207cc3a1874507b21fd44f88ae7084242f438383810f7a2b7a6c5c78f0202362c3a64e7586b627e42078e8b0f1e02b405583a108ae362c1b580cf1ad61f7c508875112622f14618896713e9362e046808b1e5d0d6e207878f015a02ac046808b06b60e848cf902c86b7103c73a840f1d161e3c03280670de2362c242835a9b171f7c5088e8b0f1e1d4449789311862019403386f11b16103c6e386630cd61d1431d820314123f8c1adc1011cce0d6c78f88b686b702b4055808d01163c3c2c5833106b640b621d84569fc72be45da840f020216041b8836f07120cc46ac89f108ee32c27d6c9310c7630c43314e759d161e2a6e3ce8b1ad5362e74587df142200b44fe858500ce128423b808b22c2471a3efcfad13f21acc03180670fbe24fc2c391eb0f66362c50a80fb0db2371c2c683af2389371e047808d011642a435989fd1d7a468c06784851c4e0c7c4f482111f8a0e2c8164d8b93ea155c6c587b3142a1b6403386b31f5a27e43ef83a30fae1da44f2869113d201246e389fd1d7a468c067848509423074262889f114e3a442d48c3110262464082866b1a6e09540984dc793ca0e8c3d98a15134a02b4055809f12ca180447b87070e12371c22b841b18aa254c4ab895917f639bc47187731a6e0aec3f94dc78f6628541f183f90ee627c458bcfe312811f7e7d689f90b5e27f458b8b7d0746285436c87df015a02ac22f846108360f8c7908c548fbf3eb44fc85af13fa1e3c3ef8d8b162e2df450a86d913ea0234045808f1cea132447b86f7219e3afa60bc0ad015602340458dc6962f3eb44fc85af13fa18042da89e51b1627d408080ad01560234045808f21522c5c2548e75181227a410883970092042c18f8be5044e1a2c3b0845f08c2106c1f18c1710b60d325f2cbe5070539d67d689f90b5e27f44fa81010f661d6c50a86870db21bdc47b4b179f5a27e42d789fd1b1627d43c78101011a022c0478b170f661d6c50a86d911ee1f7c37b8ebf0d0e433c2644b179f5a27e42d789fd0c0216d44f28d8b13ea30244f480490aae137458b8f7a9b173eb44fc86b30202019c50491bb2382362c00e84a11cea162a6c5cd8b0f1e02b4055808d01160e8c6e3c45f1b8e11826c5c5b523d2022c50489fd0c0227d425989e5011e1acc046806500c6019c85480fb0b16128400f8225141202341228dd122ae362a638c31f18e147067d689f9237647a43c7808f0116188c359808d00ce16142508479238147ae7e88c3f01f524fe00e893ea3d31acc03180671d7a16bc8d18fbb187e12848f3c01d01f546ee3d991baa3c7318c3cc4fad9f5a285436c85d70ee2251c47888bf13ea1254773cee70ae53eb67d68a090f6630244f4808f011a022c5be90a90f1e02b405591e308c20ffc12789f0a3c70e241d789e5063e1c3c4fa4fad9aaa28543d987010c761acc4fa8fad23ad47867098794914318042ae85d70b2e22843b850918c0a42428eec63b0ce5471e080874ca3871b3c31e8d4d0cca46061f1820306d1456636e8d12a19f1acc0808063003a13ec2e486c30b9e32fc7b14eeb815a02a4032827d05020e9c11241f185060a040f882249d37022c0318e9b00360a940b64e9b811a019445b816b054d3a5e23e84ca9c971c2439f4e278d6602b4054808d00ca019c8d185af1d7a128400f84770b52)) (q (ReplayFast.packedGroup 6 0xc7c1c141e5892a05e62eb8cee823f0bb4508811f004628640bc88b713d201241ad843103ca27c436c878d14290d6e45b89e9004628643d880ad01560234045808f179e117c50683a3215208447588e6283cb0bb450888b713d2008c50c81790f62047c75080ad0156106c21889f10f1a28543ef835b13da0e8c61f846107c61dcc4a388f1107a3a446cb81e4916f008c8c98a1883cb27c43c6806500ce1bd40118a1905da28440bc87b10aae047c7508101011a01241ad825d09ba27b42548c3f0d1e079482f86bc8fbf216c57c8f888f1b008c50c82ed142205e408f8ea1011a022c0478b7d232642a44f480490422303c1ad42ed8aae047c0118a1905da1edc3d78759126224dc4978c3d1cde2be43c687370dee1e9420d84311f1227c23c6c08f011a022c0118a191d421ebc42190a90f6e1b14363878d141a45445e742ed916e28343a787df0d32091c50a86d90aae008c50c81790eaa45e48868931126e124c37f8bfb1cde0bb43a048b7942a1b642ab8023143205e43aa89371cde44343a082e30d361b642ab811f0cda008c50c81790eaa24dc4978939196a2be461688e3116e137429b8d39122522de50c81790d36155c3368d1b07060c7458f47df942a1b6403280670dea155c75080231432040404783950eb224c449b8bfb1cde32d439b87410dee0b8c34384a909ba1354024849305da243c50642ed813e25940168da505721774587411f844e04040118a190fbe1a240bc89f50cda155c6218919023e284434c8755048e24c461888b7141a1b1c016910d0e82347c15c82ed1b3f08ec4188d8b90a20c4245bc2270202008c50c87df0d1e3a840478067116e1b14487c6bb0d7a11f426484fd0c1e3a6c2e548b78046286434d89f50aae089c08087df0d1e12a40bc811f14221d5449b8cb509aa124c244892f18ee24c461e8c310d121a641238c43123219b44d2809f12ca44343a082ed121e07440e98913222a27f42628d1f047620cc58887bb057602c487588b71e3e27b268fc64103c21992489c9a5013e244a487c0230cda27d42ab8c4311be246408f8a11044e040450c87df0d1e12a40bc8755126e32d426e869b221a0bb468d84d5092624e46168947013e259431a8637025e17f429581870f461eac38b87af0862243c50a89f11eaa2c4268dc9a5013e042409386350a56244e4898716878f008c50c8ea1011a022c04787af179e210c3c391512151047e621891913ea155c11381010fbe1a3c25486890d2227a402484dd113e30c468d811f0046286436286d9078e285208fc0231432089c08086890d2227a44fa85570d1e023c3a0824920921ec44fc91e90f46132408f8f0e9a37155c02484dd113e30c4506863d0d8e3b843a04c4393ea155c1138101004628643ef868f09521a240bc8e91185213743aa80491bfa28423efc023143205e44fa82271d42040404786f70e3228342ab863d0d8e1cdc48c88f118521f7c68d875513d227e450886911c4e1a2c775801f09911f7e024863d0aae23c46238e911852346c60e875513f2121450891a313fa042c0f6813086b708440118a19133a396c50a83e3229905e61c8839513d2464c508402d8c7a367a011cd8b126230f4047808d01160d6c85487df142200b44f2839b02f227a410880230e861d1c8b5834d07c6371c0efc6d91429008e047808d01160d6c854817913d208446c5893117f630c44d2809f12ca077c50a88fd1df21f1474e87e300460c943df89a113e9008e4b2809f0fbe2844047808d01160d6c854802d13ca0e6c6c5893117f6077c50a8ef911fa30c40bc89e90f8a1f8c74e8211187a26941a8888501a2008a0efcea10fbe2844047808d01160d6c854878f02f2077c4f889e9042200b44f2839b1b1624c461e8c3107fe310c1a88ddb019e27e43c5903b0b15310e3ef8a11011e0234045835b21521e3c0bc81df13e20ffc4f4802d13ca0e6c3a28dc722d516ee1ff878a82f31f7c50881791b1624c4047808d01160d6c8548321188618ec442892f176a16ec01689e5187a0e6c691842b15f221d44d2809f08422b9c1c08f89106a1c2c68f8adf08d2205c42388ed0d3e437c1e24c438fbe28446c5892f176a05e42dd802d13ca24c461e808f011a022c1ad90a90736348c2158321048e2be443a89a5013e108457383811f1220d456f8e55102e2e8434f8ec08b7718147a541799b1624bc5da89f1231e1f7c508808f011a022c1ad90a9005a27946c5893117f605e450a8ef911fa24bc57c8bb5013e259462186e3162216ea70bc7150f2a0bac8ee45bb8736269404f85ba988723f41cd89a5013e25943b885db162216ee18f84e322fd05e6123808f011a022c1ad90a90fbe284401689e50736362c4978af9126e39bc4988c3d1d160ffc18f84e302f2033c06f80d113f2371c1788c430e7216ec69fc21305760d32621cd8b125e2be4047808d01160d6c854831f0fbe284401689e50736138c4988c31134a027c4b2883515be162c6688e3c82f3362c4978af9011e0234045835b21520c7c3ef8a11005a27941cd84e31272238c61689371cde24c461e89a5013e25941a8834f0426371c17885bb0e721d0441a8f811caa06040c487dd02f116ee4d2809f1e8a3b8a178c54f0e0e4432016c08f011a022c1ad90a9005a0bc418f89f90246362c49c88e3125e2be45da8931187a) (ReplayFast.packedGroup 6 0x195c8d844678e321fba15bc46721fd002615b8008982f0bec82f4c0f8a7a3a5a5eec1f3203d2e4e06390f4970b193c8794b7d8026005c00a801911c9286600980150032005c4d64a1580263132508c0171fc1283654a8acf051a2a8a504c5fd1e9528162108f8893fb0cdc3a649f98c0239e24fac557221927c6068835093db42ec72549e991f617224f2ce870e6d26962ab86f91df6327a009c013140925961af874c927f16745c28c549237006c07d49138e0a2e4a3efc5d719f11f5e1f489b88f3f037c1c6834e8d670e346ed444f8c0a31aa1e3c3a506d9081607b85bc83bf0fa43b9411f873e0da2056c2bf0576096a055c1fb048502a64d48db0811f4504480408d970a3dea045c7b11fa1019631d91d080c7175c011c55d1609004e8e380130d66018c032835d00461b143c581de8047018c0118a190026047c4f2808b0f623232045c06306660234032835f015a090c067811f13ca004c3eb89f91ab20cc40118a190b6635244fe89f50aba12542bb88c1165e198c31d8a090e323d2423e8f6e80cb047c4f2801300c60ea419a80ab0152022c0a381510b660482031c0231432004c359811f13ca02340458065011e42a403187ad0f061e1c36283e31fa20ebc1ff89f913e227d424a810113d2305c3ef4101871608447e28bbd1cb5018e009802314321ec4009811f13ca008c50c83af00c502b6009811f13ca02b4054808d07623a04141409f83e60882009c0231432004c3d780131422047c4f28023143204044d2809f011a022c0478a150db2081485483c7071211041d5844913d226f44f8916b1ea23cc431e8a09141a1c644e043c7942a1b640118a19015a02ac1e3843108ae0f8c2278ff2878f023c046808b040a42a450a86d9142227c41f48773128e30a46874205942a1b64508811f13ca008c50c808d0116023c1d0875112622fec14987730ba60f8c75f879f123504be15286bc8027284408f89e5015a02ac0098a150db204bc1d0846107c6453a097c0231432023c046808b21520e3c50a811f13ca018c1d589e9025e2f72031c0ad0156019403191cb08c104be61e8bfb0db2008c50c899d16fa1dca009c01313e9019e5e28c311dcd004e508802314323a2c3c187870d8a0f8c00989e9040a0e3c1088759126230c461e910280273a2c508878707c6019403387830de21b1408f89e5011a022c047812f13f2004c854838f0eb224c44978c31187a2be41e38a090c76198c242831f1c66162a1e3c08f011a022c854838f078d004e09789f90046286474587830d8a047c4f280ab01520e9407b8151028e16c408289fd1a96080c3a88d99126224bc3a1863b186231dc2cc8a091b2e004a097ce8b0f061b14097884313d904be24a8557071e1d64498893718622f1465a84df092a047c4d289651a0a3f144b386410c7e012c06c8f4c823f244c08f8a15025e2cbc49b87511422008c50c808d0116023c49f83e31d7e303c85483e923a9303e3598ddd123524fe08f8a150db2426409747b78db23d4208fc12f165e24dc3a88a1112263a2c3c187870f6e0f8c362812f11ea219408f8a09011a022c047840f07fe42a44f8831f1cb63ae410189e9075a1f7a489c12f165e24dc0118a190ea21ec4508462b89724452221c4310f4908163bc89ec825f110c1028a15004628643d88a110526110c0118a190f62284408f8a090c76081450a86d90cc61214091808d0116023c2e985d713f23afc2c580cf0c560e54097462b8202018c307874d1236031407d4443823e282431d8205142a1b64331848500462864046808b011e244c5088443072a0a4c2e985d713f23afc2c580cf025e183c48d412f8ea224e4616892f18ee2be44fe810b025e189c3158db10b3a443433789a88887023c046808b2152081450a811f14121d444988bfb073623f436c8ded1df224dc737863b0cc6008c50c893f0886143c4e2877b16fb27c41f18d088887081450a811f14121d444988bfb073623f477c8937167e18ec36c8663013e2594030889116fa110c338846509312df61028a150db2047c5048ded0ea224c45fd839b11fa259404f8ef916221f6c0278d13127230b44d287050e0634e4757493f8db218ec04f89651af2155c69b8b11221a214c38283109227047c504863b040a285436c86631842080c091808d0116023c359893f215237b448989e8927f047c504863b040a285436c86631842080c05680ab01520e8c66d8c3f08be11844f88d3d08360c9c1f189fd0ee6042c4a38ce507020e1c125911c840b008c50c8e8b040a28443d687830ef21b1408f8a090c76048c046808b011e42a46f68b710cc627a410189139226018c033915713ea12544fc8587127e03ea489c11f02020234122890f83f61d323efc0ad01521d948ad82788f6f0234045808f081e0e348544205804628643db802314323a2c10287798f5e210a102c02314323a2c3bc808f011a022c85487df023e28243a88931187a18ec33184850046286474587af0f0e0f8c1ff89f10642081245bc49910b3224442c83108887047c5048751126e2cfc8ee8e6f0c76341439b87390a9e0b7c22147df804628647458779023e282431d8d5c8887047c5048751126230f406f8cf3127230b45e289a5013e25946f68b71042641ac83887db03a2110a08fc11f13e91e362eb86d91dcd0d6e00f824285db)))) (q (q (q (ReplayFast.packedGroup 6 0xb455c527d86d20dbc1d280fca4f72b3c56390c7157149e67318a3aa4ef2a6c58e8a9ea4eb0f243c552738bae33b2938c61324df172400f84eb094133f667e87010df62e14472526d866201f2935c6e305862c4a934cd5511b1424e2019092824306fc0638120a4cf1b1c932c63d21f9498e0388073083149863dd925e975f2ebc8ee525f883a107c56f525d873e0dc20d9c1d10c6206cc0995225802e489292dc6d91b312c0e5b990210af62c0c2b9495f8662257a054c8c910d202a292cd13311f6173a871d0e30b15481603a920324093fce10d8ff2975f2ebc3ab50dd8aae437208cc1190b59495e19a8333244d49562d891bea4a716c492480f70b0e1474767911f24a3087c1b8524f8fb6012a926c4dd008e09e2925c17f12b5492607b8356a48f1a6434652458602090a91fc619247d490e34792131751490608a80cca47f185c508523d926224dc5fd8e6f11fa145481e523b949248e679f8a30a46f0fa40ef90d7077d48d61f48d2ca467014413c52318b12274407d5227898a0112911d223244d48be713868aa45b0124591522b91c618d2914c4c50d1d489e0e48547060a489600a80191245488e2a381c9060a005a910c71d0e363a8290fc82d0fc5487627d9120a017402c1ec521b898a131c00a8044a433006400a80170041485e8e58a190cf616b290ac19b01f9484e329865100813b1e76380fd00de0882617c39d00921d64617813097cf0e740248be6859b0b3418d4c5198a218ca13ec1fb03ea09f2908cb291bb616ac2eb85d90baa084c035520f8aba3aa2906c5210f66483422e8459032e0ebc03a82cb160e0f72906c52105a201d488782f30635482e1d6845908b60c640cb8074a4131afc35d8201054d055e3888156a40f10d43d2409d8aba02743a8520581e60daa901c40d081601d2900cebd2346066428f8074a3ff172c2e4816323fb13cc03a51fb99ca209c3228e56a13b1a545f64bbd880e09da580c7850f0617bc88f499d9cc62ef44ce43c1878a0f04196832f07da0fac5804e7790860b5484e43618e1639dc1b051f98f663f1a8fbc21b06d13fae3448feb0d150eee4aa895310ba209c1dd86a485430a8400b51f589921a3a8f9c7250f4947c61ef81c102dd47be1fe83fb00e947b620491eb880e01d28f4c95310ea3b728f1c29907b146e61ea90fe8027004c8dc51a1802646828d7c013235d00160098004a23f004c88f4ae180262b827e3c0131f8d3b5e0098ed695a3004c5684cd38026334a6a3c0131a8d3ede0098fb69ddf004c77740178026005a00ac0130029006600980189f0b004c7c24ecf80263b3a5edc01317b52c660098b1896c7004c5b14b5580262d52028c01300a12d6e0098b5a80eb004c03a4aef80262bba8eac2c307e5418e1ef83d90382418a8e8c55f0ac22cf28e5c0131422005400c8017008a1a328e3c0130bd2179403a51c581ee065c2c347f18c7a1fc28e0c013223e1e1416a836e8d43004c00c86a09d6f004c30986151d6d1bce0098ecf0de546ee6fd8b410701100e0098402a36f0b5c16a8370a36303cc1d08f00a33f004c57786bca0b3004c00c9058a1bb1b2486e8e46a33b15048bfc5d1175217248bdc1911d6145ae060811a84d30724134454b8962152c26e51618e961a2c783915b8606090a8abcc6323b94546380914da3c6315a8a0c5e50b9d448636086bb05fe0a9a88ec013002e005400c88cea2071aec35f865721ff0bf415350f5802617ac2f6911f15c143ce009919d0f0543ae0cd836aa1d3004c3d98ad09e872cfc4ab8f429cf712cc64f8e7b0b39439629e847d09f91fa600f84f705510556348868881af2c443dd80d702aa1fa2867c339066e23a284ac7250f553ac60df8eb0a0e30724838509382c60f7a838c1c10b9541ae1188237042941962a9849309a9417e21a8433215141160e280cca077410c316502d92a62b9a72ec421064e397280fc421064e0e1a089c11301213dc631d8f70a02b093c526500b850a1a927f9c23d04fd3f8e08c816701993f8624a8ca29f4b383c6d24f818bae36944a4890916be2d74737894711e21b3c31e8cef1aae1cdc39c848f0a9e0b748324f7385761cf27b8c55d075e0eb450e8a35046236c473d86729eb718f47ad4f5d89f61322673c55d19cd3d461938a4c9e9b146427f4f498aba3d0678587709e5f29ac51b8a6d13de26dc3db4eeb94d6084451b4ee78ba217240c8816c9dc301bc2fd4ec18db229aa758c0c702d938ce00987a71c661e8a735c4951cd53a86009801521d13a6e31d86629607157c1058b029d2f0a7c1ec4e8b91de17442e481910a3a17ea742c6171d031c7c3d14e7f8e421e922b7c55d096612542ab856f19f539e6182872a9c97004c00b8019002a249a722d1d3156938f636286bb1d9138ce0e28b5a9c4f0c0c508c013142137f65f9877099630c9c6584ddd8aba3e926e3c2471ab91c3e1cb870e80070cf400145ab863e16aa6c1c69b1eb91ca63698d828e4f004c0c680748bef1c9c04d87288be717cc03885f69b2f3f2473f4d898e8a45ea6aec78f049d35460148d5095ff00a457f4d59807a44826a5c33d049d000e3c780029a9300ec8054d3d873245aa2d5c38d0b55256e051895a939311ec4e449d58e96275269cc98f2029346e31e91b69a1f151c7b84d098c86362267cc0a7208931363298f729887) (ReplayFast.packedGroup 6 0x4d3c0e486130866006425053519c963adc663c019002e005448e88d90d9e331c7ab534f87924d3400e847924454d361e4934b8a3a12829a4d345197a413696f904ca68f02640e088fb0ba14d1655b8cef15954d0e1e493418a3a129a99fc623266f026c21d53338f663eea985ca8d1af62ada96bc8f3165e2f5449b92ad8ea22a4c6df8aa0a4df0074911c7a10ba141c67598771128e25044788bb51ec2198c956504d98622fec3b887348f4306440e0816c8f37100c1b743c9a6164b5c3d0931126660f249379071260217f420d9051266e173c37b854724460f5400c86c11222413431c864f16fa1e6c4aa8b4b193a44c490c53338f420f241829051266d4c2e21887a0a5af1e841e4926f11de4b5c8ef85c926664cdc2a3930aa66f1afc1ea85cea6670c1456b8092a09b00549994933926600523d0d33f20e210ec1e49071267e2bb400c93110f42413499b84a0a67f0f24182904d26694cf655b8acd1596355455f533b8ea64ce61ca8a28a66f01cc8815335860a3e1c8815333924617f49994c6398c62782999c79719722492998cb3513d21722980c0150a7e477a91aca71158a2b2c91a8a5ca5ff2b3498e87529beb0cd46fa48c5918a4bfa6f3c7750bae379a97fca7515922a5c5258a6115862a9419092fe918b23149808a52918b0c7c0018a6f258229b44628a36a603293452d8a51146a4c0452c5237864248da997c5ad0b4616cc5c95305926224bc5fd8bb50f2e29d49828acea5b32a4c56292d915954cb63649018a6371cb450c52e3a5c629ca839d07314c14c665388ac514ba0c843649236a60b2b2491a8a60a07f40fc51e52e9a4060dba971c00314bd4b6654191d3157d25ae6318d08825304a44b5523ba4762a12941d2c114ce36c450f49b5849e29d21e4d26f0836121483889b524b205ac1e483d30f1627a42e4842d08624a0c96c8f18a56f17f495b52838bfa1834912801925054aee20d92b7890a4ada4f4c8fb08f202524dad2bb136a41c493792e3087627a4838843b0136188c98c92e8a53b4a7456752e9a0e210ec04d86230bfa0bdc18091a70836121493d92e90b02167c2d886930d320144347874b23b24c6c9538073044a09e2974d071090a49ec3da843b05ee0c0420d86930d324c143cb895512a623c45fd931b26564ba497d820307c609e42308051027a161a995d1bf0b0e45ac0789329a44e16a2993ceeb14994c96335932394fa406455a4c3398663072990c8f11696198c95c531f94de29ac5338601218d4c761c78a60a507392c46c891d0c7a1b3c94152b7a55e1e5c4aa88f118524ada98dc38925694c6675e927124b127a604d89e8a54f0e7c1b5836d07c6080c76492fb128e23c4614866b254d4c5e23b84c8a62b2b1c3858ac0a5c749640e093110c2610cc00c801525c54c4e53e8ab515662a6c9788a28a62341442e4530f84460b62036c69100d926d64da88ef094611ec2e7930d87a61d32985c01909454b961188b0ca5b311ec3a652b5a5b23d843cb895518521d4c95a49b5a5ca23bc96b843b11de2bac2e78019002a26d4252530995762a5c5648a87159e18f40f2520f8966483a983d12f0f154c165668cc726072aec58e8ac8a5cb025c47792e50b9d4bb656692ed14c149c60619270a6030c9c97fc55d11894afe6a08751126230c495f4d4195262b2c550855d1a814bf675992f90f2e25544a988f1257f2fec39a8ec9257d1cd655c8735158d4bee7648772a5f32aec54b8a87159e2b0c7b480649ec33d8456752e58946129c00e89b4a4df4b94937907125ef10b400b52f598ce1fc2972d26f20e24b9400b52f3950a2b1c5608aa314624bc60858e7aa5df167c26452ed95762b24975c38f22f14b7e76492df157131a6634866b14d62ad453e8f778df63dda974cec90cd64b9e3b98a6b07d2295a972d2e50cae4b6a972c097003e006c92c92e382da01c425052e1886e10e400b52df8d8e2b1a96ec7970f2a1c0494952db860a0bf435e52d991d62cbc5da89370f2e1d4c56652d7839207042e652d3a5a6093c53a8a6b1aaa29b2938c18d02d949be04c926f013649c421d52d594b2294c5308f4325914b4e1278a72a5a3093c5384d0d954a2b0c6868a86a59b4b3455c52cf8642324a966cb1d158d04061f481009a572a145518ac71582155c69552cb993e387e70f8ecaa59329645298a5b193e293a487c90f0d1d4b1e3218672a58b2a443218a8ea51b4a3455252c397b61e2a960ca670aba299295fc6630ee24af62eb8a8ca5771e2c21f8782a5732ad454d8ab314fa12cc68452b78ea24ad65628ab71eb62b2a959c65313f94ac61d09124a55f2b345678751168e3d82956c79525572ad43858ab2a5132b345679289152d4aa63a88abea54f1d4455b526f866e2d2489983c90f1649c4242926f0bfa183429f8c4325464a3a952c3a723ed4a3e9478a84a5473acc764929d219225544788b4b2543198c55a8a9b1566327c53e529f874e0da294eca8715922b0c7b091071d954a6e118914ca5332b3c3008aa2a52f4a4c6aa92958c022a6a949c60115394a4650b89df14962aec56187b714c14a3e5678aa3158e2b047a18c9ea51b2a1c54b8ac30bae374a759ceb3156a190c559528b954a261454b4d41958a350454952898bae3282943c60115414a1618c82d8a5071e5c6338662a5031bec47b527f958e)) (q (ReplayFast.packedGroup 6 0x4a8aa12d4230b5e17242e7807f1e763d8c311801b2772363aa11d3910b0d50860498095012249a29a6cd5514d5040608093f527e62554478934d1eae000c52b4101957629d45678a4b020229820bccabb159e2b0c54b863b02f138ae7158e469b8b000c52c8a35143a08c4380839108423714573541f8e0219daa0ecd6f1469506e9c8925911f6506604c92709c374f044be8e1aa82f19f41e4941920a2128425180710a3a50349c8874d0b0e19e4a0b5419879219f4a0c84a29e5f3cbc52641018db20402a0cd05109424d1c038851d2282185430993911ec64aec2c38d8f0e42505e3ad87a4a5e3298c5368a67143e4bc45375415a81a1d325e3ca6314e629b45328bc714cd504ea088a8ea7974f2c55154118bae2b02a07c36f06d20ea407e540d8b9e01fc74a540b99da24729bad3751e0a1514265540995822a8c7368a84a80f1b04a02c1ff0e99500e6a48674a803042c7f853ff958e2a7c4c28a90a7fb150c2654ba58ea22e9460e53fb8d921ce29fcd203023d4fde65c93f59e9636dc53753f394de000c52d40c7818e01029f8d29327754fbe53985d714c94a268279288a7d7071c9f55287a50e2b329f6c1bf0b594fae0df85cca09f413c54b53e987c634b29ded3bd0f254f9e07a8586a7cb16c45c985ac92fb13e44be53e3852e4f8618a82d892f313e44bc53df8c02299a9eec38f170d4f6e0c78e94a7b3172c2e7861311f506b61de81ad02b14f5e54e8db114553dfe7bf8a9e857b1cfc15e8736a7ab0f0c1df82e705212f1e2ab84b3130a2f1c26a53d394ce4f2c71d47ed831e1fb29e8c26b08ad4f3e3ce845ca7934f2453253cd81be330a9e5c5d715114f261f48a50a78f116422e83ab160d4f1690f8214a73b330c0c38ca0a63f0c9c44252a7943231344d6467da54e4c349ce867ca5db04346ac51e9a0a24e4233ec67d0d2523be06080408cfb23bc34992a7261a4c442fe8485278a128c3c593a524b21e0c1f1818f02a63a540b68699081e1044224844d00364bb4112867d263e47a47a5467d8b621d34028867d04f14f16953930d17314f0e1cf836ca7831aec17f86c0a77f2b9c53553bd8e024eee7a58a6ca4d300547258b7d002e49a491253b98d7e0a9e04d82a69f0f1c847c353b78db244229dac0970e5d4a9e95388ef0d254ece39082970d794ec60b38090a75f1b640ef48ef9dda193c477905109424d1c35d914100e21c740e192baa75b3c6c3278eed179e18543ce84670d7a0bec50c48ef8c9e3bb466b84a511de01cc360807f05424482973d2df0ea224c46188bfb259a198c97353a98e4a08fc347534b8f564e8c2e452a787921a649a593a9090a128c9889259274a17f40e18581094201c474a92a7255d4c1610f8368a54f49ec9c692a7260a1d42633cc671eb54e2e18b8458a60b24c49c59304a757157487e53a9a696128c24293112742184c977930b09421a4c392823f00e631341559188a74f0ccc5a453a5a62249649c78586a747150447d53a1a62249642c3861524e14e7e22e8459074242229ced05100fd4e6e1f483c2a73316a40608f6aa72f195c15086bca72b0cd4066539384622eba9c8c5c9271e173a7a8c31f1ea106be92c81af271f070c938538d94e22adc5628acb0d9e3d2c6338f56a56b4ad43a9935112624e2e6188f5aa6ef0e844b05351884229ca7adc4211eb50b960a8896105c93d8655d8ac9159e3d8456d8da49eb729ac7ad8a6ea69b29ac53793270c7a199a9a3d051094214742e453438422297a986c5e719ad4c2e309861526a14aee00a816ca56f2adc5468a9b257a35ea738ce7120e31c0437d8abc87934aec9a6930b268e11ec23b8479003e4adc1e485d3083612149a1857d0bce4b7c986842d00324df4838806d0e9a151c9bb530da70e4c329bed10126fa16a29bbc3d30ba14d4e1989376a61711ec23c86c125b62b5c1ea85d103924d4a96bd2d726162a3458e8a90a6174b5c93b930b1af62c745625345956e2b1431e9344a713198c61889170e714e1e21b861300314ade9a6847b08f24aec1e49343238e4e049a693430792179c23d84792576106c21892b7261b4c342e85385871e295a9c1ca81183a28b29c0c29d0d812f7e54b8bdf15494dfe37d86c911ed4df63068ea0a68f07249a3537b8e9a0ce419b8f6aa6f3236447689248b4b2e4c2d25377866e088a4a1c6130e3e250a9bac60f0b451e6e198879aa6e7170435d93718a8e1cba9b7c57d19ad4db63d88c3ea6d70da41b8833501f94da65ef892895fb0e4c57e5367803a13ec9115149959a2a0c8a48796a6bf29e454f91d315394d5e9af9356a6cb2a542ae8aa2a6c71d44566536186660cd47b5535f9c76391c52d535d952a35ec551535b833606741b7533781324cda9abce4714dd48d65628acb15062afc91a8ef11d954d56533810b143d4d3e5638a851546327c560533594ca2a5c0018a5097bf2f7c6df52bb87924aec9a781c90b824cd49a68ad726a7151c00c533f9cce3c7c048526f8a3a49ba95dd35326aa072499f92bb26aa07241e49343238e15f42c1851d21a6183450a85a91d420c149ab5359a4060daa9abd0d323b21284347874d003a007c34a833b075a087c9018370a5774d542fe935307924d0c2f392baa6ab4d4c9aa9347087549be828926f09414d561e4809b11f649bc9a65071a0e24a3a9a9c3c90a3a) (ReplayFast.packedGroup 6 0x648f986f705f23acc490869502564f1c1f18d2b26be15743e38e7d096629f412c8a8092431ec43d282ff093e022c34a91ef160e4e32189c0fb08f217f423d8f590556121418992df260e1a4497c8eb321924ae44aa911712414c1e96f847b090a1d341989309260e4ae65638a85152a4ae455c5307924217dc4758b2f176a25246db94270ee1248655a92bd12410c4e07d84790b9e058c03f85fd08f63d641558477003e0f2424283130032151c306806d252d1cd619883f907464ada2fbd3071eae296a189c47b08ee121424f807523c61a4418985f726860f8c39a51e3852a1a543a683cd26a60b6417c91e2a60f3d5c7e28a44a56f0f641798458a56b47bc9f080748c5301c431442ab81f611e42e480fb08f2007495b82ab0b9e01fc98342aba56e03ec23d847907923d6495a847900fe184c00c801f003a173c7b1806f0556062c8978699271b512418b93ce9a6b34d451152b5890a0f2407d92b708f201fc23d8f590b9e00748978f63031617f45e48389255e4ad49c65449862e115c1368306a88b1b1c95cc63d0df6475a95bc0fb08f2173c95b847b25721e2aa21ca51042228ea862cac5156e1b1c86251eb8f16127c8f552b781f611e423d807f08ee4adc30980190d2651069d48698a56f03ec23c847b1eb2173c03f92b6a87b100c1ec52b788f64ae42429441256e00641e48699062e50f2a20c49f23de058c24f80750d320f24a2050c5958a2adc8628f56a8830c64a1ec7b5278d50de1fd93e1852a4f829d6c2fb0d1d4d2e2ae8cfaa6870a549a182d8a5730f343a651e385ea1a3a89dc24328613d6603f897d2782006207dd347269619f467080fa9d2f2a6c55d8f43257107f655e8ac915022a7c83881f79e86327207dc67d01f644ec5cd85cf079a01fc1f1934b1d2e2d247ac8613002e1d340fb81fd23c6128a919cd6f1481478e34a808b062e0eb49194f598cfa03ec89d8b9b0b9e0f341f18e97169217f424287359d6650f4838879312aa254c4788bfb25f61cd274bcb9b23be121448e892725f61b2456d8f5881f744ec9a5867d04020f243c580fb266250dc19b91e281f712145cd91df0b9e01fc0b193ad0c2603ec19b8e97002d03ee48e892711b218f467785d712521ec404580fb160e161c3b0845aa75b4eb45cd91df090a247449389230d923d6461889112857245c80c53ad866e37041ec513ba62244ec9a5867d07923c4c9d68409080e1e0c03a87ad0eb6145c8ef942aa75b0f2433e8f1322760f8c2429443275a5104472892711b218ec36c90990cc5510e1e4867d1e2641448ef94430c9e508289dc78b079219f49a5944520a2173c65f874b07b21ad489d544787ae1b02a22c3c90cfa385482891df0b9e50843278cbf997e1b02789cc430b8e0f1a70ac3371e250f2e19c83cb01263852a21c5cf079e1b021e3c337078d510630a833902d600c4980543f8dee3822a1ecabb1592096456752b78c1a4ada9a5d34b0d2550ee5628acb04b22adaa1bc5c90b96145c0b18074a69719f41e4934b1dda338ca1b8337054a005ca1cc16907c150de9a593ad0cfa193c1009051268e477c35d85fd124a23a449186f7285f0e3c61d53ad9dda0f249d687191e0a13229a5c67d04020f2492c816902d64d2c959942ea86b1d445d58d36a86736dc37d8f28a863150c2a3868ea85f121499885fd285d4d2e242934b0c1e184c98b932b0ca6005c39292a6a85f236448e90c7124550b6203878aa76f1d349bcc33722114dd68388e0ea687099c183532b924a23a446c92eb12394afe9a18a48a56f4afc95b510981260254048931a9e3b01d41fd91e2878f0a941f042018cfa0f2419884a3040214742c191c708063c743cd4201894619f419883c9090a31bc1e382010b0216bc3ad876120a212849a3836d0e9a477c03f807303ee0884488809311b2249c04a80211e321a445be87a509661bdc36c8ca2840319f425183c718de0cc42428587237e03c410086910e9a2d2446a864f1222236449388e70db2155c6198f588403128c2c380f1237e19f41e4905109424d1c8a082012656442478c532b8c1a132c5c985a8a2130f1c33e880d03ee336a100c5fd0b0e03c48df8c6f06624dd43a682011222236449388e511ce00842598f7b119230c49db420198de0cc4621820107b24bcc96f83e326264424597894925f50f1e33e84a306620f24242932b0b02414425093472282477c03983c7163e50b404982a917e11a5e19883f925610f1e2fe83310d2e0f1c759942f0406086c9bc542fa7861a5a1e3c33118862494022804111b2239431d88ed04060dbc1b683c7079e0e242de86bf17521bdc61d8922a657128c2c383c90cfa31bc34980f1268e414403f8485285a24940228093124e02549958623275a331aa16c331169150ae7b58f18a853455448e54278bae2a42a12cbfb25f54afe6a092bf0ea218f44988bc527fd096612c8d82a56f4adc55c52639c2e2c4a3e3ca8f157a50443e34d5b8d764f04397467d8cfa498c9868d5aa4c719f41e484a3284a1a4482884a100e201cc28e942724c6508c3ad85b50ec2116422d831b012e0772a13d051094201c428e940d0d22508c2c0876116922572992d3f512aa254c4ab88f117f639bc97d918126493cd604d8f34a84b19f4251941720a2128403880730a3a5092951c13708ad4a5e94e928f252e))) (q (q (ReplayFast.packedGroup 6 0x2fec8e1446f8a6a163c23784baa8a708443f84f6190ba2fec6d2920516b90eee4a983bb1ec151460ef92c8a89f03c42c5544d9ff61cdaa25c90912ad51265228d6f1579241e65b8906a87b17842ef8d12a82f03cc1b853ff8c8a19c2772c52b0a6a24645a58d089cb312cc72c8ee49fff4dbc8e38ffea7c30e3c52753cf871e2942992c0f926494f1e0b085caa24f0fa419083bca103191c893422f845e42029d6c393146d43063b889490aae43029d1d0710f294e861fd82cb07b14e3629085c8a71339bc76549f5871e27d29bec7b508c14dbe8e385caa6d32a149aec5d714ed4c069808b34a6930f4c27a85d084570ce4115534589f6120c35d85451ab54cae6578794a64b471c2c5530d8bfa3c4a933c5cb0b92058c2778074a40b174c27085c8a3c705ac59a911107b617448e3819d0a3217ea7b0cbfb1a593c461d092048d4300543504ee1822e16fa753cc0f0b592bee00c8ea115f532fe1f78f10840b1614102858a97bf44448e343c989ea0062164c0731dc109665618acd14962a1c519823117cd040660c8d3881f7096408083c91d4e0f2c12c80fb0a3a129c2f49051020217445ef84a1003a05b40db80970132476400f90d3238e0f246348b0905920b143ae4c698e5a01b25efc3cb04b203ec28e84a723b21d3482881010ba2128400f85e7238e160c86986910ba60f242428cbf23c631a49a983cd07ae4b7c03682ab05b21bdc39183091ec219f43b88ac7157218f49c4467d928e25244788e6f0bee4c8a12cc25902020f243d387af07920f2c08082591e361eac9d186790e46425407d851d17be19f400e801f00320ab42e8815d00ea1d3434c83190676087c90182d897bf14742428e410ba205a45ef8e4a8f8f392ca0586a0855700640b485d084b303ec12c85e72681096608080fb0a3a0f24155867d003a11e42e8819102da01d40db87c704b22c223e3c51d21a611e42e881911d6200740b68be30ba612143e342aba0a20aac1e5810101f61474869857d0b460f248e3858318d2174c24285d102d6499c23d864f0ca64caa933d3810f8f4d243a28743268a3d843e3929524ce0a4c5634e4f9c9e1d4294ed2df19d50f2e1e582aaa52f18045445117947a2a7454f8231258d43162ab8a7699af08c451d43cb82020f243498ea70795331e10f836c87971a4c08080fb0a3a434c88085e70bd2174c24283cb0cfa007423c847b0ba205b404c8d5b1d664a3c6778cd687971a4c08080fb0a3a434c88085e70792121494b91c707960a745844c698f360cc4163943c97bf331c35043cb8bce471c1e5874b0cae44440b5942087974e0414e85c509f2080488883cb07b9040608082aba68203ea080c0fb0bce471c08082ab0c1e170c2e0851d0ba60f2424290d30942476488b801d003e1d349e08bdf255a0c4c18a92ad1ec231a4901833a9eb7155c5424c69a5be17f416c820318d24d443b88adb1eb52f7e94e8eb30bfa2f7a826ca81157a374c5484ad794c629946e98a6c855703ec28e84a705560f2408080fb0a3a2b5c25087b124f52b5e15580fb238e15f408086150c260f242e1851d15ae505c00e801f08f61d3434a833b074e3a8a56bc4a1094a0062155c0fb0a3a0aac2f384a692f31ecc66942ab81f614742538f3501f614748698101238e0aac00f847b15ae25e43f6806c92f303ec8e382ab020211ec1e48b0912f20b241628623037a1d7622e875d08ad2b5e07d91c70bfa174c2428f3b15ae3acc947929d03fa41c47d28cd79d2e2aca155c0fb0b860f241554ad781f6170456b86bf053a19f25efd0c9209a254a155c67d0402444419c8f1882030aac5ef860f079203ec2e18cd7163204049838b4d0bfa121486285fd25fb1d44957c931125e30c45da93f5260543168628acca55b0bfc9d65289827a115a93dc6130c2a47cc00c4bdf81f62f7c15585d3090a4b5a8a4cde314f12d362038b4c99af2f7c15580fb0bfa174c2428cd70c1e1f1a789ccb92191335e6a0935d0ea224c45e28bfb1c8e4ffa5efc2ab020211ec23b80fb0ba612142f38bde98cf2b6c3f84bdf8d261a642fe87c727524c2a3e3d2df255e49ec67590c4894b0a54189d1ef07b90aae080847b003e03ec2e085fd0ba60f242428ad7161225e49e086f7260e006430a81bd05560c4c89082c9058a121422b8389094a2f7c56644a5987629c42109148862718542fe85d3053a2c64944879312aa22fc61492ac8557040407d85c108f64f044bc80190c2a06f458483c9238e179c12cc2c9058a1ed422e410181f60f2433e8101261a147425285c30ba6471c1009111067224744928ced124d080619b829907c1040607d83c90cfa4dbc10085c10ba6121478981010e960ce486786c1124a3dac1c7829d0042471c9b441018b860f8414e91c719ad03ee07d801d08f211ec12c81010b9109663c585cf00fe1d341e6912e820303ec23c847b1eb20aac00e83c904b204049ec8f6300e2129c18993a0820309642fe80fb08f211ec7ac82ab07921f1c24284a700e25034080869126124ae497e8c672191040698492b925be04041d19324a5734b7c95c53219d664c82080d2df02014c1e306861100311f1e23c801d0f8d445e30889218b5e4df23f6c5470e591f1e2e793a506273d8c3ad87610fd9096607d84790b9e01fc2fe847b1eb20aac1e484850626184c30787b10f4a) (ReplayFast.packedGroup 6 0x2a1424a84b30aae15bca048e030bfe180c44f889d18622dd45b986631cca0b044894ce78f621e9c3d1871f29f52f1e5e392df19ce27bc5378a6714ca4b044db8a6b27de1be47c087710c06251c4a588cb11c616640d2863099cf2f1c6738a7d1c8a2a32673c6932a8e552c5e392df1d661ec43d186f719ce549caa74ce7952229dca9f8a88978f551c3498ce714ca298c5358495178d339eaa58ce72aa31ec43d387a3086610d438f8d83802a360aaa7ca791512019636c806499cf1ec43d387a3086610d438f8015002e486400c950123c624446738928aa97552c55d554d8f621e9c3d18433086a1c7c88e554b8c762a5c55295498db2549aaa3d543269955166aa8a7d151a4af494a8dd3153521ae55a92bd153621ac6c255439aaa262c54692bd252a2a6c380855d1e96384466f895512b21b841f688cb11c655066d894cc85cb03dc1d485b505c90236300808d1955329e2598ca6aa7354e42d3553f993a3d8447c553796d654dc880452f92d614ba639cc73113d54f600e811aaa77108453255398b4654de607917aaa6b4aac55d4749864e18ec2ae88250e9243f459f8497091e19c43398f17097208e45a180d715bd54ce2f38ed6aa5f1e8ca9787a68f53543c3d4553187162972a97d19d1cf145ee2e4917b0ba154b60858391070554ae21a87aaaa531abc9d8d3b10b95549e1938f48aa4b10cc21a86a09e93175c7a455238a8213faa90c5e729ad547e54d8d1b2a3b1be454e551b9db61e2aa8cc099003a13d40b685d0aa2f1ebc568545f8a1e517aa8aca570c762962a89d2e5146954462a2854109060252a87c099012e1caaa86ca6d14c6299c8aa8a6ea33b15148ce550b8592172a9e9d3d314a53d963218f64aa1327bc1f9550789f224d289bd11d16fa006400b9219002a24a446c83270aba44daa82c4f9134d053e0dd81c5029d530ea618310aa070ae439c5501802a005c36c88d8a9ff0e7c10d8370a6b30e7c9ac54fd9566504c7174b2789e62c9aa7dc433086a392aa7cc31908ad3b8e7718740a9ef3b043b84d7d94e62a546be8aa2a9eb27442c580f50b794aee21c946d012106de0db818b257553ce28c85d0a9e340fc1c98a3ca9df172c2c581c124e114ce6188bfb10ba14ca920c4f9248153b66d881a512b525362b28603167921e643c894d0ee953ae5fd8da50ba63d8437b87a929ad53a62e38522a947158c2b294a2a913281ca4489f29b07005c00c88d88a6736946c18d4d0d9e1fc4015850f07c6062415f83d91a260a1445486a50a661a9aa72d4e514f92f7e2e18bde86f719d41bd8db8a9cf509c56354e595662a349a58a9aa9c72a3c5448e6514ed354e95d80191aa5538630781c503823a9c2e84d7d8aba35f2a6fc3ab08bd537621b8eef01254c4698894d7a9ae172aa6dcbe11499535e938858a9eb3195427d8f58a80b195ca0286bca64b01bc992414d874a535c0a654d9874a0544a6bc27506e1535630787a28f5310d430a87a8a9a7045402054d1967e39bc38291dd05be1ce2a67c6db1a2633cc1a890250cc215daa66cd971e792626382873113122b7aa5ec29d297a2c2449154cb8db651faa64c9071a35531e9c8858a86ef0ddc44254c587ca0ae472d4fa39f4612eaa61c8af10ad53062799390a97f15747f64cf9915633e2a5ec29d045552ee58c877d063211627f6cfbd1fd952e65738a66a96f05ac04a54b58e8e15d2a59c2d3059e09e2a58caef0f1552be2a0872ea1270e7c2078b19043e0c64a4883690666091418082fb08b21df416c4867881e0da41b88333081e1e2c3748aef0dd6219c077939109f626c2433c16310ce424a9b5c39f081e179c58c85ed043e4daa87ad0f521e5490649a91fe9b1b05ac19c9240867f2fec3b9833f1b1952b68db91c6a9570d0c33354a99c162b02694c38f1a51529e6aa8a94a94b355455154a3846e2c2aa50c0b701c9527e19b83de9ca30c7c31d821107163944a4ed03311f1526e17e83daa9330c846dc5497920623aaa4aceb10b5940ce6188c3d20662212a49c01b01f9321e6438930a9230e7c10f82789ac336cc79c4b038642082c5818d611109523e1a18cc292d7180453c470b814e028c31b452f92f627cc540870b0f2614bc4b5548d8e86522e5a18674a913029c05089fb09661372a43c4b31ef552168f7945aa9071ca456d8ef8a05b3d84816524181da4902a40c23923b92c0e24a8c31178a2c0aa3fc57b0ae603846af547d94b60fa45374f558dca3d529fcc073043e0cc49fc547b812a13faa3cc18d28ef41442c5521d803e195490e421984320a6c16c54758096137aa39c65509f624d28f1c5d71251411619c91e3208a0052849c331212601d2a38d11f0f0d51be0b5833923c630341f0861105460052777c657066e3bbaa36c33923c5476e8ed8954a3ff471c8ff546ba64a01d2a34c41b08b1519e1278a6aa0b3005482c54658a5219c2a31d11f0f15516e1ed83d902c6516a82dd05b0f2a0b84175825aa8c3060431b493d8caa24f2a2fc5130cc5517605280a10462097aa2dc29d00e91f065fd8c310dc61f0474d5459807a00ec33a5457963247fa6dac3f11b692dfe2ed8b7e9bd325b431a43cb890a37a41e5409f858e027aa2ac4970dc6198a7fcc53108e114be3c9895310ba2fec4aa88f11f4a1fc46c18d4d16ba143c15f81890a5e3fe423851c39862)) (q (ReplayFast.packedGroup 6 0x217c6728e1f1f1208c451a8a1b07d233c2a0eca8d14a226f451d4beb8e5e1ec45f55405958216cc48952d38c062b7a397c72f0f1b0e8c1d692d28e5f1cbc3c64ddd9586263c54e92930aba3d242cb85791bb9357e0f2874316091cbe397940514e6266c4ed8a13152a2ae45678ea714be18ec1909467283a28c406f838d15ce25544a9895710be209c8198e6f19e6348c1098fb91abd519e5678aa3253252faa02c72f269a5014a0e946714662a5c55d8a6101be1b64190838d0fad519e9a693890bae1c044e28d55195a5552a0ec065189550169a69545152e2aec5528a610db218ec1908f488e5f1cbca028a73152a2ae45678aa325323a9c31d855d21d73ec43c9472fa1fa3a5c78f82c92a7e4874a1083350e9a1cbc28c85fb240643aaa02d34d27e3550caa55389a94e2a3296ac0c3031a03f259dc31d0e8e2cec1b54beb8eca0196349806517d6351c2f3875b0b0e172c2c2818d01f62bbca0d4c8b94ce28dc5318a1f0966155c0248c8aa4471574701c4b30aae380a5f5c69317d601943d687a715ee25e45688e790a8217249c69117a22e488a8b1ca570d8e296a88bcd8f21270074a9185d09c9317ac58c911f05aa1e125f5c0650d262fac7248e972a721d843ad85b300a22c642f5897917b60c6416a94bb04f23a7e230933703762852724c69317d63a7c74b95390ba616cc710ce2121252fae74f80650d262fac5478ac315663d0c53f4beb97d629ac53e8abb151a2a6c2108e489e8725e43d98ad10d8a3acc83891d697d718ec4bc87b315a21b1496a95531e8629d45528a87209e2faa7a1cf430c76475c5318a7912d652fa7a1ca891e86538a849c24f14d940fe19090c29c433884a335015a1aa15ca710c63b049e40545328a3714c64c9c50f84950e1e1d1c7104e9f80ca1a4c34a8c8d874e25e43d9884326d6424c58c8c8d028246da72bca8723ae2a5a724c55d194d34764bc87b307463354207884316324274649c2d5236e34741b4452f95220a3454f40659cae1a4c0328ac114da2acc36c852f14b2077c4a48e6f14fe155c74f452f80ca2b043498c931566395c34a83a714fe556c2ab852f157a1b643d894eb0f46245c724452f9926395c3498695074e556c2974e5780ca2b045618c9314da1a4c55986d91cae29640ef8941176a54dc9f84e5780ca2b0455986d91586324c34a955914fe2af483885571ec242ca70fcab314b24ed45214d1d818a03f2649c0650f1b2b045478ab329fa251c47888bf14fe12543c6487987d221e46494b41949e4b2470f8a5a82f3445c5a0903e80cb1a4c032953702f10dd67a88a35283a2d048b1417980ca05e434983751a3a29cc52f832115462a1455c8a1313b6266c3d88ce701161e9c3d192df1cf24d3c518841b0a4a0e3472b4d1d80ca0dd434a8179271234729dcc0fb0b09347653586932aa23acc68e53898d2601941ba869502f218ec9c48d1d14cd4e267a8938914c6293425993b89caf18ec47c8901186221c433184891cad4ee63d8808b2a9a1e9c50f8a6f0836042c8ddc38d23754e2631d8d1d8f62022c1d687a70f46014421a86f7262242242e991c7138a0c644a3846116963474a59437586ea4be655c8a85159e2a8c5e3c4b31e8631721bac1791ea24d345e38a7d15762a6c5ac84211e860dd43a18c9c978f3d4431d86d91aaa267c50b8a61154a2a1c0ef84b3128e232c5a58827193a34342b185650e062d0c59e86030b390196032954f178d046600a88d880cb1a5487e811900c943f69c492f92572355495e40658d263a5c03243758966280c4e5898b277e255472f83749f03125487e4e978b961724607932e80cb3a5c7c093692a8a4af40328a96a76b0e2c4de5389a5be4be495c87712a4e252453e9389156945ee18082449d4f1c045674b598e022aea0fdc0992769046634985d302f20b2474b95390ec21d6c08c81fa8e5f195c8bd85ad16b215149dc4119aa7e487432b94212a7216cc39784f9181e146408c8075211249a40ce831708c11cbea9c85b322f617442d68191160e2d6420c933708b507eea9c85b300a254fc90e874d03f6508489080c91d4d07ee0ff81f5280a07ec360854104f20be4397553f8a421bd274bcf812a8a2a5c55d8a8700462a920fec8f7153d05e60bc86930d2a0e9c0fe955b1d2e1614a77875b0f4d3a5e0bc869503fa1a4c1d385e5238e087c75192030afe0dc2297c6931e3e0e9caa79325198e555c0488043007e535c8e3821f29660dc42bf936c83fb1a4c34a81792ab254dc7598e9703fa4a3caae90710a5e54fca52555d950e2a94aa9953eaab31a4c1d395592ab741449a380fb0b92127c37a8583236d55663499537074e4c94aab8cc71e3e5082663d44f066a03c466391c6aaaf24f4a8c84ceaaab4efc55d5553a0e21be45645067952229dc9658a889917322c33850619696232c544860117d105e65e38179152a1a545428247157218ecaa78acf0e02276c4cd8a73067a0c9c8334179978e553c9a6817915761c04349869514fa0e9caa78abb2a724efc95e875b19be255c4ac855707c639bc471873f20c218daaa7c6932a721d6ca70c7a72a5e1e8ca708e85060a2beaaa3c8ef12b9549e6aa92f882f335540bc8a9723f71254543437591962d2c8fd859b06ea19da9a6d34d14e92f1e5e38f8195722a54489caa30aba18ec50989db1336) (q (ReplayFast.packedGroup 6 0x1ec482f90a90f4a1c848b24e37896e2d0c3394dc9919223e479e8b9796862c3259dcbc517f622146e48b3a8f9b3ec47a547899a36355c2734145828a2afcaa181450f1110f63808793087a2552268d32112a90516a9b81451bfe1f3454e8a8f14da1d0c2fe941115823e5471d894714fe22fc465898509a2165a3e6c7450bfa18ec5cb8dff0f9a26dc533897714ca29d49f78fb51c6d1f3631d85fd0f99380e3a18ff5159d1f3655c92bd29ca0fa43e64b978c8617f430986150f622f545cb8dffa1d23aca6deca6f1fa644725eaca9f1fa648625cbc7b1109e190c5cb84330f4a1c84a738dd315012e5e00a8019002e392c8f18dd31849213e9628fd32a990516a9b85fd028a273c547898f153a29b42ae8321172e2b0c7de8827109e23744a9894717aa549c6de9411215e2b026ded0e91b0a2af25cbc6130c2a2df43d884330f4a1c8455e8a9d151e15745368ab3293223ac85c8a7e828b54dc2fe833d028a2e5c5338aa51306270c54487010f263fb44aa895312ae15842af88f116962fec73793d3154625e454d86c51e86315c62e87371a3e14a47d14b97828a17f45cb8a7515ae43a418f8e0295af4fbc56b4b97972e15740a285fd064236f48748827110a2554464934b0bfa43245434dbd8bfa483a5cbc1450bfa2a5c38090610f25051630a86130bfa37fc0a28a6714d615bc53145ab94de29cc9f786c921361dc20a2c6130c2a37fc3d885fd067a16ac1d78f0b243210cc3d28e2705f2117c22c81cd03b62e5c4bc898117b6104475191a10a360514a06869504f236f41124b9795464f2c5cb4f0b875e157478589810d2a555c1d78ea312f21b143d884332aa60c5c3d281450dee389c13c8e7d040612cc53e949911d62dc2aabc0150032005c612856f11b13c2e2ae87b11e1653ec3d286f71cfa12cc5424fd3886639fa2d5c7b10c2a184c2fe8fd319aa3dd4aa985ab2431554e4bc90e90f6210cc3d282f908ba2f6c8d0851b29c7173c6c7912e8b5716ac8b74fd386421ec4a718aa32796486451283e90866037c71d8b970f4a251c0e682f910be3f4c22f54e38aba3c2c75ccd15146137fe3d88a652a9a0c8421987a50dee389c17c87212aa625e466a8a8d0d8a3ae40ee83af13023a8c0a294e30d2a09e447c82031bfd3ae622f845d07120eb41f18eb91475554e8338a94a41f0c84785920eaaa336c4519554d802a0064aa6554f8df239e2612c0150032005c48845ab8b563094594554d802e24a2907d20f1509552e00e801f06753c2e2ae8f0aaa8b158c25b8ea8aa6f0dd455f95372a8718ec55b449b961620744448bc30a12155c24d553786ea1e26549878914e1549e07085d90ae91e26550855d157e283c4cb949911d622ec7de88f9156e1e24a84cf9d2a022c4481c80e10ae91e262ae89d7141e23249638b890f122b7aa80c6dd04262dc23c4c705047219ca19fc029067d1c46388878887771b241dd51a9a0de46a295bc339256d06be2f381ae8f031e0467051b1881a46c2929c3a524a548068d09200a15f3f2485754cf8dba533a908c38d2421035e83480d6925b460c496503d9f4e40f29d2d3a50b093dc61d18f70a08b05ac8224edfa3063b7a5a0c66d16810dce3048372990312e464054bb92ee54229bcd1a129753ab60148eaca56f1d2c9bc5269885a4ada0d7c1af1ff1485e00c9268921f194c487520d9d42485a3c0c7812419470603991c0a36301bc8d8510b8662442a6e3c33d1b8d08d63238234a8370064a804735885a1cd22c1c5832835458600f9160a2ff183c8bf47d786421f5aa6ec72129b9524618c9490a9d719b4aa9539b86424e6a9b3d3670d5d4e1e0e49386a54b0ccc952520185ae4802379c5210de542ae1cc90aaa257111c8954ff98bce1612282c5051ff14bbe2a192ee8fd3026c3f444718a0a11c28dac58323694f6e1e693daa19f0cc486751a185ae46829eacb111a262b7c11a8b0aa58f2324301810f1e793c2e19085d71e1638ea5e1c55d1a0e18b431b860303a913a6451849a846b1c1411a867288eb221c23a85970bfe13a2386c70d04724b1a05ac0b527a910f67a8882686eb0dd4874843c96071c0431d91d70db61b7424a8795178625544a988f11d222dcc842808116054f5e46593d6887b0dd43d9843ca22f2acc5478ed7957a39e453f4e9f9d66221270fc10b0519380e5368a672582387a5f6c51b0de123167018a96887b0dd476b8375087a019488b8bed1f763a7c4624e0395762a94561904f1c062a1a88bc37500ca445c6d58d1ca22f174c21e837500ca388474fcb1912f20b4416a85eb17b60eb4a5d8e9f04f539e636391d6887b0dd4874837500ca1eb43b287a715ee39e44bc843d0a824e3488b87869e4b3c9454454e18f625382a5fc44d050552ce141827f062e0912a53cacf253215747fa4d778aca35daa0eccab20c3255453b870120c1230e3d888c29c3f29bc3008fee8ed70ec43b54cf184060dc2673c6f70e7d166e2ae88bf11962d2c4138da90b36191432380b316861eec33b870515bd2fae9e08bdd0d812e762ae83971739266633083528e5f080c4cc437580ca1cbc3d887a70f46106c37b8beb14e62b0454a8ab919ce18ec3b28763280a54bc193838907460eb45188d7d06ea4afc42d8dda97d71cbc3d887a708362fac1c483a3075a0ebc797941d0bae3cbc7a889c5128e) (ReplayFast.packedGroup 6 0x1cd616687351d2e3ed46f24fed94be0c7c52f86b314613ed616686110c1a17f439a812b1caf309c90b842d054651bca10865509f62c2436186c50dee395c5618ac12826384272bcfb10bae384455d863b1cad3ec655c8a851ee318ec8eb4e97859a1cd474b8de49ed3026404b816901220aac154851906253a5e166873508ff309c1668e8b1d2e213c23f942128de05ac217842d181a2bea23fc47f26891cd61d687b312f20ffc75d8fbb16324de418c87348f031ecc3c08eba9cff2b0483a8ab88903526c1ef447f890211fc73f470f863e1c3a7a6cf6b1e8704542d44ed78eea1dcca7386cf257939fe99785d0984f0cdc6134c018b46169c6078c009c8b0ec46254e2ba9fa2b026ffc5d11e9a172a6f2c43d1d664c2472290fd20e23b5a6eeceb3222d36f66de8a969a132a3c54b8a9118c7318c6844b8395662ad45c18d089b7b3acc5618abb150e553c5644d279cde21b2600cb930ba12f562d18c0f0b912d4e16b8b529227147c25347df9fda4e02166c74f028a0b3454487df0862335c5518dbd26bd1f7e1668a9b154a2a7454494a51e8629e239ac461085e42221fecc010ee90d0e86a8d06859b1d3c0a2834319b60fe41d183fd0f6210c44c6873508b209cc16643fd86860e8c3a7814506620fe41b580cf191a0ff421e8ab31582504c36c87df1b510ff61a18c8d087a0e8c3a7814506620fe41b580cf19b6080c1fe85d71b5222ec4608bb5165e308455d8b591afd0ff61a18c8d087a244c55c43438e9e05145ea83430f6210c43d387a90f4a184c39582f919ae0ff45d3c3b5151e27dc4df812b14a22a3454a87b714750ff696f87b108621e9c2fe8eb307fa29646ee8ac087fb1ec421887a50dee0ed41fe83af075a38ac7b88ba71a4e175c8b291289a4f284c9088a3087fb4b7c3d884310f4a1bdc7598ea308b2117c1fe81dd1a4e41845278ddd863e3d2266bc4310f620ffc75d85eb118b482c3c0434397aa3acc46292df087a4aec7a48f690bae1dc44a3894111e22ed49468a6115760d0c33248c58e9e05145ea88c519ae2a3a462c74f028a1ecc75d897916320b442e98bd5118a15743d98ebb0ba618046ff83ad075e1e0420d909b1bba4f5c4aa4ddd875e0eb4300855d213637744aa88cb169637947fa4dff8f663aec2e983ff08b2118420d81cd1bbb1804729909a97ab1d3c0a290e91bba1ec421887a715ae00c46ff8e7f17aa3ec42fe954d0bae2c6c6124ddda1d210f495d85d7118a175c2ae8fb514b22acc18f86d922ea35c446488dd12a6251c45f8ddc9f6b18042eb87011aaa35fc4c589cb14ae0c7c7da52bb887a529c5605211863e15746d888c9187a48427b4c5d71b5222ec45f8bb5128e1dc47b4928d8c024322907c4f90b9d459632185d70d92391c7a48947063e2d2ca895129965228b266bc12b15222a5c3008cd706c138a6714837e9c57290455c8ab525ca175c71550eb86561efa722cab31572391453e509b8c0241c43cc4ca58aba3292833c09f04420b4c115443d887a2a3a830d40515712d4e37a953f16a5386e27d8e1b268a4f049b98e8aa0bf185495d504da3be248a7facf7f25ca286a6dec03112e236f490c4fed8b8a0f727dec5fd1bad3ec601889711b7a2df27d1d1110551083625b93fe809b1f64689804d041a0982785c4b31e7d393658588891f7e13a42aa8e4d123d39fe30a84390f4d2f362ec81d30c612e9e6088bcd174d38de2598e6a9c0730c45e295089bff2b5c0188e4b1ba710e46de4bd595ae046608c8dbd1b0600c65ea833902d600c26dec169078e334a08cc43725c210e400c811899a7025c30a92bb190313ec1554bd58e420a8ca6e865516cf13ec3614ad78c2625c427c871f15d61744164953f07aa1afa568c63b193a19c47dc84b7093128365b38f64909f0b24a9f4749952e413c5678f690bae0c7c7a045ab821e4bb221ed389152d051621e8abf2a8610f40a28acd14e24a1c5508a930aba1f320a2c43d028a297455085ab14e1166e30185ff0bae1654086859b1616251c85145ab957e2adc31d8a930aba275c5078997064e16ac3d7877915a2334c58c8ac50d8a0abc37c8749110a4b1a2d5c327156e18ec549855d1596175c80a8495150510f60a283750bfa10f43a187451bfe16ac54794111582213c5618a0d22ea2aca506c9532775213e30986150f622df421987a50e423aca2d5c145087a37fc1ba85fd0b56213c7018aa2909f051421e863b14d64fc42d5c6431bfe0dd430986150f62213c2d594fb158e39fc72545ab86ea184c30a87b117aa17f42eb8dd3209a3f4c612443d86ea17f421e8a8f153a29b452c855d191a2b042d58ac314da3ec49dd45ab953a184c30a87b116fa10cc3d283270e423d243648abc887b0dd42fe843d191a16ac56b8a668b5732342d583750bfa36f45518a951336284c5678ea70aba1e4c640895511962d2c5068e370b2d36f62d58c8d1b7a2a9475cd4a5153536f62d583750bfa36f42ae928d0e0243aa6ded41d152d347645f85748b5732341d183750bfa184c30a87b11d7236f488e869b086616ac3d281cd225132366468d1c9d731ec49b68f0b1d722f54551869b26bd3ae62ae8fa31572501475c4fa38bae374caa48a7c9e171ec4aa68a9508661e943909066887b0dd42fe8a5314a21574785843d14c13c2e1ba8a5314a215742fe86130c2a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x445c54853d389f601fc42786bb01f619fc49e4f218b3e13149bd4b5399c61c7415186c30b8e13ec5a98f20a6974dcc9a553b78c46489c86a5375a68201fa7d1cfa307c14d2617c82f50d114bde54b8ac9157642e454352bb85f60bfc3445297855208aa90bca57153631c45145175954a29846388a32a253084451c4d359a6a2a22822c1691bfd3ce619b801f0036025c217872d225131a637d8a8093fb410455d4749935a13ec4d343d582d60f5459a451994c22b2455d863d0e91018e1668063013627f432886530c9e02540b58b350ba2146463482c90bf60aa40ce822a98d3018c4fe82cd0ca6194404a816b0ba22cd428c864f013647b41158ee919c12d2627c8b488cfb4b7c98492b910d61dc44a0867d176a4e243cb8495252d2d2638d8b6093fb27f45a44299866e17ac58c91ed05320f7a5a4cb4918d2018a720c4c3090531a679c874d26920252031c2cd00c6193c95d917502d60f56a798e4080c72d24031842f25ed018e5a482cd085e10b498d82cd18d22d24822816902d60f5403186af109e2c22822c2cd18d22d242e885cb0a3213ec42785fb25b6066c822809100c701040314b5ba1aa28545ad868898d30b3490b8b49059a4acc6345373860a1cb2721c6fb0d8e18f4351944b0f2931a679c8e430e9a0f4c2e890e9221211f4634830526970c043474e43a60e1d3470d83d30bda1744721847d06054c1e02180450d15386e2e485cb02d2435423e804496930b343c0946d1692386c04c84c70b4616b42d9811a9c370b349598e1aa22f445c55a4e1b859a1e045a4946d2576386c74593752696172a70dd46d059a4dcc42785c90d5e1aac777804096930b343c0946d2576386c5a4930713fa4eda9c5d38b26114ede95d82cd22123a2c572c4c315c94aee49182cc96934aec19b8b4905994aee95d82cd0f0251b470d82c925be174c8848f69003220349db869126124ae443587711282252c33e8bb511c64e2424a8a89218a370a9dbd2df060612a498488a1257221ac6d28941276e2ed49c453b7928e23c411293b70cfa1fc424a9442a76f0eb411f831704f54aee70d82cd0f0251b423f884f25751e063c093538f66302270dc2cd22ea386c9a985c89bbf2a7c56394e71bbd4e2e95c886b25be0f8c1fc8ed7128219f45da9389092a2a246c28a90a71329e46c28a80a6a7026c2a0909b09d614f434891ef1e621a3a450c8a11521386e59a82cd0b92172c0b493892636386c9db48a1953e22845634e1b9c364de4933847d07f64a6c1ec93530dda50da9c4c5cb02d24de459a82cd0d5e018a9bcc7b31d754dd61649109244e120c28c85fb221e4ab41545373a8da11fc67193618032005c020535f8ca2194c020534b8e9a0cdc913932ea60f3bb43ef884ea5db0c7c52b52c78e8633ba95dcce30032018a181c68b0d0e0c0c396529b8d2208fc345522fa45e4a9a031c4c9254e1c74aa68c252432392c0318d82a42f193c8ba85eb1c82248a8bac2cd166a248a8b2c6fb15210906344824103f250e48e551298d1e4a9c0fc94388fbf17ac8f68b190bda2bbc14e87de969f1d34a2b8b4f0dd61e2a491c6530ca218e45c289231252236448886fb1cf1445e7358a80a1fb2a3454d8abb252a3e4a721caef1c8543563458e270d0d426e2a0853d0d0d151634485450d1541d626480430d1541863c68a309fc3190c3524f4d89de148a790c48104563ae619b80929d5b1bdc9954e7f812631b619c8c6c9c433c843cb4b9d95462a5455c8a8514be29245ce8a309c372cd414f829524ce024a6f2ca6b14da29d46aa8a7299ab0eb49c54c9780a20a0a646cbb51da52c0e75c8a9c8f3f0c7c3cf478d94563554514447f86ea05a4a3683c701210dd604b809919010b36166847f0c1e38641ba447f8f1a0b3423f83750c2237943d98979191a33547dd8f751606174c58c91a105a211841d68e2096071e1c2088bed29c51e3687482cd08fe0dd4308860d0bfa163421e92170f1a2c0c78f8f4d1c361d3473f863912ba033c75685d71fc238ac3ba8771269a0fb41f58c971d8b1b6455d4c978bae4ef43e6895512b2157c45f8b4b11c6325c2bd94591f9214445888d13112a409411b8f170cea1c4c76284ba9d5b2b045678a4915723a9c9a8929a9c371d2c19a8e1b284139fe18b82471e3e0cf42fe8f0f0e9a508431c8e7f0bae3f843ba877107c61b141b5836901de087c7ba807508ae13cc18291029cff2b045678a7313b62ae45428ea726a24ef43e691d7229a255436e823711e23ab473f4f4d960643a4166847f06ea18342d98f4d0e96386c9b04b03a1d211fc1ba85fd16063fd652c8a6114be355452b4b03887a2c0c2eb8fe11c5638ec9a64fe19282252c5da88e3277a1a743164b0395822b3c5398ab9150a4d445814f4d9e1e1d3426586571e99386e27d8e1b109e50347dac0711d2f01bc37a4e5786061b0a728d3750ee1377622484809a1316cc2d14c639326274c5058b128e6b262c4e58a03162511fe39a847f1bc9010602280410b592e0e49488d512222364473870f11d111fe39a82cd087a11fc2fe860d0c22395a23fc47f0e6b0b343d98fbb0e6a1e0421790e91ac2046c2168c8d170612a42d6860d260e005caa6922520b2360c8548b7d1ca224725c1c7350f02106c8748d090e6a1e0420d89790d8a43a46de9071170637747f08c631501) (ReplayFast.packedGroup 6 0x3dea6d9c6d91a6d335e31d8d2e99ab414435f8c8ba0a2473c3614bcb8b6a2f2a5a0d1cf01f521e69ec858a807f1ec4763803f228a239c00c80151422005c43c804508cd239e3098c5290f31ec401f91452326335c763808b00320054508801722de392c82c8045123a248490c810b072221e44d687a50d1a1d2c20d84311b061bb488e80fb133a0c9c73d88e907021d848e1886890f3005400b80191c96247436486f710f24c1c3768c2501f6155c02488bd0e6e174c48c858b188e033c09848798dee005c00a80190cf2360c5fa88e91cc630940bccc310aae42ca01fccd701161ec401f863911ce184c70c87a70f465384032841b0dee1c7c2a08bf5131a2bac2e88f5107120eb42e9815302f221e45608a49150a023c51848799ea22d04536887914b12d067a88b4110f2322a473c8e7007e3b1c3d880151fa636ca473cec70f62239c3098e191d01239e01f87b101163b1c4738ea308661e9c30787a50dee17f466a8cd70d2a2fd46f64ea3802e3a8a66bc7b119ae351a751c0190cb1239e01f86391d8e022c3d88fc70cae19547e9892711b201144418035116a025447388e50db2248490c8ea30f461e942fe8431119e244476bc4b31a5e3dec38287031192232c5fd88df20de1fca751c6550cae23643d88fc7124e1b6404a8fd30c721bdc76380451242486469789109cf7022c774403f9d8e1ec43a6803f00360cdc73d80170c263a063d185411dcd39ee3d88ec7007e39ec3a683371a8e0ccc04584331d461e9a73dcfd3002e184c740403f8e9a3b1c3d8803f019639ec76b861322661e8c2f290929daf1ec4763803f0e9a032c73d83391a8e399c00e808b002a37fc2198ea38bfa183c3d28cd50dee37b273dcfd3002a302e3098c0a807f3b1c01f8613012a13d470c8ee6807f1d3476387b11cf63f1c7e9801916fa392c89880211d46284401f88d51b06506c31d8c250aae327437b87a508620cec7b7949109e64144a354c9d9df63272751c08b22de0064898802102160c741c88231070621bc4438c25011e12cc3a18cfe9cf73b1c04587b11dae0eb475185af19aa00648b78b7d0e564864612891d0f46042c2fe8e7a99ab0eb43d8843319aa0c5c3d3845f032a3dd276bc74d063a3b1c04587b11dae10cc3d387a50bfa183c37b869517ea0cec66b8deda5e63acc98992df1bda290c5228a39134a28f26f6cded1e4229fa6f6cd6f168223e46188dec9e432af452c8f198aae398c88387369dd34db49184ed7a0b200648b78b7d0e56247497287a504620e44480841b1f85023e25982310722042c0478d649d8f1ec430a91969cff1c748cd4e138e3654126eec4c921a9358e37d8a9f00462a02684d09b08fa4352652c91301f531fe2628d091d1d31ee763895c973b29949608a6314d629bc24a926496b71c743614b49808a010c04993070d1a193c39649238ba217240c895188f03018c3c086151c311e0603182cd0f6210c466b8e1923e649ec5e785fd0c26553400b8015123a392c2eb8e471296238c6eb89108ec7007c00b84c90e4a3132120c653066e005c9708725048119f631e8e7885ff10dc84a406d8e46130c3434063859a018c03686510ca6193c17f816903920a6217fc2cd00da193c3a5863900c617f417f860d124605ac00a842d09021e041f1930925723b5c4a08bb50f2636dc4fe916503ca2a0217fc2cd05fe1a44036864f0ca619443a580631e6a3c640b5930120ce3e8c2e98cdb083619f44bc83ff1dd208aa17fc2cd00da193c32986510e96018c5a4860d05fe01142cf921b02d61d8c6ee876896930b34036864f0ca619443a580630c463cd478c85430a8e05ac980868d1f46090c1d68c09130210fc164929685ff0bfc50a93730d190bfe17f91cb0d1a024c17d8c6c85ff1fb417f8e7e8533025c04883391f4501b6031806d039205a414c83c7059a1e043088b490e9a0ce49e98f189693018c036861105320b340e4878102d22ba40de81c7013217f45ce84a9099211f403f85d3059254fc35d86f716b62d225cec06300da18440e4816905320f1c1668781038e025c2fe86870d161bdc121812b173a024419c8c6d019a09a435b80cf07c601fc2e98c7f16a62a9463d8a8698ff2a8c5428c7b98fe36a25cec4fb26ea120a5a9ce130f252d260298b4916a62a545518b9d194a0ebc6b14b5b82562d245a98ab9150a39ac63d8dd696a71e4c4aa895311962fec71790fc96932b3c5438abb0db2451a14cc06300da184416682990132007c2648f3885330b34031806d03921e040de8611012e0a64348938b22d21d7416282a88533018c0368611059a025c0e481691f464adc3c0809915d217f418184a908fa01fc2e992df0a324ae4450886b0df63e92036c06d21d2018c1668b5305322d2400b4299859a018c03690e905322d4c5ad8a192a9a392c61286f70bae506c8604b5ba1d22d4c348913a85334fc486a8f210c4501b603182cd16b61e049bc842d0b864c6c3f682990a8601b49f84b5b859a4acc1668b5b0dda03ec34880630bfa4c2495c92bb256e44240b593ff0c1a4c6c9a5848109520f8c76b894712823a445da8db727ad4d2e9a593b6a7ff188c79a913aa577007457280192576489c31153b7a55a31b295dc42d255a120c2e384ef06252d6e16692b3059a018c9f88b5b26364aec63693b6a7e3150c2a38686a7af)) (q (ReplayFast.packedGroup 6 0x18a421c8169222208048f78313063a489c16285ad0d1604140dc822708ae0e2489f46298e4619e45b1922e8483172c70d8169048115263078e98835f00fc0d785d30bce4b7c2a484a50bce00fc034860f1bba1bb48e385d31e0a535421a843f0882111490684c70b5a168c2d8857f0ab2243c1b5874d055a18e47d24549807e06bc2f380690c1e4b7c2e98e99094b1bdc3eb41af80d2183c2e485cb20a206bc252867f27da4c42252c60f1e8d06be30785cb0b920bfc59a81690792010400b87231d3101a603484a5035e3c6c132d367268e3c6ca7787191e36193c8e395071bba06de21a8a18835f184c30a876300d2193c38c899110f2129401f81b7099206bc00e84fb0c521d220dbd44121a906be2648477120e3fe2034c069035e129401f8d190ba6471c2f285e71e42414470c934724de47642e8868b003e248c78390950e9a06dc15686f721664584376826524061522790cd190bce174c79086f71f85152696f8751126224dc5fd8e6f26ae15227e1c03f25be1f5a790cd190bce471c2e98069035e12944d64ea381323c824d6c7ab08361e8c01f86ed1bba10d421f8441088a19e48e589ad1d463b9c04a865321353a8e00d89611d4526b637689ad213618e43a58653260a0ab47d2c2d904063e94663cab70fa22b2a4d6c6ed0ba23b9c0a9801b198e0ab416c8203135a3e9693f8ce926ad099618c845704ca0b626a9c6510ca602423ebc7d70ea2424a034c03f1a32174c2f392df00d21bdc85987510faf24c449b8bfb1cde1dc42a4cd45150901a601f81af1a32179c6ee84a50ba61f5c96f85e50ab6471c15785e90d32091c3d584351aa6149403484e10a921d444eb8a0f15062a845628acb2166180c37f8ee38ee23abc4a488511cde0c4469b4549a5be24c449b8d9517f639bc3b88a1313b62a8c5428ac70c06155c37f8ee280d317942f48d530ba2152474a80689bbb10cc84a4d19835e172482884e1007e12941028d191bba1bdc7a3d4ef0f55377696f8d950ea22a0c5658a7114ba155c1f48ef29b2b24c449b885d1cde5134351863d102134664fa81af807e17f447481af007e184c30a8763094a365431c8651099234643928093232a1a3496f8a15047e417c24285830b0e16f49bb92e7156e2b2c5238a71276a297268cc6150c2630948e58015123a155c68c4d95835e185430984a51bba43546848477298d06be01f85fd035e23a62e985e70faf4b7c3eb8a83228e2b2a3ebc75112622fec3b88de3150906be01f86130c2a1d8c25281af223a3adc73d8c25002a24742ab8d1910f22d046c182050b161b1c47480cf27220c7c1c790e30fae13fc1f189270a361e2a68cc03f1d6e184c30a86f71b06279636389e4835f184c30a8763094a00fc0d7865116824e946ca8092835f12940d7803f0c261a6437693a901f6132423e94c6935b4c6456541af894a00fc0d79441120f4bbc23b847d272245da252c9ad094921e6309861514311f1e2498b128cf319445728018894b12943e3867901f641446c386ec8cf31f1c01f8699094a0bfc43c86790ba6179c74c86f70e4642cc1ea8dff02d21d8c8334679807e129417f87c70b92172c59a84e102d219e474c86f70e461d8c483891c8cf32d743a686530cf251ec3d5851b24e92d7619b845090f3129417f803f003a007c3288ae505560064277843902d23e8c9b7833123de0c64860431587f60c5422b44a58c261f1c01f8699094a4c5c07d8b4122964ea473d44a58f8e00fc34c82470c2a184c3b185fd094a3adc73d8d83002a309448e88b51106155c0168de30c7a1b1c3a885d3126224dc4978939040a30c47378af911c642a4a2f8741201a0c7c1c782131e8d129601f86150c261d8c21b84a516ba024c0b588791a3216125aec03f086e12943e386990e4a14ec32893a908fa173c0b191950dda148c8f78317268601d2252d1c70bca170c25247c78f8e2d7479cc2ff268e41447d24b5d8f8e121401f86130c2a2e6c120931721aa19448e78f3923be024c8e5879d0f064c2a036c65100d9241e6c186a11c96241c5ae47c79f861f1c4fac7af2a651f1e01f8fc305fe3a6439183d5086227d41028ae90ba605a43e349f59f8600fc74c87230dee4b7c17f90fd0b9605a461286a113ea42a287ec4311f8600fc74c872307aa0bfc2e991c70bca0fec3e38169062637fc2e89111058a11f48b090c19d0616f49184e8383b23a0a859d2df21272a0c8608aca8f8f090400c87c6a0cf502c7254fc39f86419c83ac7af1d75419e7e184310c26185412092df20bf00fc10286150c26162c2c285bd028604fc076905f1d6e30948e590a90aae1bdc1c7910ca0bf024c3288d090e9a4d242e793db08ad3f0e21886130c2a09048e385e50b862f7c189874b06720a5473d907499032b146f18a80935b2c7c38c864f184e00c419c8cd3135a39ec6404ddd8c2618546ee4fa58ca201b41554f398bca179c8ec86ed01f643523cdc3310f36100416383de9e431eac0e08dff0ba23bee23e8f069dd319443a64ea3855a4c3a740d3470afa1aba73dc6130c2a006270cc477268d334e309871f09f249042e88655296d302e6698031181642a432a86130e3e4902669c09919a5302e018905f11d242a40b58c0a8677007400f833b1e1d2b4e2da91bf01ee0ea4a5685b507522b4c07d87689bdb251c5fd88cb0152) (ReplayFast.packedGroup 6 0x1b630780690c2a184c2fe85490ea224dc4978cb5167e31dca44806d1cf60054612801724322fa444184b31daa33ec14383c880db183c03485490ea224dc65a948904a22cfc4988bfb186224bc2fe800505b600c40368749028625ec53190a30f3a174c8e385c10ee21f5e3628f868f3b183c53c89bb12f60014018806d0e4200fc03486150c2617f4102848513921e7425b914b272e2444058833501e22c2c2c386470b7a0e841b682030cce29f23ceca7912f6522463b859d0b2e1bbc3a185630e06522a0a1c5fd0c1e00fc2a482db000a00c403687490e4209443a88937196a24c45fd80690ec6050c10285d3238e17043b882970d8a1afa0a1c7490ea224dc65a94891272238c4978af912622fec24281431306270c800909f0aae41bc31a84d509be2c4425887db15be1fcc0d3804b048e53c23b1ca670966155c6f184d50c53174c242820484a3183c2a487511272238c4978c77126e2cfc4988bfb0c2a184c2fe80050c5201b41288e7b223a00546128017243242a47259001213e22d444180351daa33ec143876317d1094600282db0c1e1524314806d0bfa1d444988bfb0e9209441e7ca4f14c6077c36c8a7c84a317f43078549000a18a403682db0e9201a43a88937196a52244988bfb0f3a0f3c12884cf8ba627121e7c751126e32d4a4487490f3a24e4471893110ea2fec24281431306270c5299001213e155c837863509aa2c442588adf034e068c96742518bfa183c01f80690a9200143148751126e32d4a44806d05b61d243ce893117f61c8430984cf0c2a24f41288a53079e077a128c00500d2183c30984cf127a17f401f85490c521d4449b8cb5291201b416d87490f3a24e4471892f18ee2cfc737893117f61c8430a8b81096633ec3a1867504a20f3e3629397079d09463b99001213e0fac2ab8d3709ba0944587479d8ea224e4471892f18ee24dc59f893117f625dc4db8a67149a40042598ed50dde33ec143900d0ec7155c38187430aca18d428a81a527a91d263a8893911c624bc63b8937167e32d44ed8a8515462fa42598ed5201a155c38184dd0cb318d40d2812712b518a630a86130c1e17f40188e7b002a309400b9219215200d41c784b31daa1d5c0858557021e24bc49c86ef11c61c0c38284d9a01a13622a4c03f0c1e01a430a86130bfa001434d878f131e281c53f8a9d16fa378c2ab82db0062174c3a8806d14da24c449b892f127230a45608bfb10ea39bc65a8c7711c639a42ed906f214618d44868549040a121426a84af1a721c5c0d381a503461cdc2cc876f0e8e0efa2a4cac114b2077c299c6d915650f3e7af809287931c0ca4641438ea224dc65a948917021d444978c77126e2cfc65a84b31daa0a1c67d84d50dde02ec08787430a5a35d2002c00500d200fc0a18a83158a2afc1e48acb0aae1be43648ecb122e21747b284e10b92174c45e43c9800a27d20a1c0690286174c2f38315a5be1d44498893717f639bc3b88ac1150a44f456341af957a3694559414380d200142e48c0f0b9614cc00285c920a201a400285c90b96050c4fa81af29ae543c7a341af88622cd40b18169079206bc19b801709d63c72132c3cf16aa1e2a0a1c069000a172460785cb0a6600142e4809b11f6025ca6b80050b92026c47d803f040a01a44fa8751126e2cfc9a7893117f6172c1ea8433012e162c2c2807d028604fc18a9267035e09941f192fa8a674f945ea44a581ee0dc2183cfad0ea10a7e3a885331261099619b8017053e4b841ec42418dde2bca100ca5907d22b020d7c91d0042244447292cb124d00162fe803f11d2001430a860f00d200fc0d7848524b2080475982648403363c897951b1ec506be002803f00d2183c10281af25be48d43a8950d126224dc5fd8b3f28a24d3a0d7c00500db1ebc6a34005807e17f4474803f00d2080430780050e9601b40d7848508f6196414f83d907c60904695943b0ea250944984241800a06bc8e78b98835f01a4002806d0e9600fc100853b0c1e08142c58585019e16f407a907525be1bb41208751126224dc61e8b3f25920c7c1c7835121c6080c1f192b529d20f6a036c6150c2639ec00b8658800b00fc03482011d66183c0d786f70f3a01b4242800525be09043a88931126e30c4737866324ee5134559915514f90016002878680db00fc034806d04031854309860f270e10dc9708eb716fa486400a9429184906be01f80691d66183c0d784850402099696f82410ea224c449b8c31167e4a82100c1af24b2058c5cd91df090a00fc034860f0e9a2d748f583d71cf6127c36286f105a20c1c113820104832a0c5508ac5134a2afa100ceb30ea224c449b8c31167e198c5598b0d156906be01f806900db183c30a86130bfa01b475b8e7b16fa486400a8c25002e1d44259891d125e1be4377406d807e183c0348613099e01b43a68d611d7101b624185c709de0c4c14a94f500e901a603680690c1e3c6c13287190c9e183c17f9241167248320b3c1671bfd01b60d785e7007e4b7c03685d3094906be036820100d2183c2e485cb20a2535c8d281bf26be2f8c2d384c5008a16c4a9180730e9a0ccc7ff406d840201a40d7860f1e0a3a8c120806d268e53bca9085d3135a471a120c60f1d463774906420180d206bc307803f05fe3ce42a486f70e460f549af82410ba6471c2f285e72166))) (q (q (ReplayFast.packedGroup 6 0x34a25c0c1a5024a256a5b2d411035d0a7e4fb8a91258a2a5414f8a8c969b15743638f8095f74f2c7238aa28ffb15743a8892f18ee1664086810f1b6242b47c98adf1caa1ff444b80e3097a212c6614af3896e043c08693d51ab21b741048d98938b2e244e249f594da2e245cb49c5896e2e5a4d6c751126218f498f4069982a05ac03449998df215743218e7d096e12e450789971b91264658c85c31699258609989e28f431e842e8495193d619a44f349438db218ec69849239572316c5604911813213e47734907871e0e5450e48e5960e115a43ccac71eca2b023ebc24504f51e8629e847d1bfd10fea87843e82db01c4277809102d91e762f38c6f0b92513c28d947a8ddf2b1c55c92eb14bd1966364894912123d92266c1d11db112762a782b7856e2d9423843c98a1e1424316420194e6526452f406d958e18f455c40698e9a00fe32886530125008637c8b0d0e720ae483540058792068401f80211506155c0348abf040229c450789d7132e001434d8ab70c7601b42e991c70bce0abc56586d919de331c3b888bd092625044a587030e0a21cc4718adf108e2c4431b832721be0fb40bb83c280db01a401f8021157e2adc31d83c901322a0c2ab820114e201b400286af0b9223a49a38aa1040a12cc52e8321093a1bdc3558d2f1cca1b6447c88ff159630f45c691770f16135406783e31331127603685cb087f07043d543c9804200fc1008a7100da001455b83c901362bb438f84f9099a179c2e8843f1e0a2b2c0a98a5d08361b6491b43c980d200fc0108abf156e18ec5418557040229c40368a0f132e0014350879d154212cc24e83c91596174c36c8cef193a451c3b8832709121c0c30189471e822d2c2b28d74840300840368005007e47fc01882010fae133e6e986a0879f239453143c98d5e4d1ca6b402180da0014034865900420f241e795391e3e16c43778751126e2cfc267843f013223a42e991c7048a156c37b87a1052629f23d0c75112622fec3ba8937196a39bc02885690f420fb43b882af1f4e0a4c36f898b14521f8ca488557111a48b4520455b886a3c1221fc00500da01a4a9c8afb1d0a2bb460689710bd215fc74a843f08820daa267c00500da01a478f84cf2a7216c4028855b013223a48e3824529f652447828a4915721bdc6ec455b800a01b40348f1f099e54e42ad8e4a8ddf001403680691e3e133c56086ef013223a42e9876385262aca377c00500da01a478f953916fa156e7428aed181a13e44918971012a17a42f2857f1d2a11049ac8960899f179ca94849c879f008401f806d079201a432c84cd099e156c0d08751126230c41e786ef14fa1b6474d86298c520a4a377c751126e32d4a4487511272238c49b8b3f196a39bc4988bfb0dde020461b855721461d8c54d86d90e6e53443818eae8ec7155c04084b309aa121410285d31bae17fc7578705047219da377c751126e2cfc65a8e6f126230c419e89b714ce1d8c7608a6b096617fc69b94d116e2316472a82b9105a41aa1e7c03f00d200140368021099e2acc14985d3079d156e90c8c2516fa12cc2ab8751126224dc5fd8cb509aa1214a6b85d328361dc2267c03f000a01b401083c900d2133c26686591582392c4cd8a1313b62a1455181a10aae12cc3a88937127232d459f887911c6502426e87030e0a121472a8eaf040a1f742e991c70c6e0abc55c863b20ca359468981d30095133e2f383cf8d5e4d1c10243c98042001403691ff080201cc198843128b5080638f84f916c2334a010c65900da001403480210dde0f24a9c85b1079e1bdc38f8afb04021d44498893717f630f47378b3f0ab623a42e984cf149e38ec53148e98d5e172c26581bf1751133e00286f700d201b4a9c85b10f423a04267901a8f43155c76087368ab7068452f899b1426276c5428a7314620e6c6918ab90a67155c15e88770c762ebc7dc867105be344c2588eae879f0f24034802100da54e42d880510dde019432c80051e0a1e8c21a844508822bec3a88aed181a13e449889370ba61e848bf8bfb196a006c2548245050248ec4e28f2e8793008437780690a661bdc2ad8751126224dc5fd8879079e1d4449b8b3f0dee15a44748751126e32d4a44875112622fec84f8937167e32d47378557186e1cdc36c86df1536295c259820d07921352474c6f711cb299c7328a6a90f32cfc5428aa31cca2ae22adc06900421bbc100453380421334377806d0cb21d444988bfb2a56447472590a92836077a266c06d000a01a457684f912461794266855b1285080652c8a6d158208041c7853316d91bbe03689f480431964036800500d247fc3eb843107f611fca368e1519a6302c5be8019184a0e3c74c8afb116a008444187550dee12cc49b892f0dde2cfc63b85ff041a19dc5a18ef68faf179c375942c8f3b001439084331e091d2675790a28cb301b400285498e42094224ec5e72a421abc9a3425188661eaa036c03f00da2a0c2ab8069157e001475b803114e2183c55084b305b6050c5658a0f13ae265c2fe8569093a1354128848514ba08142e991c70b821f5c8a3449d913e227465a8bfb18ee1bbc47090a30b3a1c0c4a8863484a30c8412885571f2a17742ed84b309aa13741e489471282252c46586ef11c616743818658879341bc0ef87e30db2223424e42518c8a55120a1c7af1f8d) (ReplayFast.packedGroup 6 0x24bc5e28bfb18ee30448568be90bae39d45358a0323522e645d385ff1d5d2fa62c68751125e24c45fd8e2b157218ec6be4af3800a165430a8a95015a152457942158c2a16540188be905b61d444988bfb16ca08545638e75156908563a88931178a304449b8b3f17f61be458691e5042a2ae25b2cb6515812fa630a80310b2a00145f1caf315292e9e301907e95e72a4454789f712fe1d4436486f9126224dc5fd885d1cde2cfc7238de71eca1ce439b820d0bb6177415d85271b410a7e14f8331174d16560568ddc88eb180c31d855d0b2a043433a84751679185605684331d25184e05684371d2508563a889371cde3e9c4988bc5186200b43638d5703c21ce412482b906222c3c429824d1056085223ac48f08e913a630187cb15be22442748d7b0c4a0af481c460f8c7a3aa2180c64f0d7a467c3be93c6815b001430786130c2a02b4aa68e7b2432005400b8d830602392c8f1802318490c0630a8613015a005c73d8015008a0c0400282cd1b061e0488e8a1108ce2474aa6860f243215744d89193215240fc82c43018c2a184c05680171cf600543079219000a17f475b830117c6392c8f18b7d000a553400b8015116a220c01a855d0ea2378c4988937125e24e46508bc5167e31dc471884b079236a479e8f931b62425c318810f097205fc4ad8af3046a3efa5f1c0ad0c2618541808b7d1d6e001430986152a9a183c90c80171cf6005445a8883006a15742fe8751126224bc5e28c771e7a3e4c4d88d832152549c579c10d097212dc0878b3d0ea224dc59f8931178a157431d8f9d15e61c148ee4301815a3adc00286130c2a005c73d8015008a284423383011c96478c00a801728150c0673d86150c26005400b8a11008a119c48e8eb70c1e4864180911d064e0f4600b8015000a55344d88d83215218f41c78d9c860318543098e7b002a005c508804508ce2474002954d0f5e10c46c187a50c7a1bdc73c8c24815b0f440568005059a0c043d88bce972f193c3488e7e86030014166864f0e42184c307830105fa119c7ae86c2815b0f44018860f000a02b40a29517172e2f569e58aa305262a6a5cbcb9707a200c43078005015a0514a8b85fd17330b6c2d587511703175c2ae8931125e24e46148bc518ee238c7348da91f263cf4856862d0c6214a45c045ab94262b044cd8a73064e1d442ae8931125e221463b86471f2616ac79e4b9787a200c43078005015a0514a8b82db0bfa25fc4fb89bf15122a3c54a8a6513eb0c9c3a88931125e24e46148bfb15f231dc4718e6920de428c4fa84b91d5e043c20f859929460e1a056c3d12a2e02b456580051526175c3078aa10aba275c16d85fd172e232446e8f3d1b6218b4318810f0a9e256c734817f1a392e5e018860f0c9e1c843098bfb0ee21b1435e93b305f6487426484668b8f175c2ae8931125e24e46148bfb18ee238c734906f2a8102b600283d12a2e183c2fe80ad27964522056c751173215741e8864f000a545c390803105b6185430985fd126224dc4978939178a2fec61e8e6f107e31dc4718c111f263cf485684a908ce4ea411382fb0d7a1b0c36284fb0b8e4a9c0568d711e7a04142ae8a491b62043c5188bd5172e297a5eac55d215a549c81b8ed9207a18d4641895a815b304453993ef275a28dc3b9862d021e46440568ed897330f440029517006217f454a8a650ea224c4497893918522fec57c8c7711c639a48378005006229943078a89137e27dc4bf864f0e420b6c30a86130bfa0c9c4fa84a908ce4ea411382fb14761af436183930d8a13ec2e38d350706461c953810514a22e5e075939493eb16747bd810f1b2e3b6484543d1800a0f444e2c2cd0f6245121e8c60f0bfa00145cb83d1157e05145ea8999958a2b2c5498aa123ca2fec4cc43d1800a183c1e88a89153e2e5c54e82db2a3a1d444988937186221747378b3f161a2a6c93b86c7005a279424787391fc20924159854f29861e220cac45908be47bc90182d7032a10621e8cb97000a0b6c2fe8b9907a227144e98abd29ce1d44498892f12722f1463b88e31b523cf47c98631024a12e40d2924a938b1d444988937125e24e459f8c7711c63cf47c98fc9178a30445fd855d23ca2b0432189c515810f465cb85fd05b62e643a8892f18ee3cf449c88e31f923e4c2ae90ad12622f146088937167e3acc4fa8abd156a2e247ce8af30bb20f446d449f5972e2f547598c77263e29b425b89f497ab1ebc21983ff13221e1a5ccc00515222a3c42cc6f9151a1d44363802d126224dc6188e6f167e2c7439c8b0d15a20ae41248858972f00143079195172e2a8457dca9f19d22bea5cbd1950bfa2e5c5f18b97232a00142fe8b990ea12e5e8ca8b97000a10cc16d85fd15262a445328a950d9226fc4fb897f14ee43143a88931126e24e45fd8e6f11c641bc69681df1a6e1cdc31a83e314a20c2437e81cd08ae1fcc1d08a22972f46542fe8b9717aa2f8e5628acb0d92175c3b8894b11c6375c5414bd58ea22e5c00291950bfa2e665cc94e719012e664988bfb23ca24bc63b8f930aba42b479e893911c60b6c542900d0aae12bca768634972f0ed4002919505b617f45498a9102562a5451d875112622fec6968e470bb630a4734893911c624bc57c89371cde1b244df89f712fe29dc8628d370c6a1cdc18786fd20fa0fcc75781a5034e)) (q (ReplayFast.packedGroup 6 0x2ae42ae8ac10ea224bc63b8ba715f224dc59f8e6f12622f14618893b127229cc19389db1336284c7ce841d0b561f2c56f88b108ea02741c384b70cde035a1bac0ad001a046411a84f90e3e193c776938d2a090cbe837943d235106de78d8719036d08d6002811917aa0cbc0028119006200843a8893117f638ac49c88e3125e31dc57c8937167e2f141ba8b65182213a41f2847f226e175c4c28775213e0684385877107d614445888adf0b8e262411a832724be08e4106859b070d11fe002802102322fa206bc3271e2e035c36e950316e11076382948087cb29cc73a8a6a86eb00c4002897f13ee26fc5448a9514ca55345478a8d064e068431d8751126224dc497893917f6221459f8af918ee238c84f83750cea164c2c78387083a27d21bac5650ac608e411b8b3d1aee35642ff9115103a19c40ea852d0c690cbe0068031015a3c6c38c864f036d07e60fc8242835f089c8fa4119aa2e0032010c00d006202b400281190042133c38f84f916c22bac2e882c902c605ac03a832f1249008601086a106ea10e40d78c58865f195459342018e3e3a6208cc431010e02b4006847f006225c4002954d1c9639d408c40218e3e00843d141af82d20f1c0d780910d6a31b20d7c7df169d008627c8020810f02b4197402195d6515c3be829d0d7d0036002800d00422a4c0438a7115962a8456286c9064e3e0c7a440878042003400281af157e2b2c5628aa1152635044cc86c923ca021c4a4890929a21c320d7c00d015a10c40108acb158a2a840028a930aba175c4eb899700621eac6a086f70e461b248f286a1128e252c0d08169117e238c5748a5d063e341ca9390211e9234cc325863d161620740ea8bc30aae3932017c32714dd0086006800515f60014006802f040200842eb855d25be1d4496b8931126e24bc6188bc517f631dc6d491e5035e1dec2748ab5030a2e9ca688c21092e0afc631402193b62b1c0108ac084032f8c54440bf871e294a017c0bf005e0034100432d9c0e1d52100d2df15b902fe017800d1546157405f820114e60c9c19643b98fc6344c3df8c0b021a43b2196c06d1b45080605680311d320fe41988723065a392a05fc55d158e276c4cd8a1314be0e3c18f8755126224bc5e28c3d10ea2be463b824d174e1bbc53982010c7a1924325849b0baa0f9408680d9017e0ee469443e596161efc689881905120f941e1c1590785126e3aa8931178a093449c88e3208e126c6df46ef8aba297c1c78755125e31dc5d38931178a093457c89371cde30c40568e990dee297c56389db1336284c55c86ef24fe2bfc4e2810d1a5100be002800d1512001454a8a91015a1b244df89f712fe00c43c487a914ca0c9c42c85250e461eac20d8ced0bb617748628751126224dc4978bfb1cde2be483790a30e6e1d0437f8b0f1d5e0e4c0174859800a2a5454880ad0062553421a87ab151a1bdc57947a9815a00c40028e9907f20cc4391832d2a991e263648a51279e1d548c38a65137e27dc4bf843102561eac51d86f70e461b24aa681a124791c368e986c914190f46329895c865b05a421c83da801b0f4400280ad065e051475987af00621ea43a88931126e30c461e8e6f167e0cb4292800d13f6270c5448a9f153a2a6c93b8a67113200b41c78b6912d22bfa006c00500620f440568eb30f5e1ea419781450ea224dc59f832d0a4a24bc63b8cb5126200343868a91156a38dc540470d8ea224dc59f8eb328b200843a88937167e1c3442c400d951e0034536432f8f5e3362196d21916fa553400b801500325164010891c801b21746188abd0aba273c503898f15663a7c58e90b9065e0cb424787bb001a1efc44a88b1097a1e247c986ff0c063952415c2c7055113a625c8b9880431d4449b8e6f0df23e9c2ae8643125e31dc59f8b89041a2c348aa8931178a30445d3823916862b7c79e882b09d21b1c0168e03004122666fd8a9b24ee1b1c01690b9091e008425d8899105d316621c87aa87a300c405687af0f4e314c21884352432549488e8017002a006419383d1123930de366830f0e71302e7578b0b021a33da5ccc5ff1f252d9601e8039013a270a4e2c6c713ca1ca439c82e11db11d8e17f8a6e8e43194c11e85448c2b125466146139506125455b4549aa9a006400b8c251b0619f448e4031800a271405680050062185421990950f561c8496c4251895239aa10ad06b06fd00c60568549042a0014056803104a21bdc6ee861316ca2e6456094130ec52d964bf89f7151e2a5454887510d9224c449b8bfb10ba39bc59f90a30ee23d9439b8dfb1152176c236852709cd184e5328a7324e629ba10ad517042916565328a6b1cd6298a10ac0ad006208548ca84378f5e54ba17fca63217229aa10ac031042a299c8ca8a9d153e00145448751126e2cfc498885d1862190ca8e89c313060c9c78b8969110a157c3df88ad2a3a2a6ca8f89e50a4e1e22018c613015a10dc00282150062165457d8f050dee0bfc5b28b998ea224dc73792df0e6e155c7d8936925392d96962812b182628ea579cf61197916560568613000a0bfc0188af3151d085616d80050b1a18542ca8215157e0514018899995962b145498a0f13ae16344cc8d4123ca1b242ff860312921f2c48488b108e23d92579cb65128e30a4954421595e615742ca8215000a185416d87511262) (ReplayFast.packedGroup 6 0xe4c17442f1800a18342cf830284ab069c1f342418aae375c39b863503060902126c6491109090636586cd0f8501a60348ac5000a2b3455b85fd1b6e254c31e89d7132e090454989690df636dc4a9885d16be346c4ab8e6f12aa23c4363863d0e6e431c332854f091e11c40f18f9884832adc5628005159a17f42b486fb1b6e254c42e8d1b12ae39bc36387370a9e155c15b90c680d317f40028069159e2b1c12a8ab880d301a412085fd1e2600146de4241a61a179c2b485fd000a2b0c5648abb062a53ac55d8a1713be267c5528751048224c449b892f097212dc6188e6f167e31dc98191dd1e2e2b445a188891aee1662034c3750bfa0bc40348deb156901a617880050cda093430686110bfa10e412a8235015a10b403442558df636dc863863d0d8e30ec4aa895312ae50cc478885d1cde199468d8b5f0e6e095415c852708e20b74a61443985e20014336824d0c1a18442fe8deb152208d40568a5b0ea20ffc2168931126e24e44c88c311cde238c16d8a0b13262a047fd8c81092a28042ec8d6b0cd61d047e282b9161d0bc60028751126230c497b424d8bfa1d44498892f127230c45e28bb518ee238c7e4843927ea36dc1ff8a91156a2a7c2978c650aba36c4086810f1efe093452d83a1066209a46658623019e14946618575092a17643fe424d8aba45b44c9838f049a0bc436e8b1118c6207c76642f193a6264c1788adf18c633441098d9a8873277c5648abb152e413c5529303005a3cf4aa88203021a10e453090fb135a29d221cc24d15fd0dd62fe8375086e18343088439086e179c3a98931126e24bc49c8c311cde32d45da8af911c64fd46db8c650b762ad405686c5085a0bc423a8069866201a223ac5e70b761b1450589d30b1a15a43368a5b063e11d451684e315be395404488b3112e215c5408ffb190218d43a0856703a60c4402f85e288eb10b42f38d8d0b622e147fc874d090a49642fb83d7289a0c5c11f918c886f10dc21cc395071e32e49fa8db7145a1a5c52d44378bce1d4c498892f127230c45da8c7711c64fd46db85bb156a2a7c36282f11da636dc54f8a0b13a6264c6328adf086e3fe424286630e8633440868598886f31942de89d302464e247fd84d886eb179c2fe800515922aec14f83158c22183491282db05d24c741ca925514650ba6363863d000a285c4ef899f0ea645e46cd89371272121473788e31ff22a1c2d88557092628cc31a89e50e82074c0e886fd05722c4a14fc0050bce1d444988c31163a12148bb829f263a0e5407b8a32853f2a944978c77126230c458e893911c6121457c89371cde0a7c1028a60853f2c7442583c90d8e15a4394831f1cc60a7c4f287390aae3d1445b429f8792285c4cf8835150e155c8068b0f0e81011e02384de846b2b249fb8ac484032a5c8fd8aba82db184c5494161952a4b7c0368ab91f022a120a2c9170e8102b600c8015002e2472010c6df05d100360ec94de800b0014056800d059a353c0068ec700410466193863d1e81035e9ad940e810f11f42644031a18a22f2010c087001a00143c082cd006202b46298019002e0082043c7b10019008600a8dff1dce00540b684fe801b00340568005010e0514018811900420584350820101ae2ea20b0c00512e21c7c27c8c0d15da24440b082c90bf64e348814201806204643508201095204640028a93010e2b2c2eb800d0ab61bdc55f8943156d08060a28119001a02b478d84c72a49051608c80051526021c5658021001a2b14100917f09c2051455f865923c90516056800d028a0084100917f09d6467427a8314840300340a28119000a021c26392d8828b0034056803102321a840a28f050dee2b140028a93010e2b2c2eb90dd1505021ea8b8021001a02b4043919d0f5e1e8a043c119015a003401886a1028a3a4a010c119006202b404380210402133a010c087023202b40028e9900421c8c96c4021815a3a640188020823302b40068119046a46747828375000a0a7c27c8aed059254fc881429f801a08d4002837525be0a7c8bf84e1086e1d444988bfb10ba38ac43c929d1eca539a21bc119001a08d4056919d053e45fc27a84eb06290f5654a829315190c562d18ba9000a16fc08a935f248651ec343823d0d310a7e1ba8119001a02b429e84c70b92174c18a423586ea04640028ad706ea003400283d508623c1411a829e87ab003408c843121f10dd6a8b8375001a02b4043843686eb04643d788e68233003408c83d5015a00c404e8dd306ea10e400285bf2a7110e66e98005022e2ea447484cb07cb0b24a9f921c87ab545c08c4375815a00c40068119013a10d478d4119815a0034018809d028a046442c8f05046b1bdc96f8751126224dc5fd8e6f289a1cdc8f28f5a836f29ac53993ef052505160e281c10f422ea208cc0ad1d25035e77085a2813b00549b040218e560034056803107aa02747828005004205a46ff85cb003e0b247b4409d88724b8400c804080433a845b18ba8801b02b4002800d004202740a287190c9e035c27c8eed2a0e4e34a8b86f481af003401080ad000a02740a2864f006206da04ec00502322f540068021023208d405683750e3e25c43d18441013a13e43a8893117f6035c2ae83e50bae1dc41498e3b1c7a295c31c8b3a81af001454682930ba62bb204ec9710836149434d8005152a)))) (q (q (q (ReplayFast.packedGroup 6 0x22d44418797184a12cc76a867503623522020c30b0d422d8c91280170032005402085fd1c1508be4978af904620e4c49b8b3f0ce61d141c1837f0362191433b902b18ee20fc72c810b021a356458590a5045d2cee1858bb90d4122e65b1922516ba006400b8015169222e446788d9067a433c1fc8b4306161a845b192251362392c3a8892f176a0e7c3cb8b3b08363df40ee8bc891730c2c3508b63244a005400c8017169226c47258751125e2ed45a1916f072a1fd457c893117f622d44418035064e2b9c41a88b90e912d0e18586a116c6489400a8019002e1d444978bb51686233c21087c296872d2461280150032005c4d88e4b06161a8434b8b4311b12d2618586a121520e3c5a48b63244a0c2c3508755171324bc5da8b838f262d762fe860101392d265b1922511ab005c00a801919f922e65b187072449027604e92188f87006400b801518aa1e5c90c85fd008115266c08676861730942a4921906162df45b181f724490c2e00b801500320c2c46a869116c62d22185cb63244a152490c8601002e006400a830b0a92486467e8d7f002e005400c88d90aae22d4441895712b239bc47182bd1f721cdc806862d28361f0a185c017002a006446c85570a92486445a8883006a157424a88b9000a48943008cfd1cbe1e4c4aa895712b222fc74888cb1cde238c7ce8c1d06160a322a4c017002a00640228a11226224a45c485b3184a45bc2ab8b5d0a922e6434888d91706416424a89f518f630740568331113a119c04e88cf176a28249124549802e006400a91310a912d765c48017002a006489887610a932d7400a8017003244c40228a1116921a3438c86f70a912e6600b8019002a44c45ae4b898032005400b8f6a96cb48945b1c0051d7d2d761668ebe969f01bc14e919e849b158c1264b438ea224c45fd8bc51862005400b80191252478c24a8775194215ec1f180cf2062080c1a5925d21512cee00a8017003222d444180351252478c65c87970fea109c3a88931127230a45fd88e31cd235c43ba857924d52c9e2c285c109052c0e9108b6695ff168c2d486110c1a2e4c750855909012bee2c4851d1d792bce0028aae95db2a5c2eb8ace95d74fc486a81c70b512b760028a7a95af1de423a8ad19db6164a506c6cd210d280606e857493eb12542ab8c33217122661998559244e22621d4c7b3075127c61d386910ed216bc53d898113b32a2c24a8aaf09b24b1c58249d5a2b61a2a4e2c0cf01ee15d454b49999eb241324c8c9ff000a285a0fbc70103ee18043a18e60875316d41d48ad3249246fc28e85f8931f441488c498580de17e24b8c28b0779250e87286ba9277194c6a9803f012a472a492d04f000a156a48ecaa7155e1b3c555491193b22a62474ca85092a2ae2473cacf1ae22a5a2adc55b15151dde3cb895512a6232c5fd85970eee2a8a45bc7e118fa02648b54899838e168a3efc7b30fbd1e762d485a3038e1e723d4c7a922d51c8e8f6872307b522562e991a290b3155c40fc6c70e6d206698280748ffb375c53147e18b5e1f823efc5af202e1d9c5e58691074e1e243ef87e1a1ce2daa3efc5af0f3a1ea604c81c718fa44023ced16b0236161c00e85ef09411e262c49231018200745b593fd0b511d9649e8dbb28e51cae36d91588e470ce45ae470d84221b6488246ef8ad216d48898cce896312b42588ae28617155c8068635034a256c0ea881f16221b7418587408d972dc439c8d1f057209249e246bfa3422c0235ac6910ec919be4fe95548cb329d45338a4d0fc2287a325d09b09fd192660b8e568c1f32ec55d8aa5209e183c564462395262adc5509287158a1574307461d850209fc18c82248acf24c44a985668bff1d2c24145fb8f5e10d422d45f781d626c22e3caaf1552355455345ab8c3a0014311459b843e52ca2c9c5210be904de1d580f3026e14b22b3d3f526c5156e2ae8a988a5f086c199840f24f914b690194f900e9144611f8317050113a63a88aca89b32fcc55744cf8136025c18b8281142a115a25bd20324a201d225acb031549126e1cd832513e111fe6b98598875303e41d485b5238a054223ac40f0f661e1208ac1152426489c347443986620dac8d780f905aa01d221bc78115610f9e0f082df0572367a1bac23b106620dc3dd80890ac617fc25a8596862b07fc3a589d50d7a146c36142e9800a29a214fc5e714d109061208005159e2b1c37d8ab900da4b7c4ed875129922794498892f0a4e30c442e8bb5259a1a946db879508e20b9c67c424180d2090414f8751126e24bc7378bb5062a180454f85e70b92172c8288ff922ee16c4061901b1726103c3c586c5289a41c45c282e8862b4fd42f385cb0b9216ec3628169166a4144a268ff920e22e1421b85b11d1e406c30f879c853f09040348deb0df6179c2e484e120a23fe414f92950b62406c514840f072a1d643c586c51b290a7e3638d950ea10906034800515761d444988c3126061214120800515921b1c3a889371cde14ac2f385cb22ee030c7fc802d0c7a2a1c2ab89e50e8253ac37f82b915860a7c2d8935f20362e4c174c61f244e16b214fca1713be2a94102860314c23abc69e8d8a8483001455d8751126230c4981893911c60f2454380050ea224e447189371cde2b2401686c7142e267c2b48de30aae090431a87410dfe060c15c829f161e) (ReplayFast.packedGroup 6 0x24e04983f907c602540c585210a362d0c07b836500a211943629391032911961cf8691297e2fd20cacaad0ea224c45fd8773155d024e04a839f06d60da4078821b032a0246048809288a325546554195812a3ba20c5c39f1efa480c40c4095831602545ae86ec831702545ae839f1302062c76d84510de212dc16a80f70329114628d852108a106565b186f083170e7c28f8edb0de212dc16a80f717050256198839f0d220254242851f21a606540c58edb096e160c07b91b50b021de43ce8f8b25fa2ab20c5c4650315065628f84a10dda1bd44e4818b0d0203dc0289490812b1a4419a83330e960654039851b0a42162c07b835f00a2114437685010bfe4cfc049c09501260052280c6ed073e1a0c33f8279062e4612228c33506661d2c2288483244e08120cac691066a0cc4199839f240606543768edb0de21db422884b7063203dc02894910d061a042ff8b7d17121404034936b040a52542e54b8981324cdc0ee845696fb1d2c00287af0a023db43d14195a4061a4419a8333073e062c07c80f715de01d40288319292208fc34180430bfe13dc00a81950f6a10d478d8f7508ad065623081bb03292d760c5835f066603e457780f701e2193c1cf930717062d745be4b858d561a1a5c1c51f16fb01d45b1c05119892d763278e7f00e6146c8c284830d0a014413f418b8c9e062c73f8b5d16c52d0e1cf836b26b246845a14b65873e46dc37a4b5d83160e7c8db864f15de004c3748ecf19960dc4a7f8439066a11445ee858b08ee322c345871b04c6389c0eb8b49833e070422b418b873e46dc5a4818b16c6050c57780130dd23b3c1b8819f087209cc22b81c108752d261cf91b70e3a08fc5ae91b70c9e1ba4767868f21a6162a0c5cb49073e005438d8b6315de004c8958ccb031653fc611833508a213dc7b74b63873e46dc5aed53f16861bd25a4c39f236e075c57784b72a7e2d0e28f858a967708049454afd82ba173a579d1ef085e117250cc189299d28465798ace93f3303427c860d0b92064438d864f1dda24d4577953e9363001454c497d95962d4c5664929800a2ab2493c2c5063511ee23d801f00e6147c89048d9a0a2172403f85ab12fa147c70948d5a72249b42e748cf864e299a2c8cbb515f23d2c2c88ff09173082c0038cf3069a06147e748b5982e1b0a441d1c7298d1fbe01c803b05d91f0e34880028e4f0e8c5e846a18a3e16122c7c4951441119607c8aee882b16142c3851f0e4d035e3d984050f0e105406b80050bce018a20ac4050f0a1e1c29083310036105457080752216030c8e0441580de066c7f440d7880a1e143c385210662418c1658ecf00ea035c0cd81f31fd10426198840523e23c32056c7ad074611d42078779015a1eb484e40ad815a116c3d381971ee902b621a843321121184168831a813b1ec47e98e8523322d8a022c4150f0900d653e86c71501005e79b8a8c802b2d9418586a10212392c3a88931186222e482c8015002e02b4a298d8280331b543b8401786161a843a8892f176a01143c985fd013a0c2c3508751008a27e200ac30b0d421d444978bb5006a2df423281091c960c2c3508751126e39bc3e186f71172416400b8019002a163c8138393076a24c45fd88b511062364a0d82930ee644340c4850b07e51f0e00a90a9002e006420d858f07f2433c1da830b0d420424725875112622fec618803516fa22d44418a190c722e1432788d907b20aa46a68da5055e0624a2f83f28b1f006400b8015119e108418586a10ea224bc5da87c288cb1e543cb86f70bfa4834300921886f70d441a68185058601aa084c8d51172416418586a1002a006400b89b121522e247ee40458dee005400c8017006a2df40228a110fdd00d618586a11172416400a8019002e00d449389b121520e643ab892f176a2d8c9128b8316c61c049124041872608c450240358212005c00c8015008224a418586a1117241645b192250ea224bc57c8bb5126e2cfc4988bc5110600d42c78797072608c457e838503621d146c4837b08ca350a2c7c30b0d422d8c9128e0b0212005c00c8015008224a418586a1117241645b192250ea224bc57c8937167e220c01a879120560e4c11881b11ade1d1432283830f7e02cc2eb87b882130c2c3508751125e2ed449b8b3f02122d8c91288b920b2006400b8015116a00d41188427085214d472a410996c6489400c8017002a22d401a8b3b0f2e2e3c38a86071ca9010618586a1117241645b192250ea224bc57c8bb5126e2cfc00c8017002a22d44418035072608c429a80410e8a0c7c193832b065235bc85488cf0e2a1a5c8b7858f0f7e395421481090709163e020830b0d4222e482c82310ea224dc59f87450cea12b4612404186161a8445c905916c648943a88937167e24bc5da82310a6a0e4c0208af91262006400b8015116a220c01a888515fa1fe43238645084e163c72a8b430f7d14d663587130a6a19da5a1d2191172416418586a10ea2006400a8017125e2be41188393070601147508107199245ba2c7c7f92102301472a41b18e8e1d0c6b7879115f901063a1830b0d4222e482c8b63244a1d444978bb5126e2cfc00c8017002a22d44418041243230142b285630362182c2c7940283632d8c1858015002e006402092190ac615943509225117241643a8892f176a301449b8b3f0e86)) (q (ReplayFast.packedGroup 6 0x1c7433f8685002a09fc13d814106322f04a9f807f1f162ac48038792823f0e7c02180690c9e047c344836908fa130c00f864f00220e7c19886c3126a3dbc09b8501062e4a2208fc04308fa007c11f811f06623dba021c06901d6024c00889130c9e0e7c09e871b02a21a3c11e804309ee17fc1b4413d8022193c1cf813d0d0e1a3c348823f04d6075c00a81d9086a4df20b8cacb152a23a4661415185aa086c37a80910a36120a09ec0690126244c355871d002a193c1cf80ef06d217fc99f40ef8c9e2592034c64f073e0dc403481d901de053408ac71b01e71c7400a40ef80d207641cf80111f6a12dc28d8371040646dca9f94ff01261b14077809b0e36130c2a19185012224cc7f48aad09b233ac07940efa9fe0e7c3278015027a1c7418b823f172e2d6c15184590f6a001478d81710b56489c08a939480d30e7c0088fb5096e146c1b891b72a7e024c32786c501de0c5c139826304e21a243458545028e054437b87190d5a00549f585a1038a06fc1ee8ab109b23e2c0348793195e4d420a6c68704ce1a3a09ec64f026e2d6c00a40ef873e115ca7f80ef06d504de87f82fd023b10bc00a40f395962a1455c8a950ea22d1c82440ef8836193c198940d21fe1b0c37b871900d32ac426c932b155d00461cf840f00d203bc00886e915de1bac0ed80f31e220dc4a7f8331066a024408e87af0efa067c09b84572372070421d817309f62d6a09bc31704e609c45a181bf028d0476230845b062e09cc1389167168500461cf806901de025420780930d061ebc3be8137236e0dc41b594ff17da3b6c48983350ace17fc08e922704ea16dc008814c826f1a0c3be87af073e01a40778095012603cc075852f026e244c08ec14f01221d3418e8331027a12a423e8623281a1d447c5811c829f489c09ec6872a220c0a09bc09300d203cc48980eb0a5e0244341877d0f5e0e7c0778095081e053c09e92270906146c2968137027e16a209ec069073e03bc3a680690d06024c07989130f5e0254075852f01220cc409e8099013619e42fb413d86be024c207809500d20e7c07786830f5e1df407980eb0a5e053c0eb8193002a0c5c22b813d04f1064e2078069012602541cf80ef0d061ebc3be80f301d614bc0a781d706620c7404b81d90e5a53e4347823509523e2c0c9862283af08fc1358e830029053e075809101e60e7c20d8965192a0da48d3933703ae16dc307868f04de053c50a460f863a12a423e8623281a3e2c30741d7a44e1a3c0eb8a148d07024c341800515a21de2341c069081e0e7c76d86830662210c29084b700ea0c642308459027a076499b8a1529211a0e1cf840f1cee0da22fbcf8b155a064e08e875081df1d2c32886530bee332a034c40f073e01a4077819286031a242a2872c83270254049819300d2103c1cf830106e20daca7f833110860244290936b096e065c230845b1db60c5c139841b168617ec7c5868315590c060348093242a210a0c9c09501260c0437885bf03251bc6034840f01260e7c4218521242a0dc41b594ff096e1d2c91381970d16098c230430180d2103c1cf80ef866a332c1b480ef05aa01d42908842823b24bc9578bb527ea0802034c09501260e7c08e85bf00d2064c00d801d066a332c3a6867b2731064e207839f03260c041b4821b26510c0619993288327103c1cf811b038a06e422b827311320da2034c7af012a024c207839f00d2064c7c5836b06622ab43788751125e05765da8c7702ba1e5a0c9d2d5032501a608e877d0f5e0254207876d01260e7c180837125aa172c433806886030b5410d8267046b1df43b682350b922fb427d86b10d560c0479342359e6a01a4327874d28620cd400a809109f601fa0c9caad1f161bc43a8892f176a31dc3cb841b182a05762109282823b1ebc207839f023a057478181930e960cd42b39227060602649f88e8e8327103c1cf8f030efa1ebc04a80930d8a332c1b4874d25aa080c16a86390ca2442c5f688ef2722253c2fe819312aa23c46148aad0cca4cea0c9c66f27ea2b3451983951b350576327874d15de1df40ae819301de193c73f8095081e0e7c362833306620d7c793922710ce2d0c34386f703ae115c184900512321ce20ebc1c91d6905763278e7f15de103c1cf837106d653fc19883351e4e489c5a1868b03ae098c5a4411d8efa1ebc04a840f01260e7c11a864f15de39fc08e837106d653fc19883351e4e2d0c0eb819f0382057422b8f8b155a098c378943f0d1104760498095046a193c73f8aef0f5e1df41cf818d01de064c40c833306620d7c793811d10ce186c7c58aad0de22d0c0e5841b19752d0e32780151a1244d240ccb1f04691a0e65d86f0846b08d42078093073e1a0a378ca33154a2a5c1ca810b17a51a0e76d8c930de108d63d7851f0a361ba411a86830e9639042b3468380e608d404d86e90e420aa428d8093012a1df41cf86c50d0508d604986e90a3601cc3d7877d0d8a08d22b3c74b06660cd48844235812a0e7c0288ff30a220aa400a8683063a0cc403f8f8b0ab62ab465b856712aa221411a863d0cdd1a0e2078ccb06d24b5410183df0e9a4e4431c8aad1b322a9a04ac6910f39024e1cf80950316147c28d8521289e024c20783690436024432884830b0a489c34182050f3b1ecc5fa4683873e103c89286910b79160e553802d1555) (ReplayFast.packedGroup 6 0x53c25493092572228407ecf5101fa04620a7d2df1e0e1bdc7a885190232377c07e806d152a29cca338a5e81fb4b7c435863d279203f41f48f4914a503f650f8a4d27de4b041a140c1859a24ec0488005059a1a44390823d0d121cb417c8051075a0a0201fc2cd0d2246ac060893b007e0bc42dc403f818200fc0a785d0807f0b343488005007e0b3c03880fd05fd053e00282cd01824b5417f801f127646ac348813f1d16053c2dc42ff8ace192c04842cf800a13bc01f40c1827e0014984833508ca080c0028063027e03045378a6b14e64fbc31e87d081830b34167801b066a0bfc7f480c1163246aa5aeca3125322d7258cc13f25be16e495c8b19128e25543b88ae70df6509a58cc13f25724b7c00280631632254c5fd8d7117b92c6621093f515ce17f48b285ad09522f4a17fc13f000a0b343488dab066a119496f83a700c60f8c1b2844d2612014495c82810ee6089c4a3894111e233944398b1914de0bfc5324b199dba407c0a98e3882334b7c58c8ac914ea2aec4928acf15da046258ccb1927ea25544a988cb17f64a0c97d806d14622d769b28d1515452c6694c8601153e299c9e586fb19bd1196166929f00a21192167c3a7059a1a4410f8b19066a4a7c1678c96963301bc03980fd096d27d63a5897986662d7209fc13f173a17ac58c89790f662f6c1688ad5074604fc3d98ba9059a3024002806313e92b5623084590376422209fcb9d0bd62c645d482cd000a018c1d789790f664ccc5e88bdb0d8a0b445cc8461027e46dc56a4bd594f22a6ca228a9e973b2e749998bd4802f005c5e48a6497ab2e745d482cd17aa1ecc5cc4bdd802e2f22017c02f064e2994535944514c52f560028ba900c625e43d986c510862b525e9ce91214e445a5e4ca97218a45947684b9d97520b3400280630f66302442189f5849e29bc5328a1f14d628dc4fa8a6295ab3d441278b9c9277194432980908c970e9c56a403f807e3bec49d864a97871314783403f8a821cb4a918097007e34224d2ca87134a2b0a5d4cba90f66351a5d4c5e726f12e661d886b497131eb475d8ce10862148413d4b05959e2a1c5828aba970b441c3324b838e120af22c7cd070ae6163c5144b7da0c228ca50cca1914ad2d96737882496c72d8c39680991d1d2d8e91f87ec96bb0cd4913893296a7254c44f8557171e4072264c4c908fa007c7b78f0e969312bc26a4b47988e04ca5a2cf8914d12d0ea9a923296770ebc5684b35953230d452a4b31aa762a5a594c63d154d03360668090964b41ec52b4ad1951629545538a2714f61c3c51f44438f62110a0c6c331080a257c1ef80c3031a042250cca4f21722942457c28f109a22bc2824a158f4e10d400a49f1800a28fa4eac751189232421a4c3490aed163e2c78a2292cb1bec768493393aa1a1a2c9c3a5282d133631884cd0c5914b63c385930f09105e20b852c918b2aec0028aa6916b294c52a8601000a298244cc10b072239746d8488f875e2602433c2cd155d2066199833501211fae96a836a8eef1eb43d387498f4a543c18dc5470b550bde22d846105ee0c6a37ac6911c890ce619c80908de3007c3298fea81cf04cc09a80b301cd0d566808931187a2f1406f839b0dba0d546618b450e8e28621aac0df073633cc330849b06aa062489c46cb8e06519439b46b38f761234588468586620f7a341c6bd0a821b0233fc71b111d19e635e86c30a3613f229ec53d0d85188e03e83da8c1f16d48ae45f7939251cc8e391a28be7540436e86ca8b6f2a1453e8d5514fd16864ec8aa68a5f2c948b4452d9db61e1228fc619002914063f5862c88771e042f9812b07fe33843d986c50a42482c604843115522ac43808a7b1ee22a9a181c87714f509fe5948a2684f747bc3d988c484f347bc1ed4273863e1aca137c6070e9108d63578b350121075e152949e838b1c542118794832b06e40cf419394661bec5164171a27600520a8c2d5044105069f890d481df193c38c88b508cd01a6034869101de4a940a081510c9e146c8728b8482a301a407792a5073e1a443b4864f0126054428f8171066a024424184c50b7105c60398071254a193c7f48e6701f9054603480ef0022024c1cf8b6502a20da416a86f482a30cd474b80fc82831a445fa87b1172e193c008809300c6399c3a68091168613ec03f8521242a2d92077c0690c9e004404986c5081a480c8d083f90a3650543488bf507f20f8c3d880ef13e22a9a077c4d90ab63e2c0778a31159e2a8c9a88f2281df156c3b989471282232c5da928301de12a434386f702822d4caa840ef8b2e3d2c55240698c9e004404986c51f6a010c1f1920323420fe428d80690d222fd472287b101de156c7c584d902a21bdc34384a915621ddc9a88773128e25047488bb51e9616520a8c4d9155e3e2c3b98b53128e22fc59d4141954a2d4c55140ef8c9e5052034c0432406146c1fc91a107c6024c0088fb50d8a03bca068068827b460c4c540698d8a01a409e8151272205020a8cacb157223a40b887510e862cc209ec6c500d2033c0a08acb150a2ae43a88931186204f20a0c6c500d21dcc4a388f118521d4455b8a83027b412410193c281df0f8c0ca40699526453c54a4043873e01a4075804301220ccc8fb404380d203bc021411f854619e2021c043098611f4262806900220e7c08f86f70e32))) (q (q (ReplayFast.packedGroup 6 0x1b2e31d86ca927f180449f4999800a2662593c00529792c660029344887f070c21f42f19032551a077c71901dd0a66178869284f7059414c417384f64de20b7c0051f8103c6874813e812303c4048415f82be02420b2c165012103a6074809081db03b404840eb81d602420b5c16b0121032e0658090818b031404840c981920242061c0c3012102c60588090803b00740b740ff803a05ca00dc01b01fd2c0e00d816e8237006c08d4ae594922f9c54249e99c46351217fc39f05fd1e9e3d38ab0934b2ac45548a7b03ee2a6249dca55000629a23d3caa90da229ea38fcf850b450c2e3d88fd30f461e9c38f8435061522867788d3690f30e8c3d882f690db399c787809090d71c04554484b959e3a9c5dc481da55a2d6a3f6c1df1ae22942396c7511c1624c4497860517f62ed485e826e861b42f41868f288e433a1c7d346f38aba306219cc337067104260cd8ecf0bce03c416381088de31bc43c245f5881e210c3c2819b1c920b5457785210de617d22b5c7430ee215ac33146f18a42116c22c819705a201d2077c64f126a03ba325c40f00221e1230ec427106a1e62294cf931b7e18c4316884b03aa14a440e8893097917364978b81176a31922c0c0f70ef20e8458091b71d9d159e0c081890c6114ee07a85e90b0d0b9602982e50a330ea46f744ff8b6a1da224ed0510939134607d89c9229512764e4914b0d75119618f863b071640421b2c7870be22b821a1c31f0422364219ac5b3075e1da419a8bd1005e3634959937b244e31fc2d48921164e4ab407d8b030dd90cd649d867b1e850bfe206845685e3053434a416790ba2fec36791c31b4a1a8c19885d309c250320a6c06d002e04fc376816701f6001409f92df029a089425a91a30ba61dc44a48e6f05e22b24561913d150d0bc696f90711a8a16da112d2df044a41c447b85b682cf04fc036800502ce0e9c7fa82f1002d059e00b806d027e059c0028ff505e30b3c178414d827e4b7c759814c85e3001409f84b525be1d3c94782250c024a342db8e5112aa254c4ac85d319ca232c5fd88e325f60fbc17885b50b0a121499042f1863e2df41c6810b172a1fbc8768f7b1f9208ae25787f2844b2694564416782ce4a9409f8017059e01b45e08ad300a21bb4a59821f238e0894a27858b264a024403a84ef1e9a14ec057926728321732112c00516fa4a3c242858120a20dac2e483310bfa4bc400284b525be3acc11284d1251908960028991133e277c5618ed7150d059e1f1800500da04fc37692df002e15a40b3877312822ed4112822b20e20b3c07d91a3238e0fec5ff8064859f16bc1d6876884571dcc4a489091cde251c4788eb3000a2b245618f6715761be47658e9b093a3bca112d2df1d6612d4112928d157508963b98947129225044788b4b1cde24245da928d15922b0c7b38c9f1d361b2c15b4167827e01b496f8eb3002e053655c813f000a2b3c2b4814d02ce4a620a6cac1262a2b1c86490c712aa254c4ab8b4b10ba39bc365814c82cf04fc5608005159e4c5456385690bfa3b9488084a918ba328c47c8b4b10ba24640a6c8790e6e155c15b406d802e04fc00286910182040c2d7805100da36ac1d38ff325be1bb428881670506080c10f91c7029a0f8c1fc83650b161214112822b158e2a147bb8a72845708ac13189fd05fd098e84c866a844b2b2455d8acf18ce35320a6c14d066a38720a6c14f043e471c0028091059e08942c584770b921fb40a64225a38e03e42c0807515ca02bc7a64167800a0c6422691c7029e0c0413183691bea0dc42b382cf11a9053e3a58e1d127501b63488017020616bc0608051075a046411e8227048e04fc002814f0506080c11282af00da2b245198a6115762b3c377838d0fe232a4176406d8b5e001409f92df00da0bc42d78167045729f454092f52711059e2d781670df608ac17fc8f71535059e2d78a0b132628b454f82ff0c02042c47b8ded05da1c243b888fd02ce176c587422b8df61fc44758b2f18622ed44a489171b6e1dc4312873680db4b7c5638ab900da4a64647414f802e040c2d78691018201441d68119047a089c604851106120c6422682a9000a04fc96f814f0b5e0bc411582ff871a28b4847928114410bc68398a4f11ee294a115d1c70b5e04fc96f822b145a423c300943284570c7c0b3837f05da10840859355153e08aca1980910bfa499a0b3c86d19ca39bc4aa8d372711053e5198a61150e1bbc69b838d1a4e0bb208cc6f10c39040e1d6800e81fb053c2e889e9246103062da80638762003a017c5b3022e322200bc03f059a1bd409f800500c64c2495c886b25be005c31e94e71522358c6ef4017805e005c7a48bd4807f03041668691075a046407e8167192e0eb400e801b007e0b34348800500c604fc112807300de0b2427f8103281a01442888fe3002903f601f800500c604fc07e416782320eb4060801b007e0b34348813f0c1a131c99780510506542c1124119875a030400d803f059a1a440028063027e0c5c7a880fd02324c2402892b9002a486c30e860d0b5a4cbc11381050b96174c9ab894711e233941c3901f0ec62cc208cc611029d03f628c811901fa01b45ae8a7281fb03f4a3e414f803a02640b340c1800a0b34060814f003e24ec348922717864a6c5b1868a829f04fc00280c1059a4b7c01f869100c6) (ReplayFast.packedGroup 6 0x282c4e9877112962fec471880b0326375c5e984c89017357c5488771128e217c5228ad30b6a296c2c48211019e1f443a2838b06a107be5558aaf06661a4451f8b2914f6202c0f781e5954e289c0f2808b151507be37b8443035e1ec409186fd13fe261c4e38aa7101e276459a858d12220e4419381ef1142473468a841b1c09228619385630aca35dc3dd90a324be38fa407c3971339202e37d8ab08ddf22847234333a0e2102c0028332881753ac561433395520bf637c8aaa85b3176c2ee855711e630c44718917141a2c4496987f2855b0ab40028a8715921bfc37e89fd0c7a0534525813f159e285c4cf89df0dda03ec96f8bf30b16161406786ef0b6a155c5198049072204c4405880f1012311c6188bfb1cde32d457c88df1af219943b987711a6e283426e87f3031209248788384855b001454389fd159218f40a68a4b027e2b3c96f86ed0ba62fcc8e38da50aae1f444a4894b0406084473788e320e634dc2058309074632541b482d906660ab417e8d6897e7001409f9308842b00145e482151bc92f267538ac0842b1d4c4978af9064e20d45da893117f630c40028e3520de1b6409e877303be0fb410a8a07139e2b0c9dd870704dd08561938d5518421c0c31d89df142e517c58887e324be20b410a479f87d21e7a3f6ca451ff64e0a288c5af0b6600fc2eb8bc8807f1db42e98bf3007e1e040d78aed084201442888bf30f0206bca1386c9214e32b43f6451197e61e0416686910ba6193c5cb874d136e172caa580cb03ea08f48a1403f859a1a4402883a70a2226dc01f86af18b3193c6014bc997e61e040d782cd049e312ca1386c91791312e327874d103225e427d84c5194a17fa59bcb370902172c2e7853f00292cde0b48b3698931bec68d4c358e6e1d0415c82e3161d02d60728007016930ce08584a92392407a612c551158d19ee33d84c5180530668b5953d09421622605c64f26f5301600e833897ff0e2c1c88a1c97032e0471d4bfd908e214a44ac5fd2201185e6188bfb0cc61dc424288948a3f185c28f4b1b82d22ba24dbc6110c1a00524baccf519551b3e36b86cf0e69223e3058dce8f9f136458d40c7818e06fc58140c7818e06fc00e47139a261cac109866a825b31ac389812c8f8f12543a188ed1a0a0844109820b204a1f6468985130a1a15ec26f80df00951d9e2fe86ae8cb329340d78a711ea24f722b8c75117fa36d2115c38f063e1fe20d9c65f0ae106be11581b314ca298c5358495035e1d0c6778c04845706cc5328a6314d612540d78573181608ac0d98a6511822cbc3b188bf128e2f1446e8cb514c629ac24a8691146e06bc2ab8dd7183a17f450f830b14ea53dc3008a732666299a115ca6b0456287c0d98a65035e298c32c8a4d01be1c3c7468a37117e0eb44a3898129ee29ca32cc1b314ca06bc3ce8d5f14e508ae115888f14e508ae53583af036629940d78c4b14c6008c53341b397fe29cc32c81b318161d9c1d68691001e464c2d78a750456298a3b3ca6b036628dc9938f510cb2287c0d98a4d072e29cc36c81af12ee27bc4db87710f9e251c1f783f111e2217c335866506a203443e98d130926298a32cca631816030451b81b3149a0e2c7a881af12ee27bc4db808b1fa229d43d98a7314d64c9c7608557117a53dc3e787070e12251c4a083ef07e223c46728bb51f8a1fe43e341b3981606cc174c0c105c906ce1d18a1f0cb2302c35a8a370ece16bc53382e90722298c2ab81af14ea370c30081b311b63f1c5da93f48cb3302c5318557143e06bc32c8a370d2246ac2d78a6705d229d46e1860111be236c4658bb51ef64fd46bf84a90c9e348232cca1f05d20e443d981b394ea298c0248557035e302c33689ef136e29cc76094f7117a251c4a58bfb0e12311c47181b30ffa13266e1879116a50df678f8090846716d48f341af85d229d411981af0bb63012119c5dd180906be6028c1914ca174c53481af0b6a161c8f48584835f287c60c8a6514d2132451b85d3181625dc4f789b714c601241c8837d14ce4d549bf823314de1bdc327874d063a19642c580cf272225d427d84f9035d19666058a690c9e1db42e988d886fb0e4402485570ba63af48d180cf090a307444e88a7196a2ed440987d511c204d4098862718ca1e4c3cb870706fa1fcc187825e899330645328a6918161a441d680c100a214444c08a7314c60b3c5338a1f12ee27bc4db93550456024c11986f70df629bc3278eed09921a1a119c5570c0235fc4aa895312ae256467288cb17f639bc47182870b3a166425787470aca19643f187f30f7e109c11983868cb31b847b9877284574d545338601143e25dc4f789b7149a3d441c686591afe25544a9895919ca232c5fd88e321da167428a822a8cb31e3c60586f70df629bc32786870d1212a41138658983315a45ff93ee980720643a646098c12300a606cb2b0e8a35ba605c2e918151afe719910086cb0d9435f90f2981729b49a68c0594e62ffe0788a6897eb082c5ce8e9c97d3179c9614be38a722f8a5f3c5571a8a1d042958be385c63aba3dcc6dd041e412206ec5e101ba1ee23e0c7c124c52f76303896d0c612f4e3038d24977312540334ba9864a03641a84b9d8e861d1c81946b399a21994331820b0d652e56328865311dd2e0686b912696c7071c9104b5d8b5e16aa2f9c05f0be5)) (q (ReplayFast.packedGroup 6 0xe7412b821509ba19b429b84be8c53080c50b89df07f20cc464a836f07120e7c0678a4b04ae30bc09a810703a63542102cacf15761b649b18acd126230c410286290cc508165668acf15762ac431c863b0c7a0a4c5618ac90ba62364102477b87e217743bd4ad5885a4f04279948495a32fec6da4a1180fe16ac2e44a0d8ea227c65d5874093cb153c37e89e4833b2f14a65806680d708441cc806b1bf20aec3e9804c819b06740cc8afd09f603324d0c181030a04d24cec0ed0b1113f627e8a749187007c32b82ac90f3105c29641319ea23712047ca4b150e04c443c8a331186298404787d18fa224960b3864f150e155c55d91f9159e1b64558874d101a206427d88d111b24c94a0648d18ba6179445e86f7134d230e09887d102ce2a1c5258879146604c45528abb23f22b3c1cb8049142e267c4ef8557137a2ac40d78863171a3c2c26f84dd15861214254864f127a264a431c6d904220e5c479894b123e218c4d086651f8a0c3c47e87450c82124c3f1835101a21efa047c08f158522de57791ea90f3059c43c82e50b6a04c48fc8acf136a0ed4948864f15621d34959833909f6229c45b85e5238e46844d3829d0e361c741559169002922de32788d90b09229e4cc9381238d21e609887d1924a2a5c21b8aed160904c609887d126662b3a3e8c05302621f4454b851914c2292c1c58879157626f40d78335156121e602981310fa22a5c28c824f25211f462b4816715621e041668c4b136904c6098843781e22ac2098c1310fa20c7c54b8a3301be292c1c88aed159e10dc409c813035d10de098843690270fa41fe47d194c204c455882cd1896059a27ece3b14c104c62d784fd026244042d481c722d62bea098c4fd149628cc1c88a8700921f4409891a30bca2ac2098c4a90b5e2a1c51984850a3a136c75e88a7196a033c40988e102611f462d785d323463af482888b708ee059c327937b27222ac227ec6ef09fa174c86991a28ddf16bc88085a9038e306227eca4b14660e442d78a87009212a42ab84dd113a229c65a8b751026238471684c5094216240678131826204147de85a6811f2a9427e87430e8e023a27ecaa5021612cc1188cff224623443a2887114190ab635e86c10a8213f20b3c1931592059c4a48e6f150e0ab456782fd8d9235120b3cac905fa0ab45678a9703262aec558814d14962a1c31e86c91a8a246448b88f11cc63d5c530848507464c940b341bb8f660e8c207845908c206ec89581dc85fb2ac456491e5000a04fc56741e58d921bba0c9c19303de26340f288c3055a4c220f2c2fd032607948c9814d156107960f7860f03c90b66048836a83cb1f440c981ef05b228cc5168a29000a257443c863d03ca28c216cc7d103260b644f88a4a8fa3064c56e8a8685b3263417e819303de1bdc02482d90fa226745648a610aae1e741d18acf07a21a1c34484a9044e137444f889d23862be418e8a0daa5a2a921e8c74b0ca6194404883d0933b00144ae8a548fa32aec4ae8a5685b3064c462833d03260b6409f887915610b664c681931322284410883970dee26f40d784431592277c4cf8aa50dfe1bf431e8e6305b21f424c6c19303de26341c483af07460eb44ce90170b5e1ec43d98449159227f45438acf1466298452592df0c7a185c4de85570092227c0d78ab109ba12a457f499d931a0ebc1d683a303262fcc568498d83de2fe44c08193131a4c224c9c3390e990bf60c9840b000a2aa40c9840b000a0bf24aec3a313192286048895c8fdb0fe41988333829e1d320c9c1ef03260ccc3079164866715a437d8333158e31a4a738d5f20811f1632886530121064e3c786fb06662b1c38387090fda41cc0c988dd11b62fec5da88fd0a2a1f143b885db0fea318a3e2c6fb06663b2456341938f1e1fb483981930df60ccc56390710cda2284522839725be27f4108898f07e20fbc54086fb1416264c4e987070e121fcc30387910c022d4c6318c3117f61f12450c6fb11411fb637d87ed148a22860a68aaa8fdb091c0f7878f03260e8c37d8333158e282c4c989d30e0e1c2463480490fda227465a8e91176a246418788e10fe618045558a9f17f22282187c30f0dc234da450cc690df60ccc563878f22ca539c3c08d5f0cdd1fb637d8ffb18d207bc838878f07461bdc3f684dd09521a1c783874b0ca60f444fe8091092a4592199c13f068507be0f7813f15561bec19943438df62aaa199c1ef027e0ccc1a18aa8815b1eb409f80ad074e2b5c3bc8475179613221a1c1ef027e0bf2199c1ef0dee0ccc57b8343101f465428f434383de04fc53d833303de1a4409f880f06860b9456b4343901e07bc19987ad0d2204fc5558a3f154e2954363863d06863f44492480f83de0ccc37b8af70d22203c43cc13f15562a9c09f8a3f027e2e245ff86f715ee17f43d68f5114aa084473188f311ea2194471834d07c640a43c344c99d9e4684264480f8f5a105c2078f750f0e1e1443c83a309930b4456a433383de0ab609f8ab083df07bc15686fb03de001456487070e120ccc4fe8ac70d2229145408a0b1326274c37680fb25be19b47fd84c90ba6509c8d18a9f0b0a18043b0875b0b6a064c405877307c6203c47088db1cde2ed469b8c55061251a2407c6350fe6073415782f6901725244a58e6f11c634dc18787f2899300145648709148a) (q (ReplayFast.packedGroup 6 0xc24072808f075a1a444c08acf030e2a1c2da8051146615a466785af067a2aec08c86d91a6e089c48c8ce502160c7c1c68382835703940c381670c9e023c1d68691130216d40288a330ad2333c2d782830502080c113810b0356298418f838d070621a461e83511562033c13e88d90b1506ae07281870b5e2492072c1870ad2333c5438ac30b6a28cc0478247133e285c0b3855723f22b3c0728a6115761b64558827d035617f4a439147119223342ed85dd186239bc61a8c2083571abc2e4881909e6062a0c3c437152e2bb45678a871abe2aea072cac31466267c50b8569199e2a1c05e885b113a12cc519838d063e0cf40b380e50aae47e426a8acf090a0d3c1f183e914ea2ac413e858b00fa173c0becb3709f60ce2072c0cf0aae13542428ab104fa162a05ec4b302160e3457c8c7705da33fc25594870c56253205acbb50855002638b833d0012091c1274009817a00245fd81df0db20fa43ba85151a5a21d405a40bd97f60fdc0ef86d9156d02d605a817d273603940f181ab109102d60148bfb03be1b641f487750a261454696850910ea0c843e487e70582206c417884d110a085c07280bd03c606b2004cbfb07d21c5c3ba81df0a261454696850910ea30f4190833d1cb60d4c1cd8027030e1f243f3881b1002213405a856d01b222141df931d0846109400483c2877f449c9678603001103961f48321077e4e6c17390de816f275c4cb8ae28017033c2b490e3016e12142c380e514f6048c68085bd126e163465a87f70016265410b4717800a1c5c55343f797f6077c34e89dc85830b0490f83f68c5318a434ec0050d3a2aec38bcbfb275d1a765fd93af0d3a2fec1f4878f0eea177428488751566262c5ac8d2d0a2a428c40a884507d20ed49df8edd0842255434f912719ca407c11b823905211a7634e833d08421f0c001860f059e485c4ba8a9a8d3b2fec1b38bfb275e2a3232ec79f145118a65fd876d09b238ea301c08302b114265fd81df09fb1b6450144cb9aaa280a246c6d9141911a630089fa881724dc65a908487ef19748414385800a271a16ac4691f3d09f60028abb011e0e142f391c7159e09f41d880c1158618ec16a88f11d222d2c610820306320fdc5528d0d150e089c2ab84b324990fde002808f029a0e1413e85b50bce2aec0608ac3159e1b6416a88f11d3612145a5863b238e1d944ce8657059e309c54380650aae170446842d5800a2aec047838504fa2b4c2da85e7159e1b648e3814d0ba624644a384fd053a309c5438d450dee51cc66a899c84fb001455d83850bce2b3c36c91c7055e023c12385d313be264413e8ac30c760b545528a870aae32743828703228e180c77142d5800a023c2e98385238e179413e8abb158618ec0a685af150e300437785570bfa1834869862d0996237c169cb4b0ec909f6002808f029a193c1c2874d0d220b3c51985e7159e471c2e983ad063201443e8828304fa298410182d505a60e345bc8b2714e90e160028abb0ba62a5c0788acf1abe2a1a1a0d1c717be44445c98b6a86573c3c04842b999c60052159d11f06d20dbc1c480cf190e1d5212bd3311736173a120c341296908560b48b328413304c1188383070a0c9c44041a9840a06a434e817500ba2b343a889311862198c24286651272238c49b8e6f142e277c506873705c608242e981830bb218d45588a970bfa3fe410a8a61203608442d88311154a21443018be2842b1db420794b1048108263a889371cde1cdc50682e300ba24c46188665040624e44718bc5142e267c4ef86370c5a074c0e7852b1466022456f8857062234f41038a61081e0e841b880f7138a41a454b41a9959a1d444988c310cca198c49c88e3125e2be449b8e6f142e267c4ef820900be143c24685091f720f2431b8a0d0a5606a4171895b1caa022442b8311040e0e7412487bf0656041c1c14209959a1d444988c310cca24dc7378a17133e0824108869d186908265668751126230c43328663040a2984104821509122a1a10ac5690ea224bc57c89371cde285c4cf89df042a0e241cf83a1149628cc1078d510fc60cac083888d070612641249434842b080c2078569142e267c4ef8371019e03dc10a8a330fc6223424c8557186a35440838c2e842b103c10182af0572083c767873914961e2c049839f08160dc407c94b084130814530840f159a1d444988c310cca080c3318a17133e277c54b848f042a0acc15f82b90412083c5068a4b0a9e0e7c64a836914ea0c7443a896924c20ef210ac751126230c43318a97091e29843328203126e39bc43a876d142e267c4ef8d130fc61f9c588887f07ee08544428561204a35440f18a4b186a0e7c2a78c9514ea497c1de4215933e277c6c44205959e2aec36c936312622fec4738abb26c624e447189371cde24c461e8bfb18622b3c36c8acd142e267c4ef8a870aae35141028a610ef6085492d8d3d1af230d210ac6d91a6e0b8c31d863d052614542ed8d130f922c3c48687d31046084438b849b010a14ac0ea8c90840b2b3c55d86d926c624dc7378acd150e351469b82e312622fec49c8c2d196a30c450b899f040a085431c863b0c7a0a4c3b98ac3159217742ed82bb161e3c7c43682470d3225e210ac58d05c6155c56786d91562285c4cf925b0cc635e415c848509124924519862914ea427c8518b0f1126) (ReplayFast.packedGroup 6 0x27dc25485a30b6205142d6421f82be01d20f2c13501cd05160828960826b18044c840a58166279c05180a7026a284c05287af142e0e3c1ca89eb13c6103c39086fb0e02282c50380430f16174c7274135891a280a052c0a5081e04d2052c0a5014e1e143628a0c826b0e3c4f540e78146029c07341338ea2125420540e79bc218d2059c0b3141e0e4c0598a0f1716039a059c13313f601dc03c805700f6015402c80b31a7227cc0fb8990826704cc748807700f2015c03d805500b202cc69c80a1014e11a450b87011f4e24545da89f30f2613742fe89ff09524404166413380ee01e402b807b00aa01640598d39014a029c48c873f0e022642073c07700f2015c03d805500b202cca2e8d38816702cc4f5825f06d902ce0a2831d00ae01ec02c807900aa01dc10f8c63048e029405380b30266283c17289f313ee064c0f28def01ce27ec39a873b0aba18f45b2413381660e840a2833113de097c02b807b00b201e402a8077043e318c19b8a13081e04cc20d8421142e1de43d786f082670294053840f02661e1436283c282671ebc50b86fb026902ce0a2833113de015c03d805900f2015403b821f18c602cc0998a130f5e285c37d8421026b429c7118fa6826702cc0a2833113de015c03d805900f2015403b821f18c60294053813303261b2439e8915176a2b9c3d88a168267097c02b807b00b201e402a8077043e318c1ae8a0e8167097c02b807b00b201e402a8077043e318c0598a0f086e02cc50789e3028a206412f874b188a238c61680a10146029c0998105021627ec2628faf0b5a51c42fe85d30c5d02ce05989e281cf1b1c50140b3843e064c0a2881908c60cf412f805700f6016403c805500ee318c4d180a50142028c4b180a70e6a27cc36384fd0e76081c48c88f1188e42e409a813301ce02cc7ea425f89a205141c589eb0726283c10f831d00ae01ec02c807900aa01dc631824713e60b944fb81e51f761cd44fd863d1699079605287b31426175c0f2414580ae01ec02c807900aa01dc10f8c63014a029c12f82030e6a18f436386651862051227ec05700f6016403c805500ee318c05280a720ae20f448c81930d8e1cea268c39113c510de509835d814a029c36483c284bf097c4f5835d141e0e641b6c05700f6016403c805500ee087c631807b00f201dc02c805500ae1cd4334883b1cc50d761ae8a13043e04fc4ff435d843e097c4f5805700f6016403c805500ee318c1ae821f00ae01ec02c807900aa01dc63180a5014e064c39e891911e2398c501435d80f601e403b805900aa1b3a12fc25f141e369c12f8a0f043e0d740c98fa686bb0d744f180cf0142028c48c8c47072204d21aec21f04be283c02b807b00b201e402a807718c6029405380f713e627dc0c9873f123223c485c8a0284bf097c509833780ae01ec02c807900aa01dc10f8c63014a029c3648a0c84bf0cdc12f80cf0142028c3a88939185a04d44f1840f07420da219bc38918c1097e12f8ccd1425097e12f89e3073a087c3aa893117f6015c03d805900f2015403b8c6327d20dba12fc3a106d9087e05280a1043e0cdc509843709a2283c1c98753126e39bc41f8cb506ba097c113868d095202840539052891b0294053848c89a3029405383a312ba1da425588e11cde13f43a044ab942e3f2438586010a2227ea234c78f132110de19b8a13014a01ec03c807700b2015405380570e6a1b643a089eb123220f41c58668878727c43a94337866e0efe1df8a0e866f0e4c12380a5014e1d4c49b89391cde20fc471874112a21b14207878b0ba61c2a10fc21f141e0cdc1dfc0f113fd0cde19b805700b201dc03c807b00aa1cd432780a5142627cc36c8d37122e247c5fd88e313fe1dc42e9874d077e0e2c4f543bf90321d9c7e44337843e283c4f9805700b201dc03c807b00aa1cd4123833712a2210441e8b8d1232421424a89f7077e47e45094337843e283c4f9805700b201dc03c807b00aa1cd405280a1014e0cdc113825f108220f45c68919210a12544fb91f921b6284a19bc9f30c9e02840538337108220f45c6891909ba12a4347835d8dee3e9a19bc21f141e015c02c807700f201ec02a873520ae0cdc58f89f310320d7444f8cb51d22238448c83bf14260f0c3d6875b1f92023c10a846887871e141b287870d8a27dc2e98bb8877f029405390da86bb0cc44f789f30c9e0284053908509ba1984254868f08ce023c37b8ed0866f27cc32780a1014e2c7c40c835d066e421426e8485092a12a449e89f70d1e120c2c585890d561adc3ad8b0116dd0cde1f1889f17f6103c77e8a12843f1d3c1238698842b193c262868f0b462d8c2d44205a1760c420d6c21f04324f8c3eb41ab9032062a0c3c08f040905e65618c131495059e1cf8c9481cb059c32a865702d605e40729141238e47bc59341798caa195c0b5874b0d7213cc8f783de82cf059c56a817909e613e48f78215002905e662188a682cf0ce419b84fb114d03966218998811f023c0728103157605e40c3816701ca06ac558827d1ff241442e485cf28463cec0b18b61116e05aa0d5cab1159e1b64561863b02f22a940c380e504fa1614242866311e62e347368a8682f32b0c0c3816701ca023c16787df159e2aec54386d90c762ac413e858509a20f2c37b817881cb03940c385af0356249453041ab8356)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16f23afcac5071e296a3adc0050eb605343af475d839a0e243ae83ad0ec21d7e49987f28ebb1d7413d8947129630a447187550fae18c23aecacb2532372a0e5c42f163605a418085cb0bca0c4c9b782c50fde00142f380990ba223ec1fd80cd003e072c5798457027603f43af87b4827704ec09c858886031fbc2178b1b019a007c0b481bd060201fc12b84ef0b1616143f291ef062601bc162912d23cd0c0600280cd003e1fbc0de842f02d2025c7d1874b0bce471c2f283fb06260b145798457060202ac1d687b4860306f40028611012e20043da875d0601200600287f3844a12d23f7c42f019a05a427d807f2282471c14e831284f73b243b840cd82d2033419c936f085e4442066c27b067207240e38bdf019a01fa13dc339013241140e4816907c2370413d47e78df62b12066c16907b6444427983c7019a01d23f2c01f012e471c154807f22d213bc8f747e382d6173a3ebc929250d1f567c69531148d1f4e14d80748fa33d3c5474131826206ba3e5cb7515f2303205ec48d06d9021e21b836c806f00dc043407b806e01ea02ac055017902de02a80b6858301541604209806e015410447c980aa3ea20cec055006e0672035c055006e01aa3e3c03700aa1f1a3e0c05518691c4e02a87128f7f00dc02a880a8f7700dc02a88628f6f00dc02a8be68e5b00dc02a872c8d67015401b86b28f0f015401b87c08be701542f94355806e01541aa472b80aa1caa3b5c0551171133601b84cc84df00dc02a826e896300dc02a84b0845f00dc02a822e8ecf00dc02a913886eb00dc02a837486f701541bd453380aa00dc299476580aa4f1239ec0551c050ee601b805507710cbe02a832e8e43015401b8ed68e230154908470b806e35da379c055161d013602a804c8de300dc02a898887e701541f9433f80aa0cfa367c055006e51fa1e0c055006e0f0235cc055006e497a35bc0370fa5055e01b805502ad1a7e02a91d48d1b01548e84679806e01546a8467580aa00dc496466980aa428a325c03700aa1eda317c03700aa1fca315c03720d1180e01b90248bbf015481c456d806e334229cc037207914a601b80551fcd144e01b80552119144601b895a8a1300dc76c44fd806e42ba268c03700aa3eca265c0370f7512ae01b87be891b00dc5854487806e015456f4469806e015472a443780aa00dc757440b806e01543e543f7806e01543f24089806e015404443c380aa1f221dfc0550fcd018602a8060870b01543f1437980aa2c421b6c0551a250d7602a80370e210d6e02a8b3c866f290c6aa8a4085e7070c18d42a5864e29c212fcacd03521b14a318a870ba6378a0f2d3bb158506a65618abb0c7606a20adc15b14e229d45368a6b146e1c049c9415b82961d64498892f18622ed49de8ac31d362aea0a5cabf156e291c5668701046210848a64145828a4ab40fc41458d8614fc3108679012e0d6a09ac005081e1ebc43c40f38cfe03ca063ccb9018d04ce3b886d92aa9031e5738a68817732c453440b983b2045c0a540b3818e16a2053c055006e21d41938ae71e9610847f8917d0ff214e47d98089017602e442688851dba0f1415a906c808b103c17b803b008902961798926814305fc2944081881e46c4a58403d877a0f140bd869e8077118416882f6806f00dc09989d680731ebc3254037806e270c1c289df007200f43008486806f02844e78081181200ec4d580a1139e26ec4e58037007a26bc05285af137e125438784db1366227c61890b913a6312c4e340a5810230fc4d9803b13560e5c85f80b3107100ee05089cf0102272c01d8037007216cc6f789b3063e029c4d7838b0149029e348876a814b08445f240818f6626ec4ed89cb0db202844e78081113e3a445fd89190ee235c46a285d3137e1bdc4c691a30c9e1272051c9790e990286050863b1395028609a94591396240443888ff171a029c4dd80a11386028c0528037007a051209ad459139623fc5c680a11386028c0528037007a26cc09a83a7137605165fb9077137d04d64d99459120226bc05280a11386028c6f789ab10e21f5401d803700720e4412e820307060c9c66d81ae814f0e243f740a393ae028c05340e787f20cc466c92690a3d02960528937167e039c053413399660202073c03b007a507a052c0a50ea2275a059caf90fdd02961c289df1396355405240a7870a277a052c7b313b5028e01d803d0e022bd433b40a1807600f4040889d16ea31dc33a87432159021e19490ea80f7015463b8f3d021a2ed4379879718ca0de48684079854a0a740b2815b09e201d203bc64f0d0e541404389a680b3177c7cd405780aa009401b8b1280ab26440518a1300ee01e402b807b00aa016405084cb1a71028e05283be814326443c780b313ce0294507869101ce284c09989fb014227ac5e084ab026a029c46d8bb51b6e282c210864f101a27ba050c13313f6039c50989910f1e02cc4f380a5141e028405183ad028a030400789e30956042c1c68b4711bd051609989fb01ce284c4c880a5141e27fc3c089ef07ee254c655413381ce284c05989e7014a283c34883ad17f227dc2eb89f31abe280a073c0b313ce0294507869101ce2602053c0a3014e04d46278c5481cf02cc4f380a5075a283a052c1e501ce17f40528755126e32d449c8c2d140627ec4f980a50142028c053813309ba) (ReplayFast.packedGroup 6 0x35c0d7832104220e2c1a6404588ea20040228134804702d43b6825109b22a2c0f6809d15322a9c0118a7a84a307b405a87b100aa28fc5538fd1144e094452a8397137a06bc22187190c962aa2128c30b0f6225749b680e70d2a2f3c21a886316b907b60c98aab154e07b41288a8a83db02d40f68a5501ce06bc1d187b1154e2aac31e81930db2015451f89871fa229ec5fb8a270aae0bf40248a991de622f448c891707da0fac2ed88f11d2221741b68f57183e20ec35140e787461ec45f78cd901ce0bcc22141ed83262aac5538055147e05cc53d41038e120c3205ac08f00aa02d449d8055147e2a9c05a8a550422023c0f68aaf1aaa2aa436c81031516261c53d85570512193c3a689930716263c1f7828b144e1eec0248b8d11c6137460e84a9090a17fc27888a715323e2c47b8c1f0e1218ba145c08f154e2abc6aa8aa90c9e29ec36c805502062a2c2da860f05162a64262821522021a040a2428b8aae180447b86f7093a16142e9903a816b023c55381ed155e35545548103151601541d183d1101a29ec2ab805500a6023c55381ed155e1b640818a8b147e261c0d7828b15323e2c47b84c10e0e0e9c1728a270f7e18bc33488db016a10da1d3c30f1de23d52145c557154e1b6402a8a3f130e16bc28c8a2700920a2c5fd877120de427c2e985db06f213042c2848509be22747488bb5123210ac6a283658e0e121a145c0490aae227c46e891709ba35141878fd7095214dc44a862e85132a9c36c8aab05fa4dfc31e89170c2e2a620f6c1031516023c55387b323f2035c55581af0d8e07b461f85af14f64a0454c41ed80aa093a081c1030ad201540f68289008b1ecc1d1840f008a43cc0cb852c85132a9c555819304a319f453d41ef84a232c20f6c08f0206015449d80d78e9e1ecc06b4103955e15a426c8aa71abe29ea04acbb518ee1e647968f9280ab040c02a8a8b012a174c1238aa7130e0eb43d989811d763edc35a81af155607bc7598a7b21721b1c4758c311206245c3518b5f0a0e0a2c14485570bb21bcc39d410380aa136404a405580aa289c0608aa914f62a9c081808f178e355454c87df155d040e02a8a270f622f2a056c04b0fba11a202ac0950ba602b453d843b155201541d38bf71532040c04781ed0b421bdc0c98df706ca2abc3d185fd154e18ec4c384310e4206ba2d0ccd7154d07b655386c50db21e0c557405594aa2a9c53d843b155218ec09180950ba6091c4c3855709fe2a6402a88eb122a216c404889d28be39b424281ed071a0c7c5cf835103a619843e0443b981202b609180950ba602b421d8a9909ff468c3d48ebc887702b43d8858d134902b609180ad14aa0e9c53d869117f22a6448888ab154e1a4436c87b1011e23dc37b81930c9e2034343843b035d02b6091833d09fe2aa434880ad15322a9c1d687b10f6629ec0478f8b155e014436c811911ee089c37b81931ba2193c79544ff815a2a6445c8103954e2f1c53d40ad8fbe16bc557810311822aa204ac4ff0d222aa404a8a8b110229ec5538bcb144e168452a83ad17ee2a642598bc7015a023c5578fc70eee2aac20d831f122246ea27fc881180d0ec61d884fe910322ac04a8a8b11822aa434888811296238c1d687b114f62fe47c58dd69183230455348a78b5e468c4e885f88b4302545458aa7074e168445387df0b5e2abc0078aa91183355445cc7b1011d229e54c85a1114e22ae3d98aae914f29ec2ab85a1154e1b643d8808f2086370a2d0c095151629ec1d38aa717ee1ad454c8aa90c7602b455783651556064c3638d2e815b2a9c5e3808f0c761b648a38dad1a5d025653d80950ad2168204ac7b3012a289c53d8aa717323c245549223153102564538a5511562abc04a88a714aa22ac5578aa7155218ec53d80ad011e1c0445c91d6815b229c52a88c10bfa22ac557830b0159230655488c111be3ff2460c8ab155e2a9c4538a5511e229ec24a8e9b11731b1423a48ab915629ea45bd1570f2922ae553876d0ad22762453caa701be29ec74688ab114e2aba455caa701be29ec74688c1165e42e455583ad11762ed409185690e9e1ecc5e88c090b72035c554809d035e40bc04748a7917e251c440ce2f154d21fe1b68d11086d0bde23e82f689833f5c71190bc88771084254893e85fb2aac0c982fc85ef13046ad41738d8e3c6206bcaad171233849bc808f0d8a14840b9841b01ae2aac85389571cde406453d40d7a6f2338406b83ff23f22b84375843b032e2cec17b45ff8bfe0ce243cc33117e121c604d80970b5510fe002831307b210fc60248638a7e150c07741719e3e05c2424cbdb25091f863d98fd08f531ea43f048439e96408c7f848418a3a20f686986ee907722a423846e7877e242c37348018f663f444004839a2d2188235fc6bf16d50e9607b8ecf0efe0e92411c0731309202e8ec85ef0b0d20060dd884305a23b3a1d2c3a524a11fbe38d86c28fcf1df49f38aee8a03155c2808d448a8b026c3a680ab0a891f962f38a108f4317f46c38aac8ec322ac243475d81ea067a3adc1c70ab1116652a8f0d14d1095e0b5825686031bdc82582c583261f9a0e5c21b02cd06e65a18ab281fb26dc3d09100819b033400f8169012e00142178b1b0fde3e8c3a583010b964dbc3d085d30bce17941fd8313058a072c0ec81b901fa16b43ae84590eb6)) (q (ReplayFast.packedGroup 6 0x16d415682e502f22b3c1278a73150a155c52f831f14920e2c2da812310d2227c46e89171fae0b1c19a8aae858f2a8c94c900d1bae18d42e982550b0a14442428b48855b2ae40bc8c31187a0d440678589090a3f1436280fb01690aae3c080b4851728c452f838d10be33947f6872f1f11096616680b483f30bec0fc411b823654f4178424597ee405c1d6869483bb008c002808f00ee077494a40778bfa0c2c04780770bfa0c2c0478f8b0f0206bc12c88b50012254c166864f0e9e1db494a82c7275e1a444a0887315ce091437b822f0d1109162fe830b1f16023c3c081af07d2091212cc5fd06163e2c04792950db20ab20efc781051501de94a8259035e1e3c7c5876d0bfa0aac327874d0db201dc40c84fb0d5e174c2f284211d5a269a03bd2950f1e3e2c12c82ab0db206bc3b688b500120fa40ef8953128221cc163869115ce091437b85e500ed0b1e6ae81ae84b31e3c7c585fd0f0247fc14e82590557355494942598c9e264c27d87ef16b60aaa0eecd5525261b643c78f8b0bfa07740368259058e06bc3c082c9116a398c4758b2f1206252462492050ee10b261d183d110190b1e3c78f8b03ba064c2fe902c855b1db42fe82ad000a023c94a85fd03ba064c4b58f6128550ab6166829b8f02193c601828b87ca1aba144c2c9243909c64238486817b036407080bc84bf065c54e4259832e28f2122c78f1f1617f4578422f909e0b2460b830083bb2a7c0cbc601011e05e60028022801b10d4006415b845e1d5a07fd1f91f8e050c072840f021205e43be8aef0dd21bac07c815b0102164c1d0925303b61d740d581210b16051c23c827105fe4cdc0e087e501fd056e07c86930d8a01440ad858b239e128423b8479003e05442c3839f031616f40cb8455050219241224197833e133c5c98f6f26e216b20adc0f925d20dc42c5858710320e241cf8453090a11dc2de819f02b62e4c63c417981ca0424207814323f2326c3c581971d9e05e41638297048a05f4028949103ba21ac14441dd959a2a1c5198abb0352292c12c85570cc22e920bec3a1094905e6072840f0f1617bc76785d31936050c8fc81790e96206435e86c10dee07ec23c8541002a4b6c9f182f906be0d642c48457039a42242d88f8b1ca61e4c12f417981ca103c3c585ef1d9e17c40a181091936065c8fc92b1031605f40ee92e904060a2c156863902f221ac12c414b829629c20bcc28902f22b32145c0e50286103c3c585ef0316326c08491f90caa1af437b8289159a2b0c55d8a4b0c76304a144c0c71559077604886550d7a1b040fd854103ba00549f182f906c6115a0bec40f0f16065c0a18fc70882332c04886550d7a1b0496d94ae8213103c7e3833102fa0a242dd8ecf053a2ef40c684410212332a144c3311f8e2bbc3748f7d01f2062c220895f013e3c32072d1f905fa0ffc0be8aad1f8e0a2407282fd07fe05f43a8893911c60c342e9877d126e39bc1458b3f14f62aa4513898705361c041cd8bd30a662a9a186c2fd07fe1d4449b8e6f02fa050c2dd86c50f4d05f62f394b102c605f488d428b94aa326c362828a85fb47e414480e5061a0394144805123f2179c17e878b0d8a0e5c5418abf1fb629c21cbc751126e39bc1d3839705150e9e53186d114d90e5e3a88931125e2ed449b8e6f187a0e5c1cd8a210da228aa1cbcdc7217a10ac8c7843710a20e5c39c87410e02155c53f4397a98a0812186ca7b15522ab452a8a2714d2155c3808d010736371c61d8937125e2eec30386051cde2ed42118437057a1cfc428820485fb3f1c1f1814323f21a4c0f8824f25a24c9ca6d429b87fe16ec64d85d314f6289c2ab917083e31044226844903e10a2e52790791a890396144805102862ac48fc81431f8e1a4c0d486c519360394208844d089207c44da4289828647e40768289159a2a1c5618aa50ea224dc65a8e6d090a2ac48bb85e701ea2bbc07294c117d10a26076812305122acc94a91f91c162ada144d1f905122afc53f9293153a1d446f189d5125e060c5da83731c121c244b68510851347e41448a8312d6382a144c70123f22f1c5508751126e24bc54c8e6f176a179c6a286c50b7652e2076cfc7028616c43f3828b05123b3c2f785e70efe0a6c076824f053d0a6e14e9381055a439427b88390b450a267e387e702861e2c2c385bb07c6033c076824f0cb103b614582890f1616142c38bdb093e145ca0380ec85130a2c1448ecf0bde065c14d833b01d90a6e1d580b90676534c1568297002a343c2d3428b8caa195c076880b13390a262f3853b284652c42798bda84ff103c008878a83db2aec8bc8ac8832f17bc76785e70536230a02ac39900a905be1df885681af26c425a409d8cae267202ac21117b1011689985aa8077400c011c0b500462abc3d68055147e2a9c06b804514aa07b40a18fb7013a3f4c54585d30ab600ec8d0841117b62d44904816f22a629ea01dc0b503da0c2c2fe809d1532008c55787ad1f6e174c0a18a8b00aa011452a87850a5a065c01d83af04fd07b602a8a3f154e02d40118aaf008a295410880d7035e1eb455581931cc623ac47a8b7512062be44328b5f03da1f8451383971cb60edc9728c7115522a648a2851f0d7d07b605a8023155e1eb40f683e304a31e1476d852c83db2a9c02a80b500462abc0228a55147e2aac73188f510ca) (ReplayFast.packedGroup 6 0xec67f884e3020e0d6a10fc31f22f901e6151829d00f2005427687e9043d0ebe17182f0874f1d4c5db8fa0823b10b408e43978dbe021a1b3ca99144e244458a4363883610c45a2435980462ab41718753126e39bc4988bfb130e2aac1a186c91a5a391c9fd910d03120aec28583f2865f42f421b832e85c7008c55682e3072628fa171caa700460b8c5458aad0ea224c45fd8bc518621db426c830d07121dd41f18ec30ae615ec0678cf120610b8e1238023061a2ab44c38a7b072a289c34b8aa714d21d444988bfb213e24dc73785570db20a4c83790d91a6e176c17186f28697155c36c90d91a6e0b8c18843298c7604b43c3430d80462ab41c78a54861729a4180c009126200ea17fc03308d10bf668f832906fd078e36c8e470fe23d5c31e86ff0a1e0db442288a908e21a9c0f1828e8413347c11d40d39aaa2ac431d8023155a0f8c4c382fd14aa1d4492d8931126e24bc1018bfb1cde2cfca688af90d96034c5138dfd072a08245348669064e10dc20f844a8413289c0118aad072a0cc40b38bef06de28fc8b98c1303421bdc1048b391221034e10183e301a605f454542fd8c76008c5568d9900462ab431d83ef07e2261c1a28753126224dc73794d105fa34dc19f42fd986234f43798d79067d0bee39c88a30de50bc601184d681a7008c5568751126229ec36c8023155a30c45fd856b178a080c4c384910ee612544b38d0507c60afc9ce80cf0696190431f8a550eca19e41b880d30742289a172c947128233945da879722e90ab640c886c8517235414542ab8f8a1d3214dc8df128e2554734862d0ee21dd427e850d0d3d0a2e27d864f0d5e162c6878477103a0052012c02500520982144c31f21d909ce044885684b324e4471892f176a2f7200cc5db003108be52d80df1459077e25588ac82f3286452d4161842209ca071c17901c6008a0aac1931c1e09ea071c08f0eda15a43c081af02aa038c0b081c780d2064c5734069859a01a462541618ad205543c081af016a023a034c2cd0c9e1e04034874d10320a247ac40e38ad20b343c081af01c605840aa808f0f86023c1b3894710be175c7a5879f03ba457c6af8a2082c3175c6af8a4e82ab038c2eb8e3081c715a43c081af059a1db42eb8a7d01c6254c4ac8bfb0c52238c13d8a570c9e375c2fe81df1805038e04785690f0206bc166876d1e9607740718a57049e0d9c3e1894710be391432e40e3811e1e040d78f4b0bfa0b3414d866e816b07747a540a9a3ce452a04ac7810045018e44c871080af05941ed402fa12e1ada00bcc65090d003e0178a9511d22a140bc8ab9159e003c00b8a4900c616cc551936500461e0402b81ae80c72ae4542802f152a005c5248a310e1e297c0078179159e16e401181c70599005e0bc80b5005e018c00785b90152014400b89f9172e00544db802f002e193c3a68179159e1e049a881af0d222a543a783ad03be2064145895515ce1bdc0aa823d045e4ec2031c00f150a00bc54a8ab902f216cc551929900c62b0416687ce80c7003c0bc85b3253200bc9b28aa302462a544748a8515722b3c4cd86912572193c5578781035e4d4415687cd012a043447588bb11b61adc2bb8f9d201a1fec38980e2801f003c054816100c629220b0c179005e0aac0b0824702f2352c0d74161848e02a40178179159e297c557816126ca071e62592b882c300bc3c081af064e05e41238acf152a23a45428ab902c2312c55180579cbe2a8c5678557253232ac260895512b223c445f8e911196238c3dc8f9d09be2e9c8068056813b1c241168d3a801f28c4007809c815305e40178258801f0eb4017800f10cd02765428ab9005e2a544748179159e2924024870f14be219c95c855709be22745da8aaf0f02312c80981ae805f0274054802f023f1a44167402f8152027401785af023e0e8c5fc811b8cf6168c2d481c70235047e524802f14620e440bc8acf01522a142d7809d1572297c95f92e3063e2abc066811f0dde16a42f2916b1d79047e25484c524724dec44f86391be504669d38090815305e45678aa3013a00bc518856915724a6408f8a490d220eb4542805102160ab43f68a5f02320c7c1c682271ba202a41c184af186221bc672888711c625542cc900d1bae1fd4632874328be178c4598486855b1a440bc8acf035e4d44655893f12aa2abc2548ce5029a407c32791c8823f05e494c8aa3013a00bc5188acf0e9e0ab437b82c50c9e008c1c8810b059229cc066899309f6272408f86c2859325d47f842ad805e28c408583911572091c0bc8acf013a15a44cd82ad12aa255c4788ce5119639bca00859d0b323ee453989a90e861d1c2b28563045a08a427184cb091a0b242438889257e12bc24c8666855b05e43c98ace813b05e405a8179159e16dc0bc8ac125f216bc017855715722b3c27f85d30bca1bbc2548c5d11fe238c31685fd180100be2da82ad076200bc011814d1e1e1d345a0809c805f05e405a82ad07622a14060855702f22b0497c874b157218ec5e485b5159e053401782e518b612a42d18921128a4f043628ed11a8a29cc48c85ff11e20f2a172cac10c7623e459f8b4b1862255c48c83cb15ce351453986c51632264a156ca490b6a2ae40bc8acf055a2b041188c5711f22abc569846514bd0b1e2888634855b0b9452f831f14920e2c55c92bf0c1e))) (q (q (ReplayFast.packedGroup 6 0x38342ed86f31a6e29ea077c3790de1031e050824700462ab401c8a5505c61d4c4978af9126e2cfc737893117f60c0c069851511fa031a069c5551f55031e17189870de60b7c1708e2881430ed451f803914aa192c553403980722abc0118aad05c61d544988bfb1862028455480d3154d02ee1fc833106de0dac1cf8220814300e45578023155a0b8c05084d91c6a2a9a050c1351556193c01c8aaf00462ab417187551272238c4978af9126e20fc4988bfb130e15a40508b1f0e320c7440c833108c627245348669017616349249229098a29ec513822706c60e0c78d81070bfa147c3fb848d19224ea44428127147e079c12e40bb826a2aac0fd8b1f0662206418e87190c9e00e45578023155a0b8c3aa892f15f202ec07784670d0e13c4113920306c60e0c78d891110e205f413380aa81771c64327847d09861b0c49a8f6f026e21c484a40a1826a2aac3278039155e2ac421d880d14d100e601c8023155a04d455581710142193c00887511272238c4978af9176a24c443a827f0ba62ac453d8dd70aae181c3028637101a29a406390bd064e108437b84870d7a205c14283bd007a06047f883950a21028609a8aab02e2193c01c8ab100462ab451f83930eb224bc5da8af918ee028404080bb1516063454c8911051902ee09a8aab081e0284a5880710f1600e40b88023155a28fc1c98759125e2be45da864f156207ec07c810902a229a49748cab01762a62050c023155a04d45558171147e0e4c3ac892f15f2193c01c8ab10ba602847e385ef02121df45348a050886089c4a1868e8143008c5568135155600e40b88a3f07261d644978af9176a193c3368ab1014206363a680bb80462ab451f8393066225e433d80ba81432a2c0118aad0eb224e4471892f18ee24c45e28ab11532156c7c58dcd191a36c46f180a10c6105c601c8ab100462ab4554870102e228fc1c98231175e2a9a0b8caa7073e04d4555803915622aa43808023155a18ec0638109192a2a2c1018daf14f500e620781351556008c55681430ef21ebc545852d0ba62dec3a8817503362a9c36289311862019c24b848f00722aa45b8863b040625a41b88675073e28fa01cc7af0c9e1c648ca80391d12481c0b8413580462ab417c8a990d360cf44c38aa70ea224c44978c3117f62be463b8135155e0b8c13d8d4d0fe2113422484d90bba0f8c101817d07e62444193824d070607841ac4135881e008c5568aa705f21d444978af9176a2a6434d89870b0636144f2820315621de43d781350f0a3b3c2c084c9059624441c4839f031a28fc53481ff040e0c9c2b1856508120e021acd09f06b20db4193870b174e427c1ac83b8889b1b5c15f8b6c88972e9c7068b6d0bba0afc1dc44498bb61b54706440989961ae21acc6d707d62db218ac15715cd0be634d833d05f20d6418a82f906b2103c0118aad1562147c3d787850f461b143a886f7126e39bc1e3cd4514f50d660118aad078e0cf44c38aaf05c61b241d783591c1a24c449b892f12722ac42e984d917f639bc57c88e30a3e495469685ad144e04145c98a7b17de351469b8a690dfa1bfc15d83270cd218bc1c081b5086d0be60118aad067a261c17c8aaf08120b8c36483af044e38344988937125e17742ed8bfb1cde2cfc57c8d2d161a2aa411f8a7b147e0c3c6a2837907e61bf435c8f8885f31a6c19e82f9062b0d0c01d8931125e21745da90a71f42106c22c828506290be604b8ab108660be2204c023155a0f1c19e8aaf05c61b241d78e0d126224dc26c8bfb1cde34b41f18359156210245548ecb14f5102639292470d1e0e7c0a74359875e24bc5da869b1f420d6218acb5f154d0be63d7831505f21e921e3c4a9078e2aa40118aad15ea37ea1e3ca7b098a20641e38a3f073e10221e3c4c51032008c55684a907261d6449b8cb5078e10260118aad0d36102420783690406160a1e3c3a1078d10260118aad155e0b8c3aa893123862a9a1e3cf3f144d0c5620787790f5e4e7a0ffcaab00462ab44d68a6883f707fc0a18023155a2abc1718755155e24c40ff865703f629a438b831483f707fc21881fa83ff008c5568cb903fe07ec20d8ab110d61e520fdc023155a2a9c0ff8aa903f62abc171875312622fec61880d38db23a6c069877283f7050c01d892f176a2ac40ff8aa9205e29a47778e15078e07ec2048b02862b187c52a41ff88921c6432b8b1f121e07fc29e83148893195c00f8ab108922abc4c9843b14d111260118aad1562195c00f844b0eaa24bc4c98a6908861122225c023155a0e541c9838f144e28fc52a840f043605f2224c657176a2be46558a051532089c33f83150e99110e0118aad15621bdc807443b864e0b8c0118aad130e3f9443087550c0a24bc5da8af922fa09ba154caa7155618f40118aad130e2abc48e82e30eaa2db4498892f18520f8c5fd885d18ee39a41ec8da5050a0aa42ed86a7055e0db445484e708e611b42cb42f180462abc1718aad154e261c7778aab123a18f469e82f1126e38d46cd8a7b1cde17742ed85570f81108e5538aab1d923d5a20fc755126230f45fd8ef904220db424d86b724b5104692b85a287d3012c26587da87cb2ed478a43d1a5aa257a1e5c02318362ab2182c753126230c4a808937167e39bc42e8e630d8e45e435187390d965344a61847083930c140e485470029) (ReplayFast.packedGroup 6 0x2ae011800d155e0b8c556803914aa261c1d783cb187624c449782ef17f62ed477c8b7f11fa0de4050c7f5090d00760068aaf007229541808aa700162aa4050851f08660b6c011800d155e0b8c556803914aa261c53487530db224c449b8c3117f62174737877b003a2aac211945329060bec37e81e2803b193c1518ce313262d6c7da801d0a360c4a050c5fd0046003455782e300162aa4556803914aa261c54c861b10e20c6c2d587550a4a150c29f8931126e30c45fd80091cde29a42188aa705e2026477c86d9048e1dec050864f134e29ec281816f069502865578023155a0b8c3aa89311862108c15484850bfd02660058aa9147e10c40068aaf0072295455382f128a6090c2338aaa801b002c55480a1001a2a64407809901363d4a04ccaa700162aa4050800d1532203c0118aad007229540a18a3f07321d4c4988c311cc62aac32780990c42131c2a38145286102660058aa9007229545538143147e008c55683990ea624c46188e631556193c050800d1532203c558893b07fe02642178269026a02ac26286990d15050e0058aa90142003454c880f1562050c0118aad007229540c686f70686193c18f838f0ea624bc49c8bb511c63d2c53483ff024e38540a48099037a05c409a414980162aa432780230c42486c0a0943114f605241358f33192106360068a9900162aa4050880f00462ab4558803914aa050ca174171898a1a3c5e1826d27a10036050814300162aa40118aad007229542c6861b0f5e0e3c3aa8937125e39bc57c8c7702e2106c3d28bcf0dee0c6c555818d154e160c3638739147e00e452a8023155a002c1c7830907ce00341b3418d8142163430d87af00162aa40b8841b179e2aac0118aad007229541c78755126230c40c6417180462ab401c8a5500162aa4050858d0c360e3c3aa892f15f224c418f89871a520dfc087810d044e05c41168229033610d42d585252862121c31c90e10995066e0b88023155a00e452a800b155202842c6861b071e1d544988c310f5e2f3c555818d9cc62a9a0b8c00b155202842c6861b007229540118aad071e1d544978af91a522444086810f063e0dfc63b893110ea30f43d78143130e28fc1d581710f4a2f3c18d8aab03b217ec1f183ff03d629a44b8837482e3002c554858d0c36008c556803914aa0e3c3aa892f15f20c7c1bf82271a52043c638893911c624c46188987086a16ac2a18aa708ce29ec5558b1d0e52403464883c90f91028601c8a5500462ab41c7831f00162aa43aa892f176a050c09b8ab115f2187449c88e301422a646468c77126230f46188fe514d20ffc3b689871b6e2aac0b88569154e06342e9878b29621b140ba819b0a1218d48868707090e144435985651b61066e02f82130bc60d44332802f11a506361c7831f0eaa24bc5da8af90c3a24e44718c8d126230f46188de31b8618c42aa854f090e10dc445818d0a121cac1098ede831b159c0bf834e82e3050c0118aad007229540058aa9071e1d5449781371562028454c8c8d130e2a2c2ad8aa7071e1d5403d892e81e714243e486348143002c55481371562050c0118aad01421d544978bb51fca29a40799034828702840118aad007229540058aa90bfa1d544978af9176a24c443a813715621814303831f028629a40018421140a3fc48be8247090e11a440b8ba102cb3a9401e4143954e002c55485fd026e3e2c53d8023155a1d5449b8e6f156203cc555834310b104de3d7919518a62852079c3ff00162aa40118aad0072295418f838f024e03cc26384c5026903ce1c7864f0b4616b40828755125e2be417682270d1e03cc0df811707ba0a7435685bb1d9e16fa09ace1506720f6c1ec816505463afa093c64f083604745eb867e8017002c01c8a55154e2a2c0118aad130e03bc53d40e588621d2466c403b87fe1ebc2188cd90f4a14bc18d400b80162abc33680ff0075031e33986770c8a12ea01dc023155a00e452a800b155e00ec33680e51556190c5588701076a261c18f838f18261d4c0638c3b177624c449b86070c0a109c61e8e6f167e022478b8a7b0f4e20bc66e86cd042e0dea072c3ff02861ebc2188ebb0f0a3b3c2f785f1059610fa01dc00b155e19b401c8aa714f6049c54580e5155600ec49b8e6f0aae1be440f412780462ab43a88aa714f612540118aad0c7629a401c8a55130e24c46188b730426082c09387d90fb6180c2ef8ca0824f18ec4988c3116e6084449b8cb5187a2f1424a812700960e6c9e68d230f8d049e31d893118622dcc10582131a0a24dc65a8bc5092a137c26d850d095a1b3c05e85d90f8e15da077c4950c761d442ab8daf060e24c449b82110426082c65a819d09be0d542ef924e818f18ec37c8304814300e4186400b807229541858023155a00e452a82e30ea624c45e28bfb00162a2c3b684d901422b4449c88e3126e2cfc4c38dfd004214541bc836d018e03bc78b860281df2f1444285750c8e191405e40c78e061bc2050c2410ee9002e01c8a55063e00e452a8023155a0b8c3a9893117f6028412380c711fa30f44c3851501de2e1c6858773069a174c2ed86d905820e141b68ad90ffe20b400540ef807229540118aad05c61d4c4988bfb0a2a24e447188fd0e0a1c0c4c381270dbe1dbc0774127807229540118aad05c61d4c4988bfb0a2a091c49b8e6f130e)) (q (ReplayFast.packedGroup 6 0xb9432792fb00da27320c6cb851a8905ae4078136823f04ec0988031035e047c127415f83ba04c401881af1e9625544a98ce5119600245298a1d18663dea0aac137001d04c60058031000a023c09880f1001e06bc7fa869d12a64ef2098c00b000a023c078800f059a00c42fe81dd00ca183c1678130810b021453b811b81c604fc00740858276021453c85af011e055439385b7010a29e4047815501170e8c5fc85af0d22022c08d41598c0a09ba0aac08514f2293c0aa87b302b22fe401881af0f8616da0acc031035e293c0aa87b3001e00244a98869010a29e41c4884282ab00c40d78a4f010a29e45fb83ad0005022e01881af01160ba41274085832e00c40d7808501161f84047800f08421e5c4a98009149e0ba42db413f81e2002a042c031035e0c9c0cb8a2112f6042c005800501e2023c00784210f2e24fc4aa895319ca232c5fd8875203e16642b285630cd2427c40a88930e1608dc0f484bd078a02140ac40fd8bce002a07dc35f065503962d1875b0b5101fe27d807f051502ce01881af0276093a037d0f5001501164659486806301bc05980e50062011403787f281cf07cc41540e58062011403787b101c90336138828e818704ec055403180de064c06185af0f02033400792df09b2038c01840cd8f0201bc1ff87b304a1030e022806f018604fc1ff87b3048a0942061c0c3008a0ed400780e3019a10f45478a3b151a039c3258a50819b011407e808f00de4b7c376800f0326030c00580cd0c1e1a5c0b5833701f63fd42e991c707160d5c18f932b0ee20abc0678429128e25244dc88f11cde0fc409e8538819b03340aa804509fe30041a0860d023905560228331067215642d484770f1103f602287b10489030e037814d001502562f4800a808b01bc059813b01fa003c0ee806f0dda023c0aa85d30016057c061809500de0334959816b031a162c80d807d0089063612b905101f619442a28a1082d716d49dc860e81fb002c0af80c3012a4acc111806f027e1bb406685af066a051403e916b01fa16a4a1b84c5238e095c2c2415f812a0cc41fc83a30665030e03780c2828b16bc0a4883d0b11030e036800a816704fc005406f80de025203bc1f9248a0f72037cc2700de05bc061406f80de309c059406f828a030c78783d702be443c57785210d8a01bc0cd86f7001e174c03b85f91c2209f20afcc2700de066c00580cd063608d209dc005001504e688d800a8187066c0a2813b1e1e0cc406186ad07ba468409c849f062504e62c58585033208ca061cc27028a066c09d80b380160674584406f83360514613806f0166030c0af813a818716bc4e880710caa11e423b86ef278216a42d1853b0e3e045c2a38620816701bc613819b028a02cc03a8149018604e409dc3391be2264a09ccc2700de02cc03a8149018613c48a0800a8187030c787865509e2511a059c06f184e16bc0a2829d0166161475e818d0e960ce423c9380816705142d7806f0166101c14e80730272444419c8b090bf104e60a285af00de02cc203829d00e6309c1e6816b0bf102ce14e83d907ba1d2c19c9381161211f4059406f8b5e066c0a286a9037a1ab4900880d13260f74037807515de0b4409c81bf0b1201f441185c316d604ec95141bf8b5e11dc2d185c3104504e62d785851d7a11dc03e85a902724a8a037c06f221e10520cdc1451dde066c0ce800a837b1484350419d85460a7406691ff238e005429f91330fc60f5c787419b828a3bbc005816b0e962d9c19c416b9e1e05ac1f0418d9e1e030c1f04145828a0f4c6138f0f02df05ac0054145828a002a0a4c5af15f5051608e920f09f217948e385d123de0a740e483df0e96541a09ac403087104be0d78a708157023c56640a79f720db204cc2111a7a01541a681850e5500e632b812e80472e3c19380a7000e134200ec7430cbe330a00cc2910079005e0ef84e6801b0c94255400b80462ab401c8a55001a2abc171801d0eaa24c449b80091cde29a40058aab002e2ac421887ab0dee1b241e34017801a2abc01c8a5500462ab41718755125e2be45da821f004600345578aad05c61d544988bfb0072295400588fd130e2aac00c8cbf06f224bc5da87f501321814243400b807229540068aaf00462ab4171800b155200743aa8931001229a4055800d155e008c55682e30eaa24c45fd90a1002e2ac4303800d155e00e452a8023155a0b8c3aa893117f614544978bb5231e23f44c3887e802f00345578023155a0b8c3aa8ab1125e2ed43fa8023001a2abc55682e30eaa24bc5da8ab118ca00e452a893117f6145447e893911c6261c00b850906f2176c31640ab88623c6a00bc00d155e008c55682e30eaa24bc5da8ab1231e005a04cc931125e2fec5da835d0f2500762fe800d155e2a9c1d7892f176a00740558ab0803b2a9c0068aaf00460ebc4988c310072295409a945315560844123800914d224bc63b801d012e17f40058aa9155a186438c8a990132496c2548252826b00e452a800d155e008c1d78931001229a44978c7715f224dc7378bfb18622a9c00e82e3155a261c09a8ab10c322a6477c86d90ef61b6418f829316da175c2ed83e3070a0efc1b68269111a215c19c834b08c63b7c0a1c20b0e16112a09ac00d155e0ebc4978bb5154e17f4055c7930e0e02aa00ec5fd003a2ac43108525154e) (ReplayFast.packedGroup 6 0x1f245c1851085df241c042838d00fd0ba60b7828a85cb1944262848285c711f427242e184de01d216fc1dd05150b4e0ee85a685a30a1443c40cd85ce0332167c3ff001d0b2e13782ca81cf4b5407342cd89c2077a0c8c191043a0b2e134807481cf1a1424080e685832e3c243403198de0cc49d3874d04de09a4328807502de089c01880eb172a07740cd42a98bb2280208cc5b10b5a01f42628118854f077c9c7800a854b2e6c47d941905150a66329937a852b047c36380688487090c518405b8aba016a026c05d00990006191800084a31314128428f8c0217320d9c7450365011601c80448017173c005428b8b96002a13ec5c1001509d627a800a84e31794005426f8bda002a136c5c50015058e0b1800a82d305a4005426b89de002a134c5eb0015099e308800a84bf13e4005425d89d6002a12bc4fb0015018e279800a803f194400f84c51265016e3008062809b016c2f94025804a0132129c84b01c50006000876a843f0e3c10f41718ca205c204ec4270139094632a82f682b70e4c0ad424da3061aca124c5690b1d09161da93bc84872b94071424187aa022a0dbc1b7025d08d60398848817b009c05e423380561d9a116c0290ec9089e039879a844b145c23d4223873e12da110c64f16b507fe6608124817f02fc04741fda7c203020fdd38500d107e69e7808a83ef4eb409741f3a63a02aa0f5cc990249079e5d6812483c71d446f189d5126224bc49c85dd0bb62fec5da88e30a2a31944b6851283bf172400541dd936e002a0ecc5d1001507468388079023e01a478a944b16bd0726a5480e2838f175c6af41bf81f2015a002c0050ebd06ee00287d4835f00143eb41a9800a1e820d1c0051251052e002814a833b0014152419b800a253a05bc005016d066600281a8832f00147c84193800a25f20b6c00502d9057e002861282ab001497f414d800a4cf20a4c00525a1051600289c0827f00147ec4131800a291a092c005132d047e0028ac4823700141d940f1800a1ed2071c005159503060028a82816b00142de408f800a2a82046c0050b7d022e0028a92810b001452e407f800a28ba03cc005157d01b6002869280d3001455b4065800a1a6202bd14b0b15014e19c8056808b1af403c86ba807f0014274403188020a54342400f9936002a002c00b00ca02142ab8031000a023c02981af1e96255c4ac8e6f11c618b42e9803f01e2003c002808f1d924c8a01fc069007e00c402282e90c9e1d349d3807f10310196042855701e2003c01f8069000a023c018804505d206bc36c80650c9e1d349d388191da201fc27d86f70bca269a032c06d01e2003c36c8085000a023c032819303f901b6078800f0db202142ab8005011e00c44b281ae808b002c022800501e2003c0348085011e019454e803f00622acc36c822511ee1bdc78f808b238e01b48288cd5054e2842045c069007e0e8c039947303562064450406d80d200fc992803123fa220a032c045007e01a41d18085006206bc2d78bf926da1c9c047800f00ca155c0058ad305322acc36c8f1f028a024476886f70bed019601f808b00d1014e034803f074600c42fe805317f24404005867b00c9014e2fe804503ba097c0aa81dd016a3e2a022c66d00a6091c34a803f00d21e7400783a317f207744ae866d011e00c4022895527790116042808d007e01a43ce800f07462fe40ee804500d9023601f80690f3a003c1d18bf903ba25740478053010a01b40248031035e260c38085570f2613044aa895712b23a4473788e30a96409c317406d827e19b409d80c10015014e336803f00d20e8c036813b011a423c61f87270ed212d45be80f7075205240298275240605f2060c069007e2b4c5be408d8276023c0fb808480db04ec042808d0aae25bc0368743024619b404780c10e021e4c5bb895512ae25645a58e6f11c619cc071873f057a003c16f862e811b01b43a181230cda04ec060808d0236002c01f8069011e19b4018814d028a13fc9de837d1082471c1698954811b04ec0478085006206bc259808c8237023c07184b480db04ec336806d0246023c07184b50182048c3368069010a13fc2e98ff681c700fc0348085006206bc8fc81bb061210842ab8e70818300fc03483a3018203c43d98bf71f1503062fe808f007e01a41d18031001e07745fc80650b8d01b601881af0276023c210806c816b03c4007406d994e0212034c13f0e9e030c00780e300d22a240ee8085151a1b64862897f006206bc47b87090df61c1c036866916fe1084422843718aa25544a9895911e2232c43a88e3050e18d40d181a50782166486f8bbe80db00c458b81ae80d301b400780e3151a1b64862803f006206bc87b808f1da2064c0348a8a80db046c3a780c300da003c0788a8a80db002c04290c5144625fc01f8031035e0b34036895512a6255c4ac8e9117f639bc4718669016a077454485b90c6a46ac0e88a3b0092307c7eb8436816b1db401f808500d24cb4548406d8eda00fc01881af038e00c405a81ae807f04fc09d808f00da00c40d7800f01c629440048953016a00c40d7800f00da038c528800911ba21a419090c50276023c09880c10dea00fc5118637071a3fc40928812818301b400780e3027600c499a40b384920f9a036c11f026200c40d780b301821a448c99353011e003c210815f03ba)))) (q (q (q (ReplayFast.packedGroup 6 0x23c04181770c0e18140228153090e34444ab8e6f0182155c0c941538026025c04280e303e606ec1778159011e0e240418177008a03042ab812502a617742ed837907de1b8477941538026025c04280e303e606ec1778159011e0e240418177008a03042ab8125048e22f436f86e106f20fc447e91e1129225047378bb505ed00e6671864f00721aec12f825700c6047400a91ef00a5011630385fd0dee0b143808791031e01e432786bb0d7a097c12b8063050a054c5c0812f008a047419c827882a704942e985dd0bb60a2c1bc8153008a1b8491b812e82ef03042ab80e3024a05dc0c185d30bb6073c1bc83ef0a2a1b844a08e21176a10846db8793025e047c37b870100f2193c671804505bd073e060855701c606344a98957001239bc09781930dee0b14380818f00f206843278ce303fe00520c9d0d900d1063e3848364831b34443fa83650f25060e0bb863318a2237446d87090e0e2fec5da85150ee21fd41cb417791fa177462f408381e2038c060831f0246091c0e6808300ba0fc447e81cf030605dc0bf89471292250442f8ce51cde2ed443983531dba04bc0c78193031a1e5c37b82c500f2106c327845b0d76018c8f7418f976a344406085570c0a022442b82051a6e2ed4688860508d220b440286d9042e001c0f0811105ee0e1a041c0e3024a048c04186270c0e18142888709084e4cac36f86e10f91020e0718123031e25544a9895712b23a445fd8e6f0a2a238c0608557024a048c1238082831f34443fa87930e0e14420c6c70103261e4c1f1895708c239bc184887682b303040928123048e18040c6855702b218d446e88db17f62ed41b98c8d0a2a3444044848710ae0de410286df0bb624aa0c6d00d1c0223f20acc6010aae05644a088db122a227428a80839bae40041bc83850bae1f243ed8853111a020c02583111b662c8a0accbb506e6323468885108167193c38d81fe812f0e3c0fe81bb0276298404b8247016607ea08bc1170d7502fe6888158812f0e3c09d8a6100260bbc3a8892f176a025c0c68ae7195641cc07680be831b0b3c526411780c601d2059c97314be026e36c8292812f1d440fc81bb071e04ec530892f176a344449b8cb505de048c123918f0fea11a43ee804b03f62ec40fe401385de02cc2c6813b03e6004c060812303f61b140dd824701361d0c04b8557022e03b40fc816d0abe475c33187010e0e23cc5c68e6b09be12fc02588930fb1045e00980c10aae07ec09d81f305ae026c3a180850d8a001416289651a8a063448c8917122a082c10988f110ba2ed433186a5189222bc6db4097816604ec0f98013018207ec0dd8389012d026e059813b03e6004c06081fb03760e2404d809781c6025c0e385b10115026e00980c1037604ec0f980b30aae048c362824705ae026c44f891712a635143fa8707058a10dc07687d902da51d204dc01301660304042831f03f61b14442819701da07e40b68262812f155c0428123048e038c376814d01e2193c04b809b002a045c16d823f0e3a073410a868f0952063c0048c0b025d063e44f88dd12a6137484887f50159026e04d84c703ba168a08bc0e3010a1b1400a83170602254c0c74097812e045c16942a1802a0a84110426398622f141a4904881ab043c08680b68167004c09d81f30376091c0fd8085011e030418f81250d8a0b5c18180d50852182c769810f12aa255c478885f19ca232c73783871a3e0c14380823b106620c413188510e820c4405982bb0cca0d4c84b856c860b1b141318736860715343838e250c110b5e362870913d2344206ac013027607cc0dd824703f6021404780d5063e049409186c5086e121c3fd885104c60b5c181855d0ac61594265820b0cca23ac47a8c31176a219448b8741040a0aec02e94a106a50c0e4128827165e39bc4aa86650e82084c10242d78246121c04781250e86065c2b68aef021a05d4288808f035e11fc31a42638026155c06040d581820c7c09286c501c6355416b8bb515f231dc76986091a2210dc234848710a22e8406a83450416084c3b9823b040a251c77a8263104e158c2b280b684c71d0c2b6810d070e1e442cc40d58c1210dc428848701c6030409286c501aa098c33583ef07e230c41028379122e154c3a040d581c6030409186c50926122406a805d1df214444a585570c0248aa06ac437024a0db41f88773128e23c442f866506a619040928437016e03541b642d791d6250448a8ef90ee60d141f8866b09260de447b8d3710a61c2418840e983b609bc0b181d7033e03a412b800a80270e240dd8247071e25cc091813b14c207ec0fe82d70d8a0bec839801301e61d444978bb5126e32d4737855718aa1fd43cb80bf0f6e03b43ec81f90096125426f42d783fa0e3c4b981bb027629840fd86c5048e297c149c55705f61d445068709052624c42ee85db17f61bcc15d8772831f118422f91a105ae106c08e8797083217f40c7828a86032fec0048773025e0f8c2168456858f023c5d382c685f71d445d58d4485f3097c0ef41a782c60a2a079c41b0ea224e4471892f176a24dc737855705ee378c64881cd0306069c22b8309141a1cfc36e86db0e1203ca17bc6070c0a1e4439f82bd217609ce139820485e3018c0ef41ff84be1aea0d2d16d0c021d442ab900d13aa24dc49781ff1cde31dc1b98f3d034a) (ReplayFast.packedGroup 6 0xce408e8fca82c74fd418593de826b0ffc07e8163034e52c2054c0a9039a00143aa892f176a07f410b833b026a03f407f864f042a07e413392ef03ba0454956918a8617108408c421781fa02a40e6821703f90b7e2b68662842f0ffc0b1821483fb02d40fe80fd03f316140fc858683fb02d41ff80fd02c6085a0e6c0a901fe05c607e827e815305c416f80fd016a161c0fe85bb0b0a02a42c3417185be00143aa892f176a05c49fa85fd01fa08520b8c7551272238c4978bb5126e39bc07e83ff048e16ec36283071ff6513408c82f70c6a1bdc838841b039a05c402b83390c450c1e6db85fd04290b7e3a88247126224dc497885d1cde2ed416f93f50cde046417b8ffb01fa07ea16fc92f176a24dc73793f906623b3c2dd827f0d8a41c416f944c860328ac514830114390ba61748a8c860b001452d83a71499036606c8576820b001452c951520f219cc5dd8e0b036a0412180c31f1f2d0bce24a861501b31c4c06c86b685df1db406c8ba9069e0afc1fa42e995222944095927885c32a4459890a683f707ec6db42df9b6e429c2fe841b03be4e845f6428980064fcc5358eeb0059086e2658803090e044414441d7880a075c10d83d08147193c05140298bfa00a216ec02905c20a2a16cc63b0eaa24bc5da8931089e2fd46d1862b090d0b4e3a388a5006d083e31e86d3041e1992167c62b110904163468376805724c44978bb515f23fc401181050246066a014c26905e1009e0158027005246f44b941eb83d625ca166cc1113050af642e8c31163a11c462442a7890e0a96294862b2a4d03364978bb5126e39bc498885d01990a862028784853341cc45a8c3a852f121c21b83790e56125c74d40cd97ea033203dc55d00f5045e5778116850b15b46d142798cca36bc01a420b8cca084c10580cd1502341454840cd9b6e429c37d852b036a033213ac20103d909b6a4992d522150036191800c847b119c38c823d00ca1a1a131c20b11d909762d185a7098a0a64a694215842e0a2c0ef85b1042908e652b8a5b22c63d5a11ac58b20a2002a10bd05503bd02a676d80a8842b01f4a3b40cd819a2d7a0ffc58703fb0a9c152858483f731242fe82cc83f3414415341f39ce602aa0f0cf0f06fa0dba0cacb93032a15620e0d1cf0f8a162a0dec5ef00d204ec05580c100e2047c73981af0352145c804407180e601c4a588aef0c9e0ffc007411981fa06f45ed83ff08261e5c3ca8c550bfa077c145851700c63ac42c2858b20e204640e041bd837a1e5a0eac00b16aa0f720b1c0fd0f1652c43748163027214fc12b811d0e4506f607e878b0bfa18040ef828b037a070407e828b03be3b6c8288b550b0a162c2d8813500fa3c347588119274507068538a9e837b03f4a3c94b0826b03f420d81350f2e17f40ef828b038249c4a3b413581fa16ec08e842d1d7611040ea80b50b0e06f409a807d051614fc00541d581fa07740ef828b04ba09d40b1813505d2246c02b41cf95d6168a0e1c81923ee02420ddc74b0cae195416c419397d60a9c1b8417b8016077c0e18e9482ef0fe40598ce3023a00540b48c2282b31bdc1628701007201e20a9c35b08d2407c40281108227095c32a86ba815f109c38a8239116d025e5bf8adb1af1020e0318d5a808b004c34180b080271d2c32a816f07bd003e05980632242002c0ef81c305410016007813b03e6011404b80c100260bbc2ab80050116020c2dd878b17b602bc08f80ed0c9e018c35d800b05e6077a057c12f0d361bec14a8ed08107011404b800501fa022a002c13b03e6025c00780450182020c0028097010a09bc13480750ba615a418f80130c9e02cc058812f0842044c14280af02da054a057c097002609a413780750c9e02cc058812f015e2b9a0a9c95512a622fc43a857b068e0ef2089c097018215a42ab8085063e004c0dd8235233e080c37b81fb02da2b9c768895512a623c445f865b206215ea058c29d270204741368312815f025c0608085037609a45ed826f00ea004c18c82190166193c2e985690aae0c7c09282ef0dee1aec35e8b4f04ae09f414b812f016200547a5842b022607ec0b681af031e15b42d69015095218ac26a820b18e5020e00780450026020c09d81f3012e0304002c005058a19f403440838ad216ec05980af0f162f6c0318523044a128a007c13b03e6011404b80c1002601e40ac812f07fe003c0fc85bb0aae1c043b68097010a049417781230376091c2e9808302a605dc46f89551bae0bdc3ca41778e02155c0a982bd10ee064c45f8e91169605ec8108f1701c205dc451848b07d2137a0a9c5570e02246448f88bf169605ec471902101c2375c31b860702a5064e2ab87011a8a140448c891f0c0e22fc5a5817b11c64084070863702a7054c41081d481071c04092869b0c860a547fb8d450c0e246448b8b4b12d2020a007c013001d060e2ec85d507ea0f0c43e417b969622fc38090210aea1d0c7fb86070105056604b80c10aae01e4380876d010a0c7c09281bb048e10848178ed112aa254c4ab8295117e2d2c43a8e6f0d3603fc78b8877057a05640fc83c5077a05ec1a381770baa228c2bd41778de6107437341599da21cfc15e829505ba0c4434d8bfd0521011609d804482a73c5c04186450955020e78b86730ce208e4258404583e6025c071808500260bbc0dd838902b2)) (q (ReplayFast.packedGroup 6 0x42f48178a051fe20c9c2108ae70046121c5218229020e18ac142411b9ef21d4c4978bb50131037e3a6806513e9033600d8f790ea624bc63b8af9176a00c40298d110232463c3fa8421090e25dc51b8a1f01be4f7c5338f7b1b6226a42b185650199037e20780990bfa0a7c062c78b2962077c12b81be81334ef403bc0650145014e7bc8f8f1ea2093c498892f14d625dc5268a37143e3bac61e8bb515f2138c24d918f1a2210dc04c8486806301dc198805300363de406289fd156a29043ac8937125e2cfc5da92e50f2a36dc559841b252a21e4018809f05563332062c07700a6006c7bc8753126224dc497885d167e2ed463b80df022a2a4451680c50062387c54f403186620ffc0188edb274e09b40a88ccc822b429c37d841b05a22d7a06fc01b1ef21d4c4978bb500ee0cc4029811908362ba443c809f199a03e406f85fd01fa09940ef40df925e2ed449b8b3f1b6e0aac06240cd8452132a062d0711d66512203ec753125e2ed4498885d148a1bec62491790d8e463c17d82b680ef006c7c789311862014c49c88e3125e2be45da89371cde30f45e283b51ef201dc17481eb018a181c302807d13fa2ad45148a5714821e5406f8c37084e42ac153407d925e2ed4498885d186201f4839916314b608e451a8b251a221a8c6cd86a5041e081c457407d926230f40668a4502c228b203bc01b1f1e24c46188053125e31dc5da885d07fe3de403b829900fa2ad494a8db680fb03f43c581fb0d8a29145168a9f1a7a18043a18db080ef01dc55a80fd060d01de08c841b07fe03f43c581fb0d8a3b6c0ea8a4514b63f1403e8d6c80a704d408b8115003604d43a88931187a180402988b5252a2a2451e81611449014e08a801b0ea224c461e811b1ef224e46168129126e2cfc5e283b50eda049c0a292ed1452295c52080531a2e376c55982bf036201da0a2c12700361d44498811b1ef2051450e8a1b063e08440298b9d060105160938115003604d43a88931187a1814303811b1ef224e46168129125e2ed449b8b3f178a17f46888469028a0584082805303360b4c5c985d30515051608a801b0ea2181c08d8f79127230b40948a35063e0b640298a42824f006c09a811b14a228ec18f805308d62a3c3e88c12822b04d408a811787fe0cc4037813904de09a403a829d177a1a1422087ea822b006c09a8751126230f47bc893911c6057408b40a995661c0491940778306341a029c3ff1ef2193c0938e1500ee051438e811503ba05a4054805280ef3cc417a88e500ed057609c85d31bae29f45278a2102c228e208bc751125e2ed46328939185a04a457c8931187a2a345288a3b1446510c18f849b0ff2463c0c68437013315b404c40ef94ca40bc54740e7a05e28147f8832708420592026cb9114d6287c5368701083a4774026868d05520a5a066c93118621b1c39480cc818b07ac002876d1b6e28b452d831f0c3a201c6ed8bcd057e060c26640a984ae0762046c75500562992019c2f9051605a400a401b81521d44046892f176a006c019839f01ce4fd42fe8601006a03141378269044646cca4988ef0335031613f80c481cf103c1988c9501ce332a019c0a90ea2006c4978bb5011a001401993f50bfa181c30080350ea224dc65a85a3005612a42ca403597aa2a22019c0a900360ed409580330ea224e4471892f18ee2ed49c48bd50c02432c0d240338ea224c4618817903d624bc5da89371cde21745e2808d0066174c1348249006a17f40cd85a317260b8c0ec40358e8600d43c9820b13f900ce3a88931186205e40f5892f176a24dc737885d178a00cc01a85fd05162e4c0cd4035806a36dc6f18ab506aa28b2019c03303f61bec4084033956a2a041178966803702a43a8892f18ee2ed400d803301de032c57386f70e020044949824480230e7c207864f002209fc089826f10324c1408b40ef8066006c1cf80a90ea224bc5da808d00a2032403680ef04de09a411180752926166a077c0c50bfa4ef2064c64f002209fc9a0874d032a2062019c01b073e02a40288331192a075c66592d50bea2ba42228033002205da019c06d22f60a0200dc0a90ea224e4471892f18ee2ed449b8b3f1cde24c4618824703d6011400d80330192174c0658ae7217a463c12c8731086e370c31b8a9b144a074c39540cba7be4a0a064c24701521d444978931186224dc7378b3f00a2011400d80330d8a03240368fb703e21e2a019cbb500661c0481783ce819302a43a8892f0036011449b8e6f126230c4123866d00661b143c5807117b500ce7a8800515f22ed40ae929527be14ac85e8a050ff211a468f8032803702a4022801b04de09a4577807517b60c6410c80c90152006c2e980450ea224e4471892f176a023406585fd01dd065612b8251090503be2d185a7181e2e4c0ec40cb848a1ff2064c64f0e9a552c064819b03ba09f49e0401b8152011400d80ca805716344978bb51fca2b9c21085fd0055032e0f58751125e2ed404680c50bfa09140f28a6b149a29940778a62818b077c1458c0f0b49006e7db80a9008a1d444978bb5126e32d4046864f00e21d345ed954b01ca1e2ca5884a90b2a002c00d81951412066a005c6eb0196031416e800b033e077435886ab088e462a022c13907fe09bc1348aef00ea0a7418c8219008904e61ff878b296204e412b825f0d62) (ReplayFast.packedGroup 6 0x392023c01114c200140aa8931125e24e457c88e3008e07b413a8abb159212146188e630d8e30f418f899f01fa438c54385570926014c0c49460808f004455d8a6102aa24dc41f8931187a30c418f8005133e1db40468123008e2a5c0388a4b049e084402a8fdf069a2ea45ce80e100d501c60088abb011a011c54b8a6102aa24dc65a8931187a2f14618831f000a267c0228a7516d22a1c3e38da31f3a0bca023c01114c205544978af9126e32d44988c3d000a03b409a89b5048e0eac07e899f150e03fc2ab807117b61e2ca5886c502ea076c07a819f00a604842498047028d02360088abb14c205544988c3d1466023452589b502c204d454b408d802228cc5308155126230f4002804514ea348c0468a97126e32d44988bc518622aec4cf8201150e1f1c9e6408d80221a6c7e6800b81fa011407f81f90c9e01c405a8bdb042a1e2ca5881dd0b3e1d3419d800b0e3a313200fc06501fe007c327899280a7155c18f82fb141a20d469f86f2809704e413780b0805b027c075865504ae1b02015c40f01f203f4a584025876e429a00dc3270c7607146d189690abe054a008c02d004a004465c866e802300940168a6b0842006c091802b0ea232ec498892f0c02181c5da8af92aaa40bc37b8023156600441c98a40805700940168a6b0036001401a80ed0ea23f94303802a806b4a547f24025805a006c012804b00a61d444988937125e30c465a8bb5231e4fd417087f51a2217f4300876308d200d47d0902f112e445c55e84a9097e4e9c2d6846329a5014e025801b005a32e4029404b805a009400d80cd0ea224bc5da918f126e32d4046812307261fd468884370fb2012c065902f19562b9c37b80ef002201940518a3c81df03bc5d88a7e819b0e8420792b101ee05f40dd80ff009a2064780809f00ca458437586c113ea4332046c01b004a00b43a9892f176a02343a9892f176a463c57c8931178a30c409187f51a22033424382470102174c08284211956008c573410592ee299453180e9a0ba359c103862a819b1d4c4978af9176a24dc65a893110ea463c3fa8d11090e10dc23488170fb22e84073804b019729945d88a62811b0e8420792b102fa06ec07f804d03ea0234032809f02a224cc86686c0809b3f1c07f83a504fd0096016801b000a3d443a9892f176a00940298305009a0a22029c16301fa16c40ff4025804a006c091802d000a3d443a98931186230f40138937107e2f143b68053049e4c9c99a8a37149a2f845ce8ba91f3a549c035cda305e601aa029c02d000a3d44012804d848e1d4c4988c31187a009c4978af9176a21d48c78d110ff210dc243846910f6205c5d080e7149a014c5324025800a1d4c4988c31187a009c4978bb5005a006c091918f009a093c51b8025149901360028753125e2ed408c84210756091c09180ed000a1d4c4978bb5023203f44988c31187a009c9ef93bd00e22f6c0798a62805b0ffc00d804d005a27f406583a10ea229f449b892f1272155c17d8e6f176a238c39f86c50f2a0c24637841b08ae174c64240cb809a00b455a89fd1316006c091800525da295c0658a411f1e30ec04e8931126e24bc2fe86010c0e181494a8c31178a39bc59f8af9090e11a461b92e5100a2acc06682e90bbe411c08882ed04520a92066c5b104b9032e55a89fd048e1d5449b892f1cde2ed43ca8db714fa03162ab82f681530bec53e402d809a006c09180a9018a0e8419890fb0d2e332c10180cf005a2a0454880cb1b5d03161da80051f1e24c461880cd018a0ba2066c0051f1e24c46188c3d004e24bc5da885d076a15a403e80fd03f6296c8c780248153013400d83ab01520cc487d86970ea2332c101812b1262033c0168c31150209e4065c7430c2902a6026801b000a0ed43a98931186221744978bb5187a009c054812b018b1d4c4988c31187a009c4978bb5231e34443fa84370816121c43d88b100a60af452d40a98756091c1ff812301fa04640fd80f31501013600d8045018a01340228a410726262c1da801b02463e3c9768a57126224dc4978bc5187a2cfc5da8af9026a02640588a8d156602a438087cb1e2e08c43a1864502b6109c21485352a4e086c21b887b05dd013600d8045009a0314002404d808a006c02680c587fe46c404090fb15de027c43c8685023a06440098682809b006c02283b5024604d404c80b10ea624c461e8c31004e24bc5da8937167e463c68887f5009a10dc243810510f6014a058caef0c9e16ec0598269016201d204cc3ff01d1014e61e8bc5063e2fd431595271b460bbc2b6404d8ea624c461e8c31004e28ec52880258ea624bc5da8d1115f224dc41f8e6f126230c43b6831f0456084402a843717c2061443d83f505761cac02f82610e823f14269802480630774019401b80363de4018804d00a62e8c33740538062013400d8f790ea624bc5da93f50c0e18048c789311a22102c45882bd14de2a7c210811900550136018801b1ef2014c0268a6b0eb210844978bbb176a2acc7a580772529023620780990bfa03f4062404d80363de43a98939185a24bc63b8af9176a24c40188053019a04a402680cb15ce28147f88327084232ac2158023031e3c940838a3d0ada08a4167404d9ef21d4c4978939185a04a457c8bb5126e2cfc7378931178a30c42c6811b0c0e181403b808d009a))) (q (q (ReplayFast.packedGroup 6 0x1b643b9818912e629844978bb51a2224dc7378c310bb6463c3fa824f08d20fcc44682bf061e3b7a00ac00502760054034808b004e21a448b8953001602ac07186d9010a049418f87f91a2200ac014803b128e23c445f804506f209342b08058808b0fbc109910480773be401083788053121c0c78c4121b1009e005801500d2038c0458085024a2fec01086d90ee236d4618856b187a2f1401481b301b1007643b80c6802b0054528838f0016005454a8a8d14a225fc71a87530bb61774498892f02762fec5da8af9152e3be48c78379043e028200ac01514ae00140058ab9257a1d544988bfb15a2145401088c5125e2ed48c782591a221cd200ac005004e005400e4027800a04ec005801d007e24c45fa892f176a266c0c3918f063e1fd468884870c5623a4023401d801639d452f40158eaa24c45e28c3d17f63be400e8c31004e005200ec745003900b60058acf176a1fd44cd929900f62a8a00ec7430c8218fc02c80bd003a0d42015c3f10bc203841fe402998622f145fd8bf5110a3be46da8325046652ac2bb401f8ac61594030836d1122123424c8262802f18ec096822b0f0d00563ab893117ea1d444988bfb1df230c42b8945506da180c6d183250466523c476401184ae0b92005c01f002e00b400880cd00fe002c01481a9005603f4a31825700ad002e00f8017002a00b400880ab021204bc7a5895519ca002c0a58421026206741c88b2d00ee023a016c017002a004414a811f01561bec02540178022022c0058131003e01a400b81a3015600b40ce812f008a016c03c803b035e013202dc7010c763752026c01f0022022c00b81a3005a04bc092800b015601140a58f4b12aa256445f88cb11c6013409180810ba60b2c2ba8631055e05fca66803b011d0136098807f00ee22640474045834602ac00581310e861574047803b00f21c048ed902e8077002c03b402d802e007c005833100de04e408b877d05960e8487d821d005a332a00bc13b0022065c08f829500d2022c0058131024a007c055803b033a04bc21089651f42390c2a7855512aa254c6c98d3312d2081c00b403b881e0cc401d820321f60da41b792d5182a110420b826d054100ee6c98665292e045200fc0110346004400f800b007604d40a4403b80220214005813100d202ac08f82c502e6030200fc13b002201a40458085001604c409280ab0076007c04781af0292157402d807f01322bbc058815900f208c48a88c570a92109c21488f909721cf4243403b8022022c042800b000a02ac08f8197052a04c40348211063e0494162809d2186398c6c990330fea1e4c2b0855f11ea245c30280b710ca30dc67980e10a7100de75981b88017004400580c2802b00440d1400b8022002c03c8015023e1be414a80690076023c0928247035e36141b080af286607444aa823705622d2c188820d10a2215438580371fdd005601d801100d2002c0088079011e030407f808b035e15ba005c011007606bc03480c10016047c09d81f28017004406080690076023c09280150156002c0918045037a01345ed800501fa04d43c594b1025e1b1416b80f519560b24181858b12aa043c086848511e20b7c2434045802203042ab803b035e01a40478125048e022c0b680670aba0434022812f19561f344aa86b71d221f64a3a400b802a0044055803b011e01fc085806702e20044055803b011e01fc085806700163f1a033c0110076023c045828d008a232c228812e80ab01a4045816d2755012695590ee807700440d180ab00760a5408f82c50092012e00880690182012c6a281a9122e138442e8c48809701a473980c08093004401d8197034602ac162829500d2022c8eb80c0807700ec02480ff24a60152024c0110076022c024801100d201e431d81a301561c04060806d23ae1b14207878b073e0b2c18c81ac8093004401d81a3019100ee09d801100d202ac00f82c5023e00ec045867d018100ee008801f0156047c07e8069018208542fe8e72803f0044042803b026201a410880ab000a052418f801f0116012403c82310c76527462b4049802200ec02581488077004401d808b010a00140248011015601e4380831f024a01a431d8045025e10848178d3b12aa255c11b88f110be209c737950116d2180c0534049800a00ec00880850c9e004418f808b0156049403480c102be01140978049186230f45fa804716d21d0c301872b0cc50126434889f12a607ba023cc31178a22147ce952701b100ee00880ed0d36002c09f40118276004200ac13702d646543d787190c9e00ec90380150a8608f4687401180222aec023840f00d6292c1c98753126e20fc59f8049152e019c56181990c764b9411886c518262b243c586f70e66174c134811304b6206410186610565019e0088049152e2aec0358a4b07261d4c49c88e3125e2be44988bc51862011c4cf8201150e09d43dc855700962e9453a8a33064e02042e980670af618dc36d825502fe1f22024c01100d6292c1c98753126e32d4023840f01fa1e2c0388a330d8a06645258a8700ca07042ab82fb0dee0122038c17d256207d40a8404980923cac26e406b8022011c20780710ea224c45e2806b152e174c13782690446033c100857a80e3103c07e806b84fe1e2c362819880ab103c1cf814f1e3e09fc3a682ad0bde17c426282230afe) (ReplayFast.packedGroup 6 0xe7c013869b0ea624c46188b91125e2be45da887517f6030c55981c5089e10ac1938a051fe210842438237216e205c4238018818700043a9892f15f22ed44988bfb1eaa030c1f183ed03761d3418e80c703ca014c2158605019345f469c40c78ea624c45fd8f55125e2be45da8937167e1fe419440c38ea624c45fd8efc817b000407b9255012a09c4111409d84e20774178409780022fec61891c3157a2b240178014810b3d5400a4005867a0006002813b000101161fd82768077463c24390a106f100a630584250f2d00565fd909f08560ca2004c759125e2be4a004003812a09c403a4001800600240428069002a017c36c808f035e02ac09285690052251c4a48941129623c442f8ce5119601147378bb511c63194304831f031a3b4c00082110e1a19941a883f10e8615b428480d1058d00063048ed308d22e8421b8851063e355436c820504121d041c185550a12042c08685dd000215b425585631e8100a602f8d550db204942b48ef916fe23f41b6837900c220c4448802912aa254c4ab88f119ca232c737831f007608447e2809d0cca3b7c16a87430c820c0c06a85988077214c01d87391e8a0c4201dc709031e0824214837e8053017c77c812516fe23f41bc818c8013000c02f80690db201ec0558085024a00ec0988211131e0fbc1f88009023e065c1628e631b2630c448b87f50a71002602f80ab0db204c4108898f07e20fbc004812f024a025c4a38949128223c47378bb51f8a34443fa802906f2124c06040978c9e030c151822104ae264a01dc06900f60024097805f0db202ac092803b023e065c1629483018e1fd46db8605017a03042ab80971de60fc41b640c7a9061b644aa895312ae364c4788e6f1eae351419f403b863e091c02f86d90156030401d80c3128e25244a08ce5008a39bc5da87f91a8a34dc688870704e5030e3b885d3006100ee11f871d085a0a8c8c4400980be4ebc00489bd128e21a44a988f10156017c6aa86d9085642f401d40bd82ae2d5c21b400b8016072205bc00b1bc902d60058b7c8167002c12940b1801616da054c00b11d1029e00584b48147002c12040a1801606da04cc00b0879023600594e68103002c715407d80164a6201fc00b007d01ee005814c80f3002c966406f80164b7a036c00b26a101ae005899a80cf002c078405f8016038a02dc00b146101660058a9480af002c560404780162b3a00fc00b154500760058ab8802f002c524400d801629ca001c13b001a295c0018ab315762d640058bbb15721d4c4978bb50f2606d44988bfb0a2a24dc59f8e6f1316113c46388fd01a61cd41c290bb05d6225c00e400d8276002c00180150ad2061c7fa8753126224bc6188bfb10ba2ed457c8b91002e2b0402980091df223f436c8e35231e37942e981fb157a015c018929301ae319400680470e86007a02bc2db045634e200bc00b030e000c3a9892f176a24dc59f8e170c7604b473789311fea005c7538c3b1246181c21b840b10a2226c18f8c13110a193423740178016061c3a9892f176a24dc59f893118622e4457c8bfb1df223f400b40538dc6176c706404798ee2ed44478100807326a4755402f8dca1dcc15f8664800704ec00180278016061a001c0270072000c1238053005e262c3a98931126e24bc5fd80091cde2ed428a88fd14d6463c53e855713da011c7068d370bb61bca017c0270072000c12386d9005d014e00592df00a627f4054405380164b7c123802f9c6a1d4c2ed8931126e24bc2ee8c3117f639bc5da813d0a2a0efc1bc8857040a1d04312818c800700e401380030ea624c449b892f12722fec7378bb511c6145402b802f148229ac47e918f14fa155c7eb80470ee2176c0298734808f1b1436f87350342011a017c02700721d4c4988bfb0a2a30c400a85690db22dfc8c1877307e20e141bc888d005e0a4c17d841f031e181c0f140578016009c01c875312622fec28a89371cde30c400a856925be09ec09e88fd0bb60e14030888d11624c8c3a9892f176a463c4988bfb11fa145449c88e3126e20fc618807d057a084482d8edf18c6014e2ab86071bd100e6005802715721d4c498892f186221745da804d00ae2a142ab800b048e1d4c4978bb5231e2be449b8e6f126221d461e899b063e34443fc808907ee20dc42b881b01ce29cc01c8741040a017402f805280731b1436e8039040a339a02bc00b15721d4c4978bb5231e24c4618885d009a193c49c88e315f224dc65a8e6f187a00540138569049e292495f8a8500ca155c7eb8057154601642d881cf095241940058fd713360c7c3fc8be118ea121c0c2837906f6421a02cc00b150a292412189052471015e005918f133618048068dc3192225b41fb843711ae1cac06d85e2809b002c55c8ac7259a30946248db7214e0b9c2988505036a1d82025c00b1509011e05982b8807710845028b8f05fa0bfa017d1291dbd00363aa893117f61dcc3b881891df224bc63b8af9187a30c41b683850c020a1c00681430cca00bc1a84027801619b400a856914be25cc52b8a61004e091c71a86d90ea624c45fd8773031224bc5da8d11126e39bc61882930bb61fd401d8029057e222c76f403b8ea624bc57c8bb5126230c41bc83f310660c9c2108a0522fa0bf411d402b83021a7a013ca57002a15a40058a5f1c6a28d43a9893117f6)) (q (ReplayFast.packedGroup 6 0x4003800d02760054023869700b2007400b806b07420fe4198803f00ce24c4497926918622f1442e8bb5009a463c025802d0fea344401884870ba603a200ac001001a001c34b8751126224e45fd88e3002a00640e3801f800a001c1da898b257a35c42ab87bd004200ac31b4019803e29f49ae8e34802b00143a889371cde001c1da897f14762a3400a8a7701460c3c36c80530bba0fcc8a7400d82760004003869702560034054801d0ea224c461880790002011c003804b00d6091c1d083f9024603cc01a8018801b04ec00080070d2e0ed43a8893118622fec01480350002001400386970ea224c46188bfb125e2ed449b8e6f1852009c0958247001a2e442eb8d7105361b640628c2b156500d600083f9008605da014c0051d9209ec6f3813d257a4d740c494270c7a00bc6bc83f2800f04ec00340258002453c8c08d98803f0e4c51c4015872628ea007c029065d002e01380a701321804147800a8013016c3c6839d066d001e004800700ee001c00480270ea224c449b892f17f632d45da81f70856427c85e906f187200ea006c0b1150d00260008015004e091c00680490ea224c44978c3117f62ed4004801f012600940078793010a1bdc08981aa804b091c006801f00921d444988c3117f624bc5da8009002a001c1c48022803f1d444978bb512622f1402480270142007c7a5896b01364a52011c00101ee0042004c0090cdd004600080930c9e02140c58223012a008a007c027000e01049ef400d802a091c003800d00ba4ce43a88931125e30c45fd8bb50012003c73a803c801f000404980968013009c5bf806f001204f484f8f55085600d401c400d802a009c12380070712048c0068751014224dc4978cb5176a003c0368059009602a42ab842b171e42f405684de801f00040038389002a00343a8892f176a24c442e8bfb004e0094008800f0d8a3bfc021400f80c601cc327892f176a24c45fd800f0d76174c37b81328023129c00880c2801b000407b85b124aa492400680b90a3a1d2c40c84112406088c262814103b6536200ac007002a006e1ca80b4803302cc02b4015804e006c3a8892f176a4b7400c84210029006e2c68123004e02dc2108751197624c449786050c0e02f46188bfb176a2be404c8b9101021e5400d8b588093011c036804880830e5402040778726005a02dc017073a016a02ec39500b500f61ca8a22801b00042d8818b237e147492440078276001c023800d0ea624c44978875176a2be485e806d064e3e845028ff10ff22e3c1fb808910362134193803d03d20a4415a805d2169012603e8cba800f04ec0038ec90ea624c46188bfb001204f44978bb5004e02fc7a540399d922ad41498a80806b0c541b640099d9204f413d8773031229bc535863d28be00e2003c13b00ee0124000800702761d4c4988bfb006a1b143b983e300ee01c40044007800204ec01a8077000e024c024403580ee04ec01a80488047000440c8257004610340bd40498ea624c45e2801f125e2ed401380a11956012201ac005000e04ec3a9892f176a24dc737893117f600d404386f72aaa38d436c90d91a061dcc285818929762b9c01340358002001c042920300ee04ec3a9893117f6193c1cf81ab0046174c3b88035004d01de00080070c9e02bc0488001012601da057c001000e193c06f8001000e193c04b80af1805030e62c8000815f04ec0ca8225094d025e000839f0276193c05e80850e9a480c0d584c5032a008c2be80e48123244c0088c02810f000432780850d7a044c04f881925d203e43e98090804b09ec97d80a1257a509c012855080131d4c49c8c2d125e31dc4988bfb1862009c09480351c1a1dcc0c48009143e4f7c5338a6b16fe36c43a1803880131d4c49c8c2d025224bc5da80410012012201acec10db200d2042c64f00e609c400740498eaa24bc57c8bb512622fec5528a9b119e3d542158b7f213e10848be8379058101065198cab1449001e09d800680730014535802f07e5008e00082570325007e166897e802b4f7c7054007800e005402b800d008e007400f863b064e1d4c498892f0b22221200ac007002a2aec01a8a6a802b001400380151586267c5528a750c760c9c3a98931125e30c45fd888515f200bc01c82370e1620a48358c20802b001c05b8755125e2ed400a8019a526079200ac755125e2ed44988bfb1eaa24dc59f81e70029001e003858d0031001e0038ab3157629ac4c5872c800f009c3aa893911c624bc57c8bb512622fec003802314da2a3c7aa85d7213e1fd40298579064e0322011c755125e2ed449b8b3f12622fec618863b03ce00bc00a80b6800f163400c80070ea624c46188b91125e2be449b8b3f17f602dc0118ac3118a292c716863b064e014c84f90b11ade2cac1bc85370d71008e3a9893118622e444978af9176a24dc59f802315660104520402397f63d5401181e500a6427c215832722fa1814043402397f6021200cc06b00ae0034023801d00da18ec19380af0ea624c44978875176a2be43ca8b8f13c210ac5028ff101120fdc01183b1109a206c16a803d21be23b2003c0b700020e7c123858d0ea624c449b892f167e00646188b9117f63b24759827b000e012455d4007800a2fec3b983eb07da2ed46188569012e198c332945f063a0b54116836d1b72001c3fb40198002) (q (ReplayFast.packedGroup 5 0x71c001808a8003001400080ab0022023c0038005025e002c03486d90262040c060830301160674210800f00aa23c4672863f0c82412406a901f04960e02008c013001601940084001800a002c03280c10156005400980070012001403486d90016023c181812f0262040c21081af11ee32ac71086f712b20f8c1f5808711c60004317807e802b004c005801180922c7a005c0050182002c0458005000e071c034400b8026002c0088005000e030403481c70115004600980150046010c0088051010a00a4020805300ea00740898319005a1a04141400f800e00244a38955001d004e09d800500f5003600280070032022c2eb8d712656252420d8909201500260028124800f017c002c005001204ec023800700321d44498892f186221745da8b1f0099002602b813b000e005c00680670166106c02c8021160e117422d80150149001609d80090ea224c442e892f176a00145fd827b0ba6009c04681fb2579001600380630009002e021807c801300140038003803200f4040805b0ca205bc00140058276001400f800d1ef21d5c49b8b3f006e1d5c4988c3117222fec7598ec9000e0ed4706914f005e517c0c48034800b0024002800a8013001c00f8019002e00f403c809f0025001600f801b01321d444988c31172224e4471892f176a24dc59f8bfb1852001c01580310ba61ef400687711d8a002416180b517a6001471a8d11066e00ec55981b101b9006e0038019002e00ac00d809d00621b1404a8075008a0a7408e80130d05007e09d8025003e002e0058750803f007c764802519d6001c2eb812a803f007c00dc00700560034018801b065900ae21682a300b1007e00380250256091c00683b51d8a02d400d8753126224bc49c8c3117f62ed461688e317222c845e9918f1c6a342c36f8d1108d2007c01587dd009e2682012c13b007e001c00b801500ba00e40398019008200cc7598007003209c413581df0bfa1d44012892f15662aec1f28ab4807f001c02e804b00da00e2019c13b006500e601f806a80673b2436280070032005c00a805d008200fc035807704e201cc04191ad0066127c7b640038072000c11a40138cae004a000c07100010206155800080fb05dc000407983c2000203bc1bb000101ce0e1800080db03ec000406b81760002002c0050535018e5d9800080bb072c000405ba74e000202cc8790001014e0d580008097059c000404993ea0002021c093000101060c58000807f4fe4000403d901a000201cc227000100d600283f2805b5244000402b800a1a7a014c0f9000100865748000803b0d7c00040198662000200bc3f9000100561cf8000801b) (ReplayFast.packedGroup 2 0x9d8001000a002c0078007025e005c05582c5032e00340098005000e000c09740078002001c004800b000a003c0cb806901560b147d0842112a60eec9958e4317f611cc28392fb1eaa0fb403088b109ce149c768400f8002001408f400b80de000609d8013000a001c060800100d2))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  intro h27 h32 h44 h45 h48 h52 h56 h58 h59 h61 h64 h91 h96 h100 h105 h112 h114 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3417,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z837 65),(R Z3998 u45 45),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1512,(R u48 Z2388 48)⟩,⟨⟨(R u7 Z294 7),Z3610,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1002,(R Z4108 u100 100),Z1002,Z1002⟩,(R u65 Z1685 65),Z2627⟩,⟨⟨Z472,Z3792,Z472,Z472⟩,(R u71 Z1153 71),(R Z1902 u69 69),(R u56 Z2811 56)⟩,⟨⟨(R u6 Z647 6),Z3918,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R u27 Z1345 27) u59 59),Z2158,Z3204⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3471,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z894 u114 114),(R Z4020 u100 100),(R Z894 u114 114),(R Z894 u114 114)⟩,(R u27 Z1547 27),(R Z2432 u112 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3654,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1043,Z4129,Z1043,Z1043⟩,(R (R Z1742 u100 100) u114 114),Z2713⟩,⟨⟨(R Z526 u91 91),Z3833,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u57 Z1223 57),(R u70 Z1951 70),Z2847⟩,⟨⟨Z686,Z3938,Z686,Z686⟩,(R u96 Z1413 96),Z2205,Z3257⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3514,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z937,(R Z4041 u114 114),Z937,Z937⟩,(R u96 Z1620 96),(R u57 Z2497 57)⟩,⟨⟨(R u65 Z396 65),Z3712,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1076 6),Z4156,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1783,(R Z2751 u125 125)⟩,⟨⟨Z568,Z3873,Z568,Z568⟩,Z1275,(R u71 Z2000 71),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R u71 Z726 71),Z3958,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1452 u61 61),Z2304,Z3323⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3568,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z977 u52 52),Z4062,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u96 Z1639 96),Z2560⟩,⟨⟨Z440,Z3761,Z440,Z440⟩,(R u7 Z1118 7),Z1852,(R u56 Z2768 56)⟩,⟨⟨Z613,Z3898,Z613,Z613⟩,Z1307,(R u57 Z2074 57),Z3098⟩,⟨⟨(R u1 Z795 1),Z3978,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1480 u125 125),Z2348,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3432,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z852,Z4004,Z852,Z852⟩,Z1517,Z2399⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3632,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1013,Z4113,Z1013,Z1013⟩,Z1696,(R Z2642 u123 123)⟩,⟨⟨(R u27 Z480 27),Z3806,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1163,(R u6 Z1918 6),(R u56 Z2815 56)⟩,⟨⟨(R u6 Z653 6),(R Z3922 u45 45),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1375,(R (R Z2167 u105 105) u122 122),(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3488,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u27 Z900 27),(R Z4025 u114 114),(R u27 Z900 27),(R u27 Z900 27)⟩,(R u27 Z1553 27),(R u48 Z2444 48)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3661,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1053 u69 69),(R Z4134 u45 45),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1746,Z2727⟩,⟨⟨Z533,Z3840,Z533,Z533⟩,(R u57 (R u27 Z1231 27) 57),(R u7 Z1965 7),(R Z2854 u120 120)⟩,⟨⟨(R u7 Z695 7),Z3942,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1417,(R (R Z2220 u105 105) u123 123),(R Z3261 u125 125)⟩⟩,⟨⟨⟨Z161,Z3521,Z161,Z161⟩,⟨Z952,Z4046,Z952,Z952⟩,(R u96 Z1626 96),(R u57 Z2505 57)⟩,⟨⟨(R u65 Z408 65),Z3718,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1091 70),Z4161,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1794 u100 100),(R u56 Z2755 56)⟩,⟨⟨Z575,Z3877,Z575,Z575⟩,Z1283,Z2005,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z732 71),(R Z3962 u45 45),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1457,(R (R Z2323 u105 105) u125 125),Z3327⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3574,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z982,(R Z4081 u45 45),Z982,Z982⟩,(R u1 Z1649 1),(R Z2566 u58 58)⟩,⟨⟨Z448,Z3773,Z448,Z448⟩,(R u7 Z1126 7),(R (R Z1876 u5 5) u45 45),Z2787⟩,⟨⟨Z622,Z3902,Z622,Z622⟩,(R Z1317 u122 122),Z2117,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u1 Z804 1),Z3982,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1488,Z2362,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3437,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z860,Z4010,Z860,Z860⟩,(R u96 Z1522 96),Z2421⟩,⟨⟨(R u71 Z308 71),Z3641,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1027 u5 5),Z4118,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1704,Z2682⟩,⟨⟨Z496,Z3823,Z496,Z496⟩,(R Z1184 u32 32),(R u6 Z1924 6),Z2821⟩,⟨⟨(R u70 Z668 70),Z3928,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u27 Z1383 27),Z2183,Z3231⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3498,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z907 27),Z4030,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u96 Z1564 96),(R (R u48 (R Z2458 u44 44) 48) u64 64)⟩,⟨⟨Z368,Z3670,Z368,Z368⟩,⟨(R u6 Z1060 6),(R Z4139 u45 45),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1752,Z2736⟩,⟨⟨(R Z551 u44 44),Z3859,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u121 Z1249 121),(R u7 Z1973 7),(R u56 Z2862 56)⟩,⟨⟨(R u7 Z703 7),Z3946,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1421,Z2253,(R u96 Z3297 96)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3545,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z957,Z4052,Z957,Z957⟩,(R u96 Z1631 96),(R u121 Z2528 121)⟩,⟨⟨Z424,Z3724,Z424,Z424⟩,(R u70 Z1099 70),Z1800,Z2759⟩,⟨⟨Z579,Z3881,Z579,Z579⟩,(R Z1293 u58 58),(R u48 Z2022 48),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u48 Z746 48),Z3968,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1465,(R (R Z2328 u105 105) u125 125),Z3335⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3579,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z989,Z4087,Z989,Z989⟩,(R u1 Z1656 1),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z457,Z3780,Z457,Z457⟩,Z1132,Z1884,(R (R Z2802 u114 114) u120 120)⟩,⟨⟨(R Z630 u69 69),Z3906,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1321 u122 122),Z2135,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z821 65),Z3988,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1500,Z2374,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3445,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z872,Z4014,Z872,Z872⟩,Z1532,Z2427⟩,⟨⟨(R u71 Z312 71),Z3649,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1035,(R Z4123 u45 45),Z1035,Z1035⟩,Z1715,(R (R (R Z2699 u100 100) u114 114) u120 120)⟩,⟨⟨Z513,Z3828,Z513,Z513⟩,(R u96 Z1200 96),(R u70 Z1940 70),Z2843⟩,⟨⟨(R u70 Z676 70),Z3934,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1390,(R (R Z2193 u44 44) u59 59),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3508,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z916 27),(R Z4036 u100 100),(R u27 Z916 27),(R u27 Z916 27)⟩,Z1576,Z2488⟩,⟨⟨(R u1 Z379 1),Z3701,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1069 6),(R Z4151 u114 114),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1763,Z2745⟩,⟨⟨Z556,Z3863,Z556,Z556⟩,(R u121 Z1261 121),(R u7 Z1978 7),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R u71 Z717 71),Z3952,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1431,(R (R Z2271 u100 100) u112 112),Z3318⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3551,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z965,Z4057,Z965,Z965⟩,(R u96 Z1635 96),(R Z2537 u114 114)⟩,⟨⟨Z431,Z3756,Z431,Z431⟩,Z1105,(R Z1822 u52 52),(R u56 Z2764 56)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3885,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1297,(R (R (R Z2062 u100 100) u112 112) u120 120),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u96 Z771 96),Z3974,(R u96 Z771 96),(R u96 Z771 96)⟩,(R Z1476 u125 125),(R u48 Z2342 48),Z3351⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3596,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z998,(R Z4103 u100 100),Z998,Z998⟩,(R u65 Z1673 65),Z2621⟩,⟨⟨Z466,Z3786,Z466,Z466⟩,(R u71 Z1146 71),Z1892,(R u56 Z2807 56)⟩,⟨⟨(R u6 Z638 6),Z3912,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1334 27),(R Z2142 u58 58),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u65 Z830 65),Z3994,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1508 96),(R Z2379 u112 112),Z3410⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3424,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z845,(R Z4001 u114 114),Z845,Z845⟩,Z1513,(R u48 Z2389 48)⟩,⟨⟨(R u7 Z295 7),Z3613,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1003,(R Z4110 u100 100),Z1003,Z1003⟩,(R Z1687 u105 105),Z2630⟩,⟨⟨Z473,Z3801,Z473,Z473⟩,(R u71 Z1155 71),Z1905,(R u56 Z2812 56)⟩,⟨⟨(R u6 Z648 6),Z3919,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R u27 Z1346 27) u59 59),Z2161,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨Z35,Z3472,Z35,Z35⟩,⟨(R Z895 u114 114),Z4021,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1549,(R Z2433 u112 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3656,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1045,Z4130,Z1045,Z1045⟩,(R (R Z1743 u100 100) u114 114),(R Z2721 u61 61)⟩,⟨⟨Z527,Z3835,Z527,Z527⟩,(R u57 Z1225 57),Z1952,Z2849⟩,⟨⟨(R u7 Z688 7),Z3939,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u96 Z1414 96),(R (R Z2217 u105 105) u123 123),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3515,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z945 u91 91),Z4042,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u96 Z1621 96),(R u57 Z2499 57)⟩,⟨⟨(R u65 Z399 65),Z3713,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1077 6),Z4157,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1784,(R Z2752 u125 125)⟩,⟨⟨Z569,Z3874,Z569,Z569⟩,Z1277,(R u71 Z2002 71),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z727 71),Z3959,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1453 u61 61),Z2306,Z3324⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3569,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z978,(R Z4078 u100 100),Z978,Z978⟩,Z1640,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z442,Z3762,Z442,Z442⟩,(R u7 Z1120 7),Z1855,Z2770⟩,⟨⟨Z616,Z3899,Z616,Z616⟩,Z1309,(R u57 Z2078 57),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u1 Z798 1),Z3979,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1481,(R Z2354 u45 45),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3433,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z854,Z4005,Z854,Z854⟩,(R u96 Z1518 96),Z2401⟩,⟨⟨(R u71 Z301 71),Z3633,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1019,(R Z4114 u45 45),Z1019,Z1019⟩,Z1698,(R Z2644 u123 123)⟩,⟨⟨(R u27 Z484 27),Z3816,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u56 Z1167 56),(R u6 Z1920 6),Z2817⟩,⟨⟨(R u70 Z661 70),(R Z3925 u114 114),(R u70 Z661 70),(R u70 Z661 70)⟩,(R u27 Z1377 27),(R (R Z2168 u105 105) u122 122),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3489,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z902,Z4026,Z902,Z902⟩,(R Z1558 u32 32),(R u48 Z2450 48)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3663,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1055 u69 69),(R Z4135 u45 45),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1748,Z2729⟩,⟨⟨Z538,Z3841,Z538,Z538⟩,(R u57 (R u27 Z1232 27) 57),(R u7 Z1967 7),(R Z2855 u120 120)⟩,⟨⟨(R u7 Z697 7),Z3943,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1418 96),(R Z2221 u123 123),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z162,Z3522,Z162,Z162⟩,⟨Z953,Z4047,Z953,Z953⟩,(R u96 Z1627 96),(R u57 Z2506 57)⟩,⟨⟨(R u65 Z411 65),Z3719,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1093 70),Z4165,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1795 u100 100),(R u56 Z2756 56)⟩,⟨⟨Z576,Z3878,Z576,Z576⟩,Z1286,(R u48 Z2016 48),(R u121 Z2943 121)⟩,⟨⟨Z735,(R Z3965 u114 114),Z735,Z735⟩,Z1459,(R (R Z2325 u105 105) u125 125),Z3328⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3575,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z984,(R Z4083 u114 114),Z984,Z984⟩,(R u1 Z1650 1),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z450,Z3775,Z450,Z450⟩,(R u7 Z1127 7),Z1880,Z2788⟩,⟨⟨Z625,Z3903,Z625,Z625⟩,(R Z1318 u122 122),Z2122,(R Z3104 u122 122)⟩,⟨⟨(R u1 Z806 1),Z3983,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1490,Z2363,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3439,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z863,Z4011,Z863,Z863⟩,(R u96 Z1523 96),Z2422⟩,⟨⟨(R u71 Z309 71),Z3642,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1028 u5 5),Z4120,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1705,(R (R (R Z2694 u100 100) u114 114) u120 120)⟩,⟨⟨Z501,Z3825,Z501,Z501⟩,Z1190,(R u6 Z1925 6),Z2823⟩,⟨⟨(R u70 Z670 70),Z3929,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u27 Z1384 27),Z2185,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3500,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u27 Z909 27),Z4031,(R u27 Z909 27),(R u27 Z909 27)⟩,(R u96 Z1569 96),(R (R u48 Z2459 48) u64 64)⟩,⟨⟨(R u1 Z370 1),Z3675,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1063 6),(R Z4147 u114 114),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1754,Z2738⟩,⟨⟨(R Z552 u44 44),Z3860,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u121 Z1251 121),(R u7 Z1974 7),(R u56 Z2863 56)⟩,⟨⟨(R u7 Z704 7),Z3947,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1425 u91 91),Z2259,(R u96 Z3303 96)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3546,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z959,Z4053,Z959,Z959⟩,(R u96 Z1632 96),(R u121 Z2529 121)⟩,⟨⟨Z425,Z3742,Z425,Z425⟩,(R u70 Z1100 70),Z1812,Z2760⟩,⟨⟨Z580,Z3882,Z580,Z580⟩,(R Z1294 u58 58),(R u56 Z2023 56),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u48 Z752 48),Z3969,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1466,Z2329,Z3337⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3589,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z990,Z4088,Z990,Z990⟩,(R u1 Z1658 1),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z459,Z3782,Z459,Z459⟩,(R u71 Z1139 71),Z1886,(R Z2803 u120 120)⟩,⟨⟨(R Z632 u69 69),Z3907,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u27 Z1328 27),(R (R Z2138 u44 44) u58 58),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z824 65),(R Z3991 u100 100),(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1502 u32 32),(R Z2376 u112 112),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3446,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,Z4015,Z873,Z873⟩,Z1534,(R Z2429 u112 112)⟩,⟨⟨(R u71 Z313 71),Z3651,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1037,(R Z4125 u114 114),Z1037,Z1037⟩,Z1716,Z2700⟩,⟨⟨(R Z521 u91 91),Z3829,(R Z521 u91 91),(R Z521 u91 91)⟩,(R Z1212 u120 120),(R u70 Z1941 70),Z2844⟩,⟨⟨(R u70 Z677 70),Z3935,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1391,(R (R Z2194 u44 44) u59 59),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3509,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z921,Z4037,Z921,Z921⟩,(R Z1586 u91 91),(R u57 Z2490 57)⟩,⟨⟨(R u1 Z383 1),Z3707,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1071 6),(R Z4152 u114 114),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1768,(R Z2747 u125 125)⟩,⟨⟨Z563,Z3864,Z563,Z563⟩,(R Z1263 u91 91),(R u71 Z1993 71),(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨(R u71 Z720 71),(R Z3955 u100 100),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1433,(R Z2272 u112 112),Z3319⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3563,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z973 u52 52),Z4058,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u96 Z1636 96),Z2547⟩,⟨⟨Z433,Z3758,Z433,Z433⟩,Z1110,(R (R Z1823 u44 44) u52 52),(R u56 Z2765 56)⟩,⟨⟨Z609,Z3886,Z609,Z609⟩,Z1298,(R (R (R Z2063 u100 100) u112 112) u120 120),Z3095⟩,⟨⟨(R u96 Z777 96),Z3975,(R u96 Z777 96),(R u96 Z777 96)⟩,(R Z1477 u125 125),(R u48 Z2343 48),Z3352⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3598,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z999,(R (R Z4104 u45 45) u100 100),Z999,Z999⟩,(R u65 Z1676 65),Z2623⟩,⟨⟨Z468,Z3787,Z468,Z468⟩,(R u71 Z1148 71),Z1895,(R u56 Z2808 56)⟩,⟨⟨(R u6 Z641 6),(R Z3915 u100 100),(R u6 Z641 6),(R u6 Z641 6)⟩,(R u27 Z1336 27),(R (R Z2143 u44 44) u58 58),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u65 Z832 65),Z3995,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1509 96),(R Z2381 u112 112),Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3425,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z847,(R Z4002 u114 114),Z847,Z847⟩,Z1514,(R u48 Z2390 48)⟩,⟨⟨(R u7 Z296 7),Z3620,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1004,(R Z4111 u100 100),Z1004,Z1004⟩,Z1693,Z2639⟩,⟨⟨Z474,Z3803,Z474,Z474⟩,(R u71 Z1156 71),(R u6 Z1912 6),(R u56 Z2813 56)⟩,⟨⟨(R u6 Z650 6),Z3920,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R u27 Z1347 27) u59 59),(R (R Z2164 u105 105) u122 122),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3483,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z896 u114 114),Z4022,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1550,(R u48 Z2437 48)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3658,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1048,Z4131,Z1048,Z1048⟩,(R Z1744 u114 114),(R Z2722 u61 61)⟩,⟨⟨Z528,Z3837,Z528,Z528⟩,(R u57 Z1226 57),Z1958,Z2850⟩,⟨⟨(R u7 Z691 7),Z3940,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1415,(R Z2218 u105 105),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3517,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z950 u91 91),Z4043,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u96 Z1622 96),(R u57 Z2502 57)⟩,⟨⟨(R u65 Z402 65),Z3715,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1086 70),Z4159,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1786,Z2753⟩,⟨⟨Z571,Z3875,Z571,Z571⟩,Z1280,(R u71 Z2003 71),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z729 71),Z3960,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1454 u61 61),Z2311,Z3325⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3570,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z979,Z4079,Z979,Z979⟩,(R u1 Z1644 1),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z443,Z3763,Z443,Z443⟩,(R u7 Z1122 7),Z1864,Z2771⟩,⟨⟨Z618,Z3900,Z618,Z618⟩,Z1312,(R u57 Z2080 57),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u1 Z800 1),Z3980,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1486,Z2360,Z3376⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3434,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z856,Z4006,Z856,Z856⟩,(R u96 Z1519 96),Z2419⟩,⟨⟨(R u71 Z302 71),Z3635,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1022,(R Z4116 u114 114),Z1022,Z1022⟩,Z1699,(R Z2645 u123 123)⟩,⟨⟨(R u27 Z490 27),Z3818,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u56 Z1170 56),(R u6 Z1921 6),Z2819⟩,⟨⟨(R u70 Z664 70),(R Z3926 u114 114),(R u70 Z664 70),(R u70 Z664 70)⟩,(R u27 Z1378 27),Z2170,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3491,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u27 Z903 27),Z4027,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u96 Z1562 96),(R (R u48 (R Z2456 u44 44) 48) u64 64)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3665,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1056 u69 69),(R Z4137 u45 45),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1749,Z2730⟩,⟨⟨Z544,Z3854,Z544,Z544⟩,(R u57 Z1234 57),(R u7 Z1968 7),(R Z2856 u120 120)⟩,⟨⟨(R u7 Z700 7),Z3944,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1419 96),(R (R Z2222 u105 105) u123 123),Z3291⟩⟩,⟨⟨⟨Z163,Z3524,Z163,Z163⟩,⟨Z954,Z4049,Z954,Z954⟩,(R u96 Z1628 96),Z2511⟩,⟨⟨(R Z417 u105 105),Z3721,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1095 70),Z4166,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1796 u100 100),(R u56 Z2757 56)⟩,⟨⟨Z577,Z3879,Z577,Z577⟩,(R Z1291 u58 58),(R u56 Z2017 56),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z739,(R Z3966 u114 114),Z739,Z739⟩,Z1460,(R Z2326 u125 125),Z3331⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3577,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z986,Z4084,Z986,Z986⟩,(R u1 Z1653 1),Z2594⟩,⟨⟨Z451,Z3776,Z451,Z451⟩,(R u7 Z1129 7),Z1881,(R (R Z2800 u114 114) u120 120)⟩,⟨⟨(R Z627 u69 69),Z3904,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1319 u122 122),Z2124,Z3158⟩,⟨⟨(R u1 Z811 1),Z3984,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1491,Z2365,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3441,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z866,Z4012,Z866,Z866⟩,Z1525,Z2424⟩,⟨⟨(R u71 Z310 71),Z3644,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1032,Z4121,Z1032,Z1032⟩,Z1707,(R (R (R Z2696 u100 100) u114 114) u120 120)⟩,⟨⟨Z504,Z3826,Z504,Z504⟩,(R u96 Z1191 96),Z1926,Z2824⟩,⟨⟨(R u70 Z673 70),Z3930,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u27 Z1385 27),Z2188,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z88,Z3501,Z88,Z88⟩,⟨Z911,Z4032,Z911,Z911⟩,(R u96 Z1570 96),(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨(R u1 Z373 1),Z3697,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1065 6),(R Z4148 u114 114),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1757,Z2739⟩,⟨⟨(R Z553 u44 44),Z3861,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u121 Z1252 121),(R u7 Z1976 7),(R u56 Z2869 56)⟩,⟨⟨(R u7 Z706 7),Z3948,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1428,Z2265,(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3547,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z962,(R Z4054 u45 45),Z962,Z962⟩,(R u96 Z1633 96),(R u121 Z2531 121)⟩,⟨⟨Z427,Z3743,Z427,Z427⟩,(R u70 Z1102 70),(R (R Z1820 u44 44) u52 52),Z2761⟩,⟨⟨Z586,Z3883,Z586,Z586⟩,(R Z1295 u58 58),(R u56 (R u48 Z2025 48) 56),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z760 u32 32),Z3970,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1468,(R u48 Z2340 48),Z3339⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3591,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z993,Z4089,Z993,Z993⟩,Z1661,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z460,Z3783,Z460,Z460⟩,(R u71 Z1142 71),Z1889,(R (R Z2805 u114 114) u120 120)⟩,⟨⟨Z633,Z3908,Z633,Z633⟩,(R u27 Z1330 27),(R (R Z2140 u44 44) u58 58),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z826 65),(R Z3992 u100 100),(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1505 u32 32),(R Z2377 u112 112),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3469,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z876,Z4016,Z876,Z876⟩,(R u27 Z1545 27),(R Z2430 u112 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3652,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1039,Z4126,Z1039,Z1039⟩,Z1718,Z2707⟩,⟨⟨(R Z524 u91 91),Z3830,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1216,(R u70 Z1949 70),Z2845⟩,⟨⟨(R u70 Z679 70),Z3936,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1395,(R (R Z2195 u44 44) u59 59),Z3245⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3510,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z928,Z4038,Z928,Z928⟩,(R u96 Z1614 96),(R u57 Z2493 57)⟩,⟨⟨(R u1 Z386 1),Z3708,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1073 6),Z4153,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1769,(R Z2748 u125 125)⟩,⟨⟨Z564,Z3866,Z564,Z564⟩,Z1269,(R u71 Z1997 71),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u71 Z721 71),(R Z3956 u100 100),(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1450 u61 61),(R (R Z2274 u100 100) u112 112),Z3320⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3564,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z975 u52 52),Z4060,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u96 Z1637 96),Z2548⟩,⟨⟨Z434,Z3759,Z434,Z434⟩,(R u7 Z1113 7),(R (R Z1824 u44 44) u52 52),(R u56 Z2766 56)⟩,⟨⟨Z610,Z3896,Z610,Z610⟩,Z1301,(R u57 Z2067 57),Z3096⟩,⟨⟨(R Z787 u112 112),Z3976,(R Z787 u112 112),(R Z787 u112 112)⟩,(R Z1478 u125 125),(R u48 Z2345 48),Z3353⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3602,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1000,(R (R Z4106 u100 100) u114 114),Z1000,Z1000⟩,(R u65 Z1679 65),Z2624⟩,⟨⟨Z469,Z3789,Z469,Z469⟩,(R u71 Z1150 71),(R Z1900 u69 69),(R u56 Z2809 56)⟩,⟨⟨(R u6 Z642 6),(R Z3916 u100 100),(R u6 Z642 6),(R u6 Z642 6)⟩,(R u27 Z1339 27),Z2154,Z3198⟩,⟨⟨(R u65 Z834 65),Z3996,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 Z1510 96),Z2382,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3427,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z849,Z4003,Z849,Z849⟩,Z1516,(R u48 Z2392 48)⟩,⟨⟨(R u7 Z297 7),Z3629,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1009,(R Z4112 u100 100),Z1009,Z1009⟩,Z1695,(R Z2641 u123 123)⟩,⟨⟨(R u27 Z477 27),Z3805,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1158,(R u6 Z1914 6),(R u56 Z2814 56)⟩,⟨⟨(R u6 Z651 6),(R Z3921 u45 45),(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R u27 Z1348 27) u59 59),(R (R Z2166 u105 105) u122 122),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3486,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z898,(R Z4023 u45 45),Z898,Z898⟩,(R u27 Z1552 27),(R u48 Z2439 48)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3660,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1051 u69 69),(R (R Z4133 u45 45) u114 114),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1745 u100 100) u114 114),(R Z2725 u61 61)⟩,⟨⟨Z532,Z3839,Z532,Z532⟩,(R u57 (R u27 Z1229 27) 57),(R u7 Z1962 7),(R Z2853 u120 120)⟩,⟨⟨(R u7 Z694 7),Z3941,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1416,(R (R Z2219 u105 105) u123 123),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨Z141,Z3519,Z141,Z141⟩,⟨Z951,Z4045,Z951,Z951⟩,(R u96 Z1623 96),(R u57 Z2503 57)⟩,⟨⟨(R u65 Z405 65),Z3716,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1089 70),Z4160,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1789,(R u56 Z2754 56)⟩,⟨⟨Z574,Z3876,Z574,Z574⟩,Z1281,(R u71 Z2004 71),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z730 71),(R Z3961 u45 45),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1456,Z2317,Z3326⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3572,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z981,Z4080,Z981,Z981⟩,(R u1 Z1647 1),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z446,Z3767,Z446,Z446⟩,(R u7 Z1124 7),(R (R Z1874 u5 5) u45 45),Z2778⟩,⟨⟨Z619,Z3901,Z619,Z619⟩,Z1316,(R Z2086 u45 45),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u1 Z802 1),Z3981,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1487,Z2361,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3436,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z858,Z4009,Z858,Z858⟩,(R u96 Z1520 96),Z2420⟩,⟨⟨(R u71 Z303 71),Z3639,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1025 u5 5),Z4117,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1701,(R Z2646 u123 123)⟩,⟨⟨(R u27 Z493 27),Z3820,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u56 Z1176 56),(R u6 Z1923 6),Z2820⟩,⟨⟨(R u70 Z667 70),Z3927,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u27 Z1379 27),Z2181,Z3211⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3495,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z905,Z4029,Z905,Z905⟩,(R u96 Z1563 96),(R u48 (R Z2457 u44 44) 48)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3668,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1057,(R Z4138 u45 45),Z1057,Z1057⟩,Z1751,Z2732⟩,⟨⟨(R Z550 u44 44),Z3858,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u57 Z1235 57),(R u7 Z1971 7),(R Z2857 u120 120)⟩,⟨⟨(R u7 Z701 7),Z3945,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1420 96),Z2252,(R u96 Z3294 96)⟩⟩,⟨⟨⟨Z164,Z3536,Z164,Z164⟩,⟨Z956,(R Z4051 u100 100),Z956,Z956⟩,(R u96 Z1629 96),(R u121 Z2525 121)⟩,⟨⟨Z421,Z3722,Z421,Z421⟩,⟨(R u70 Z1097 70),Z4167,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1797 u100 100),Z2758⟩,⟨⟨Z578,Z3880,Z578,Z578⟩,(R Z1292 u58 58),(R u56 (R u48 Z2019 48) 56),Z3052⟩,⟨⟨(R u48 Z743 48),Z3967,(R u48 Z743 48),(R u48 Z743 48)⟩,Z1462,(R (R Z2327 u105 105) u125 125),Z3333⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3578,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z987,Z4085,Z987,Z987⟩,(R u1 Z1655 1),Z2613⟩,⟨⟨Z453,Z3778,Z453,Z453⟩,(R u7 Z1130 7),Z1883,(R (R Z2801 u114 114) u120 120)⟩,⟨⟨(R Z628 u69 69),Z3905,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1320 u122 122),Z2126,Z3178⟩,⟨⟨Z814,Z3987,Z814,Z814⟩,Z1499,Z2372,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3443,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z868,Z4013,Z868,Z868⟩,Z1526,Z2425⟩,⟨⟨(R u71 Z311 71),Z3645,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1034,Z4122,Z1034,Z1034⟩,Z1710,(R (R Z2697 u100 100) u114 114)⟩,⟨⟨Z507,Z3827,Z507,Z507⟩,(R u96 Z1194 96),(R u70 Z1938 70),Z2832⟩,⟨⟨(R u70 Z674 70),Z3933,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1389,(R (R Z2191 u44 44) u59 59),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3505,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z913 27),Z4034,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1575,(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨(R u1 Z377 1),Z3699,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1067 6),(R Z4150 u114 114),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1760,Z2742⟩,⟨⟨Z554,Z3862,Z554,Z554⟩,(R u121 Z1260 121),(R u7 Z1977 7),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨(R u71 Z714 71),Z3951,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1430,(R (R Z2270 u100 100) u112 112),Z3317⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3550,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z963,(R Z4056 u114 114),Z963,Z963⟩,(R u96 Z1634 96),(R u121 Z2532 121)⟩,⟨⟨Z428,Z3746,Z428,Z428⟩,(R u70 Z1103 70),(R Z1821 u44 44),Z2762⟩,⟨⟨(R Z601 u5 5),Z3884,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1296,(R u56 (R u48 Z2028 48) 56),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u96 Z768 96),Z3973,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1471,(R u48 Z2341 48),Z3341⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3593,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z995,(R Z4102 u100 100),Z995,Z995⟩,(R u65 Z1670 65),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z463,Z3784,Z463,Z463⟩,(R u71 Z1144 71),Z1890,Z2806⟩,⟨⟨(R u6 Z635 6),Z3911,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u27 Z1333 27),(R (R Z2141 u44 44) u58 58),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u65 Z828 65),Z3993,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1507 u32 32),(R Z2378 u112 112),Z3403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3470,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,Z4018,Z882,Z882⟩,(R u27 Z1546 27),(R Z2431 u112 112)⟩,⟨⟨Z315,Z3653,Z315,Z315⟩,⟨Z1041,Z4127,Z1041,Z1041⟩,Z1724,Z2710⟩,⟨⟨(R Z525 u91 91),Z3831,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u57 (R u27 Z1220 27) 57),(R u70 Z1950 70),Z2846⟩,⟨⟨Z682,Z3937,Z682,Z682⟩,(R u96 Z1412 96),Z2201,Z3247⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3512,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z931,(R Z4039 u45 45),Z931,Z931⟩,(R u96 Z1617 96),(R u57 Z2496 57)⟩,⟨⟨Z391,Z3710,Z391,Z391⟩,⟨(R u6 Z1074 6),Z4155,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1772,(R Z2750 u125 125)⟩,⟨⟨Z566,Z3868,Z566,Z566⟩,Z1274,(R u71 Z1999 71),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R u71 Z723 71),Z3957,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1451 u61 61),(R (R Z2275 u100 100) u112 112),Z3321⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3566,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z976 u52 52),Z4061,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u96 Z1638 96),Z2551⟩,⟨⟨Z437,Z3760,Z437,Z437⟩,(R u7 Z1116 7),(R (R Z1825 u44 44) u52 52),(R u56 Z2767 56)⟩,⟨⟨Z612,Z3897,Z612,Z612⟩,Z1303,(R u57 Z2072 57),Z3097⟩,⟨⟨Z792,Z3977,Z792,Z792⟩,(R Z1479 u125 125),Z2346,Z3372⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3603,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1001,(R Z4107 u100 100),Z1001,Z1001⟩,(R u65 Z1682 65),Z2626⟩,⟨⟨Z471,Z3791,Z471,Z471⟩,(R u71 Z1152 71),(R Z1901 u69 69),(R u56 Z2810 56)⟩,⟨⟨(R u6 Z644 6),Z3917,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R u27 Z1344 27) u59 59),Z2156,Z3200⟩,⟨⟨(R u65 Z835 65),(R Z3997 u45 45),(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1511 96),(R u48 Z2387 48),Z3415⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
