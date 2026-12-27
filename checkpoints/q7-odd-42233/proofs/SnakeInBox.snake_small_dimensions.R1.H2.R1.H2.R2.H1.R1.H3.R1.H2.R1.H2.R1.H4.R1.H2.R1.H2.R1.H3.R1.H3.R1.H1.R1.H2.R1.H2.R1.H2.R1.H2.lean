import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2398605 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 10201636888) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 66524279136297) (lf 136904298930329) (lf 1085498367919390896)) (node (node (lf 945840594210685075) (lf 1187894) (lf 945840594210685075) (lf 945840594210685075)) (lf 15235326147) (lf 9371954918371161194702) (lf 136905775456441)) (node (node (lf 14832378013) (lf 13422362678) (lf 14832378013) (lf 14832378013)) (lf 129206375243971) (lf 9076870068535266394278) (lf 8389599345)) (node (node (lf 129204361715875) (lf 136354877866086) (lf 129204361715875) (lf 129204361715875)) (lf 14698569923) (lf 68726792478765) (lf 3440961))) (node (node (node (lf 1220741) (lf 15704342533) (lf 1220741) (lf 1220741)) (lf 94905178124558541550665754) (lf 9224371956933029675162) (lf 2056437)) (node (node (lf 47832447000599) (lf 16644186232) (lf 47832447000599) (lf 47832447000599)) (lf 15369576645) (lf 1859683) (lf 8523833403)) (node (node (lf 87046200935750735069642768) (lf 126456320278586) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 14027432133) (lf 66528037642341) (lf 3416479)) (node (lf 7449468967) (lf 1098999269854576788) (lf 139104396091565) (lf 3539287))) (node (node (node (lf 1679505) (lf 442375) (lf 1679505) (lf 1679505)) (lf 4094074925) (lf 16980386013) (lf 7852564533)) (node (node (lf 101715094462613) (lf 131951596797976) (lf 101715094462613) (lf 101715094462613)) (lf 7896134315035445444742) (lf 15772442819) (lf 114852565098911132447113276)) (node (node (lf 55528894275619) (lf 119861129461846) (lf 55528894275619) (lf 55528894275619)) (lf 16040730831) (lf 136905372803273) (lf 3375385)) (node (lf 97318457409680) (lf 8191327264458147414166) (lf 69826438324303) (lf 3539303))) (node (node (node (lf 927837191354318982) (lf 15704342535) (lf 927837191354318982) (lf 927837191354318982)) (lf 139650796044446) (lf 123710025195735) (lf 8523800679)) (node (node (lf 102815008792731) (lf 16912449576) (lf 102815008792731) (lf 102815008792731)) (lf 128107668906183) (lf 1062977070778040516) (lf 1148555360443678942)) (node (node (lf 126455515504774) (lf 139652607492186) (lf 126455515504774) (lf 126455515504774)) (lf 8265082710607389065360) (lf 131407411962027) (lf 3375413)) (node (lf 134152768102548) (lf 14564384969) (lf 140203773452463) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 442373) (lf 1204359) (lf 1204359)) (lf 31339638497305) (lf 52233044189259) (lf 1007733)) (node (node (lf 86321931657363) (lf 14630920282) (lf 86321931657363) (lf 86321931657363)) (lf 14161633475) (lf 9371954918370892693662) (lf 1121531563521933496)) (node (node (lf 10805829783) (lf 15301640246) (lf 10805829783) (lf 10805829783)) (lf 129207314800843) (lf 9076870067985174806694) (lf 1024113)) (node (node (lf 1053937981860438178) (lf 136355146301546) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14832787653) (lf 139104396091627) (lf 3408201))) (node (node (node (lf 319495) (lf 16643981317) (lf 319495) (lf 319495)) (lf 104466155389082) (lf 1810525) (lf 2023651)) (node (node (lf 118207768879251) (lf 17046839422) (lf 118207768879251) (lf 118207768879251)) (lf 47833655337027) (lf 7181492323) (lf 17114833147)) (node (node (lf 725166411895472272) (lf 138550948364346) (lf 725166411895472272) (lf 725166411895472272)) (lf 15906480325) (lf 57731139051561) (lf 3178761)) (node (lf 12819243183) (lf 52232641470535) (lf 9298240007368016167084) (lf 3490139))) (node (node (node (lf 1679517) (lf 13422362631) (lf 1679517) (lf 1679517)) (lf 8523341883) (lf 16980353229) (lf 16712114357)) (node (node (lf 119307817394325) (lf 12080021544) (lf 119307817394325) (lf 119307817394325)) (lf 8486466157489704943750) (lf 64328208785445) (lf 139105000128732)) (node (node (lf 55528894341157) (lf 128657222615126) (lf 55528894341157) (lf 55528894341157)) (lf 14966972615) (lf 1117024664621465800) (lf 3522841)) (node (lf 3557187619) (lf 9076798001593970114710) (lf 132507192090831) (lf 3285391))) (node (node (node (lf 663569) (lf 16643981319) (lf 663569) (lf 663569)) (lf 4228358193) (lf 123710025162959) (lf 7986798647)) (node (node (lf 120409073885339) (lf 109963242962996) (lf 120409073885339) (lf 120409073885339)) (lf 128107668971721) (lf 1892455) (lf 1148553160883421374)) (node (node (lf 89464347826477860678565896) (lf 131956428636256) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 6107619411) (lf 9224444023324234498218) (lf 3506485)) (node (lf 93696104703966975552176150) (lf 136904298930391) (lf 9372022478413690945710) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 14362386518) (lf 1597587) (lf 1597587)) (lf 8120639529) (lf 122610379350227) (lf 1007735)) (node (node (lf 10537345173) (lf 15302008932) (lf 10537345173) (lf 10537345173)) (lf 55530236715075) (lf 123710025212065) (lf 1121530463204868280)) (node (node (lf 12819095707) (lf 16643981366) (lf 12819095707) (lf 12819095707)) (lf 1053962173398221003) (lf 57731273498697) (lf 991329)) (node (node (lf 11879686315) (lf 138554572243056) (lf 11879686315) (lf 11879686315)) (lf 14564237461) (lf 130307900350669) (lf 3178833))) (node (node (node (lf 1368199) (lf 17046741118) (lf 1368199) (lf 1368199)) (lf 137451504222362) (lf 15101305051) (lf 1859795)) (node (node (lf 963857191810515078) (lf 102264782405656) (lf 963857191810515078) (lf 963857191810515078)) (lf 56630687899719) (lf 7181459491) (lf 17114816747)) (node (node (lf 2885984291) (lf 123158724870216) (lf 2885984291) (lf 2885984291)) (lf 5436465223) (lf 136904835916005) (lf 3260685)) (node (lf 16040452267) (lf 103367511405016791359471638) (lf 62129856929895) (lf 3424613))) (node (node (node (lf 1302673) (lf 14630469639) (lf 1302673) (lf 1302673)) (lf 34638576148527) (lf 53332690034775) (lf 2007269)) (node (node (lf 7969714099905612644488) (lf 14362001448) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 48933703852041) (lf 107598678058756990325784612) (lf 2089087)) (node (node (lf 30239724216359) (lf 139652339056726) (lf 30239724216359) (lf 30239724216359)) (lf 1712209) (lf 61030076604459) (lf 3227943)) (node (lf 3959840787) (lf 53332287348761) (lf 132507192058031) (lf 3391859))) (node (node (node (lf 1712273) (lf 17046683655) (lf 1712273) (lf 1712273)) (lf 499761) (lf 140202833862815) (lf 16712130775)) (node (node (lf 120409073868947) (lf 125356405981236) (lf 120409073868947) (lf 120409073868947)) (lf 8560262142083443753096) (lf 108203214782563847118569510) (lf 8523849825)) (node (node (lf 58827831861283) (lf 126459138850916) (lf 58827831861283) (lf 58827831861283)) (lf 6107586579) (lf 9224444022773874507946) (lf 3424567)) (node (lf 3825655861) (lf 15101272265) (lf 132507192107217) (lf 3441021)))) (node (node (node (node (lf 172037) (lf 15301640197) (lf 172037) (lf 172037)) (lf 16644513972) (lf 121510733373595) (lf 811059)) (node (node (lf 1237015) (lf 15704662122) (lf 1237015) (lf 1237015)) (lf 13758931139) (lf 1013431976714764448) (lf 8389615707)) (node (node (lf 14966841503) (lf 117660227125306) (lf 14966841503) (lf 14966841503)) (lf 14027432139) (lf 62129454243881) (lf 3219847)) (node (node (lf 1433647) (lf 139654889193596) (lf 1433647) (lf 1433647)) (lf 990910679371776148) (lf 139104396091621) (lf 3408215))) (node (node (node (lf 684626317392527492) (lf 327687) (lf 684626317392527492) (lf 684626317392527492)) (lf 4094124061) (lf 14832853149) (lf 8121131109)) (node (node (lf 84628054252196339615170568) (lf 123155503644696) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 127008023060679) (lf 15369789603) (lf 16846250171)) (node (node (lf 15235113123) (lf 131954818023496) (lf 15235113123) (lf 15235113123)) (lf 100949364644900102929465414) (lf 136904835915977) (lf 3326223)) (node (lf 1450033) (lf 122609976631495) (lf 62129856897103) (lf 3408231))) (node (node (node (lf 1695879) (lf 15301640199) (lf 1695879) (lf 1695879)) (lf 140200551866543) (lf 69825364451415) (lf 8523817079)) (node (node (lf 1269787) (lf 15435874344) (lf 1269787) (lf 1269787)) (lf 99135754527527676485861384) (lf 130307766132933) (lf 140204310388959)) (node (node (lf 56628540203047) (lf 128657491050586) (lf 56628540203047) (lf 56628540203047)) (lf 123709085573321) (lf 131407546245291) (lf 3457321)) (node (lf 93091568007182266614972436) (lf 66526963769417) (lf 131407411994799) (lf 3539315))) (node (node (node (lf 10134659219) (lf 1187880) (lf 10134659219) (lf 10134659219)) (lf 6644392003) (lf 140202699612367) (lf 1144050661371723990)) (node (node (lf 10805813403) (lf 136351522422836) (lf 10805813403) (lf 10805813403)) (lf 58829979607107) (lf 131407277777095) (lf 1040505)) (node (node (lf 102815948431523) (lf 138553766936676) (lf 102815948431523) (lf 102815948431523)) (lf 1728659) (lf 68726792478821) (lf 3359035)) (node (lf 3825655849) (lf 14564270233) (lf 132507191877809) (lf 3408255))))) (node (node (node (node (node (lf 1204357) (lf 327685) (lf 1204357) (lf 1204357)) (lf 66524279136281) (lf 136903761928345) (lf 1085498367650955440)) (node (node (lf 1220629) (lf 13422960712) (lf 1220629) (lf 1220629)) (lf 13624729795) (lf 8265145767599913156766) (lf 136905775325369)) (node (node (lf 14832345237) (lf 14362001462) (lf 14832345237) (lf 14832345237)) (lf 129207314784459) (lf 8781695141208057757862) (lf 8389599329)) (node (node (lf 129205167055019) (lf 138553901154406) (lf 129205167055019) (lf 129205167055019)) (lf 14698569875) (lf 68727060930661) (lf 3547567))) (node (node (node (lf 1613957) (lf 15704563818) (lf 1613957) (lf 1613957)) (lf 94905178115550791936065562) (lf 9224371956933029609626) (lf 2007267)) (node (node (lf 47832446984211) (lf 16912449553) (lf 47832446984211) (lf 47832446984211)) (lf 15369609413) (lf 6913040483) (lf 8255266907)) (node (node (lf 123705863954589) (lf 128655343566906) (lf 123705863954589) (lf 123705863954589)) (lf 14832771277) (lf 62129454227529) (lf 3482023)) (node (lf 7449600047) (lf 1761367) (lf 139104127590605) (lf 3359067))) (node (node (node (lf 1286277) (lf 1105974) (lf 1286277) (lf 1286277)) (lf 8389107765) (lf 15101304989) (lf 16980582645)) (node (node (lf 101715631349911) (lf 136349643374616) (lf 101715631349911) (lf 101715631349911)) (lf 8486430125394151096454) (lf 15772442787) (lf 139104664527069)) (node (node (lf 29140078370853) (lf 123159664394326) (lf 29140078370853) (lf 29140078370853)) (lf 13893198023) (lf 1117024664621465828) (lf 3424537)) (node (lf 131953275027600) (lf 9076798002144061571222) (lf 69826438324271) (lf 3391851))) (node (node (node (lf 139273) (lf 15704580202) (lf 139273) (lf 139273)) (lf 1144019321196232862) (lf 123710025195727) (lf 8523800663)) (node (node (lf 120407194837147) (lf 17046683688) (lf 120407194837147) (lf 120407194837147)) (lf 128107132035269) (lf 1099005867797004484) (lf 1148555360443678910)) (node (node (lf 89464347826477860678582308) (lf 125359358771296) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 8855378520966094717072) (lf 131407411765419) (lf 3391797)) (node (lf 16376045716) (lf 16711885015) (lf 8855513644349823500462) (lf 3473785)))) (node (node (node (node (lf 1335431) (lf 1089590) (lf 1335431) (lf 1335431)) (lf 66524279119913) (lf 52232909840411) (lf 958563)) (node (node (lf 10268876947) (lf 15033171985) (lf 10268876947) (lf 10268876947)) (lf 15235375299) (lf 9371950412022486253726) (lf 1121531563521802424)) (node (node (lf 12819112095) (lf 15435874358) (lf 12819112095) (lf 12819112095)) (lf 129207314768067) (lf 1908841) (lf 1024097)) (node (node (lf 1053944579064430763) (lf 138554169589866) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 14161584277) (lf 132507057873101) (lf 3424585))) (node (node (node (lf 581639) (lf 16644087928) (lf 581639) (lf 581639)) (lf 137451705688234) (lf 68725987057755) (lf 2023635)) (node (node (lf 118208171548823) (lf 10200875032) (lf 118208171548823) (lf 118208171548823)) (lf 56629748359235) (lf 6913024067) (lf 16980599019)) (node (node (lf 1008894837821505680) (lf 139650460008506) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 15906611405) (lf 66528037642281) (lf 3178765)) (node (lf 16040468655) (lf 103367511432038939215151174) (lf 8855504637150434525356) (lf 3514795))) (node (node (node (lf 1679533) (lf 13422878792) (lf 1679533) (lf 1679533)) (lf 4228309039) (lf 16980353181) (lf 16980549861)) (node (node (lf 101715094446217) (lf 442408) (lf 101715094446217) (lf 101715094446217)) (lf 1646665) (lf 107598678076773038304280644) (lf 139105000063196)) (node (node (lf 1368103) (lf 131955757547606) (lf 1368103) (lf 1368103)) (lf 16040714439) (lf 1117024664621449416) (lf 3211553)) (node (lf 3959873587) (lf 1777753) (lf 132507192090799) (lf 3441009))) (node (node (node (lf 1187977) (lf 16644104312) (lf 1187977) (lf 1187977)) (lf 516157) (lf 140202833862871) (lf 7986667575)) (node (node (lf 102815008776339) (lf 117659824472116) (lf 102815008776339) (lf 102815008776339)) (lf 7969930299079227113608) (lf 108203214782563847118798918) (lf 9408965512754617893054)) (node (node (lf 1400875) (lf 136354475212896) (lf 1400875) (lf 1400875)) (lf 5839151171) (lf 8781713157805590528170) (lf 3522869)) (node (lf 93696104730989123407757334) (lf 136903762043081) (lf 1974385) (lf 3375485)))) (node (node (node (node (lf 1597603) (lf 14630821978) (lf 1597603) (lf 1597603)) (lf 66524279021593) (lf 122610379350219) (lf 974947)) (node (node (lf 12147957909) (lf 15435874321) (lf 12147957909) (lf 12147957909)) (lf 55530505183301) (lf 123710025179345) (lf 2056315)) (node (node (lf 14966579355) (lf 16912449590) (lf 14966579355) (lf 14966579355)) (lf 1679437) (lf 57731273498665) (lf 925793)) (node (node (lf 15906218155) (lf 139654083887216) (lf 15906218155) (lf 15906218155)) (lf 16443482309) (lf 130307900350637) (lf 3211601))) (node (node (node (lf 1630343) (lf 1187975) (lf 1630343) (lf 1630343)) (lf 1126004372998013082) (lf 139103322218715) (lf 1126035163149254866)) (node (node (lf 1253401) (lf 109961363914776) (lf 1253401) (lf 1253401)) (lf 56630687948871) (lf 15504023779) (lf 17114816731)) (node (node (lf 6644129827) (lf 125357748158536) (lf 6644129827) (lf 6644129827)) (lf 7449747535) (lf 128108608659657) (lf 3162383)) (node (lf 12819226791) (lf 103367511432038939215052822) (lf 69826572574827) (lf 3457381))) (node (node (node (lf 1695889) (lf 14630838362) (lf 1695889) (lf 1695889)) (lf 34638576148511) (lf 69825498701915) (lf 16443547829)) (node (node (lf 7969822186296669536392) (lf 14630469672) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 99135754491495030974873608) (lf 107598678076773038304034852) (lf 115457101795695841518534718)) (node (node (lf 56628003282983) (lf 123159932829786) (lf 56628003282983) (lf 56628003282983)) (lf 62127843434569) (lf 109412288176133265261609034) (lf 3375401)) (node (lf 1482805) (lf 66526426882121) (lf 140203907735759) (lf 3424627))) (node (node (node (lf 1204243) (lf 17046757502) (lf 1204243) (lf 1204243)) (lf 499745) (lf 122610245099727) (lf 17114783975)) (node (node (lf 837756402579759250) (lf 126455917625396) (lf 837756402579759250) (lf 837756402579759250)) (lf 1663051) (lf 108203214782563297027211302) (lf 1040509)) (node (node (lf 10994736874783114616866) (lf 128658162139236) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1761491) (lf 1941613) (lf 3473719)) (node (lf 31339772813353) (lf 16711950553) (lf 132507192107185) (lf 3473789)))) (node (node (node (node (lf 303109) (lf 15301910628) (lf 303109) (lf 303109)) (lf 16644513944) (lf 122610245001371) (lf 679987)) (node (node (lf 30238247673875) (lf 16107044881) (lf 30238247673875) (lf 30238247673875)) (lf 125907840311491) (lf 1013431976714698912) (lf 8389615675)) (node (node (lf 1318945) (lf 119859250413626) (lf 1318945) (lf 1318945)) (lf 13758980293) (lf 66527500755017) (lf 3227907)) (node (lf 4228243499) (lf 1098999269854691476) (lf 132507057823949) (lf 3424599))) (node (node (node (lf 900799099506311300) (lf 1105960) (lf 900799099506311300) (lf 900799099506311300)) (lf 8389107771) (lf 139103053766861) (lf 8121131061)) (node (node (lf 84628054252200188107210760) (lf 125354526933016) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 127007486173379) (lf 15772475619) (lf 16846119099)) (node (node (lf 124256223805603) (lf 136352864600136) (lf 124256223805603) (lf 124256223805603)) (lf 14027448523) (lf 136905372803301) (lf 3358995)) (node (lf 3288719401) (lf 122609976533143) (lf 69826438324327) (lf 3424615))) (node (node (node (lf 1433759) (lf 15301927012) (lf 1433759) (lf 1433759)) (lf 140200551866527) (lf 52232909938719) (lf 8121147495)) (node (node (lf 50031738724379) (lf 15704342568) (lf 50031738724379) (lf 50031738724379)) (lf 114912455614661) (lf 134705812644037) (lf 140204310388927)) (node (node (lf 88859811120685952352403462) (lf 131956025983066) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 132506252353743) (lf 130307900334251) (lf 3522857)) (node (lf 12349513876) (lf 53332287234073) (lf 140203773485263) (lf 3252619))) (node (node (node (lf 10403094675) (lf 12080021521) (lf 10403094675) (lf 10403094675)) (lf 97322144410151951708749891) (lf 140202699612319) (lf 2039929)) (node (node (lf 10537361557) (lf 138550545711156) (lf 10537361557) (lf 10537361557)) (lf 113813212455107) (lf 128108608413863) (lf 8523751521)) (node (node (lf 129204227498147) (lf 139653278580836) (lf 129204227498147) (lf 129204227498147)) (lf 14698602707) (lf 59930565189709) (lf 3391803)) (node (lf 3825655833) (lf 16711884953) (lf 132507057856721) (lf 3441023))))) (node (node (node (node (node (lf 1335429) (lf 1089576) (lf 1335429) (lf 1335429)) (lf 3825639465) (lf 9150593986187843141784) (lf 1085497268139327664)) (node (node (lf 29138736029715) (lf 14362001425) (lf 29138736029715) (lf 29138736029715)) (lf 14161600707) (lf 9371954918371161194654) (lf 136904835801273)) (node (node (lf 1302559) (lf 14630469686) (lf 1302559) (lf 1302559)) (lf 120410416439491) (lf 9076843046387410583718) (lf 1024121)) (node (node (lf 129205167022243) (lf 139653412798566) (lf 129205167022243) (lf 129205167022243)) (lf 14564352197) (lf 68726792429645) (lf 3457347))) (node (node (node (lf 73735) (lf 16107044869) (lf 73735) (lf 73735)) (lf 105015911211163) (lf 9224362949183415074970) (lf 2007251)) (node (node (lf 47832447049751) (lf 16912621692) (lf 47832447049751) (lf 47832447049751)) (lf 8412634141899923931268) (lf 7181475939) (lf 8255266875)) (node (node (lf 123705863954585) (lf 131953878499386) (lf 123705863954585) (lf 123705863954585)) (lf 15906513101) (lf 62129454227497) (lf 3547567)) (node (lf 11879702699) (lf 48934106587159) (lf 139104127590573) (lf 3391835))) (node (node (node (lf 1417349) (lf 12482723847) (lf 1417349) (lf 1417349)) (lf 1564735) (lf 139103322218701) (lf 16712114405)) (node (node (lf 119307817394327) (lf 138548666662936) (lf 119307817394327) (lf 119307817394327)) (lf 8486466154191170060422) (lf 8634112179769926238370) (lf 1139548161054703836)) (node (node (lf 55528357437477) (lf 125358687682646) (lf 55528357437477) (lf 55528357437477)) (lf 14966972619) (lf 1080992019110461640) (lf 3473689)) (node (lf 3691421747) (lf 9076770979996205891734) (lf 132507192090855) (lf 3441003))) (node (node (node (lf 270353) (lf 16107044871) (lf 270353) (lf 270353)) (lf 139650795946142) (lf 140202833862875) (lf 8523800631)) (node (node (lf 102814874558611) (lf 12080037940) (lf 102814874558611) (lf 102814874558611)) (lf 128107668906181) (lf 1099008066820260036) (lf 1148555360443547838)) (node (node (lf 89464347826474012186542088) (lf 126458870415456) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 8855446076609906966672) (lf 129207851638955) (lf 3424565)) (node (lf 93696104730989123407855654) (lf 14564384921) (lf 9372026984762365821102) (lf 3539321)))) (node (node (node (node (lf 1597575) (lf 12483338298) (lf 1597575) (lf 1597575)) (lf 66524279119897) (lf 104576584825608357357961290) (lf 958547)) (node (node (lf 10537312403) (lf 15033573472) (lf 10537312403) (lf 10537312403)) (lf 8338874188302428700867) (lf 1843297) (lf 9187586568371679461560)) (node (node (lf 14966595743) (lf 15704342582) (lf 14966595743) (lf 14966595743)) (lf 981897982156300482) (lf 62129454243941) (lf 8121098337)) (node (node (lf 3020251173) (lf 139653681234026) (lf 3020251173) (lf 3020251173)) (lf 14832836805) (lf 132507057873069) (lf 3457353))) (node (node (node (lf 1122439) (lf 16912449541) (lf 1122439) (lf 1122439)) (lf 137451705688218) (lf 68725718605901) (lf 2056419)) (node (node (lf 711652314142883974) (lf 98966247473176) (lf 711652314142883974) (lf 711652314142883974)) (lf 47834058006599) (lf 6913024035) (lf 16980599003)) (node (node (lf 1335331) (lf 117661166649416) (lf 1335331) (lf 1335331)) (lf 1695823) (lf 62129453998121) (lf 3195149)) (node (lf 11745452199) (lf 103366625961301253300994070) (lf 9298240007367613317292) (lf 3375461))) (node (node (node (lf 918828892453732484) (lf 14362001415) (lf 918828892453732484) (lf 918828892453732484)) (lf 4228309023) (lf 9298167940976811278492) (lf 2072821)) (node (node (lf 101715631349897) (lf 12482723880) (lf 101715631349897) (lf 101715631349897)) (lf 40136939708425) (lf 107598678076773038304280612) (lf 1139548161054703836)) (node (node (lf 30239321546787) (lf 136353804124246) (lf 30239321546787) (lf 30239321546787)) (lf 16040845519) (lf 1925227) (lf 3359011)) (node (lf 3691405347) (lf 53332287348809) (lf 140203907735783) (lf 3482023))) (node (node (node (lf 1319057) (lf 16912449543) (lf 1319057) (lf 1319057)) (lf 4228259873) (lf 123710025162911) (lf 17114800375)) (node (node (lf 120407194820755) (lf 119858847760436) (lf 120407194820755) (lf 120407194820755)) (lf 8560262138234951729288) (lf 108203214782563847118798886) (lf 8523849849)) (node (node (lf 58827831877675) (lf 138553498501216) (lf 58827831877675) (lf 58827831877675)) (lf 5839151123) (lf 9224444023324234301610) (lf 3359031)) (node (lf 93696104730988573316399126) (lf 119311441666201) (lf 111225344864161882050265136) (lf 3391869)))) (node (node (node (node (lf 873787397950718084) (lf 15033171973) (lf 873787397950718084) (lf 873787397950718084)) (lf 136901614280857) (lf 138003676373211) (lf 1007667)) (node (node (lf 12147990677) (lf 15436226662) (lf 12147990677) (lf 12147990677)) (lf 112713432342723) (lf 1013431976714764496) (lf 8523849851)) (node (node (lf 12819095703) (lf 17046683702) (lf 12819095703) (lf 12819095703)) (lf 7315497035) (lf 66528037642343) (lf 3162371)) (node (node (lf 15906250925) (lf 138555109113976) (lf 15906250925) (lf 15906250925)) (lf 14832672917) (lf 139104127639757) (lf 3342673))) (node (node (node (lf 40134926082057) (lf 10200743943) (lf 40134926082057) (lf 40134926082057)) (lf 4094124085) (lf 14832853197) (lf 2007157)) (node (node (lf 84626873552489231146975240) (lf 117657945423896) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 113812943986883) (lf 15772459235) (lf 17114816699)) (node (node (lf 87650737709102135901454371) (lf 126457259802696) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 5302214727) (lf 136905372803303) (lf 3211535)) (node (lf 16040452263) (lf 103367511432038389123694614) (lf 62129856929871) (lf 3539301))) (node (node (node (lf 1302663) (lf 15033171975) (lf 1302663) (lf 1302663)) (lf 69823216705591) (lf 69825498701911) (lf 2007221)) (node (node (lf 7969822190145161576584) (lf 15033172008) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 99135754527523827993837576) (lf 128108474425541) (lf 140204578824415)) (node (node (lf 56628540153895) (lf 125358956118106) (lf 56628540153895) (lf 56628540153895)) (lf 62128917192777) (lf 109412288176133265261609002) (lf 3408169)) (node (lf 93091568025198314593337380) (lf 48934106505241) (lf 140203907735727) (lf 3473779))) (node (node (node (lf 1543675923) (lf 10201735192) (lf 1543675923) (lf 1543675923)) (lf 401441) (lf 140202699612375) (lf 17114783959)) (node (node (lf 981871590655615122) (lf 128654940913716) (lf 981871590655615122) (lf 981871590655615122)) (lf 58829979623499) (lf 128108608643271) (lf 8523817073)) (node (node (lf 102816082665643) (lf 131956697071716) (lf 102816082665643) (lf 102816082665643)) (lf 1794259) (lf 62129722712165) (lf 3506487)) (node (lf 31339772813337) (lf 15101272217) (lf 132507192074449) (lf 3359103)))) (node (node (node (node (lf 565253) (lf 15435874309) (lf 565253) (lf 565253)) (lf 1531963) (lf 9224371956933029675210) (lf 111830139851395718072385586)) (node (node (lf 30238650343447) (lf 16107315312) (lf 30238650343447) (lf 30238650343447)) (lf 15369543875) (lf 1013431976446263456) (lf 8523833451)) (node (node (lf 2214846489) (lf 123157785346106) (lf 2214846489) (lf 2214846489)) (lf 14832738507) (lf 66527500754985) (lf 3260675)) (node (lf 7449468971) (lf 1098997070428668052) (lf 132507057823917) (lf 3473751))) (node (node (node (lf 9887797121271134814212) (lf 12080021511) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 33539064504365) (lf 139103053766813) (lf 8389566565)) (node (node (lf 84628054252200188107194376) (lf 126454038577176) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 127008023044291) (lf 15504007363) (lf 9372081034554964132026)) (node (node (lf 29139809902627) (lf 138551887888456) (lf 29139809902627) (lf 29139809902627)) (lf 14027448519) (lf 132506789388489) (lf 3277077)) (node (lf 7583703081) (lf 135804653068439) (lf 61030076833871) (lf 3457383))) (node (node (node (lf 1695903) (lf 15435874311) (lf 1695903) (lf 1695903)) (lf 105015844126878) (lf 69825364418639) (lf 8121147479)) (node (node (lf 50031738740763) (lf 16107044904) (lf 50031738740763) (lf 50031738740763)) (lf 128106595147973) (lf 9003074085041039229124) (lf 140204310257855)) (node (node (lf 127005338427555) (lf 136354072559706) (lf 127005338427555) (lf 127005338427555)) (lf 132506252353741) (lf 130307900137643) (lf 3195179)) (node (lf 16376070325) (lf 66526426767385) (lf 140203773485231) (lf 3375481))) (node (node (node (lf 10403111059) (lf 12080783412) (lf 10403111059) (lf 10403111059)) (lf 13356277955) (lf 140202699579599) (lf 113643491687329514818043960)) (node (node (lf 14832345243) (lf 139650057355316) (lf 14832345243) (lf 14832345243)) (lf 120410416455883) (lf 131407143297191) (lf 1040497)) (node (node (lf 129205167038635) (lf 128658296356966) (lf 129205167038635) (lf 129205167038635)) (lf 14430134467) (lf 59930565189677) (lf 3440955)) (node (lf 8120639543) (lf 136904298930377) (lf 1085498367919587536) (lf 3473791))))) (node (node (node (node (node (lf 1597573) (lf 12080685108) (lf 1597573) (lf 1597573)) (lf 8120639541) (lf 1794139) (lf 974965)) (node (node (lf 10182728842672787832836) (lf 14362484822) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 15235342531) (lf 9371954918371161129118) (lf 1121531563521933528)) (node (node (lf 10805829787) (lf 15033172022) (lf 10805829787) (lf 10805829787)) (lf 129206509461699) (lf 9076870068535266164902) (lf 8389533793)) (node (node (lf 837765199746654370) (lf 131957099724906) (lf 837765199746654370) (lf 837765199746654370)) (lf 14564352149) (lf 132507057873125) (lf 3375433))) (node (node (node (lf 188423) (lf 16107217008) (lf 188423) (lf 188423)) (lf 138001528610987) (lf 9224371956382669815962) (lf 2056439)) (node (node (lf 84023517438318590189256710) (lf 17046683665) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1630279) (lf 6778806339) (lf 8255135803)) (node (node (lf 123705863938201) (lf 136351925076026) (lf 123705863938201) (lf 123705863938201)) (lf 14832738501) (lf 66527500738601) (lf 3383707)) (node (lf 11879702695) (lf 52232775720983) (lf 9298240007368016167116) (lf 3440987))) (node (node (node (lf 1417373) (lf 12483354682) (lf 1417373) (lf 1417373)) (lf 4228341815) (lf 139103322218653) (lf 2040053)) (node (node (lf 101715631349909) (lf 139648178307096) (lf 101715631349909) (lf 101715631349909)) (lf 8486466157489772093574) (lf 1876069) (lf 139105000128748)) (node (node (lf 55528894308389) (lf 126458199326806) (lf 55528894308389) (lf 55528894308389)) (lf 16040714443) (lf 1117020816129425608) (lf 3490073)) (node (lf 3959857203) (lf 9076798002144061472918) (lf 140203907735787) (lf 3457387))) (node (node (node (lf 401425) (lf 16107233392) (lf 401425) (lf 401425)) (lf 1144019321196232862) (lf 123710025195679) (lf 7986798679)) (node (node (lf 120407060603027) (lf 102266661453876) (lf 120407060603027) (lf 120407060603027)) (lf 128106595131529) (lf 1099008067021611204) (lf 1148555359906676926)) (node (node (lf 89464347826477860678582280) (lf 128657893703776) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1728595) (lf 9224444023324234498250) (lf 3473717)) (node (lf 93696104730989123407855638) (lf 123709622509769) (lf 9372026984762097385646) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 13422862408) (lf 1335443) (lf 1335443)) (lf 3825541145) (lf 104576584825608357357961242) (lf 958515)) (node (node (lf 12147925139) (lf 15301640209) (lf 12147925139) (lf 12147925139)) (lf 1613893) (lf 123710025212113) (lf 1121531562716496056)) (node (node (lf 10671579287) (lf 16107044918) (lf 10671579287) (lf 10671579287)) (lf 1053955576194228418) (lf 66527500755045) (lf 991345)) (node (node (lf 7315234859) (lf 136355548954736) (lf 7315234859) (lf 7315234859)) (lf 14832836757) (lf 139104127639781) (lf 3539279))) (node (node (node (lf 1237127) (lf 16912523388) (lf 1237127) (lf 1237127)) (lf 1126004372998013082) (lf 68725718605853) (lf 2056403)) (node (node (lf 963857191877664902) (lf 10200989720) (lf 963857191877664902) (lf 963857191877664902)) (lf 56630151028807) (lf 7181459523) (lf 16980598971)) (node (node (lf 2617548835) (lf 119860189937736) (lf 2617548835) (lf 2617548835)) (lf 5436465227) (lf 132506789404901) (lf 3244301)) (node (lf 12819226795) (lf 103367511432038939215151126) (lf 1957999) (lf 3391845))) (node (node (node (lf 9961593105864873607174) (lf 14362402902) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8523341879) (lf 1826911) (lf 16980549813)) (node (node (lf 6789122479188201341064) (lf 13422362664) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 48933166948361) (lf 107598382910851810972958756) (lf 139104597410012)) (node (node (lf 56627600613411) (lf 138552827412566) (lf 56627600613411) (lf 56627600613411)) (lf 8781650092566125297862) (lf 61030211084331) (lf 3391779)) (node (lf 3959840803) (lf 66526963769431) (lf 132507192058063) (lf 3359091))) (node (node (node (lf 1450129) (lf 16912539772) (lf 1450129) (lf 1450129)) (lf 516145) (lf 140202833862863) (lf 16712130791)) (node (node (lf 120409073901723) (lf 123157382692916) (lf 120409073901723) (lf 120409073901723)) (lf 8560262142083443769480) (lf 108203214755541699262988326) (lf 8523849841)) (node (node (lf 58827831894059) (lf 139653010145376) (lf 58827831894059) (lf 58827831894059)) (lf 6107586627) (lf 9224435015574619766954) (lf 3408183)) (node (lf 1515577) (lf 136903762043033) (lf 132507192107241) (lf 3416479)))) (node (node (node (node (lf 73733) (lf 15033475168) (lf 73733) (lf 73733)) (lf 12416614552) (lf 122610379350171) (lf 811091)) (node (node (lf 6641530511650192507012) (lf 15704342545) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 13490495683) (lf 8302034753247350751392) (lf 8389615723)) (node (node (lf 14966579351) (lf 109963645616186) (lf 14966579351) (lf 14966579351)) (lf 5436448837) (lf 62129454243913) (lf 3195139)) (node (node (lf 129754184655018) (lf 139654620758136) (lf 129754184655018) (lf 129754184655018)) (lf 1098999269854691524) (lf 139104127639725) (lf 3359063))) (node (node (node (lf 79791760533807327459983364) (lf 10201653272) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4094124077) (lf 16980353243) (lf 8389599349)) (node (node (lf 84628054252200188107210772) (lf 119856968712216) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 118211393167559) (lf 15369789635) (lf 16846250203)) (node (node (lf 11476983971) (lf 128656283091016) (lf 11476983971) (lf 11476983971)) (lf 7449731147) (lf 132506789404873) (lf 3244303)) (node (lf 16040583343) (lf 122610110881991) (lf 69826572574823) (lf 3359079))) (node (node (node (lf 1433735) (lf 15033491552) (lf 1433735) (lf 1433735)) (lf 69823216672799) (lf 52232909938767) (lf 2023543)) (node (node (lf 7969822190145161560200) (lf 15301640232) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 99135754527527676485877768) (lf 130307497681093) (lf 140204578693311)) (node (node (lf 56628540137507) (lf 126458467762266) (lf 56628540137507) (lf 56628540137507)) (lf 101553901350691461298487312) (lf 109412288167125515646877738) (lf 3424553)) (node (lf 93091568025198314593337364) (lf 66526426882073) (lf 140203773485287) (lf 3506547))) (node (node (node (lf 82814444134824463330082835) (lf 327697) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11806195463340117327904) (lf 122610245099679) (lf 16577781975)) (node (node (lf 1286173) (lf 131953475846196) (lf 1286173) (lf 1286173)) (lf 58829979639883) (lf 135805726957799) (lf 8523817057)) (node (node (lf 129204361732267) (lf 136354743648356) (lf 129204361732267) (lf 129204361732267)) (lf 1728707) (lf 68727060930667) (lf 3522871)) (node (lf 66524279136309) (lf 16711885001) (lf 132507192074417) (lf 3383707)))) (node (node (node (node (lf 1122437) (lf 15436128358) (lf 1122437) (lf 1122437)) (lf 94905178124558541550665770) (lf 8191345281055680184474) (lf 2023669)) (node (node (lf 47830836387863) (lf 16643981329) (lf 47830836387863) (lf 47830836387863)) (lf 13758963909) (lf 1013430876934635680) (lf 8523833435)) (node (node (lf 6509830169) (lf 125356808634426) (lf 6509830169) (lf 6509830169)) (lf 15906480331) (lf 57731273269289) (lf 3350935)) (node (lf 4228243495) (lf 1098999269451923604) (lf 139104396091597) (lf 3490135))) (node (node (node (lf 1286289) (lf 12080701492) (lf 1286289) (lf 1286289)) (lf 68723570860085) (lf 15101305037) (lf 8389566517)) (node (node (lf 88520954929301) (lf 128653061865496) (lf 88520954929301) (lf 88520954929301)) (lf 127008023109831) (lf 15504007331) (lf 2072701)) (node (node (lf 55528088969251) (lf 139651399532616) (lf 55528088969251) (lf 55528088969251)) (lf 14966989007) (lf 136904835899593) (lf 3277079)) (node (lf 132503030849709) (lf 9076798002144061571270) (lf 61030076833839) (lf 3506535))) (node (node (node (lf 1695919) (lf 15436144742) (lf 1695919) (lf 1695919)) (lf 139650796044462) (lf 69825364418591) (lf 8121147447)) (node (node (lf 50031738707987) (lf 16643981352) (lf 50031738707987) (lf 50031738707987)) (lf 128107132035271) (lf 1099008067021611234) (lf 140203773386943)) (node (node (lf 95668720124038) (lf 138553095848026) (lf 95668720124038) (lf 95668720124038)) (lf 132506252353737) (lf 131407411962059) (lf 3244331)) (node (lf 134152768102548) (lf 15101272279) (lf 140203773452495) (lf 3408249))) (node (node (node (lf 14161240211) (lf 442385) (lf 14161240211) (lf 14161240211)) (lf 13624713411) (lf 140202699579551) (lf 136905775456473)) (node (node (lf 10805813397) (lf 12482723894) (lf 10805813397) (lf 10805813397)) (lf 129206509478091) (lf 9076870068535266394310) (lf 1040481)) (node (node (lf 102816082649251) (lf 131956831289446) (lf 102816082649251) (lf 102816082649251)) (lf 14430134419) (lf 68726792478797) (lf 3522875)) (node (lf 31339772715033) (lf 123709622395033) (lf 1085498367919587504) (lf 10200743941))))))
set_option maxRecDepth 524288 in
private def p2398605 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c00884c4957f1e643f787d0957319ac55c4abd837a059a55dca510fb92ae605083ae956f19ac05087270f2e0eba55ac6430d8d2ace038806f0b8e16243004ab1886e1b22557c6ff11192ab635684330d912aae187842695531aa43624aa78b7613aa552c6b50dc52a8e0e581e6954319ac4404a9f8cbe220254ec5bb09d92a6e14984ca95330a4415482d4952f05542774a958eda1fdc3a04a938e26223238bc7e90e2d1cb6396804e952307140f34a8f8cb619f2546c207038e08d44d5472b8e5600f2545c3df110d2a2638288a4950f0ac41d54a8594061332541c37508412a0632686c90d8e112c2cf4a7b8ba205742804a6d857e29b2291ca7b0a46233c29289328a4714b429188d694ff17443014a7d80da01c4443888d07d2127253dc975127214a446e4a7994f224d429488d894f3144428988ce94ef18c41ce4a758b9a13fa539c2a7142f0f9450b4a71854219442714a6f8c9e1b323c6c7cd0f1929b62e784fe94d712cc2714a698c6a299e04981e294cb052c0f24a6387f62962530c649042a1a2a52fc3fb0d0d297632482150d11296e0f78a598c8e1a2a52bc5c713912956323868694a71fdc3d6479b8fc21e6a528c7f70f2d293e4f587ac93ff142c29a853b103a27fc40c4a4d88821b22525c2b109d5292625a8632948f10dc3664739872a078a38fc04f0e3e1ce2522c23f04411ede3db87f70f0d290e0788426946b0dec51a4a3184fa0b0a3adc59b00991c96392875a8eaf1f843ab49ff803a006c4ff459f8b3e28c2520c4a309d5134e25184ee899f133c30584d2947f11f451ec5df0dc128ee15c84fe947306cc0304a378a6a1a1a3b1c7ef0ec528d623083c294671e243d7c7ef0f5d28c62d0804c945f26cc3a947478f561d1a516c2a109c528ae2dd84f2945319c44f147598e461d62513c4410d521b22512c61d0ec21fdc3e74a238d921b1c510c4490896287e2d2804c941719d45054a1d8b9a1b8a3f6c7ef0fd9286e32383e30d1928661f1868a942f0dcc1e24a1593661d82509c7af09da284639087b8941f11ac1e14a0d88ee0f22505c46b06e60f7c1e14a0786ea281a504c30b084d281e21884208ed71c943b54a058b321812501c7b30ecd280635486c68feb1fdc3fa49ff894613423a8c7db0ea11de6393877893fb14c434349fb8b1e27e635586c693ef0fdc34349f38cee27ca4fac66706d2115c15983aa93e70ae44f8c37307c20f124f7c63b0cf927b60e3823f03a927ae3fb87b693d3128c26649e78126085432481de93cb19b4200868a939f0c744e749e386e60f8c1e149e189c6137c194859d009927561a589d493bf17841a5806093bb06142b849db8c922766337863293af12942bc855293ab06dc03049c98cda1b8221dc43b12ce272434b896d0d2626c24e9c5b112c927460b187b70fee1d4a4e7c31f0d89272621d89670d2e25b4351843712a5271e25c86329383174c37049bb8ee626e63e687bc82af055c0ac89a39346000221dc9bb12da10ec4dc817d111a205c4e0831d089601324e0c9bb12da26e421d855d0d2626b24ddc43b1372060c0c28693111a215c40b86950d3225bc4a9830b0612005403080f1139126d61168119084110ee4dc818510ae205c21d837706f200523d9c7230f651cd605081e68d8705540f2443b9372060c0be8693111a215c40b86c30e6a25bc34a869f12da254c07780f101d201844da8595009a159c21d834d08391cd636189b9030605f4349888d10ae205c4dd896d0d32254c07780f101d2270439a89b5009a10741958566937726e436182250d2626ec4e386c91397187c37149c793721a4c2ac864d0d8d26ee36189b902fa223440b80fd13991b0e34986c3084e254c34f896f139626ec42b888d0d261b0c21389530d3e25bc34c896d138e205c4e7844b0b29273e34986c3084e254c34c86c712d92736224804c9397215c44686930d86109c4a9869f12de1cd44e4c25b0459271e116825b0e6a1b244ddc61f0dc11b0e4dc8183030a05f434989bb12a61a7c34c896f12da271c4e486c30ace16244b486c90c861c3c4b549c98dbe08b24e3c6230ab61b1a361c5670d8608b44e2c6dd0c6526ee349888d10ae205c21289c112de1a544b689bb087a01324e0c47b08f201824dec673097618ca4ddc43b084a0e0c1c08014937326e4349823093731a4c4468817137603c4072895304561a644dc896d0b2a15a431186c693771a4c4468857102e26d44de80ef01d208ac4dc85690ae21654184896d00c21a544dd49bd937a25ac40b8857136a1a4c4a9869912da08ac4dc85690b121c3c4b449bd902e215c4da8693111a08ac08889b90ae226f400a89c1061201844e1c1b302752706349895301ea1a6407e896d137f190c36449bd911a215c185830712a6018434f89bb84b225ba4dcc111111a215c40b81b700c2176c1a3896f13721a5434f896d12a603a42ca49b98d26223442b88170ade15b426084c3002a03c407589530d3e25bc39ac5dd0bb60182396c7350e3300f438c872c936f16c427649b58982130c00a4715800200f438a87e70e5526ce3fb876c9363193436445958b2e165402649af861211e420e49ad8c9a1b324d5c63b03a926a615c83be934f199c27549a5860a0a324d1c04f0e2e1fa439a49a18e6a013a4cfc28104fe159a4cec09303c1266e0fe820711c9) (ReplayFast.packedGroup 6 0x1f843a647a38fde1f4209ac7ef02691e7e3f787a48ef71fbc3bd473b8fee1cea397c7f70e5d01de3fb80768f071fdc3d1477f8f061dfa3a4c7830e911e3e3d587a88f0b1eac3cf427b8f9a09ea30ec7d90c391d3e3eb861c8e9b1f4c30e473b8f9e1872398c7d50c390ce63c7833884f71e1413d41358e9e04d2397c74d026901de39d8076807b1cbc01e471d8e6200f2000c71d00011c6e38d800093bb130c35c89dc951319ac5444b118c822c42527c4a3149d2b8e32284e482af00a40ab4ad187062b8a53dc6b9045528ae3358b2c933b19544ce49ed895228aa4efc673169926be2898ad086af12fc53d41218c7e27b2053c03313bd021e01380a680cb019409040198032021a0adc02902b500de35b89ae802f005c01b406980d20d5a4dec6b11379275e34b89d684c319c41304b1780e22c9252bc6b114ad28c63238b1686cb00cc51842c980660b22160c03305810b1601982c4858f00cc16342c380660b0a01dc02d00750d86038836086c701c41b241c180e20d8a04bc021012d01be03781c0838701bc0e1412980da04a201cc02d0071275601989d4815b00bc05640af805e02ba0b0c03102c1057e018815e816300bc058412b80da04aa152c02305492c3e18d8b0e96a70c2420e4b51861215ba5a7c309069d2d362e68aa48f8f1f343e34a6d8cee29b251dc67714752d2e2ae84248ecb1f843b24b498cee18ca3e1c7ef0f852d1e3368aa4968b044c116458b8b1616340264b4382fa08aa399c64f0d8d013e399804e9683064c0c44b3f8cea11ac3724ad985622b620d1c1a30342079259ec45906d20eaa59dc1c50cd602840fa81e915860eca38bc7170001139e04181d689c3138431184e6967318bc31383c2966f061411543c18c560f0259ac6710c8a1a323adc4750dd516a62ce875a8b4f169c02585a8966701fc5694b318d6e15a2597cb2f0cca19ac4a84b2f9206198c48a465d8cba197c4814a05930a198c4a349e38c1e183430380a1140a2cb2130c1150232278a12fc26100b6097a596c0a107aa0ec2595c22d04521ae40d88188939b112c4e64445888a111c0264b298cda1a1a593c6b30d7624aa592c32506c12c8e0fc8b1d8396091c0f247d18fa21872584c66902aa2c242754a39806228e2450c64311421aa41f18b1c9643175458fc2590dc52c761b98a8116370084011839c9633071c0e288fe962f0dcc1f1839a9143190c35483a311421b22588c14716222b4258ac86b00c12c4e08a83c89423128c252897c8fcf187450884ea8e671f9c3994b1194060752587c27f061d2c364ae83f7125d293e2758a4f09952afe30e8abf07552c2e0e381d48f7b199c3de4b0993760792583c66d15e52c160e28734960715cc2724afd830a08c23cbc7f70f2e0ec253ec5d70dc11ec63f087b0914300fc21b88a08e871f843a148a195fa228439088a50e1629f23c5c7e10f152b961f08ae4960312cc57fc6510c65077e04781de8eef1e0c3bb4afd807e10c421b888d0e06229257dc6530c652be621b803e95cf0e540684ae58cee2b9251bc5cd0ce62bca3dec3ab09d61c8e4dc879c807f1c8c450803f08822b9a391c03f0882223432687230e4228dc45486a90cda1a1c57987bd0bde1b1a51bc03f08822aba020c66f146d00fe39080710e4601b401f8041093a113257bc4b515eb1ae43194af38d521b82578c53109bd2bbe33a83be95db19d41b9863295d70dcc1df48878cea1b82391c723110e0fcc4504ae98aea2272544c0a103f62ae41278a059586079a44ec4a509991cde39b804e8dd312d427246e78dce189c37448958a5e1372443c72308822a22391c889007e0104391844c910719cc3704723911a1c8457388a107c6221c1b484510e461bfc454472387c6221c1fb888307961aa433686e10e461ef6389889c8e4716bc038806f0b9a1c8c44a866705620eac3ce87cd0f7a13ac285851114092b9e388888c95cb0dcc4d44ae3802203c45554ae186ea18ca56ec22b0ac218ca550c675078522662b984de91231954533472785421392390c727114a1c8443cc70511411c8e2e685c7112a12a444c472195ba19b439388a50e420fcc39147278e4e014c02884370882120a390c727110e2a8439087238e162232390c6470d0e1c9c443844f08622224440869906d2142c384889d0a6a150429d8879112a220c4488155056218f425184ef0f721ef439087230fa21e7430e83b5038a028443e8a6110e91c9e3938add91522b7437988a495bf19c43238a1895bb014c02884370882121a56dc5b115b312a42754ad7898618ca56ac1c503a92b3e0598216952715cc363476d81061db2393c727113a11ac5494ab3848a16bc3714a9f84360782419c2190126086a393c03f008211ac23a844d0c9a1c9c54f88a10cea0f8c3438535112a19a44404727807e01042358475089a2acc354864d111a19d41b9871111420f8c34387270bde28023b6c28f07391c9e33a86870a6a225429d889110f21504285868b03de01c40378051106618043718573048a22040aa8acf078a02640f5876d0e4e1eb4568887d14c202b4569cac10c652b46320814713d12b3e029883305860a1c3194a5394a61db2566c56104652b2e1f78a60959315cc2654ac782aa13b2508ca110fa11dc63f08770958b1fec3ddc7e10f752816502889095871e7c3d587749583)) (q (ReplayFast.packedGroup 6 0x313a629c39d139a2fdc0c9823098a31904627c4e312f52ba60e282431009284e2d8850d094a085447e88e3122a2ba433481551425313632383a09897041c24b4b41845a08c40d78b40989318f41218205028e312261cc4a10c6230e42654c238c8212946118ae898931ec43b284cd0c32075240fc6b706ea30ac2188bf70842207c21249bf888226fa623c10d0251311621d86a71239310e61184ca98831a6c21d891c936f223400580090fb10dae08780ac833f079c0cf81e885530dac15483b08d2312a44db468f8d1e187c3484c3f801600340174c3d8042008c1d04c3b878a0d241b243dd87ba0f544a64c39851e0e5a61bc1d914062fba61ac52f130122561518894986718bc3644c318a42235a0cec19d134130be05d87490f41006606f80db003130b616e827d054930ae1ba843107352ede5db8bc49853149457449fd8cde27f2613c4470d91309624c849f067e0702574c14715d1308e3d98730943f051c0b245a38b46287a031c063028e223a60dc0ff093d1c863908c1a98430084011844107411c8603680710e42127a60fc64d088230761b9839a983701b4038849c9833187c31283be8e5300ac01383b0802f013c3948016982f12a43d14c158866118424c4c1386a2127a608c2a10a6629aa607c66f0a6a1a32606c2a10ca21372605c15516f1302613f8c0786360a9253bc64507ee14fc1508a7709c5301635684371359300e041839e97e71aac5f94c0185420e725ffc66f12152cd61f18531166926a61f589a897f32fe420e4bfd931212944bb4bfb806a0b525fcc11308492fde07d807b012d2fd611a8220970b00ac0128b8510912fce325858f0d992e5e0e58b9686330c641b0487d90fa0024006800b0f9d2fc61b9839c97df128c28984d097db002c3d44beb80161f5a1b6c77b044101d603a836d075d2fa6181836097cf19441508396847b2c2c11e8be5827a1c525f1c29d072d2f86273839a97bf26e43984bbf8c9a2efa5eec66f0a112f6e47b85b711e52f6647a85b311ed2f5e4b485b312cd2f5625a84de979f100c5e743ed8e761eb426641698f661332033c3ed05720f12031c06300ce05a25e9c3eb171d2f464ba85b312e52f3e29f8686847b08f40a18b0a979b100c5c74bcb8a761a225e4c4c302f62cc2018c00d001200c25e3c4b50b2613925e2c03505b12eb62598bac9787051c2674bc18c9a2eea5dfc6ad0d912ef63218bbb8d5a2ac25dcc345161d27ee32589fa976f1e343a24bb5813228a25d9c3710e352ec632383e30ce21a1a5d7c11f01751db63d7876309a21db40ec4bad8a5e137a0adc52f02b52eae2578ba986de1e8a5d3c23503ad2e9631686c682b712cc328859909bd04be0b48167025e056a5d1c15515392e864c38355126d2e7e000873e973b194425a858f09bd2e6e2cc8b998a76137a5cbc25503cd2e5625985310cde13fa5c9c377053a0a325c8c5350d112e3e3378b80971b072c4724b8b81be1c525c4c6ab0b2a1b1a5c3c6ab0d912e161aa82d69707091c48a4b818a721a1a5bfc963128a11444aa488991120034004800b00c12df635086a712c10cde19b89a096f723b422888ea902708d4409445396f6114c4a984591285114e229845512812dee4b7895108a225825bcc1cb03c92dde0bb856c96eb11f423f800c96e70cfc1a482ee96e32d6414383c496df061453d4b6d9246091c1104b6b8e0a1f5a109c0a10765080e10188cb042622ba101c203040222aa5b4c90d0af224225b3c11301e92d962d4804d054613925b1c15d0a112d860c2858b0ad12d7e2c5856696bb1a6c34b892296b70d241a2828c96b300cc01783c496af1a6434b8958953b12a43308a9c96ab259c2158958964b2c945a6c98d0af225ea596c11301e52c964c68a9712f52c46508857909952b463e987ab152f1294265485790ae261c2bc897493db0d5401a82d6890b25ec4718985122a128c3348a968903121402e848093a7016402a848890e71a6c34a892a90df0ddc260863290d70a5c1754867822e02c2431c4bd09fd14ae4e9896680d714942958976807701ac01d485f90b6232c0fd88aa90b7083c0fc88ae90af15dc2c1897290a7242441788e4909f0e74081839690970de431948478d321a6c48d48438fb20f3c3f4483f84fe0a6441b41df8caa077a41dc0330062142241bc567101e16b2417c1470241208e28688d8903f0dd4185830308260a941cb4813838e08140a381d49023191c1fb853f0d19203e2b381930ae120360a289e8900b144c58847f78d762b423f7c66113d9005641380148fd320443f747e190161fa23edc82f0fc11f6640b87da8faf20ac3ec47d590621f5a3e9c8230fa91f4640787d28f9f201c3e847cd90021f3a3e4c81f0f991eae40d87c88f5320143d547a5901a1ea2030c8130f4900b600f802c8077007c01d4039803e00e200bc063004a005a006c00d00c1002e005806080130024030401590ce00523f7c84f00291fa642180148fc321bc00a47db90ae00523ecc86b00291f5e43980148fab218c00a47d3909600523e8c83f00291f3e41b80148f9b217c00a47c990b600523d5c83b00291ea642380148f4b214c00a405780ae005202ac055002900ce0198014806300c400a402d805a005202cc059002900be01780148e3b1f2438e40018f92000238dc7db0e351d763f4875c8e9b) (ReplayFast.packedGroup 6 0x24c1cd4caf81ae035404580b0995b0bbc62782f09957164414d856706960a32654c23b11fd2a162948147150a204a5b3c6730d622d9a653c5750aa5301e4cf8c06994b1ae40c2856e9947194c0ee49c38986270c53d4ca1842a00e264dc3731935327e32284b909c932761c1847701da108264dc64707c60e5a5d9c36f1765326620e841f0d76041c07c80f2992f173c234834e992b324c35784470b3e1b1a649c6af0d912a6e1af83f10929161631e8585153532464858bff17212206440800b001200343f044cf8e0a1be44cc401d803a006c2674c5986ea3164541487590ea002c00680090f9931ae0e2866b0c8231aa647c1c503e20792646c5b111e9322e605866b03ca079c0aa80a11179322647b8c3f8e2623ba605c947123219a46054003800630fa2d1c0030b452e760018b9c9713000c5c44031800600c25b2c00316c92d860018b6080af000c02b49d38006274a5afc00316bd01560018054805f000c0174059800601625acc00316b100ce00180329077000c41d4b7180062dc24e6c003139916a600185a8888b000c222458b8006162a540c0031501167e001859e93c3000c4f0404d800601322cac0030b2908be07e822e95d307cc5744c8786520a92642c31b0619320e22086c498df1e8c3ef867c98a703f407a4c3d897619cc2844c2188961b224f4c64f101b02540f1413f93d2203409f4145828a04fe09f871497e307143f040b7814202da5f2c54107fa1a1a5b5c3fd171d2d9e2eb86e296371934319486786d211441d5483185860f22415c235038e201240dc6ef0029129e14884a709a1205e32383f30d15201e35486e490030da422883ae86631074120c34d0acd050e1988068808b161c37440438c9e078a011c4290929008634b8c16803f19540f140038006201c32a8003100e00840f140078c92078a001c023102e000c41540058482050c0ea40038046205c0228801000e0014001801f07f631ba00fc003000e001400f88310fad007e40d8023008a20040218021003e000c3368647163618bc62980d10162219c08a86e49063008c388881690571bfc418481b808a200440d83e506e6193458d481b800e001400187db17e2008e00380050006008c3f4881b0fb61c145b3882a904f06dc132481b808a3084400480b83060964119424d8cd607140f8824d014a079a22ec14317c9018622e82ad0755008e0228801000e001400183f518421f6c61e843100c21a641b480231636191c5b54023987a10a4121863f101619ac0e281f10046001c00280030c621894382882b104e07543d481471036138c29d8c818e12005263fc0d301ae31e608480b0904f008c003800500061d843b2873b0fe21b043848573104e1394020881b09461f2261ec023004230f24d8c6a9136101160038005000601143eb8c790df220c263ccc79102e001c0028003008a1f5c63e87050fb531f63268a2698f3001c0028003008a31be38887d6808b000c0028007008a1f6c63c8bf18e16205a022c007000a000c02287e916cf0f8c5f8404598f2205c40581c503e201140218007000a000c1d1866b07a20284637806106d2114454483af10621e8433686a90eee079c12282470dca1b8c3d2834d16ce120c119805b0312171c63dc713002931e61f981d30c8e02cc0118021073a18ac63bc2170d152fc601180210c8e2fc263ac0b9152a07a2639c15f0a1131c62e0804e84af199412b809d03cd31be3268023004210dc636c375073d308632683f5184131ae2518abe987b30f4312839898d31ddc0f44c678cda1b8a62ecc5d0ee93196315862f0dc1318e23d841c984714946114c6188ca1b9262fc24f03c9315e08c8113045d314e6298c57025531763c28a2a934f0ac425489a698b719ac39a4c59868a109262bc10b0dc9314e086812a950f199c54349a78b62269a60ec3df183922760a4889c973b164c2c8804c9447199c1d887238e4613ba509c6670562147c01a84ef0f6e0b5a136c1550142199c158851f006a28ac3ce87a10eb21d243bb8167017609b40f542b38a820bc200bc66f0ce2254434086570c4e187c0f78a130566261448a88e302aa0a3c0e28bbd12c20da4511801712f62e74150898d127e12a435182b10a3e1e8c3dc84ee944722a44188641144625ea44cc7770c390ace340861f0c52314c4bd889913320acc341c70913250ace629897b133224540e2866f130a19c44a886810d06195c315861f0c5207bc62b893f0562238c0aa851f18b20acc3dc4c5989de12a44c68be18b0e137a159c2430c7e1fb43b182b317c1315e629897b0542284a62ac127093d314e4cc863f14260a3c337867112a2195c0f7801698a30d7c1774c4f84fa0b22510c35f093d0ace21486c10d321c2c4b0843112dd005e4c284a3098e24540e288a710e2238c0aa81470a262fbc3d687b513d626cc392848509da07a40b282b10566068c05280a1002d284e48a81c50cde261434086570c3e18a40f78a13133218fc4718155189e090c0ea87670eb226e4271897b0946201428985730b06058c2768993037216bc2ff4a13922a071433789850c4e187c0f788e3142624ac36385730d9228844bd82351009288645488311441284e30f86270d8e18a430f862b0d061a0462881d30cde261431388a910621b24271897b109e2a046298b891326284c4c64c4f828e))) (q (q (ReplayFast.packedGroup 6 0x264a0cac6030bfa06540374d8b801a002400587e88eb71c144c142d98d661d6a0a1c2d502860b626c4c04d05460e5a6c3c4bf097a00ba6c2c3f51a5e0e6a638c65303c12dd65ba837d07910ade15b83c0878f170c63843c187820f1a6c1c1c30b4e065a6c0c3751aff2a0c20e80e9060601326beca5d14c2100c2a24d7b8ce20f8c5754b438d722d0a6bcc6a9167d196e32d865f1215311e24f8c47092935de35286a3123535d61fb8541165135ce32186af0c6535c65b88a03105d35be0b585689adb18bc4df4a25902619042518a249ad71c144a74d69801628e40d7813a830306040054d6788822aa26b2c1cb1205358e317862b1ac317843714d5f9ac2168c6af4d618c4a20326afc62f0c4a18c427283890d99357617a872c9ab7077441981e2839b07e40e6814d160935660bc822a9aaf18f431f88f09943328426084c30f51328635b8d4d0ade06c42e48bec8a4f25e429388e0807f00fc6504c95807e32522d1c03f0b452e7601f8b9c971300fc5c44b65807e2d925b0c03f16c12d7e01f8b5e801700fc0054009807e0022006c03f00192dd601f8b74939b00fc4e645a9807e16a2222c03f0889162e01f858a950300fc540459f807e167a053c03f014d278601f89e093ab00fc4ea404d807e01322cac03f0b29314e118822b0222314a6aac03f00620024006800b0066140a6a9c4a30a1e132a6a8c03f087210d40264d4f86d2114454343e586e60f941ce4cbd894a32f25f5c03f001a2faa6a6c6b70acd2c5601f847908f62c526a5c24f1325352633489eb1366346c30c81e89a8f241c0aa89649a8b18a45164d438932127419181c09a8319a456d89bb03cd34fe2358b3f110e06dc12e8ce902160f1c16f849c9a7b00fc23586b5167e221c12d89d515de0f1c1bf80ac9a7700fc2ca856897db00fc0068bec9a7303f46724d379a6e1c0438189689a6f25ac383898e9a6b01e40564b4582322d12699c1f302aa19a428984a30c82051c26887ad0f6a26cc392876b03ca058c13481d4941f0fa45074d3187360e7c1f882a49a5f00fc21f8443009934b61e68a869a5710d42124d299a52266434c89609a531a5434f895e9a4f264434a89928f4b00fc0058009001a1e92690c5671a4215b2692c6290db6159a691c03f0b8e2d7c2b686e31a43130c68fc1af030d2e1e01f8b8708962e22267c4cf1329347637c89269a37055428f84ee9a330d0c141830c9a2f004c18381889a2b17843754ce5821e339264bc2bf06b6325a05fc0bf1a2703fc0944d118a5e1402687c6211a1b03a41184d0b80ba017c1324d098b7623d24cdc99b11f1341e32388f90c9a341638288fa9a0711bc4e04d01837e180201cc03f007133fe19d831883db09540e581ec99fb070424a4cfb832201ba67cc53519e533de1f483be99eb1e8c3fc86d299e7046430f86230a0213fc1a48a3899e30ac42dd8a4e93870c2c07889c300ad2e365c688e699df0c741874ced923e051c466485390a6232a675c1f1040a232a674c11504b9339e3128621084e107407e80f299cb01f40794b11807e1b9458886e0800700fc0048002991b23dc64688f299c705fc1154ce197be2b6a66fc18314f5337623e8cdb8bb61b82655c1b70bc5329e01f800b001a00243ed4c298c422cfc01f86250c4219b41f4846b07861b8460c8b11822a27520dac1b5006300fc018426d87aa09b217dc4c105f522562a68b1083eb07d444a459b8ca2166a44ec57d11392dc63208c28954f198455348a98c522dc2283c03f01f60132281c5070a051db6320876c828b1904454401b80360512136c1f904d90bee17d8caa94270f54509472185021c82588c63d1621317e2528ca680db198c0364b058cca317a44ac66b160920ae102882a80c3198c0304005840a00122cdc59b11292276320889c97571a8c5d542138cd6084a553c4a9154d2dc63188b70947f19d451f49a78a2e269a405c6b91015019e33b8066979f19145e74b63897e2d8a425c6551095204e320881296431ad45904ca58986329240bc66d102d30f62eb8c3c93fb19144fe4c1f87be307a00bc66d002d2e4e25b8b9299870d0c6614cb589ae32d21b5c07d06d5336601f800b001200343e44cd7807e0024006800b107528e601f8a388063002c0184cd58c7e090c56ac1f115a9334e1ba89bc99a31abc363428985120c325e1c64b0d992c2e33986b50c652be61278c8e954731a43e0468d8a6219bc34649b18c861b12454c1f3028e2f0c5018b0a914b06142b4488d848e2a8a01fc03f111a229201fc03f11522be44d84ccf838a07a252ac3f714a933363238c4d07360ddc1524ccb83d228bc0b24cc98022025a663c64707f6303a557c4a309d900fe01f8aae998b19c43194cc385060b0a5dfc5890d892a2e32884e490f318fc12181c503ad20fe0788a828e430a7441f403f807e229439083f310f11b3e0fe81ea88bf14c43444071870218ca036c09f08be0eba029c38301e21aec21040518616107201fc721151601c4036803f09361b3c029805107462efc24546cf807e26c2365c6cf0c421b2a01fc433007d0a1e14382c285930a1c1644cc181e208c265fc6310c460e6a65ec579099932ee0458404997303c42124cb785020a9265ac281190d223644688788e6b1e8c3b78734911b1c2c44683f30e41141e314850699671ab44d64cb18caa) (ReplayFast.packedGroup 6 0x237c488894d118612a45094df98cb237e44cb4e159b9a118c6c7800d001238546534e2d8bca335a6cacd951332265437a899097b32f6447e441f99ca107a605c90318162342715c96912ca259c4838e1311a9386670c825e9c4f02347034e19828a135426d86b306ea27143598e1888470174587842297eb071c5fa4661933219844c14e19884210740888e18828b051435d82fd1b5603c471189ad01d208946f58e2704ca06a402b82991c0d284e0aa8a129c5316ec3694e2786ea1aec20e82590d4a11940068ca70e161f62711cb0f04fe01620a2ccb3028933b66ab8e22978b33b44734a3394662f12712c6f51249342668488f299e315e46784e2392f2190447d4145828a097a16ec2dd1c352c9e6ab8b2711fa24fc5a68a8511c537ae02e8dea9c3709f41604a45931616ec4c1414596ba0dd417e8245051e142c3598dab01b204446ee8e1b08f21b7c23286dd1c3a051400680090f4a329c3e987ab01e615e431e84a5099601243d682a50ef20b941cd86551a0e2fc45224145822237740d486010289387e384870b12d10516147850b1a6e191c319839b09420b9434281e1028a24a44bc898b11f6238470f8990828b388438481449c431c2447b4e1f927a19042ba8a849c3b0b8c19083609c371acc6d5811106ea107470ccb0f00be0972639c66f18e5385e00480149c2b1bb43eb4e1382aa1a42103c20703e22442352c479083a0e041c180588d3b1a94350869d12451a9649586a5131936566ca89970dde263a6eec07b1bb938464c8871312d92d765ae89290d4a262a707c3810706015a704cdcb1332264437d896c9bb70c8430042fd85fa37ac0058ddb1c1237de25c8df69c13376c17e8deb0016096435d89ad035206dc0098e091c161a0e34189990dfa2642341cdf10d05383612188f095d325ec47e891511c626145a68ae89bdb37b448a86691309382e2a0860106420a92704cddb0d7626b417e8deb001609642674e07832e01326edc2fd1bd6002c0d78a391bb612e409d4d958dda3652702c3611c07180469b4dfd9bfa380631b863f11f137fe1db82c09bfb265431d88fa9bd704640888a83083e1adc5874ddb9bb6130c35b8dee9bb706bc0d9805b1bd60b941ba800f1bf636ac6ee8dda9bf718b409d4deb85fa2c3c02d8013001e0a9402480f31b5618b46f5469790ae1a5c4bc4cbd8c7a32f26fcc6590cca24426edcddb073537de0d98df582fe04ea6f9c25904b6002a6f8c6ef1b851a5e4c5857513211a5634b86949bdf06dc0d785688d2b1a544cc4ded8cc219944854deb9ad2108e08c8111083f107c317842284cf017c1334ddd81f603ca6ebc047031537366eb8ddc964b355c5928dcd0de2258a17ec2fd1bd3017c02e825c9bcf071c5224145930e24944ba899111ba243c2bc823f0289376625484ec94eb196453a894c9a8f351c46a4c5986f62bba53ac6590cce260217ec05f0d7629d462c822505fa12e42978dce85fb1aec53a801305fa1504152831b1bb2342a6f2c93f11c626344cc897b12a2261448a88c7056222540aa80a103fe35243d64dcd9422355c6e64de392e625144b8893305622a9a6e6c4d1112a23d40a388da940b373450289509bc318dc31c89788d2b1a5434e898a9bbf19540ee4dd79bbe375c4ca4ddf8dda1bdc4b642fd94ea0bf468544cf9b4e133a6eec99713321c0c4b74bf792e616ec4b842fd8d763164074837500be017400984791bb20bf41a1833b054a0b94173853715de058424a822502562fdc6edc62302752fde1cd8833195e07745fb4dd988f236fa6ebc6f112d53726037860094eb1aec02f8a7518b20dd432382251ba6372425c8dce9b931aec53a83750c8e374c62c80e9044a151414f8dc89bab25e44c188e1122623ec699c1c51a65374e25f89d89ba325fc15889389b9f058409d4a058cc22812508ca1112e612a44b84dcb9b96264c37889689b971bbc383896e9b871bcc4c946978d2a1a5c4c64a759b861aec02e8dcb097231641128a75027537363338a049b93013402f8dc89b971aec62c80e9044a017c2a5829f009a37260e181969b8711e46e1866d0d760dd420e83470dc1371e6e3866b0cd2251a6e3c9030cce242a6e2c6bb1359370e6e184b909b60dd41508b0b0a91370e23c86bb147a150a69bcd3713222654386896c9b831964488866b129928f63398a3c9b7f0dd420e4dbd8cee0f120abc15703c936ee07486bb06f6108423b8db984ca08b26dbc32b1a9936d6026830316bd29d60d982648163043c03e80b083db19940f6456d8c4e18b429a8a748ad715b4316856a96c31ae45b04c0d828e08140b242538a7a3032028c6b707020142128c25104a626826d9c63109660f141e18349050d054e0a985bf09d936c623684691b1f002c6c74daf86420c9c24f4ce1895233826d6c5a10e652a3e31c8a8e9b570dd462c8b0f084933ee30081a519f536a6313862916be162c6034da78e0a1bcc4cb4b8b86d211441e783aa8cbb175c32e465f88d61b9a32ec6b10dd5196632f86590e1e243a32dc0db1715196632c865f122a196c6d1865c9b4b1aa45404da38e0a1c44489890708d628da608c651182136863548d9f8baa1b8a6cec39d109e025a58dc6a91635366e15e80329b3306d42824d978382127a6cac7011325364e0d486009b230bcc2064d8f801200343ea4d8d8e1e)) (q (ReplayFast.packedGroup 6 0x107463c84248b8b30242a385c50976353271ac24712212f265e48054971b253c4c18a8712792c6658c8b8c98f3044c6ee42fd980a0bf2562cac50da5077e45a83d31165035e06b81df18f2034a716c2e505c6125217ec2fd099d388e60482a5064e10726fbc39b1066377a662c24912512d3e0a388fa85fb0bf421b85f78c9a2aa217ec2fd05ca0b8c2fb8b50948711e423d8bf2943b002407945f788ca10c424a43bd883a301c02e8b0e85fb05142a386b305cf19cc50e429b8e1623ba0a2c29b053a051212fc25f0b6e16cc4be425f92fe16ec4c3414584be1aec14d82e7070217dc140827d198a05141c9829705fa0ef413281b703662f742a243bd87021aec71342fd84be1aec662829b0702051421882e70bee09f413f8e2d0d7609646fb8e3b13920d04006429b998a097c35d8145064e38fc1de82fd09b6135429883751aa2389c14d42fd877a05141938cc51c7e097c35d8c2d054a0dd42188d5105c614e40be82fd0536130c52184190461290e35d856b036e388c1a68a4300b10bf612c825b169e0bf40048c7b98f626da1deccc504be1aec72084db09aa0dd42fb8e2704ca097c35d8cc5028a0c9c72084db09aa0dd4713839508620ef471a4e41828a0c9c6628e3f04be0a941ba8393086210dc6a885391c12096433681c30d7618cc2628179032d38fe29d854105490b9e140827f07021aec2b78def133e0894213811905cd38f633b83be9c77096423c800c9c7324240fb88f09c5b38b41324e3782fa15ba6fbc25904b6003423c85d3069d0ef626a825f0d760514193805f1bee015c07880810fee0ef431945f7823217da71ac05f00b637dc24487f700ad38b602f8e1d1b7537862618de09c0b11d42f389d5110d33160a28c59886210dc5a8cae112da1c444ca4b4f88f2176c5a74ae18e0a1c2c4b545e788ea316214dc6bb1bde05f4598856f0612179a131c1150005097e12f82630d6e0a6c26a84db16a219b45704b51828a10c40a2826305360dd415084371aa22d4413186b7053613540a283270a92171c2b38b31061206447024b5189b626f2211c3810d6e00441858422938b099c208c6ff0dfa25a2133c96f0e26264a131cb510232051420a84110536135426d8431138a098c662826684c727140a2843116a2046413389c51c5a0514218829b05422d442398e1d0a9204641314e2d938a05142188b510232099c14d852f138a05146a88b510232135433b8473198238b24e2c14505362d4420a841109aa136c4e24e338206078a5a8cb5104bd389e33686329c330a842a44e03923202844584d93931624f44a78983134e2642674c1b70dc12d460a28d5106ea1acc2fb884b998209722afc96b0e26263a27bc4130e0a1c244c74413932a1c3c4c842e7869a003214dc4f70d6e051417384130536046412e42e785ce097a17ec6b702f6002c2618b5085cf051427b86b705fa0a5c1ca839305ce0b946c983750d6e380c3368e19036e0974674868b021604440688217084e2b5c2af884b00a9386633686b70dc1380e21b8deb886234da6c9c14509ee1adc17e82e30b8e267c1ba83951aa22f246c9825d19d204446f0c08100a9364e2e38d9285fb0c9c60482a506ea10e4213801105f9099e133848884c7098c6ddc1b71b252d4e37986ff12d92c9e4bd8b27133113de12f8145086e3544218832709ee046423c8e1d16a633040068009194e002c4db82a50a82347e3838014998306bc0d4819696a711e436f811916a62fce6538e1916292d4e0d48e0289ef1acc1ba814509ee004413f842289ef0dd435985f7028a0c9c15284f704b91b6e6f089770c7a2652211c423084d17de02e8111161e109a27bc2e30d6606dc0d486e10ce619b43008542884703f417ec11101e5051617e81450d6e108c5a984db09aa37bc5f9829d06ea37ac15082a30db613dc71880591c2a14ec29881c10bce2cc40be804d15ee36ec33f848918360e6a27bc6db06ea1adc6f7883f1b0201640be8b31032e2bdc2fb84f70bcd1b6e1ba86b7138a0dd435b8d8102fa2cc436d8af696a733046f58b5304c933066f584231c4e2d4c71881450d6e0bf436f847908ca267c68f8c09135a26dc66087d70a8231ea660ce19194d2d4e21181450d6e0bf40d78cc116a5389e6f583750846051435b82fd00a220fc20e805700b230244d68ca71c4e1f5437780150a822fac54d8e189c4f0bf40a286b7084620fc028805700b237ac4d68ca705ca0b8c6c0817d06ea107471386290abe1b82713cb310b8e125470f4e238a8214e42f34d1f8d6e35342b58631044a10925a9c1b7133e015a211c4231bd6051435b84d51bde098c6f581450d6e108c26a82fd09b62d4c1ba89c496a70dd435b8def15062d4c07980471a3e2cc413186b70db618ca5a9c6b707062d4c00444239bd6108c12e4e19801a1c0c4db4c0786ea10742108c091bba0b941cd442385fa05141ba86b7036e37bc14d899f180e188c181805705ca108c1cd4d218c7618e44784423835206bc713429b836e2ddc6904145828a136c70c86bb0d9a0bf40a28e1905361aec21184d509b60a741ba8dab1c0e03c431986dd1c2a14ec707c7db10361f52703c6bb107e388c20e429b8d76017c0d781a91c1e2c3c65c842500ae03a414d8e069c6300241a28cb98d760e0c65c4e2f9316244c4c18ba311c1284e4c4893b1302) (ReplayFast.packedGroup 6 0x290a26dc4db09aa1f845a780370d760dd40a28c05177210946ac80e916c9301635d8b0b9ab22c2a5a7c2dd1c312c2e35d841d08420c6c074804c8fc3136c1ba80370d76381c5dc8cb917f2015c3f08bc31c291f863eb8c9308ca1f6c38187d88b8b1c3400a42dd85ba1f842e28b0a966703bc11945c58a6e1712585cb0b1b8a00da585c2dd1b2a05145b34a47883608b216ec3750fc200dc35d82dd0a6e388c6048bf9197205144ef8b0b054a012c52385cf00be0c845994b0b80ae2b463658e1485bb1f841ba80370d7605146d580ef01e20b745858ad0965b0d241a6850896171aec6d580e90a9628ce14f8b2c85bb19cc6f5847508f20b7451984bf0016178417e4a3388ca28ca568c7d7002a1bd43ea4a338fae005438687d88fc30dd401b86bb09b613542978b0b135a36523e6c179027513164bf86ef13090d560e28ce085b32d3c47042139a96243a09cc1850465007e32a87390caa007c7268dc9006e1aec1ba801f180a29bc32a828f0a160e6c658808f027214e429a89db1ba600543d484bb0fa21eac3ed87d90f9a160c1aa83db0c7a28cc56841398caa0dd41cd8cb1006e1aec00f8c0514de05146da8c09054a388c69581390ce211cc161836b078904e600f80370caa1aec5378375180a37240a2839b1b6a388c60481390a8a0a940258bf90912017c1a6806f1c1504e622783750d762fe432a839b011e32c4537850b0cda0b6431984a11b8e04e43e887ab0fb61f643e487cd0fd213143f083db0c7a0ac410987990f3a1ebc4dc8c391a36328400a4139827208aa6dac08f012a301432a829f1b6a0134336822b0c6605e40be84c49b93195400f83f31856023c04a814503020dd463180370d7630145378db5054a36fe1908c4699c7338c0054db5853e15040268d591c1d301632a84d51c8618ca599cdc90a95007e5998391003d2cce32a83751bed2cb66ac804c948f12fc005815d1bea002a23bc93507a6251a20fc4650929061e2e38db4806f00dc0c386ad0c86291a0c3cdbf006e393c0c385351c11061e72780370c8e0dd46028dbf1ca6150471f8c090092012c193841f1cb60f8c33f8477083a10945fc8b2d0912003c599805f0b92061a72dc3750c8e0e6c72084778d6e28445a98b26883f150471f832700923024323828f1c9a279c32383750736023c72086271cb6107c23b8473058602b41e24e5b8d6e279c2858b531bc9061e0c3856a9cb3191c1ba839b0d16189c7204e4f806e191c1f98c2b180a10c41ba8e530a8238fc60480490642127c72086270d16031c6234c05980a393a72bc68103c139564648ac711c9394e6df86829ca30dd47208dab161e01746ee41db8d0a076a727c0371b7e14ec3414e4d87221a140f04e438d02077220fc41f078536fe6df8bbd006d36fe01b81451b7e390a725c97111b2204c4794e439b9e0dd433686b30a8238fc3728c09009234ac371847b08f2175450e4dcf830231826dfc0370c8e0dd433686b309aa18ca640c2471215318670f8e10830319b43598c60806f00dc21b81809647179c4884aa7854e2a9a0c0c18116a1179e0aa8b2285b319d42f382d906960b0a1eec23b0486239a0c0c431006f060426d80370d5a1b320efc1df07ba0f5c4964c6387ea32c2625c34905852e0e4c9870913312836689849880fb01f401746d9970624aa24bc37b14190cc6315862717f100de01b84ce83371adc0cd4241812236120cdc309066103b635b83090481039e35b830908c6107201bc18109b61acc366803681c725945258930819f24e4460890f1ba228aa01bc375006d02c61118221033605ca01bc145006e11ec0c080b10cba016c35984d518c6108418d80ed01c601542b18dce816311ec02e86b3161e36fa01bc6b3030213540a28375054602c42328a83083a033c24b8037190200240738e4d0099125e35984651895033e23284970b8e1b9a058c181054202c436c80ce9903393c0058c799902329a058c375016200dc70e818109aa171c202ccfb1661033e0c084d506ea1acc06740b183020a841ba80b1080a1b663398548880b1acc26a80cf89b618ca058c181054200ec26d83750d6636ac6ee839b09aa051463c847508f2101470e86330db202c430080cf16ca06fc50e40cf81f2078c10c80ce98f30dd43598c4b892e107241dc9191206091c6054497961e392c23c86e68727091c48742fd99ae2d8c41d42e580f200ba0c0cc0506ea0e4c35b8c79086206042338e2308420b941718c4a83030bf40c08542835b159c0d8856e83030e4c63c84971ca2118423182dd05fa10c42a582e5053e06040058e14830312ec2ec8181166205dc0d68e430a12187c1cd4e51872631e421886b71c5a388a24bc4310d6e119401b8e23083a108417282e30606125c08380f9180e287402686231c99206e0048ca70016206c6c74b778bba2dda61cc5831871393e2ee818100ad39362ee817716611976339865c98f30bf469b439386ea31e41c982fd0a8631e40a28d950c42187c6f584650c42187c6b08a429bd71bac725841c98f30bf46f58d94877b0ef46d58c790735392e1a38b0e9bd70bf42a582e51bd61acc1de8dab073611ec6ee4e4992f618e44cb4e4792ee190447c4e45849e23fa4e5c5c713962aa20c0c4c303022cc25e4c4c302f615ba071c0e301da2f240264e43809a061c04680569c83)))) (q (q (q (ReplayFast.packedGroup 6 0x10c450383f11bba0e62591c981082a2c8a6edc2b108092c9e21c85a909c910162f389bb1a35061e25a85c70b0e061c59384049b9b161c5454dc9820e03e450e4dc58862281c636849b1b6b041c6ee4d8d821609726c0c31d084d30e634d8c389aff2a0c63681111bb9203e5418ddd18d90c26184880e9ac31acc5404d5b841620ba6acc00b001a1eaa695c59f0d952aae02e805f0ba609743734831943a003455542e186ea1acc23a86751696270437285d505c238141f0883085c311d4359811502220b842134d2584360772598c8d70bce2422170c67505c22cc25f4c25916de015a593cb2708f20d820c3c0490096061a593c5c70d661b8437386291a4a2c9c5f4413989820c2c09c471f8caa011c38f4d238caa356a5a5c6b308ea221a0c3c6b3030e2d2c0264d0f815200ba5a5c6290606348a21ec595087a1ab4364862501d22d2c6874c5f8f86317a219c4331a56150a407c80f19890c6630083190ad535362688a0315a9351e0d7822c9a57326426749b7801a26da686c3751a19347e0be82309a1b19341cb4cf789820c2c4074cc58d6e3312678c6b719c60c0c2b74ce39a1a0132670c17d032d33166a88d8097db00245f64cb38d6e08b411580e9194b05f40264ca1805600a4277472f86ea0fc43974ac98a160a3c564801e99331ab45404c59820e03e40944b5388622a6a3e4c14719791e5646b8ac7121110ce21985f78d5a133a219c4cf0bee265c387899308660c6a2fbc4cf063610cc2fb87c8886716642198bc285c30f2417083c28e3f0dd404a8b5285ab1c7c3ca82d4987308fc0e3821e862f02cc04342d585aa0b5c18b8068980b0dd42188c6297d7136400f469193721a42352cd5115050c1618286a4938311e44e04bb9927a0ac44a74b6582aa2e8c0e289bb16092d4e6a8839e85d3126c1748498969f00245f54b37801600340048d8b07a61f42598ccc3079120c6006800310612c9e18485c91a991cbe2188396839316ec3de414f827a07240a7872e860b0c1402c4b25860a0032585c8d512ce2e8c4834ad1870200340778426953b17543734a4f848623e2523c6710791290e0848d428493092436c4a3391a2251c4a4890302aa376220ac659130219a448841458ce233da01bcdd909e20ac449b401f803e00dc20a86b3028a05fa502c4a31495007e62c801e93b312a4277483f806600bc1e047e98e26259a01bc01f086210dc01b8327028a10546308a051c7d105600f8431086e1f8216ecded130a238c4c689151256384c4dd85e68533264431e89748337245c46789350bce240201bc037053a0a5c2a5801f086e10c46a88dcd08f2290c70e85d51a0100de00f8145006e060620b84150459007e00f82dd0336060413f8381083a1acc0088c990fc20a061f984988303060400f8145050211e423d800d053a0a5c35987d90a890a064ec8181003e09fc140883f05320b722f2ca1114650a6670485e500be0a5c14c81c100b60fcc3f4849e8bcb0a0413e8013053a0a5c523834d0bc9291e639854493b3007c1c086bb05ba06044ec4a338f621eec2658de293b30a0414e82970c8e27642a2418185ba066c0c082dd003e05143f08a058d6619b423c847b0dc61754006483f8d6e04e23f0cb5313321c2c4b7418185ba06040cdc6ad1361060600f827f0502119c231800d0fc2051416e8461089e066c0c086950a6a14ec5088a050a820e04147850b0c8e0fcc1de883f164e318c6f2483f8de6262c49e8983129e33142dd8ac515b11fa613f83810c8e0e6c72c80ff018e04a20cdc01f04fe119c231800d07021aec21280e903360a6402681bf032d1f8635b81ac85bb007c13f838105ba107435686b3099d0b7665982dc8fb319cc6b047d5848e247a3e7c5f7132e1f2637e898e8bef1be46c6431b8636265c239c6ff12d50c6e37c871112dd0b76267846516a106960508cce833706940ba81b11bb6013209cc38117f2066c0d6800c803f051401b86bb06ea0b744d8801f083a04e40bfc66d0dc904e618d8e3f0d05007e01b86bb05ba26c41ba801f028a0a3c09c8bb919722fe40bf818108f211d467187d30f9e1f6c3ec87e90c7e1c1c3f0801482ff00dc35d82dd13621a0c01b86bb06ea0b74147801f136204e45dc8cb90bee20fc5fc81450a1614ec2a0822b02fe002c23984631baa2c943d689eb0f92261449f8951056212123e4c6f112ce351c54e89648bef142c3e987cf0fb61f54377863f0de200543ec853b0a8214d423087ab0fa228143e48cf10fd104e60a2803702720b7451981810bee2d1c3ec87db0b8e347a519c145006e04e416e86830a7615046048cb90fb61bcc3ea49d38cda2c8241fc6471ba51f86285853b0a8214d43d587d10f922d1c2bc82b10cce16bc52744db96b2274a20dc5c715490b761ba8037028a0b7426d841a8e0736542328d3688371aec3658d9508361b9c20e85638ac608aa26dc2dd06ea00dc0a286bb166e1b2c20d883f1afe1f5c3ed817d0dda136c3ea441b8d762cdc20d8cb917f21f5c3ed80570e06385423287d888371aec52341398d76329420d81388bef11ec078880b1c61136e2e386eb0c522cc216ec4db006e1aec1ba87e11772109407482dd0bee051451985468fc300dc2fb83750d76051458545f786ea00dc35d8e07177232e45fc805715a200dc1ba8e07177232e402b84650bee) (ReplayFast.packedGroup 6 0x1004757c5450d0d3ab63b08ad49d1f253c4c1893d118a238413689128b5b016c02e8e8e8793012402385ac805f00cc01783c89d57247448385e711a93aa649488e10bce244a6a3cd4704613a9e2bc88f486c70bbc176832106c5386670c89249d4b24242f388d69d47145c4bf88d90a5a24d2677c42719de1082748c9670e26261a661c1f103f22322548c1f115210dee1bd83bf1986107221ec43d1d213a8633689d31382362c74bc6bb1d2d3a7e02389e09d3b0ac468d4ce38b22338a4f6c2b113d93a6e33686bb1182274c4e08e9710e93a6633686bb11ee274c4e0887d1d2f11ec74ac25b0dc93a4e01580270052288a748c6bb0d8d2fa65f480f11015396e12c8df304b6003472d4e8f86162b425f4c6bb0bba060c5f484c1061615c254ac25919bd01c6260807083f71a6c3508998816f047c0fd8df5152a02da745c7b91a3539d635984a909423a3c74589491cea362a747c4a312f23a3638589629d1719b429d8b2914ba0f2c30b84a11d1639d44868e87117d3a2e4408e8710e93a2645d89091d0f2ae45618df49d0b37144a74e819d021a1a741c2170d1d28861fe8a209d03005c3474e7f8de6363a0facac303e9180e3018b17962e17fa73ac66d1cea367a73ec813142a179a3e8c009001a002c3e84e7b9cce254273cc8b90dfe231a73bc4b51ceb161c6f74e73864a0d8a738c70b126139be38588b89c871c2c4a1401d8a2600721dec375077934fe33a8d3e940b14445024e138a32384a6f0c4c11bc1272e2c489ca9b5b17ac7214cdd8cea337268cc5d7169612ec3588b67147e19d4370847f19ae06bc2b88def063e28e468c850897bb193c6d684450d91055e2eb86b10cda1b8423284bb08de1b8c08c8a3917ba335c0d785711bde0c7c68c413f8cce079c05280a302ad007600e813e9c4f1ad471343bd877a0e5a69fc3e71a7d2f7e3338bde9b8b199c6e24d4d8c823532736c6bb045939ae35a86e09cd3191463b44058cd2101201bc667006d2d961028b649037003440d49c38aba270a69ec6751a7935260aa8d48950b19045424d1f8d56347a56cc66715b128163338a04958f19a45634ad18d762b42728c3951ca1384e3348e129bc318c46f049cb8d62272a0a9c4a902a5292e3338a4a9a3719a468d46538ca6271a721c4e91c8538de35c8e3699c71aec67149c18d662702182c6b30609053e256814e9caf187c72b4423884601422f3c6690bcd2dde3588b769bcf1a6c6f34e3b823238ea718c62103c52e2e32c8b8a96eb19d45ba4bbf8d562efa6d9c6291b652a3e2878a8e9a9f0f346a74cdd8d62337268ac6731a29351630f8d449a771aac69d4a0f8ce2283a6a9c6391aa52e5e3328b9696c3130c5b049ef8cb227ba33ec6590cf9092610e82489c2f12e47184d0d886e34326ffc6471c2d2eee3278bba83bf19ec0ef4df18da237c26d8c3491bfd35d62358db09a2f191c6ba4c8580be345a346c6450d19166e259859a84ff09fc64242dd930a0b7428c88e28b571b3418f85aa9ccf1bfc4a14e6593762e8a731c66903cd145e731851f0a2e2372731c9390a32233a730c401042a1a3a702cde90dd5375e359817f0cda191417489c90ba6175452b81611c0a18c41c1838100aa27846eb813a9c0b04442108427063a38141874df5839607ec6fa46058c0a180c2c685e899cf072c44c85e681e71894004800d19ce3874024831d01e6108265ec51319791cbe28f88d685d30ba45de872e9cbf1c4c4b14e5d91ba24944bf897511ee397470a4e4f8e262592605c011070638742134c07919e20ac4744aad8c862ab2397c2e90e5e19145f58e4e9467371c51989bb181508260f98209115d2f7e5ef8a4a8e5f038c1748e5f18c2191c218872f003e0b8c2d3849b0d6e281c0838c069cbf038c2a24e5d942a204a72dc0090f5539664c885b71331394e19585ac9c9f385c0718c609bbf0e5c3428dde9c9b19b40bf86e11bd232aa721c25f0b62263270bc37508620fcc1cb4d598016385a588cb1115dd078617281e0850300246ac40e381c61adc1748a5705021f8206bc093042a0fec06b4e0f8eda1ee2071ce0f01c61f82707c2e906ea10c432383f3092a0e5c2fd801e9b6b0b0c08a8bf7802202b2140c3750862281c32383f3050236d41cd4b3192a216ec4a44b2797ee25ea071c2e90a761504285866d0d6605fc17089c10dc216bc2ea85ef003e2c9c1ba86471afe10d421c88310222371c21382f31bb6038c48c894f166228ca6edc9650e16260a071ca1101c63716494893d11c2376c48940e39422038c3dc8b310f86248c4eb891e81c71c2c0714b318f721f043e187771c1e275c5984b2785d21acc33686e10bde007c3238dc485d32f0417445478e1e1c444b442e988661acc174843309ee2c9c2a34dc58d6636dc2fa8dc49b6f1acc37086e70c3e36da174c2e916a12c9e3598beb0ca22c9c2fa8dc516a12c9e32886b30dc21b9c3148b271afd34e620e8d39084d38fe0e58aa2906f02840ff81e886070c0c41b4e318c9616942724e1d868e0c3a70cc97f1c2b243c2f388dc9c1f25f448685e711b5382e024830e9c13252462d88be9c0b12dc3194df7886e203a546c87d151a1e926fac24718b537ae11a88f69bcb017402d85e29bbb064c0c54db7886235fa174c431140e38b417481071bb90c0e1818db6980f301c4074ddd86ea)) (q (ReplayFast.packedGroup 6 0x320c0c01f08f211ec23289cf086e2fcc12c8180939f19cc23d84791d8a119400f854b139e2fcc359805701e2351a4e7c1371c76277a2a5c64d192504de33983750d662c0409b843d803e152a15dc6b31a2a388c60482bb15a104de33986b3087a04dc182c5cd0dc10aee33984bd057504de21e8a030d663454339801f06ea10c4503841d00a603bc5928305026e3b3c18780150c46273c5a78701194d0c163398304943b0dd45804a0397822702182c343097e0c124e0c01f1a6d10f633986b308f211ec21e85cd163d26f64c489770af2265221ec67308f211ec232801f0d662c7c2f0854716290e363878014812f204c5018b70803f191c336801f07ee2e0404b401f812e191c1ba86b3003e11d45148d7b057e0af41c689bd1a720c3c677804919c90e3604b84751af60af415f83e30cda191c1ba86b31ba60e343fb8b58803f007c1c6c0970c8e334a00fc0970cda191c1ba86b318f6025c3368647071a35544e080970cda191c1ba86b3003e32d4711401f9382377c1c68c09012e19b432386b308f211ec70d81b5003e32dc6d5843d009228742f08b5c871b025c323838d008227046ef838d0c8e2ca200fc435086e32dc2d3801f03690e3635983750c8e025c6e989c118122ac433683f30d0a0e3476b8e971972381c58f85e10b9a301a4e0c0970cda191c4e08a791aab14d42e68b2916bb3b5c35986e10dc611ec12e81b316ba27524e0c0970cda1acc53c89c10a6a173474b8b1e94f337fc53c4b1f963e35526efcbbd1da5218e35986eb022233bc213828310c52ac632380971b062ac26e7c5df1c0936c62f086e09b0719b45c84cb5897a18ca63dc4b30c65301e23d84790f4a31ea5aec503097a36c2569c5cd13912ac640b8a79978231823d2c47908f6003239cc4a3038a346c0a38e0e8e3f128c6cf443d86ea10f22f1c08b073910f6720839a816f18f44a240978cda025c32385e3087a02dc6e786b30e3e1b842328c608e3f176c63c45e38cda191c2f183f308ca0ba434345e3977a02dc63042e18d120fec10b429b8e720baa0c3cc0901c615aa05bc66d012e295c232847b1382326405b89d31bae329a05bc09714ae119468b81870cda1acc2e386e305c2270464c864706ea2d740d781a9063215cc2c6858b1aa2038c38f8397073e0f2c04183fb053602dc2f184a31c15178e14d80b70946178c3d88c068bc7246447f88cd122e367c45840e3981232d42b840978cda191c1ba86b3012e017c23c89c102fe1b841a3841d084e35440718a79044a2f046c140e3812e11e433689c10d66393204bc66d0d66025c07185e30dc21b8c23d825d0d662ac463c40e3812e19b432383750d6617ac64c82e10f4a0fec5308b290d1614ec0f780e31d2e3a645698cd9001a002c6538bed05022fc412187d30af22012071c64705c21e941fd8b290a76284468b8c99012e3b6c0718e0b08f6375e38589b685c30b845d847a59a2e17ac04b866d0f4a3a5c4408ea11d363364006800900161f443e984a917da367e551861b04d91e9604b8b5d1a2e326476d866d0c8e1acc6ef853b0d12085c6eb86e5089e11ec66c87a51cea367a6ebc25d0dbe375a6efc0971a2e19b432383750d6628446cf847b02fe04442138cef051618ca6cfccd910ea1f446c588810f4a2fb45e2c1cb15452d7633686b313921b8c23d825c812f3b6c33686470d663b6464c8d17164217546cf8b4b0352180c29d8a111c16025c1fd8a61077a10d41b08dbb0ae6284473887b18e16258c46a891d150a23ba04bcedb1db2345c3368b210d6617545a58d9f0352180c3238375012e18ca05bc9631176242448f80b712890a6e45e8965128e248405b890a812f326429d8a111c16142c1228b5d0c8e3b7404b829b085210d41b08dbb0ae607740f78e711c8639bc56082b10f6218f44f1890895831c2c4b247b19d0a1fc4360870b0476247214dc64706ea377a04bcac1193228447058b5d19da025c214843506c236ec2b9829b0f621d943dd8e9d099a2f147428e4a85371fc414d82430d813a163b8870b1d55382e7428982812f0dd41cf8e41012e0a2c7054edf9c96248276eccb5003d3b6e1ba86b3086237fc2328b0f08392ac63238ab09db32ef46304ed78d6611e451e4ed58c8e14fc4fb4ed38b4e007a768caa30562185c51549ed87a214644f64aa38562199c0aa81ff01422a8c68d4ec78a6a3b1a767c2c1036926a633789a89d9b190c3434ecb924a3b2638489288bb317642b84ec78b9a3552762c01300160b042f08b62826f12fc0058df30bc204da761c2590fb1345612c8d148577177c15d84fe86af0d5c0054ec1849e244a0d5c349069a13fa0d3c1ab034e140275fc2bf028936660be858d0ad1360649c85b3126d2f465e8897a97af191427147f78d7603c40298d810fed27560da8a3913aa14024d2c2bb13492cce49886fb127100be25e84bf005d25be47881c512110bf66cc82fc82bb2f5c4b741378d7614040ae8137166635520dac505036a13fa1a1c347068613fa75ec501069614124f2c21513c929e621380f114f218ca63cc25b04b237cc006800918f13aee19e849c98d70ac46354eb98216127275bc6fd121d29e625b84b900b11cbe53c872f12653a764a2893312e2242474e88d68e5f1cbc4b84eb590fa2fb40068cd911022d943e94eb3896a05f45ce856e9d63) (ReplayFast.packedGroup 6 0xa02454c8a90cee141261dc2a105d930c6005800d001200cc0168b3710860d7c29b82ee985f015402c80570df21c146c787db0b322aa25f3c3f108822f9a615c9b71b1e1bdc5a74c19873a0c9c5184b8d92da12343f04b17889e11ac5c643618c060d840ca43bb953a069c2e88b16836b19dc1dd81170369302e33b83eb057214e45e98c190c4618940d581b5022e36f2565c67115952dce656805d16e6301e24a849d17e7040409445bd85ee16f42a94be38ca22f8a4f6c3730c8a28c41ce82a3089927064e089ec97d32fac6ff4bc187e630aa1b0c361009601ba11cc16f043d08de11c82369703241c45c8df512392dc64a1894f085625025b4c8c511c225b4489895f127a253c08f89d1006a02846174b5d8d96218c2cf4b538dfe25825a6c9071d0e24725a5c5350cde19241f98686964b32a448946d9848a08ac124c6d90492391258fc6f312512c6e5b48912962b2de470181ea961f2d344cc4aff92aa257c2bc89588b37192425985351d3e166c431804c95a31bcc4894ab58de6253a558c24916f12a760d38a7e88f719bc35985cf08f529f623584948b73281c1b2805d1a690abe0aa82af0b7213c253cc6bb1505275e1b983c5077e045c4eb4a3793be34d250ecd471b71280e1f180791406281a109c21311ee2a444874a138c82075a503c3e306e619c461d8a2894070f8c1b9864713ae277e02e811706ca35ea4ebcd35015a0e6c0088449054901e61b986470ce20e746ce8079002228a462583c493a3028433583d11001178e1fd864706f2178a4e7c6c90b2e11124e0c78714a2353a4d2c3f31d99266e7438914910718c427142ab85560abc4d142b788d20ada244c6af1569120e241801f091110ce00f843290f70d041a6849c90c7025400348318a7e3512407c6171b3d1fde0fc815513a22b1a3eac4b316911f4e3398a7c8b0300346ac403d8afe160401e47a5801a002400587d28e072cfc0db888688eb11d44a546eb969e1c444db46df8f0a0ec2366c0ef19dd1ace259852f09fd16ae75589648abf248c123890c8a8f1f54484406b80d630c446f44fd8966344224bc91d048e241a11bc2370e3111ee29884b3036911e64558e87119510f60e5843c88eb19ac48744659212239404b88ca887b19ac55f44358cba2472184c96712c623bc5b888d4803f007c184843508ca2d4a211c03905e1018e43d806310ed107e752891e877b28e44ea8c2d0a110d0e470858311b908364bc8a41130506964a788c511f6244c10681a4861f081c4cd4305932223dc11f8924826f04dc49042e98dbe08aa0c0c98b094a25e2079c673163500be5e084f6803f0604079802f003e0dd43598bc10612171c37386e10c52187c1828b5105d236dc2118be11c450c265e0801f09ed0c166cc8cc48517055448942038b2a1b320c0c46501e6007c5a884370c9a2efc05340f3805e007c35980f31782060433a8b5108620f7c1bd41818d660dd40798435086210741798a07178200bc00f84f706860ef41a8835d06b60ba41878b0f051636dc2d785d50be23724592849902220f2c1fa86e50c3e137436d8a131422080c3ad81810cfa1f7c3f187c313720c2418289d7083d10d600f8bc116a1107e4b88933128a146c52543bd8d66281c0778375086210741a1835d06b60c3c592825915390d0e3598a070862107c24d83f518b10c264a48937140a25ca182c983129e24f44c5818115b10aee4798bf51241062e25c84de8303143c28d893281e7007c23283bd01e504de479823f130503ce00f8465014f151c2af402f826e34643598673143a00bc09b85cd169500be09b84750ce60dd435980a70302177c2f0802f087210d441880f3022204546058cef092e004c6cd40f3826e11d435986730dc900be0c085e10bbe029c09b84750ce60dd4359841d084230240798c9d021e00bc24b82bd006613f470e804b031604ea0c0c13708ea1c0a053c137087a11d433983750d66345415d81810bbe1fdc0178e970bbe19cc4d280a705f9060623a86731cd504de09b85d70ce61acc37081370bae12ec23c847b03021acc182830b058230f451c8b66860b12ec2ec81af16cd04de33983750d662c041828309026e19cc1ba86b30b5610c420e8c0906861b922d5c5ab086e1bac2e689c08dd70c14184813706ea1acc3d286730dd6373c40784bd13a9203e33986eb04ba373c0d982c10a051e96339805d10c51c0e35988828b57007c1828309026e19cc1ba86b3083a30242d583430dd6173469b434386ea10746bf87030c460d0a079c0f3101d1c0e1ba84211afe044431189d48b571acc1ba841d181219cc51b864d1bee16ac02e804b196a0c3a182c67306ea1acc58083090ce61acc182843c8b8b19cc6d84309803e119418483bd9ac22d42184c3090ce611e423d8ec50d66171425e82c1077a17842818a390dc50ef623d847900120ef400a465d963a241a2e2c30908f611e433986b3036a275405386e28613007c18484370e050c2600f84650ce611e423d8ec506122c543d289b7001217121dec01f162a119423c847b0e1a26da184c67308f211ec7628465026e007c35983090c4612f42598edd077a015c65d8c6c861319cc1ba86b315fe10f209bc6730d6604dc25d85d717d20604184865d04b6335a0c0c67308f211ec66b41378ce61acc09b85cd03021b824d2c4bd134a))) (q (q (ReplayFast.packedGroup 6 0xa9c1b387e6800711fc23e800290cf199c433475d804e00a4667884081631d7438b80df0161210e0e986210cee0fa463b483f86d22f7a40dc0090fb711bc66d47d1828e1904220864d07160e5c041828f186d1eae2208b5c8e0718b426f464b8c961ea43548d7908d61c0c6f48d8d1a851ea63578cd10f4b309c2d141c988b2072238fce610126395a375c8311da916563688e808b030fa476644478d561b242238b888a97234c409895489a3190c243c6ab0b121b1a20fc7710e9a128c20f447b928a3a2448f438d9bd21b8c1a686e486c70b744c942ef86520e5a143c3c307d60a1a0c9c9e90b45040e35786430d92040c21b819282071abc39986430d92003c0818b89168201ec02141038206001a0c9c6af0e66190c3648c5303262732134c0f51439058e2358702801724cc2ba893680130024005800d005a2d3c0b1838c84230034004800b02c600540168701169d058e0168b4f0a96000c66c81631b1e17343398cd70c5a1b8c311802d0dd6325412e4163805a1be45a74003805a2d3c5f6851d001a002c00482ef0f5618e400182110cfa058c3ef421197da00b41088b4e82c71d8c006800b00120bbc3d5802d169e2fb428e865900060d8c43e820b17e227bc0a389ab0fc61f743ac89b311020554647826902c50d8e0168d2285fb1a8c60b42ef805a2d3c006800b00121c1438786eb0fb61604220864b185d0a064e78cd0805b0a046c7800b001a002401680150e121f6c3548713137e26da140c00b001a002401686fd002904ae0e38a2482371d1c3c280bb075e046c2278d4280671b242258b888063051c3b6402d801a002c00480310fa200b401980d3136e345c37f8d8e8063003400580090f520bf443a8009001600340958d8b006600c4140847b19b20ac429d888105de363c12786650c8e05541b18d1b0f821ddc64789e710f90d8e25084a917c21e9217ec00b001a00240198031050211ec66c812b1b1622045f6826d9b3e185c13640318012002c006812b1b16220417e887517da1c7c66c866f11020024005800d0256362c17e887517da1c7c66c853505de00cc01885050c5a39fc54087da825719c409542fd8012002c00683fb0b2a362c3238881005a010466c851109460ac417e862b17da035c0fc873910f90bf6004800b001a0fec2ca8d8b0c8e010466c82b111020bbc6c7824f0cca29845f6887d02aa346c4dd8c8e85df0034005800905de36943ed42ef8c8e0bbc140853b16520fcc6eb42ef803e222434c8ec719b20024005800d094618f43d48ec719b20024005800d0cda04ac6c582b1003e22241b48dc7110200b46cf8d1b10ea1ee406b87a317e221f2167c15503e607140508ed11586333a095c3e31035034e1fe8486800720fc43a83630b020024005800d07960bbc2ca8d8b0c8e0bf4440866b0006363c3368ec71a2e2ca45308cd90fa214ec5f6887d02aa0ac43d584d30c82051c25187b90f821ebc39284d1059e3032001c0030dfe26da001c2ef000620fc43a82150012002c00683cb06c6160432382fd00823ad437987db08822efa001c83f10ea0d8c2c082ef0c8e0bf41e5800d001600240168003181e035406980930de603fc3ed812b08822efc75a483f86c61604004800b001a0f2c17785951b1600cc01683d507a21f4424389b68b2b19c440d4363907e0d8c3e885eb05de191c1e585950c5619b43388d8b079a0f544db887510861a0a2cac3630fa217ac1778647079600340058009005a000c40d8d8b079a0f544db887507b20854440887d17da19ac0e287090fb62ef4220888906d2210c31789b10b4616543d587a50d46308a421c44107160e5c0638daf1b2d206e1b98b5886c70d8c3848ca686c7206c63e881b07960bbc3238b8f19b2003400580090bd620fc1b18ed50f56128c5f68003006627c46c582fd136e120c1e88b0710ea16bc10a888110fa06f43fbc1470fed206e1e582ef177a191c2f5883f06c6003400580090d0e000c01989f11b1e122c40d86fb136d206e32384411c5a35b41cb436385de0f2c005800d001200cc01686270d0219b41b189bf103520fe177883f0cda1bf46c7483f85de191c1e5868a8a4320c440844878a8231421ecc091024e0342177c00b0012003417780150e1e2d3a1c5c64d08820e6a177cb4f0796002c00680090066000c1778c3106e636f2177c2ef169e0f2c006800b001210cc1c58843107e0dcc5ac8675090d0e2e1e5800b001a0024019802d07160f642908b3687b30d7c175438b8796002c0068009071621d41eb85211b150e2e66c83cb001a002c004802d000622a41ec862506e60e2c59b80d1024e2a6c24587050fb6167c55448a98882152e3828ca687b30a3c1e5800d00160024658887d0c760f6459b853d0f562fb4105814717de1ed43b58bf1151a0754121854b0fb50f661e5800b001a002429042ef969e0bbc1ec47d789222b9a1ecc00d001600243e883d9136e2cdc1e58521907e1be46ba42ef969e0f2c005800d001200cc016800305de0d7c42189f10cea30aa17ec00b001a002429082fd19b21eac28987a88a4314843e883cb0016003400480330a1600b461d452185fa3364006800b0012147c3d442fd8a160f2c005800d001200cc29087d70cde0bf431186868a430024018800b0006003401983cb0a1622a40168b3718620bb400a85210542) (ReplayFast.packedGroup 6 0x2d9424389728003190c15c84530a1614d42a08019114211e46f68c990e3a2074479885d12ae242c46c89850c821a7c0a3824f184e248476f87670ec21bfc3d98779094e0aec06e80df1366093c33883a3039a2a442d583e90d16000410b873f062d1c7600c88a10e3a1cf432084a308a614d46f68c9919d61e0c4658905122a1a7c6138b1911fe266c09583e906ce1f423c1c45319d614d400c88a11bda1e0c6138a1c8f0707143388c9908a6142c321824f15221b0c04c88d30d3e1e0c1f48c95119a134446d85bb173633d43fd83670f762a9c1e247838dfe235239ec8c911ca179c61388e68e3b128c2298535003222846f6850b0ee626e438e88fd1caa1344684471d8ede1d8c3d786430572114c28585350a82006445084791bda1c7446589af102615cc66888fe8e3b1dc43fd88a11932114c28584db11a6238c127869f0da616ec26888da89b719043b989b90eb21dbc3d784a302aa346c0a38c0d059a2fba23ccded126623a44678901126a24fc0f9824f16ca136c49b857313f1006664c84530a8214d415c8dc7184e2c6400c893311d224b448b892f126a066c32083690d4e128c44c4019984e326422985350572190c00c88d7123e2514484895512e23a941588775080a1e145088d4f177e11044b14019984e114c29a8019123223ac48188d11cfa251a00ccc271632114c29a8dc719320ae4321801911e624844ab8edf190219041b486a7046a1d843bc87830e76087c2508a1102d62efc2c486ab0ade10a46c84019984e114c29a8dc71932006447288cb11fe24141b483138d4e04aa00cc6430572114c29a8541007632646e3847907f6309c3fe82b109462c640598d1b100621dc46988cd11920da43538247198608d43208c6b083e1cec30e83cd0efa1d843bb88d517ea26a40ea844101b6006404181490e7a3334189871c8ffb1ee43b187fd06d2246e476854b12351ff64dc87fd0f821ddc3df87850562128c58c8d2d076a16ac04c844107b22efc2cf8ba515521cc41248a330c8234243694b0d8d4e19fa519c8fd12f624ac471898516fa04aa41fc945123223ac468812b128d19fe49988e9122e233c095893488f3085c32184790d16189c540447988a619fc1e585410a6a142c15c86430cf60fcc6138b4d0d520e345f68bf10b5e171c23c8b0d1282234c45b890504da255a23ccba5142211ec58c821708f2239464889031202190441f4479974a11ec23c891906d22fca23cc85f174a091c5198dc706d211e45bd8e87025622f25a6c3cb169a2d4a613c6af15012d364cd8b4d127e254446388e304da26125a6c99b163239ec1b48a891cf1266e48386ff1229114e54086ad0d52190c313868707c60fcc22983fb07961abc5a98e7b06d2266c5a688b893370da437f892b1336231a5a9cb5312a511ee4a2847b06d22552611c2170d11306e12a8c5a982f22c445a88bf116622f40e585bb17bd303e02e805b0bd10206040805497e7239c48c891f1242247448d891708a231aa5bdc8eb11de2dec74388ac900f3684596880697e31b8c08c8af297db002424185d513912f8608c86e2974b35dc49186a712b12e6e12a8e289427251c22c8956883f2c643b2841f1dbd26a658c8edf09f21b0c4648a1311ad13e647289091196051c32081d48573190c2cc8ba50c862e6a0dac3eb0a720ae44d4834d03690f06507846b18ca13e41e041019a8601240808cfc8c97236c2bc88d684071aac10145818ce216041f4853f0c952b0e05081ff15722b0c5cb4ba987d22ca2524c6ab14912e7e2d589bb1c552e6608c8482972326ec6ec4b89854e10125bcc0df0441103e214840e8f4b1aa43d28732965b11bc5964b5d8d522d660bf86e31bca0d342414b4f848a2d1a5a0c4b50b0e2e6259bc4511d0d2cb623880088dbf1b7c3a745cb8c8e0fcc74045059d7a141470d84e2821b17d424f810d092917262e485cb00112c4e3268c9495fb19bc5c84a538ce20fac1be83c289b707144d78a530d850dfe4dd8ac686d7072c44c8b78850f18bc3188569068e15ba134c6b904d20a1c25d837313b509a6324826903c50c7e2b48571063e0c32134c6b91a8e060c115836b04b2016c338864900f603ec134837307c621bc514846115ae136a143c6b90ce219241bf818503c60df431984c100aa0b9403d822d15fa002408c828700ad2bf602e8cdd04c90dfe35c822b04622b940888cdd00110df61bf837d00a92b9e37086e3164204640044087973e021a572c231045604441324a3f8e2624e2512ca3f144a2a3612d82590011289651f817f0fb2023623f800880a7023402a405180a2014c02a4a1d930a245447185e7125528261c08a0893e71ae457e47a789562ea2312c62f0c56340a0dacdbd036a38f20efc1df129a230c1ea893a8ba334bc6c445cf8caa137a206c655012a110c1cd43a18436328a1ccc00902be2cb202cc3830702015202bc1191625015602a805900ae002218ac5d10b9e002213cc3990c4a0e820c7c6a10d4e254400f894082671a643be87a70fe2088410f840d0d8204cc13c8315031e196a4f8c9790a4a23824f4cd651231273e5a886a9063526de4f98ae50a6e325c0da40bf8932042405f49b188821b2a4d5c62f0c420b0c1b280111b3922a660d8c4691132fcc24a48818cf6348a43ec0991415024e049887587ea0e2a3f3c3c10786)) (q (ReplayFast.packedGroup 6 0x1ecc4d98a51094e084c0e68ab1049a028c38d81510e6e01841b48399977a256a140c6430c822ef4244828112b615cc21d898706d212941f640d78f92264403380d7073210ea06bc7c91322190c3548a9301ad266e0e281470e763ab206bc0670f9226443218bcd00761a7c4cd852312ea23744a5801f12b60da423a890f0732261c25280d707db07140a383ec87331aa433784bb0bae2d9c0ab87d307522fc412c839909060d144ee499b92ea190406bc0d711ed1f26033894b003e256c1b4866f0d7e1a6423a890f1c3e1a7c200815712ea0a64530898711ee129412181c50e761d8456a814711b91a7e1fd89fc88bf19bc53143ef8cde191422f40a98106051c53b8974810f279c47b4067815226445d888dd0a6225d4285837300ce021c48783ef0cde298468c88f7130e07cc0a387c90f6a1dac0908925036b1ad451240a997620fbc1b9869f00ce021c33786a90c8618ca033c53900ce06d40548d86810f279c043868307de19bc321868a8d3f266c27a80a91b79021e4c9837307de19bc043899b01520f1437984f51d9a2642043c93913260fbc4fe85230de62644321899311ba0fbc379899106e619bc05989c5010e256c60a80c31469021e412886513d2264c47b890f038a352c4fe8975028e1904379899107461a7c4fc89251bd6204c3b387610f6626cc3bc84a7039a084c11080dd01be021a4fcc6af1691278e4f189e99326199448749e393c625fc334890e93c719644c786470cb2263c29c83f71651275e522863d164d02de05b894e935f25ec31e89989353093c47e46cd8d761b320dac1b51475266e25e84bf00a910ee21d801f177a1a5248dc3f7171d10ee21d85ee8b8b05fc51e85c50e3b096c00445ef96ae17bc4c5443b8d2626fc5d280010e3a1c4c21d48a1992616964e685a50d8d2266334800111ee256c46e89871986071417e815516ca12a43b787b913261b0c27686a915651ea632187a8836706cc0b048898a762ca23e8c46b110d1eae0618d42898b13144c1473d8e7a21ec1a088888f071cf439fc10b1a851cf66a1810102511c8e161833d00ba301a38ec95b0d46261a362c47d0ba6221a2f7c6a312bd13462ed85dd0011121e338864306e62922229c2f71ab910f64a5871312850ea65b387d3062704641c684828573113c52b418f85621c8c5434001875232642298541007614d415c818f184e10f46e380d7000224bc58689168003114c15c843d184e0c4c29a800111ae247c48489450562134450884048003114c15c85410076063c21e80d70002113c29a8dc7184e0c4c1d48c990a16128c24385ef140a16bc5838a3308b21e0a2f7c4530572150401d818f087a035c6138c990f721f043b187771236114c15c85410076063c21e80d70002113c29a8dc7184e0ea464c864308b2114451985ab0d52272422085ef0d890c4e2298535184e150449a82b912e2063c01d843d01ae0c4c47989850c82228221ec18f06e61f42189c4530a6a063c64c85410076035c5098000831f0c4c2298535031e2a0435489850f561cfa189c18f15021aa418987ab13350dae1f1871c8627063c229853515021aa46f686ab0206150428583130336233c49f8e65126d0c4e0c78a810d52040c12484530a6a0ae43558a110d260ea464c85410a160c4c1b5848710be0ac44f188ab080a22c21b5ca111bda10f41b5895112562f14463436b82aa284460b81ff0e7a0ac448c825506d51cf65088d1b0f721efc00c8785145627a221ec8d311a222ac46688e305620f5422c843c8627114c29a82b9031e2a0435586a90c4e18bc08185410a16190c1f1871d0f560a9c39e418f984e26a464c84530a8214d415c818f11e624d43208a030002284c4508984831f26a41d48c9908a6150429a82b91406371c0c788cb120a23fc18988e4831f114c29a85410572280c6e389a909462c641d48c99031e234c46788d1119222ac46682b107aa028432086a70dbd063e22985350a820ae45018dc71352128c58c83a9193205540c7892f125a245c47488b301421a9c32081f3113207a20c7c4530a8214d415c8a031352128c58c818f115a2a8c475418f88a614d42a082b91406371c4d484a316320ea464c850b0c82051c0f9818f116e0c4c458418f82aa00d455181651232063c392861c9353114c2a08535057223c446b893312e2242445d8a030cd20b3c4a248a18d5222841d48c9908a614d428582b900022c646e3844f1392295c2d78a11174a1cec41f876117be3b7a3fec24706d51e0e4aa88d3120a255c4b088ed038a05540fc84db16090ea6613861706ce32642298541007614d428582b90c861e0c1fd87d1090e035c1b4800112aa24bc46988ed120a255c1d481f30e711f461fd84530572190c3388acb0d1600042278a2915d603041cd839d089230b23c1cc270c2e326422985410a6a142c23c84870ce2114c2a085350572142c30b8c27193211e42438a0315021aac45083e306ce190c38e82a70f561cf44c2873f8dfe259239ec73d143a1bfc2d5473d8ee626e424286ff16151c761df83c513ae045c69a839c890f240c46889471232179c3b989b9158e2a0435486ab166111e630d861706d224bc46988b7120a2a8c4ab431792060da448242bb92a20da44b0401994222e943d1400188a614d428582b90c860064450800111e2235c484897112f6) (ReplayFast.packedGroup 6 0x1a860e0805d067e283234ec6c30d421a745d246c3925203b400f88468d43110436586cf124e1624350892b0c9a1b0a367c643088d1b0e00f8847088e24a2222c4470d8611142e385890c46187c2b4880717e205dc12e46c38b8e16245df89cb0c46187c6f78bf104b91ade2358aee8d431a84712469d803e1a7234fcc291751178e58f8d1d0dfa000449245978c4218b404885a309ba0a742cb45c18c421c0a2dec0df047109462de89810b22263c60885948473072c38d87170e6e094411c45bd931e146446f45958b2a24ea2cbc18b0115165629688de8b27070419e846915d51646035898e8b1f205c1f184828b031aa4633455d811e18ca0c7c4a3031d145e42f8b6889b719044cd43ed8c820fb20c7c667031d13660008b5c839312a40e441a58cb2069226ac52909b50abe33482ae894f072c60d44898002160222fc4a90b79112633486c2859f19a4167442781d608b20ecc37503b10de62208a9a81eb0ddc5f1408f86ee03d202ac08f00a90396072805481d703ac02a408981120152045c08b00a903c6078805480ff01fc02a40f586f2015203dc07b00a901ce03980548023004407a400f801e03d2056c00f0159104e32c86ce880f163c2c382870825100e0488443054209e21f3c95f12da11444a740f981f227ca1d3c01511810a1e2c782870b0e1a0a1d2cec1133100b64d488e4800719b40018e9500590a1e143858f0b0e3182143c66d050e2e742c88587102e110c1f98ed5042e049c20143998e12252a1c4c91d120e22e4743894287071ac433682b704b6096440d42b78d6219b40bf86e30bba2cb2143c863173907ee1ea8e8681db07ec4398928810f2e7407486b70b2603b44f9855d010e109c504838300a9021e5ce80e90d6e351c5a28087001103b625a8ce319e1021e25a801f01da16446858cb280c30f9c15b4015802a256c00f899300c21bcc4c84061873200564f388f707f6191c00a806112d216541fd86470d061a1c033c6271499018600a89e711ee0fec32386ff1d0100561d2899300ce018432380870a8a136426a80151402318200ac067053a0a8c33688dd080e243c4f388f7038a0fec043893900c225fc1d389910c7e00541c48d2f050e261c254844906ca10e44a5846b077d10e615883690871112646e866d121e191c49c897f08de112435a8925080a0a9c6e88aeb129511263368e2707190a1e35887db04fe2ddc5968009024a350a00ac66d11ba191c1fd868b080e019c48789e711ee0714043893900c225fc20180c3018e049c503839b009a252c1b383790562005421c898702f60a1c317827f179110e633484a905fa3a2a201c499093e11bc0e043a788821aa45e143a593ce23dc487808700c21b44341850b12fe23742a28b6513f6261a0ecc09108720e6a033c3fb074a2644043803b0bc6191c0308067074e0244347868b0a8a18a42d184e480cf0e944c888dd13ce23dc48783fb0c8e021c49c806112fe07643b787730ec626e4033860b1a360a9c6e8894b0ce20dcc1f280c10789076648788dd03e625fc0aa81c50cd2191c70c8b050d5e005c4508eae80cf0e944c889e711ee243c46e81f3038a0fec3238067073a020c0eb81d91bd6051c49289750d5e2282033c3fb074a264468689e7121e021c030897f0a2e178c32383670c560ddc44c80150806019c626440386ee18bc22489cd0b2e2f240bd828706190e9603085e313ce23dc1fd86470d7e18fc14083a50806020c1ce8c4d0c620d9c1bb8429002a090c22f87eb16061b0222fc90f12fe23740aa81c50cd226cc39d8e19191e12a41228b6f130d100e1d286bf0502279c47b863f121e23740f981c500c225fc33483fb0c8e100c1ce8c4d06ce090c0eb8e1f0ec234bc39d84a9178e261a201c9e711ee18fc48788dd03e601844bf8155010e145c0e2866907f6191c6e1866d0d16030412181d70ece1d844dc89b31c32323c35a82450dc616bc27882a71ba2285c4a543a787ca31fa1d2c9e711ee243c030897f11ba021c28b83fb127225d42a281f30c8e1a1c5d8862b12960ac439c428193221a64693801f12b509be6048721190e159a109c1c5094607cc289803081af05540f98513143d02a606e872c810f100c46e80d7121e084c04380a912ea01844bf851309460914336826f14c22a9447b85af0fed02a6109866d179d021e04388dd00c225fc487815503f2278c4f388f70c7e090c0e28c8f0ede1d8c56a80a903ad084e6e1808681af035c4c9866d13c6100c0308a61179e397206bcdf1010f021c4c8864301ae252c46e820503a619c44f1840300c225fc3458687179e243c28589751cba07140aa86410946051c6998bbd051e084c44c83670eda0f943dc80c114e6134a109c1cd1321035e4c8808701ae25d432081d313c601844bf890f11ba2ef472e851312b60da40e6898711322d943368992839b1abc321803281af20c45e740678122080a030c0d7132627a4033894b11362194412890f1a961a7c4ba845f03de085446e88f7038a19040a386f31322190c5e689390076148c4e28401050224943508deb102601843b387610f661fd44d98779094e084c0e68ab1049a087c04c80a3074e0e9438d815102d60f64369899b0e6e16bc2e084a11a76261a140c6af050101864128865113627a44c9890f11ee19040a386f31322252c40987670ec2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x252404b894a8ebf2dac1f980410cda1a2c59483c108d60dcc4438ebf0f56210a3a5c3f30c8e23ac020846b160e05ca098ccc307e604c43238041144e05ca098c2610ece19ac336874b0c421b842378cf30a1614d429c81308e9719ac00e81f302ae10ec03283f3003e2ca4020850b0d2e06ec1b483ed030209de2528709130d098600e81f302ae01941f9866d0e421b9c2c086e300be11ac3108b290d1601045b5850b03de05cc0f8866b026107c64a7894b1ae22522098c01f00ca055c00e81f303761a5c21d83f306d204c41f683a70e1206020ddc95f12b635c44ac41739c4223ea098c0a10d2e0fb40c084a5105e24dc3b4803507aa046a032c66d0fea019426588310ba6396a032c6470a8e07cc13087f5000225e47068ced11e224240f8896f003e255434e881910b2223c1f9866d091a31dc02080b312e2235c3348ea50ede1dc43f687630ef61e9c3c08cd5000a30e45fa81310cb6036c06e80df085a1c5c38d86c10e961d7c2bf806502e606ec13b469d88761a9c1c1869c8feb1fd43b3897884c31d9c4bc82610feb1c244ba42618cda0fcc32488d71212279445d804117ca25c4499826d04c2251239ac66b0e69033e067894a8413082445681ff11c91f660aa87fc89971ad44e984ca8b8b1f64265cb2d02fd007635a85c51d862cb200bc909121a005c21d803d0fea00743858906803b232c252863d115e210443f85eb091a122448586f3122a007c3368d17120a240413089031b8e11e40a987a30f5e1fb426585850522007435a89d310622cb42e9871d8e3a05fa00ec63d108221fc35f81f3164a0744360842f0039054e01a815284c3191c1f98b291a2e12240018a0b08d62aac6bd82c317ee0984084865f0bea12720a9c7b902a51fde1f9868e8feb24242858647119614a4289890117fe27da00bc0171a2e04363798914802f242448684a50c7a0fec323843b007a24043fa8215119623942948a851892090c0f987f10e161bcc36088b1120e2ba47408017085220c44e9810d0ba608423faccc714c619b44f386f315d100f635f88170d7e1c144de803d0fea345c42b479586d2116c04f83ae807b1afc01e87051379192e1938cb6834313bc0d084ea807b00f43fb83e30c961e5435f8b1b007a1fdc33885791422215c3798b0f000607cc202870b054e218c40347db80360592001c9d30d6a1b14001472d80920d741938c46807b1afc01e8aff0d7e007c40b403d8d7e2c6c2bc82b10cce10ec3ca8a1106d2219c403864b1a3609b43dc872d007a1bcc31e8b0f0f4619b40e282d50fb5219e35f8b1b0af20ac43ca8a11079a219c3ce89b91a36192a046c47d0119239e6978a9a8af31e542bc48cd8cb20da41e98c6e91830f7c4d58aee9163191c1fd804090e7085c57e479590e61e5244cc66f0d6a171419f8ae690e7215c35f8705091226f2418c6b516422cb4370481b855a029411c46638cc62cf218ac3151472140a2bcc9710af225f23cac70b100d00f633d864b0d7e26f44b888571636055401e86f31a2e2c3a01ec6bf137a20c41fd8971111e206442c89730f2a1d8c40d81ef12120854706864b1aae1f6c4b78cd503ae1bcc010813d01062c3c00b8367003e2bfc1b48bb30c8e251401e8e81073a0e6c07b8327185a1134431c46b15d520c64b886bf0cd22c6a3cac9710d7e26f440d89090cd21ee43b789711422242410a872f0f2a3a943ed85af164e07cc5a78c8e90371afc4de86bf14c619b440bc6f3161d201e4b1857912cd1fde4a4857912891fd649b857912651f6e75388f08e5b22fc2bc88ba8e432cb437340118022043c007401180fa043c00842db891e0e5c16d8e1a8bc70d145cc44898c8e0fcc02041f38bc6122432381f30cde085c3908001124a1a2c1f9871312391c8632381f312523b24379870b124a24ac48e853507e62ca22f1c3fb0c8e07cc0208ecb0bc61c844958c7d123912260f9872d16963b2c0f9872d169624943b3848882f737fc69786bd02f637ea3e4cad700a91c0e147870306ee0a940248dbe8e0700d4206839b188e020c1a88bb70171164e1f983731936103462384e18642164a243c64712350b562008a6082a7054c16a42cf8c8a14ec34341f9854239cc27041f3859e249446688ff03f207cc490851902aa1c0c375891713ce22c401a826d157a24643a989eb1c26248c2438eca83e70b3c49281f309131bf449541f38cda233447f88e703e62c6449082cf124a146438186eb122e122448c82b10f92248c25485b116123b2c1228c7d09b11f264fd8eca89130b3c49287030e263b2c244891c8f130f8c73442cf91fe23343818645124214ec3c48d1716522ec43e4891707f6246447382cf11611f26381853b1242233447f8bb10dd6246448b89e704da22c23c4c00112521bcc495476d896e01523b3c6a9137d1ce6503839c8e071c0c1f9872c8e071c0c47f42d587aa0ac41b486670f121e641d889f5013e0b52381c7030e5b2474390c72100021c2c49447218e262492381c7030e4231f476547218e0619b4323868b03de233448f89210002345c49489170e42279c4738b1907ba135440284490af2091415b89228e431c0c68b8921119a19b4323868b03de247c28988b1122e00d4490815504da24641b9846b14162bbc5558099054e0d946a4839d0ea61d04041816704ea02d2381c5e31255) (ReplayFast.packedGroup 6 0x128c034416380c200fc2d7806507e619b415b86e50c421ad43548b290d162f945c781f30a1607bc50881311226260c470806986fe179a031c1b704c5018601f83f30cda11ac614868b00d2018c02e835900c207ec43d406380d211ac34f83f300c62ce4529817f1be634fa031cc2900d21a7c29c83f3007e018c336868b08d605cc00481630c5e051416f849d03f7030c60341739bca045415b406987e600fc34f806308d601a42f085df0782290c004406987e600fc34f854500c711ac2ea85d30bea002424e810b02122ce459f403f87e619b413080630c92279401f806908d61b9c3708c65028a04845558b39169636d2034c1730ece244c0348017039f1c24487406980ca05cc1f980630ece244c31e801f120a1a74481864913ca22bc01f890107aa19b44658035062e21044048b290a1609840f9848d02ae1ac42a28dc712161b842f584a30562113c55f83ab0f7a07440e787990f3a1ebc3c6858515320b5c38b83330f2601a20b9c17303f609363b3894e83f7018c32489e502e606ec336826103e60fcc01f806516521a2c00f81ef026605245a58121089e1d9c49e81fb118906ee00f8767129e0da44af417387e619b41308063007e19244f2806516521a2c00f81ef026605245a58121089e055c0f9839902e60da4384895a82e718f421d81730e120e9a0b9c24703961cd474384a507aa24da0a4c1f30396007c2a28dc712ae24d44a388bd00020da46fa83d513061dbc743863d05720062099c1f30396142c27484a30a8a00041238e0b0c7a211c09988d3115623440a0c3690e6904ce11d88470c7a091c33484a309d2072c0aa8c8b0fb21dbc3b984790f5e1dec3ac8941125a221442688b50b0a08841b78371006a036c3ed403f80c619b41f986490d1607bc59489e504c207cc0328be50a7204cc098803f056e16044c188e11322244c1238140807f19b413083f300c61924594868b17ca14e44f2813300ca07bc098803f0ece244a01fc66d04c20fcc031864916521a2c5f2853913ca04cc03281ef026200fc09bc767130500fe336826107e619244f28b290d1607bc5f28539026604c401f8767132100fe336826103e6072c1f986491652142c3458be50a7227940998dc703de04c409b8b2d035e1b5c0d98de9048a00fc00f814902e6055464587731372134c15381bb05d621ac13f857103e3078c26180548377123c17183970c6204ec04741a18c92111a0b9c649006623820a4c1410ece23820a0c1f30396322c3b989b91c261d9c4c541378cda2c1c370898311c2264448986b11d5205544c586910ee504ce336826107e611ac69f86e718ca051459c82df022a301a098c01f03e6371c423863d07321c244ad890f11ba25fc1b484a30fb1018e32381310cda09840f98065026e018c47989350266251c2358b070dc2260c358857914222a1446c4133803e04c4031895706d2242c335866d04c207cc479823519020194320869d1126207442e813707e61a2c59482930a8a085c46c841f0002136c3be89830942284461c86b114ae05ac2278569026617ec2c5842918a9018e03284a3026e19b41f9868b03de09840f9801f00c623b447288e90d3a19a40a0800119da232420287d9054e0ac41b386b711d5050609b88e911ca007c47681310cda09840f983f31d6222b4090844f08d623ac1b481fa82431b9c6f4878280c7019409b866d07e61a2c0f78b29052604c413081f3003e151410b80010242018c23583730cbe283c52b82450132190411a81410ede3aa401e882b1cc6232a0a0c763003219a427c4121803e19b413081f302820fcc34581ef06ce0da4090846b141e2bbc55580c106ca0e720a0c92f120a234c26a85e6824324b441d890309aa2342031c4a30a8a000470588471b8e190428581f3107e1d3439887a30e7619fc3be87b30eb226e43b7876105622f7c4ff858500c632842a5812110a606840a08149048e09345fa80db0cb61c64148833704f504de51383f316521504336868b03de142c149813104c2019400f8ced026e1ac4370846b042e00540b981bb11b2238446988d10686128c423836905b106ee336826103e606ec384882b130506ee15b866d0d621b8459681af08d6371c13081f3003e15cc2c1856912be260c4a7891309421a741b487d8826f33b41f98b290a8219b434581ef0a160a4c098826103e6019421d8a110d2e06ec0f8813702e507c646c88cb11ba236c46886690b6211ac3f386e718ca02641228aef054e350209bc261028e07c4266846b0f6a1b9c3708c650ed6091459c8aef03aa048404c82a7026e0c144c58d41122506ee21d83f316521504336868b03de142c0f98065003e1a5c5088ced02e6103c1b481bb11a5103e20782d912fa260c6b888d885b3199c39d87ad099a1c2416c440f91ba278c095897e852719b458c82618d6a2a943708259165904c600e8b1907e604c43238041003a07cc0ab890d08ca243a098c0650262191c464815707e62ca446d84a5008223742ba801f11a620e443b880316d6233c285801d03e610ec320875f11a219ac1b4873b0e9e310c3d6878f051e0a4414984cd113a050432d8261048a1c843738d63089e103c1cb42618cd618743bf8bf4826300740f9815700ca0fcc33682610262296c3a587690c42190c61486e119f207c23b4c01d03e6055c1f980410ebe)) (q (ReplayFast.packedGroup 6 0x2c42208a5b12a20aec59783ed17b2279c46389bf07aa02843178703072d057637f815c8047008c630417b9b5a26120b9c9350b6224da0b1c1631a8e108421283450011058e07789b482af051427b41498242078a0a2c6bf0d06001470f4137854214fc1fb82f105da0cf40fc413389ca048625c876c81a3195406881e282170a7427240d1939a112c2d18655072a139470b876c805b00b447c80d1024223ec01688f918fa042a098c675110e1b8c12c808c824300b438288f882372cb474a800882171c4447741018e1e23da068c6f911f900b610b802d0c8e03440028d831911034647e86470dfa2bf447b402d9192239447981550cd200e410b88ad19860404478851301a20fdc52c866d0ce223f401688eb01421bfc0f588ef0ee626e42698aaf054e034c5ed40d191ca232410b88f30c8e0344456410191e6191c456852101a323a413688eb0ce22862067c9bb0891030e37988fa816319c41f4868b016200dc10b40b186e600dc1f48671000a2ec42c9843f1a5e11042a2807f185a13d415e84fb073a015431987cd02f501fe1b983e90ce205141e2846d00c334d45fb82a5073900fe64d85b9183900de1f4867100461a2c1f48671183e1104063849f09c2326a00ec3e90ce200143498d2908c20072011c0050d05005e1f48671002e1a1a00ec43106f5005e298867107d20dcc345801707860f146d9846906ca007401180c707c9008e002849f08821a0a00ec1c1064a2b8a00bc67107d21a2c0608005183e1a0a002c66d07e6005c32282cf16521a2c29f801d000a0dcc50780c30045001600b8645003a0fcc33682cf002a2ca429f89fd007e001401b80610e1231f44c1406586a616d415682f708ae0ce2030c4a918fa1c246e240378cda005c3d483f3059e007400a89fd006e1c244c14037802e1ea41f9866d059e007400a82d5006e1c2447d4037802e1ea4002803f0c8a00741f989fd1b8e018421d866d059e0054594853f0a16007c01b88cf11a6238446582b106d218fc1aa4037800a12a41f9866d002e0b3c4fe806104c237942d787a90d6a00fc322801d1b8e0054594853f00761a2c0f7850b003e06f4384893d1b26244c4af82b10f7e1f043dd81c502aa0da458487850e4a1ddc3e58245157a07a43728099165a11bc58b83d903620b1c16885ed0ae600dc21f84910fae0c440688c9f1726022a01bc0f50466003c03d807f0735001601f80170c8a00741f989fd00c219b4167801505aa2ca429f850b003e256446d897d11ea00143d48709131500164868155038a24dc1588821112e218421d81f30abe08d42f384050ede1dcc30584ab095a1d8c3bd89b9000a2db410f8037055e02c406e819c807f018401f894880c3005c322866d07e62ca429f82cf07060adc3588287096a0e346f781fa807f005c322801d120619b41f988d113fa251c34582cf002a07bc3848e13129e1f043d487771075008e2358aef1d76350a00ec01707e61914594853f0cda0b3c00e8383056e1ac414384b51bd237bc5968782803b005c1f98645165214fc4fe866d059e007423580230242379439e402387e634f200ec66d07e6005c3228b290a7e27f4167801f003a251c4ab897f06d239a43d287091d1d007600b83f30c8a2ca429f866d059e007c00e88dd11a2233c46988db1156269c15883690f7e1e1451588ca803b005c1f9866d059e00744a587090499007600b83f30c8a2ca429f866d059e007449c87090ece24f200ec01d002e0fcc3228b290a7e142c4fe866d059e007c01181f304c21ea423c85af1d1e292c38487bf0f0a033a011c2b1003a005c1f98645165214fc4fe866d059e10140e781bb00461e94747402387e6005c3368e68803b005c1f98645165214fc011801d07e6005c4fe8136803b19b41f980170c8a2ca429f89fd059e0074011c4a9121a24dc46d894904da22fa00ec70912fd005e1f9866d00ca00fc2d780610262058c32489e50d16005c0ab801d169617842ef843b03e6070c59687830dca18bc35486970b4e046c13b81010266012c08581c10045046e01f80170bc22cb433681630c92279409883f30bbe2d2c3c186e50d5200740f9868b03de018449e81bb11c2253c48988c5006a19ac1ea80a11bea046c3ba410b8216073a099c04d1a5e12541908396821718f40e5810b04761b02085c1ef0fe21fcc3b887c7032e05ac2aa855f1c11005e0b1866d07e6192434581ef165227940988061007e019400f8545000217542e985c70bea2cb40048a11093a042c2658e0b002e04cc0a44163807e0fcc33681630c421b5459481730baa174c2fa8009093a049463b417384c60fcc0b1862102e5098e33683f302c61884345803f0daa04c42e685e10bbe350c0048125042d058e098803f07e6058c2e685e10bbe17140fdcb2d03f600220b1c64702c507ee02e873e82c700fc1f98b2902c605fc0db81fb0ba617d475c800883f70fcc0b9cb29026215120b1c3f3165204c401f8b2d0baa1512098c17303e619b41f986470d1607bc594850b007e058c59685e10baa01842d7806502621d9c0344173807e058c59681b10daa0ba20b1c647144e0fcc5c7866d17ca1a2c0b1803f02e631e412d835910f60d2c60380cd05aa0054175828f0e1237520b9c66d07e61a2c0f78b290a162e3c5f2803f00c216bc03281f3026201a6489898311c2) (ReplayFast.packedGroup 6 0x18bc68b8647073e0b4429a856d1c360cf402f819485a31afc15b80050526071c31f823f0ec619b421482ad16e2038c1638b54859b1afc15b80050526071c31f823f0ec619b421482ad16e2038c5aa85cd058d0ab632383e314620ab434542c785260abc3b1863f038e074c2a58e4b06d2199c01042b9856e0014336821d13920c4c37140e388520adc33680050c8e0abc3bd86b10572051468b8a570b8e162c3718245023230e40b580e31936120c1a285710c62130426182bb80a60e7a15cc429056e0abc3bd82b902890ace35882b30dc10ae6358866d000a345c52b85c70dc6091408c8c3902d615ac0c3834519362fb215bc6f3007d0ace3718245023230e4241816b068a15aa149c6f305250abe37982af007e19b40e983fb0c8a051410b8bca855f19143798e810a760512156c1ef09cd0a7e382889f05371bcc45380050e16222a14bc8a7000a222a0a7c171029d0a4e00f803e84ef00fc4cb427181a2064c36542678c9e2e1a131c6bb086203bc2338a8284c3022c1ce425f8c8e2d0201fc03f04871f840e0c001138903060608a06837b1a342cd821681af045c69a8c1880c30dcc1f186470ce235ec1e2811700c1033610987b8807f238c066893f02f6264c00089990c8e12241f989850a3e035c48a89e702aa231c01a81bd03fe19c41b9801d059e10344bd89af0946070403f82a7007e121420284290f721f040f982690fda1c9401e816704e21b020e0c35d0381035e066893f11c605ec4c98489130a147c000899911fa172c29d897b028e035c4a882b1122a12143dc876319a9035e47e837302f6264c24489850b9614ec4bd84a311c6051c066893f0a3e0fcc32380011332245412182131a9a1d543dc80d7059a12120dec91512a20f5440781bc849b186c55141bd92a2245405082b102aa28ac51187a10c321ddc0de417b8bd605ec38486cf1331070621f8c46833b044400741918ad215bc1a3830c819b032c002817b0d9e2e0a033c0670d05032e0ce83fd0a821a3c1af864717ca18ac066839d01960aca066c64717ca189c31586290a822ec4244819d07fa1a3c1af8005052e0a7c0e080d3019603345e08d85093a06440fdc05f00b6122a0c8c19510f60c3430285e90be606442b741c1989e017c1a58194833b0d7c2a083fd007212245d88b7282f72e0c4c68993033a25ec2ba8267038223f4033864707e63a04285864108821a2c0b989bf03de05ec0f9862f07160e5c041828f152e1ed43b58ba68383099c1f9806714c20702033c64700cd070613383f3033a040c220864713263b344df862d0c5e0b74206839716d6311c19081c1185a0a9402f8341002631ca0cec26707e62e0c3d489fd06c505ee0f981cb1229057600586bf02ad002e0ae819d000a05ec337800b134a26620fac25b084d06ae00f8bbd133106762d7800b02f606744e28c610cde2c1c2c081190906017c1a481ab0a0612fc0af41db8c421b8c67986e0837b254448a8b2f106d06c61b983e30c8e28c4325839c82f706c40ae817b000a06f20e1c217143506c6005815d132616bc0d88157132105263248148837719241b987d4836319b400286a9160e2fc40d88103071a2ec424141b18b020914002801f11ee2ec408f419d80162ec20aec64704be19bc00586870da20fcc0ae419987e6318209eca2f157902f625e84bf00a9002e09e8023177a002c05e825f0a7236042988643033216cc1d388dd033a02c40b9894b03e611641ea8ac3121d0676208800a8333002c37e898682e7190c3578a4c827b008c5de800b017a097c29885390c860da409e894901623a4209ec00b00462ef405e836904be14e436885310c8616cc4a580b102b902f64ad85b312b1002e00580230b5e06742c080050cda1aa45f88b07017a120c6f48103191a2ef412281bd023f0e9c4ad89690386252a05ec00b004616bc0ce8b070cda1aa4002850b026202340f98199036214fc0b981bb037a2194412889b002a0e9c4c388dd12d2243c42f803507b6047c25485e7080a05543b98775054e1d643a38165017602f404c809d0136020c155812d027a0df447b81db078906ee005819d000a073a0d8c00b033a00140d881bd002906c600581b1033a008c2d78b070d5204c423e866d000a190c28581bb07d600e434582170e6639cc36481cf037a278c46e890f1c3205543b989b909a60a9c14d41cf9c9e25fa0dec7130a5506ee005854482e705cc49c400b804616bc0ce8b070016023435485390a6219b40dd8acb037a2d8c1be864306d506f61dc84f513b506ee01185af033a2c1c00586a9026211f4298866d17e2001432181bb187e07cc002871311aa259c04b8962837719b400a82170b1e1a2a005c5390a62008c2d7819d0b02091433686a917e22c1c0028bbd0a1610ec24181bd001606ec1d3895b12d2252c47b81c3921e07d44e8400b927224bc49b88cf126624b4005890111d20da40e741bb8386279c2858023033a14c400281bb08762ef438981f992a623544b38963120e23bc1b48575039f129433583ec8387008c0ce85af0cda1aa45f88b07089e14c4002848303762ef40de87130612254c45c89070f5a0da41ea8ab6837b19b43548103071906ee002843c836325c44b985b112e906764e28023122a26344c9817b0a622f4425285750a7224fc471866f177a190c285843b07e6))) (q (q (ReplayFast.packedGroup 6 0x21e211ec64710821fdc0f78bc1010600a40128027005620d411e884907aa31d405c861b0f2e1d0211ec4310c8e2f041f9835f144203fc623420b803e090a0bdc6670052009c015850b041621a40bd88590946134c3dc87bf0f5e1e1411e88650002150443688490c7a0974428801f159221c46ff8855079a11541d9425d841621a411e88650a82212401580290a16199c0bd885909a61efc3c2802706d2353c1da885508b2001401f423d805600a4285866702f6216426987bf0f0a082c4348027047a215400288710dde21b45de8260847b142c0bd8859047a20f4251820b10d2097474983d113ce20d212ec36910a2007c37d887082f7082c434850b0cce00a4015853b0a7e2194424817b10aa0f3412e878713d6294427786170e5105ee10588690a76219428586670052009c015800502f616dc27887bf0f0a2fa4130423d8a16199c014802b10b2134c3e0872504790986428836908b20ed212ec849079a2e1211ec8590a1600a40128c0d1071082e285866709d200a4013802b0cf610cc4288369047a0f4c1e7884910aa082c42c84d30f7e1e141da844f04ba0de411c425d8cf613a42a1420b847a0f4c424825d107a14f4105425d847a19541eb8a67106908f6274867b086621441b4850b0052009c0158a230952128c430885913f608e6054886c841718ec432865109d219ec219885106d2142c33388390a92082c150823d07960f3c1eb8855106a100c11c84e50c62090625c84b704c108f633e8abb0e5108e62d1870110d9084629b8673153a29fc31681a905cd081e42386a712bd069e0c2817d01d60384180804c82e3016c572416b92b600044ae41618cde076c6c141238c8e157208dc0050d7e1ad437286e102ae096c2e98bec821319cc071c6b510622c842e9811a810b03940264075810a227c37c88a700ea226c14f8da51145021614d88a30002021206fc4b315e1021644d86fd0e260a5a03ac70f0e261bf414b889e80c719442d4859d0481008601080e31b4d008601086bf01c613da010c2ad003e038c3f6869b047e18fc01085730d8210a4031808506d20b3403a83df0be229f2054c70510d1018e0108705043a071c31f80e3055a1fb411f869b0ae61b040318429003e0a7c3bd886910522574216842f00ea042409186730152016c23887210dc209143588c391bce37044c4817102da037c5d58714824726040b08a7513121e8c2c384a312ed02a600f80e312ba0ab43bd812300be0cb42378a3d0e421ac41228989187205b405441238ce60ab4071821111be048c54e81db06ae275427f808f0dce124c16d412381c61d8c2978977040a20ba084c4a11b821e8a03ac46b0cea221c32f83df14160dcc54d862d0c4229f45778397022a0d6c2fd89d506c9018e214801f0b8e17342e985d50be22cb4004849b092a048c2d4801907be29d2010c2ad003e038c31f81c703a60ae403a85cd0e0a26040b08063082a0082031c5d30baa002459685cd06ce282c1ef8063021202ac24e8b3f06be23020b0ca7512ba0a4c4a6415f90d220a44d140858e0a257203ac2c70c4e18bc310862d0572153415687ed0d3608fc31f821d00ea197c042815f0a5e00f4360842902c205ac6dd825c82d70ab432f816101c61d8c11f863f038e0d6c1ae83bd040e300c0eb416181b20ab20afc2ad0cbe17fc53681a70012036608a8a0a810b0ae43bd82ad00ea197c1228c3902da05c46f3801f01c60a7c11f863f038e1c1420a87c30ef61a6c434882912ba24444c08bab01ba037c32d82390afe117a03ac2c70c4218b415c854d003e038c14f877b0ec61a6c11f863f038e08746e080d900421e8c25784b1010a00644c08075128d021615c80e31b8218fc34d81c701b21e8c25784a5058e189c31786210c5a1534156801f053e1d8c3f6823f03a6057c297803d12ee255442c88191c72235c360842d085e075c11e8429010602141cd83f51175036616386270c5a0ab400f80d902c2057e2fe85ff0a0213fc1ad835f034e0b04009815e82c3038c3b1852f02c20da44a688d11ab625120b0c0e30ec625744698d5b12a90366163862f0c420ae42a682ad003e038c3bd87630fda1a6c11f863f038e087410381d701060b5437382451872379c0b580d902c22a6c1cd83f505a1058631786210c5a10a469786c11096330401e811509ca0a740b08dfb01010b5600f8b2d05aa0e6c2478d011a5d0b561fa83f105a311e4166c70512990b1e15c82ad01c61a6c31f81c7043a1f4416340759216207442e81f703ae137c285853d08ee24d44f787dd14a201d422786e7048a379c4ab845b08ae16f203ac3ab00ea206c1d742c78e0a370400f895d129a0da401087a31302129433982e712ee1b841c68119147213f215cc2ad003e038c15c86b10b8e1f44382895d129a0da4071877b0d3618fc0e38dc112221e8c12384a11ade30e215cc70513110ace35884b50b8e15a2157c27d069d0ab60718ae08153038c4148869053e1dec61c8de702de036c054429393020da401040e38e160adc15787ed047e1a6c31f80e30d8200f42b9866d000a191c3bd89630b0625a42e382b307c634641b98965120e084c46a40e3828a1afc15b80050526071c31f823f0ec619b421482ad16e2038c5aa86470572020c0eb81ef1b060b1a15cc1c70c7e08fc3b182b70cda10a415682cd0572) (ReplayFast.packedGroup 6 0x16c35d818918ad065e4198ca282eb1aec02c80f10849054e3a8818a82770afc15e86210c5a38c402a809502a635a453584e500b613ec5ce813b044e37720afc21b18e1054e3168055072235a408a81191671039e109876e81a709840c540638cda018c12140c38a3e034a033c975000225e2027c04f01cd018e315861f0c52019c061853b02a6018c26f415382a6019c061853b07e63a0a0a9c0c300ce0fcc3158629081a08f2069c2b102aa02841ea81ff1456288c3d0861918d1030e33780670196030c38f866d01a6000401f867102a6019c000866d007e19c455a415388f21bcc74740c38cda019c00083f3007e19c433780cb04ba2ad412f824f01860ac411c866d007e054c37988e082a7128c315861f04263a2a033c66d00cd03565628aae81a719b406a8bbd02a6034c34141538cda090a06ac66d01aa10c412140d5977a10ec338866f0c3e19b401f86570c4e18ac06a87e10d062f046ff83f31ca20a3c6d580cb01de3024397841d089e118c0048153180a1cb42838175037e065c36c857302be1b4c3fd87bb0bca38bc31e8de282bf1bcc52241538de6375203ac07502bd0096012807502a50ae603a802508a508de03a8236855b01d4012845c8557009403a82aa827f01d409f429b804a01d432d4297804a01d41e3401b804a01d400d4293804a1c5a130c0250e35076601280751341062e01280750e6d013e03a8025009d039e03a872a81ab19b41218bbd0c3e19b43138bc11bfe0fcc5f48dab01aa03ec2d4868281ab187c07a818b00f5034e30f8b410c3e0fcc6ff80d303b2032c06a8da881a719c4337861f1bfe10c431580e7189e0fcc31386290072034c40f8c09081a0cc42e48b5e847308e4489866d007e09260008eb681ab19bc06a85c8847319b411c803e847b14ec2d485ce84731afc568419b8a3e292a06ac401007619c400080050b5e303c092823d01aa07bc340819b0002001401f8499093a17c42fc85af049208e212fc6f3127909763798978849f1bcc4c1424999c234ba11cc61f03e62f5439786f300d1066e33c803f0cae189c30f844f08ce04640898d29045a09240f986d30ff61d943b887bb1076066c11c828717a908e676f8a051d490356092840101aa08e4347423d824a100410a8e6101aa08e62fa8117093901be3008dbb00dd01a6034897882f705ec4c042079a5e3072100c3a712962cdc4b441f7947e24c20dcc9070e261c2c4878001122505ee49388df19ce2442054c9650e222602015c70b11aa258c4b38cbd12c900a62b88345063d009e10386c2804b009443482b9004a08e4012886918fa0972012c025109200a4243885c804b009401386fd10e1009e01282cb02f62134013802b003e0014428885506d20b341e683ad0f3a1e340548b84804b191c0bd884d005221740128027005621942448855079a06e4438801f1b06214445881ef06d20b3441a83ad0f421d245d741b98052217443284890dfe21520bdc02910ba302c0bd864707c6010443280b10e2621520bdc02910ba059e2988bb0815314b441c4029847a02a40bd884d0052142c5d8402982f621340548671005200ac0dc84a10952128c4308859050e19140b384f10b5e07b443885b7168221920f6c6b10dc6221c6f7808c837332840b3c7c10eee1c940bd884d015200a4012802702ce20f441c81b9108207a40f581cb03e62af41278865000621c20dcc17b109a02a45658835041e20e20b3c7c10eee02a40bd884d15be07bc3ae40a990d20ae443481b902f621340b388710cea19640148027005611ac0718841108a091c20980a90ee621b44dc86a915e611142d78861095213ca0dcc70f10c9059e130829b108207dc14981ed0cb200a4012802b0eb226e43f784d309e2218442c85af0b0e18040dc88390402059a0fbc65900520094015835106be212428d81f70f1a26e416987ef09a613bc147886110b212846e641f7908207b632c8029004e1dcc0f688450dda21b464a864f1a0e07dc3ae423d8cd221020bdc25f047a21c40bd88390a32147c4328d171091097e14b817a847b05ec14b802b005208f442883690cce009c22c83b50f3a26e43f7886104be13cc25186f30582216212fc02b005208f442883690cce009c22c83b50f3a26e43f7886102f616dc432825f10b2144c41c417b847a21441b4817b0cce00a4012802700560ab443482c710da0b341da87990f3a1e7c3c689b909a613bc2788859094212a42d7864510c20a1c26e828f05a221c42db88650de221542fe835106be0b4c42442d18d32001435888550ace10ac6c842cd88b2114401f800510a90b1e1568869047a21441b4817b0cce00a4013802b0002190c43282cd10c212a41638ada859b0ab44348643047a21441b4817b0cce00a4013802b13f6216425184d3058f288c3df83cb0f0a1a1c1da866d08b221c2160c9fb10d90ab615682b98e222152156c23d10a20da43338029004e00ac156887108b21bb437a83b510da21943ce864d08822efc4dc87ef10c10ab63828c7d10d90a7e3268d6685371bdc42a429790d20a4e28e883884bb1be4438423d847a21a400f887104ba098637a886484bb097464c886c84bb08f4434801f0dda21c211ec01f10e205ec333820b047a219455686ef10d908f63238bc1010610c41ba80010fee21b40f78841047a318c41e875d142a)) (q (ReplayFast.packedGroup 6 0x260a0f8c4c103e1068e03b80b90c6a0fec0d18201042a222463042278e26005210ac0b900ee068c1218201800a0b3c34141f780c62d620d5c08b096e2b8a0d1c9e719d905c6198801480ef01dc31a8032819f033c709409d925e11444984077813a02e41318171060a1afc000807682e302e4021800104c605740358607020607cc5cf87130c16181c4bf890f11ba0dfc70a415f862e1bec1824137871a04d6031800509b2000416d8cab17e1027631a809d0d8d02e66918dfd0c6a1b1c0cb8d231c8e37f431a809d9842168a04dc03502aa07fc035860f0c16181c6658165013a026c3aa875313d626cc68d8ac70346154409a82aa80ab348c6fe40438172010c02a824f1bf902e602a8197008637f4723844b0b460c4203bc713062d015602a8531008633b429a86350d92355c18b8ced08821c4c182404380ee0154534804307e614d429c80b90206318205cc3e307e631845dd826703ed01de03b8a690cee0dcc31a8633017a2a7a03bca6900ee010c1c38635153d01de31a8227017a18cc03b8251026d01de0cb894d14d2230c02180550db614cc49d88df02e224440af81ff014200d41e5806b032e0bcc307860d0c0e020c1c780b918ea1d143a0814d0f1a29441388ab90552113c03b82ba82bf1b6c534815e82e30b7c021ca69008605c203bc1970c1e183430381ff014202e463a874102a2294455c8795081601dc03a404380c618d434580550a6a14e40318635042a06ac0818bbb04ce07dc1b9804283ef07cc03189bf032e183416881f704860e3416d810505d608dc4b483db040108de0fb806b0c1e183430386090fd21c4c46a8953027a20544a18b81092e0bd417b815107aa3a1c3b781d908161dec11b822085d722e416ac713074d0b461758906835701540adc5350045015631a81ab02b6015434341998c6a0a6202ac15b05a201541fd83e307e60fdc1e5819905aa2e34199c01f0a2d0af61c282bc86631bf401f432f92da18fc477432592be18fc476431391c218fc4644309932218fc47b42d182b606ac168830906250c5e47b864100cd0c4e31a8c22862318d436343098356056c31a8a5e85a30b440d586350087010c319420180020802182c9630c8223ba168c1ab02b60b441fd863518460b7c16842018e2608040b5413d90be25a4498865d1172235401a813c85d71c4c48742d183560b340ad405582b606ac31a82d100aa0ba61c2868685a312cc168415b832e348c7238dfd02b6263c37e899718fa1c4c4b54055896606ac16e4043897e12f402a804285bf18d41c381e28357018c0d58137032e018c33989970c6a1bfc3e7896b0b32320a09bc19700c6391c3398137132d0aee20e895c84a303440c98a6e835718d46fe86db1946299c031821a826f1f3c5ee847280d701ac12881ab032e04dc2cc898f05760a842ca42bb80d606ac12885a308960aec28582d18c6a138a15dc6350c6212dc25c84d70575094609b81ab032e0944168862d15010b46035850b05a104de03581ab0a1604dc068819314de18b42e742dd8c6a18ca16dc06309060024674817e859723dc1c9811e826f06ac2858063134a000403582cb007204dc751821707dd0b2e0d5850b00c60fec766406b8356142c0cb863500d6391c031800113ee148a035c1ab032e0b2c03589971b4a1642035c1ab032e0b2c035898f0da20b6c4d8831a85b718d411c42d985b2149441142d991ba144c4bf42cb8a16018c766800107ee148a0d5c1ab0596055c36d82d50e5e032e0658d1704850b5631e84891d190b2e16581ab1a463802167c06307e60b3a165c2cb07e60fdc0d5863f02ae1c2c47788d50b360b06160893085a318d426f42cd8c6a1a1a165c6350a160a62163c93111aa14b44b442c18a3e25920dfc1bf047906ae28581970c6a265403181ab0d0d0a6603186868357065c4ca81ab13060fdc49e851f11c106ae0cb8995035625e414c83f7127a14a4470429999da142c31a89f105322d2c16541ab832e265416088fb0966018c285863511c20b1c1fb83f307c624f4282852d132206ac5ca85cd171906ae1fd88c507c60fcc1e582a70296253c4b68913167611540d583e6858f018c16782c685972ca45c642c791c212cc2858635132214b4516893c8583142c2cd899111c214b449e82bf87ee0afa0d1c60f0c16181c0d1815909d909c619a832f05ad066e0cd87b717f5084e3b7840b06d9065e10986370c7225e433d8dfd032e084c33d8270857f0a8431a82bd073a048453842bd8c6a220a138c2271bf9097e31a863109c904ce0c981328427220412f863b11de1104365863b0426097c4778c7d11fa166437a88f684c71104127425f842609c413185990c76097a131c21304e218ec13186f711f9098e31a8a0084bf1c3447b42138c72084c220871112c509766d2831a849f18d43644239901a167a109c6390cf6084c72486a90e1e2a044ba4213842608e431c8d21012a167c37a897484733484113c63503c5084e31c89ad0d521be44bd41339abe034431a8133073d06fe31a880c8313253c1ef896c82e31954692402f837e05c407786bb042610dc5de8a79005e06242d089ac8427007c13187e0837f05c41ba86bb0b5a0c2c5fc8d5102fa315a0b8c0ef0d76007c10981bf0d4a05f40b841bf823206fa109c3750d7601745a286cc837f03bc73641898026) (ReplayFast.packedGroup 6 0x1b4c2dd898100da024c43a8e470a5e165a036c197005a263c2a680030da2087435e88df0b7626042e185af0882257417a82f7091a189c316806b0c1a230c107809b129a02c449d81df006a01b43318297054e1e443598509028625dc0a584c902c902c654d853706be07ec0ca409b832e00b446189810882000c313862f0c5a01ac179863507be307c4db8397010624ec1478035013602641e18dbd08da0a9c6898c1305a5026e1078b97016a09d408e8153025d0256220844f08b225341ef8c1f017e2ce203cc197005a20a430786090442087c06d80dd02de05b415c4073805a065c31a8235136208e447c4043805a273c001402d800600b402186a904860fdc31380370d5200fc03989e70c5e18d422089a500f20b8c1cb407988821034623407380021afc37e8316808700b402185410045010e0018627005a0fdc16640378c5a14fc538402d800600dc01f86a90046000c01b803f0d5200b467686270c6a222429d82e0805b010c1fd83cb000600dc01f86a9000a007c01685171c8600dc01f8005008606e40168037007e001400186b503e60fec354801f0796145c307860d0c1208ec123870b12a62e0410983888087000c01b803f0d6a1aa4002801f005a18d44f380431112008a021c0d7016e066c1e685170c7a2dfc23d40378da201cc0e08037008501ce021800300e600de4f3803680e70fec313862f0c6a0004220838b072e298c0638daf1849010e01680730006189c02180010dfa252a039c079005a000c31386350c0e182404a80b1017201cc00086ab0d5e026c0ae81f3126224bc12a83f308b21a2c36981ef0ff61dc425340b9805a000c31386ad008502c604a8079005a22cc45c809b03320b3c37e83a68137000c31386350c0e182400086ab0d5a1abc0ae81f304aa026c3ff88b9117e22dc1f982f705f2116434586d303de1fec3b88b97162a029405188ab029a0544069409b80061ab40cb860f0c1a0f5454486fd08b205aa04ac079120e092410080b880f301e404a86f11225025600086fb121d01e6246807900e60004599407980f201cc1e6845500061834303860900021aac357815d03e6095436987fb0f362ae437d83a680f312340168e6680ef1c4c4a54073805a000c31380438de618d4306804307e61a1c01185351d1d010e3688242806f33b43688037059e090a01bc6d10d0500b6035860b07c600b401b809501620c4c184814919da01dc10480d1026601e45038237053a026469a80ad00e6057c0f98bb117d6010c01f84c5172e1bbc72c837e80870c9467683e300060014358832f13da010c38380f705ea0be441688fb13060ab404d415f81a20c4c001806b0d6a1aec35c803f064a010c17b82f902be1dcc4dc8e2f174618fc479415f8c1e181c12b819f03d207640aa814d103a0a4a099cced042e2cd2068c9130c7e2392058c095006e00b400186270c6a1afc35481c3007e034429880b102bd03460018627006e02540e1802d0f12151204ac037000602540de80d1032604cc51885c10a62068a0dec02d0045068e51b8a06833724f431e89328333094446240d792da18f44b14095805a000c04a86a90045025631a802d0162271201bc9e7005a18d401b8003012a1aa412140959c2218fc644402d8c6a00b400089e719da0f8c44482cf0fc100b600083e30006217c0168095054e035c29a819881af06fc05c800300d6183c3058607042a055427787c10eee079406b86b5007e1bcc1d240d79d5218f42a3409587c6189c3178635078a018406b8aea805b00041f180030c5a18d40de802d047a02547198a308293231431f88ac80ef24f431f88e88087262c31f88f4800701dc00180430173242431e89128087000c03b80b91226010c047863f02922392021c0030086068c13880b900ee244c31f88e51196240448588af00c601ac306865306ea0dcc482890305620f540cd890d039200fc12f8005121e2704483425f8c6a14ec15e8888833709c40018901034622bc03b89130c7e239405c80630ca60dcc48183d50086242c15884b9119601ac179860b050e159c12f85af051e066a138c00300ee244c05c80030c7a242431f81f511c9098e15082ed05e20cf41648a70846f277c50341f58a7e0afa001c0b9000601dc0114003800601dc05c81bf059e23840f8c70b11a906fe470863d11ad05260318148800701dc05c802303e2068c42d80770172010c03581bf03ea345c10a815510b6183c3068607046e1f043bb85e703d207cc00180b71d1e0284128c63d117508de10a8155005a018c306860b0c0e2b1c27785af054e27243718119000e3a3c31e8e9c800f018c1b983e3078a34d400341f5842a0554307860b007e275c1bf8b04837f010c05c8077034600b403181bf06e605260a482dc837f02e40218077034600b429d82bf059e01ac3068e8f037e12dc25c8243046e274c12785d303ea2fb2127c9c906c20cfc0ca423790b6018c307860b03e60e341238bed1916016c3b98361137216bc5638ac0837f02e40218077034606fc016c0630c1a33b410b802d0a76204450d863f1d1d07c605c8635046e2d0411b81a310b601dc05c804300d60bcc307860b19da0854127877313722b1c2d781f10b1602540038cec83e318d40f88566849f055403185e708922c140f98245083600fa11bc077004602e210ac9710c7a)))) (q (q (q (ReplayFast.packedGroup 6 0x25c428c88d681f703ec07e8a30823b10ec4b18965128614340fc411b83e6249a086ca950011042e2c384b50ad2094c2b38cff19f5037626188a480ff0f8403f405580aa257406e871112a503de3268032817f02fc64a40e79b3234ba04ac35f0129037602a895d01ba01544ae870518fa257a06ec6f912c1036e652819081ab06dc08c834d001102160c1817d034e002417f8c850109034e3268202815319cc27e40398072018c29f8811006e0fdc131821706e62bec090807e803b06e400e80050219026e1fc809a814f02a405340d18cea1b145908009011a3a52066c15904960792063c0b50002376a05fc61f01c502d6034801c815714f415083f106be108a03fc651180101ce24f81271a5501a600282b680af018c1c68be117d9010e03186b516421b14046871c807f1914444401d800e190c000801d007e26fc22083f30c5e0e5c1cd88a906421a8201fc005000205c200ec005007e001c000801d0dfa005200ec007000a190c5b5806307fa1a2c766850b007e000410b8103034207cc00e86fd12fd00766f686fd130e385446e8e65121d001e003804300ae24f403480b5003a2e3202bc0cb00ad01a6034893d016a01cc1f18007008601e45c68647087e01fc15383a50532260c4bc85111226128c33088c5133223840ff8155017e02ac0e5892904d2346c52287c101aa1ddc2278bb503d502fe48980431306055403988c503fe24f405a807900d225e42518647000e26645c68b05087e1dcc03f89b9054e346a05ac91300d225e402189830946001c3308073118a253c470824d0185010e02b84890085027625180cd158d01ce04e807313ce02ae47089131306055400389990cca01a44bc88fb0d062be42a084d5127902760ad807387f6191c14c406b838a039c224406980860b3c02bc991000e1bf44cc4043971a001e021800700c62952021c007000a15046304007800a25b400f8055127a008c00383e7129e0da41e688e10086142c29d853500ad010e03180430c421a1c1fd8007129e00144b6893d079a0cca021c069000e253c00f805506d2008c021864700d63a3a021c0050b9a2b4c021824e80d300144b6893d000e253c1e6801f00aa0da41f380230a1614ec29a88e100af25e44c1828b031d001e0118041000e16bc2e985d500120234034817f04b6015a034c023000e16bc02086b500af07cc5d8850b0a7601a2003cbb100e6015c01188e10082260c03986b1131612a435a81f3127a1b9c4898b8908fe008c29d897911c201044c186b5127a244c75484d511f62b2c0034057804614ec4bc88e10082260c358898b09521ad40f9862f0c8e24f403186d712263aa420284d5054e23ec1df8a4700ae2b2c34280ad17ee0782039c0230082260c49e800500c6272436286e3026211fc04681f30352244c301853b11c23aa44bc84d5094623ec2028acb054e001a020c00500c614d42e681db008201cc04e862d13921b1423f83b70629027653683bb06c101ce29a80630b9a076c02082e70dce0edc2b6402b805606c426084c3011500ae358802b04de08dc268402b8d62001400f80731936012c18e8e530ace06b42ed808d001202ac51440258c8a018c35a89c68037018c58040198d7e113c570806302ae1f84385870914ae007c08d8953128631044b381f306d208ec05a8ac10cce12a4323809d0a16150429d893111aa2dfc06b803d0f62279c73780250f5e1fb400c802b112a161436081d1052210bc00d409d8e16113c05a8ac103e6018c34481ef013a02e64778021016f1dbc2d5409d8e161afc3f0844f02ae295c4b384a90cce007c4a983691882018c52e88d51cde06e413687d9013a07d406b40b58d7e1f8400f895306d207cc0ab80630b9a2b4c29a816103b618b42b681ef0d0e140415383cb029606e433584350ede1dd4010878511de0ec452e80a11cdd02c637c893e81370a841298631013502a612e8b508137194412040958a6e173410881948127337c39040799936068c51840738c8e0dcc1f18c9b109e1132036cb6f011d017e25a8aec80ab015401f805f0de6257a02fc67b0dfa05aa02ac0550002017a035c3fb1651017e002805f12a501564ad800500a9017e385895e80b71ac437185e30acd015638989528087017c02d8482805b02a4727800112fd000e0cb8003005a010c4c486ab1bfa1b6c1d08197005a000c02189890d5601ca021c02d0006010c016805480871aa402185eb0f9d010e0cb802d0086249c01680030d5e0152021c197005a38d40cb802d131e000c0218997003e1aa44ae8995047601e43be877100d6237c03685cd164501ce5348dfc80db065c01686db1bfa237c00186270c1e181c4ce8911164607bc53284fc80d7065c0168043132e000c35489950db637f44c786270c5e18b431a88c30e1625ac03585af00da25341ef846b0cbe10341df85a90276094c085872280db065c0168043132e000c3548995003e257411d80790efa1dc4036406b805a065c00186a9132a007c4ae823b00f21c2c4b5877d0f761dc4039802d00061aa436d8dfd0c4e18bc316806b032e18d4305860707be11ac20683bf0ba20a9c74f84eb186901ce0cb802d129a01b66fa8910808700b400186d10bee010c368821d032e00b44c7854d000618bc303860912ba1af403980790efa1dec3a187570ee21e2c3cd87f9012a) (ReplayFast.packedGroup 6 0x10c059824300461aa400a8c0b0376010200ac00f03e600740e580b5003225a402188d5041e2594133801480830dcc03080bd01e6015c0034019816a00641218d170082004200cc0b50002001c02180b3001e250c00c8069003e015468b836912620f541c4405f80062b3c0214003816a000c12140478cd60072001c047008602cc05a800f00c6191c56f868b0796000c000800700320e22001c063016a2b7c4a1800f03e6007c02a86a70086235410780b312d2008c354805f07de014c4b1896702ba129400e84971702072c0a0876f0006317a02fc6470065011e05a8243003e011c02a40578e1225a2023c36915be250a019c6a90066006a021c0b51172279c05a88b907f623540238001074e190c007867b11de081402b89650dfa09dc02183a306e6007424b806b000a1bac4b14057816a22e41fd80b511aa011c00083a700c6015c4b185311d99015e05a88ef001e07cc031867b012e1bf44b382770d62014e68c83a8808f02d445c8007008e25941fd86470e1225a429a8b290485011e05a800709d2003c05b80b51172003c0f9802113ce23ba021c0b5117213a400780b70ec6000427480b5001e07cc03188d5003627ec6be8963102623ba017c02f006f1c4c063897e805f00bc0168076805f1c4c0178037005a0e9a01bc01f00aa353c3ce89b90f1a0ac41e6866706d2003c0f986a70e16001c0008ea311ba23dc095803500ce0b5c4fd8ba102ba2b62017c939005b0004015c70b000d009605a81cf0023000400383a3016a090c560801d000b0044012800507c6191c031802b0d523b3456f85450b4a0f8c1b986470736326c06080788057008c002c005000207c400340258022234200dc00f00c61aa409b4011800a004400b843d0d62191c02f83e306e6005c358864700c615147668a1b0056018410b886f0f91005e35880050c8e003c0318a570b8e015c66e810b0dc60dcc1f1808d035e06a40c38319109e162a008c005001e018c00880070d52005c26c8de90269005e0008ea302ba0554334800f03e6005c70a8b91130d005e03183e314b6001400781f303961c4c00ac967092e033a008c005001e07cc3858943002222e44f380b880230f8c00282c10d7e055400781f3003e01543538669016601e421485e7047604f43b7803f0fda00f406b86c0801f02d4008800f0046040c644400f802202d4121801f00aa006c0078dc7003a0004003870b1582250c4778d1706d2279c49888d5018622e2008c0b50486007c02a801b001e00bc00e81c50022000406380070e1618fc4a189671a2e24c421c88d48023074c05a82430d6a007c007801b005e008c0fb8643048a047c38988a10239003e0078001000e010c15b400f801e006c017801d02ba191c1b983e30046051456f810302e600b409082171912005472f809d0e262352007c64500c60dcc1f1800f002612dc14e80f5109e00445eb853f0a76005c01b8d73004900de322839d00e206aa012ced9089900461f1800f0c8a0dcc14e839d109e12dc6648103047a008a007c011097200943e68179001e006c0d98228804b00941b9864500220f8c02682a300e2327a012c06306e6191400889c70036009401b83e3008e213c5038237015a024410382428023004468782e507c619140318a5903c6085a008c00f07c60dcc00d806314520f140408349011600e4161400f87c60dcc322801b001e01ec03e807f0e71003e07d83730c8a018c4e386bb0022003c0898a288037191c00d857301be006c2b98647005e00f4668800680370454036801b0d5e1ad46e580068037014c298864700c6006c25982e909c501b6072811080a7045403680530485044632388b110e501b608a8ed900da06d44e2406d890e148c017811501ca10ec00e805519120444389806c8223261c4a5847512ea044446e4115891205cc011411186d212941f640e581ca040c244802281cb040c3f0810300a6008a030c3e306e6191c098839d054a09f4030406d83f2250a029c5350b9a274c44c8194805f014c036802f00a6191c35c806315b9034e35c8acd15e901c619582ee80df159c4cf8301109e0132017c0530d7208b403786b900c6014c5b7812309761594323808f10de00bc0c1817d01ca01ec075804d001204c40698d2f064e0c8c1ce83f700e1034e35c806300a62dbc09184bb011e191c437807b00de05f4072804d0262060c07580090aca00bc65f839f07e60fdc1908071858a0d3c5a38480805f060c0be86b9005e33146a88009068a01c40ba406f80a62dbc32386b900c601bc437807b046501be069806f06560c742b5406f80a61ae4069822f00dd034e0298b6f011e191c35c806307360e7c1fb8af7030d01be0298b430099014e0e686b900a60894323806310de01bc04780f100f60394088812f0046191c2c5856b01a60c3413f831d073d034e6858345139101be02982250c8e1ae40318ad706ea21bc261819d00920644088812f063e00a46858a57039a01ba029c9f300a501be14383c880a7191c35c806310de014c0e6825b04b20024099864700c6023c57a86b90dc20cfc118817d0ab601bc01140538c8e018c0478af51a1601a468f89cd0276002408a8de100a6034a09dc6b91a8d01a63f08069000d04ce3238063011e2bd435c8561046104c632383e3183104be26888268243001c00082d900ce)) (q (ReplayFast.packedGroup 6 0x1ac43e8800f0012024c17380170db600146e0801f002a015200bc001002d003e35880bf088900260008009001e042400b400f800200242e38de9001e005e3ad8980801f1ac400f84bb0fa604645968a39035e30f42ec8283063d002600085c70d621f446e08007003e01542748009151a111400286db001e00564a6897706d2128c0bd400f80122a343588445001e1c14494400f8b8e002454686b1088a1f446b585c7000e002454686b1088a1f4400f805506d200046e0800f00021b6c00281fd0e0a25e4009c4a30fb22382007c7051225003638289788013171c35887d1000e0174237862506b62aac370861f0012125424d800d001e04a46898049073e34c460482ae801f1ac42e3846f0dc218a45558625024e03140648b610b162d7c00b83070101003602e83ff015e04a462c8d1301f2020418382b5069d00262e3846f15561ac4370862901cd001e00486b1096a171c2c38567000e007c67d835b04fe003473b8b2d0dc2187c022400d8012171c2c3800719f60d6c35884b50ace007c1ae8289061a1b8c37387210c3e124c0bb806e80131ac425a85c70b0e159c004825319fd002600385870b8e33ea003c5870565001600285ef003e1a52002c00500aa1a640078d29000e009c268825b001a00244bc829d000a015434c8d29000e009c268825b001a00244bc84071515003e0028d29000e009c268825b0d2608b400280271a52001c268825b16de03aa006c6230c5218c426184c101d6034a004c0051a52001c01384d104b61a4c0048559045500260048001000a34a4013800709a2096c5b780550d32175c4c189950b8e0a0428a84c70c2216bc153820d13721f8c349860904562d14116817d01d6043c0708107009a0a14489800f0cfa00341e58aa0801f00040fe8994801300146948027000e134412d869300122dbc2134009800a009c0048e370002004c00280550d3234a4003802709a2096c2ee89950d262cac5a2810f01c2041c5ba804d122607f400280550d3234a400385d7130600345dc829506ee0a32006c001000a015434c894f098e34a400385d7130626542e382810a2a16bc3088609041a1efc4dc87850fc62e2c33e8c45079610fc24c4009800a34a4003802709a2096c3498562800f001c0048005001e009c694869310162cb400a85670c5200040068d36802b001469480270012001c405808d165a1a4c1a28b450905001e0028693004e001c00780170c52005200bc569010a159a00ac009022600140138d29021a00140138009001e34a41a2856b044a2a92004c0051a521a4c00486290dc1002600280270d26003c2b480070ace021411680010d26003c2b48005004e001c2b380850306015434c8d291226005c4bc89950c12091412d8009060e0cec17f81fd01b6006431586750ce6253c4c1850f002a1ddc3f2867d16a20f2c2218494802b185430881e718b6026400a88c480331a4c00286e11a51005e0008693000a003c25a8567002e09fc19d856919f613da00bc651001e1ba200ac0890101003e00280550d32101c000800f09ed004600084f6801f000400280550d3225e42b98995105a009c69486930b1a03444a78913001a19cc4c18b5103fa024c122825904b61b74004832d001e239c49e400f8a1e185430483d30cfa1f7c3ee87af1366354c148813e801b00044188b50800f001401389f3000a009c5b789dd0d26004c0c284c3063e0cec014819d01fa03e4000849b16a10016349801f01da001c077800501e20614261800d0ae229ec06e89c304c9003600f80ed000e03bc00280f1025e2dba002c693003e03b4003800500260144006804b19ee0354659400d803e03b4662801f01da001c074869301de105c260830b0702013409c832916b600340c1857101aa08aa003c01f01da1a4c11889f302fa01646a88162800b007c076869301d2106400780f1098200140038b5f0605001e000801f01da03bc003400f8002106400f80ed01de2774003c5c91b29001607780e907020c2c26080871d6606b402682fb0011000e6918001816a090c00781f3003e00040028007016a0b2c3898002800f0014000800315be089c10b4001800200140884001816a090c68b800107c600140178002800300040038003003e01542158d170c8e001400783dd03e61a6c031803f0d16355c0f780111b8e005c01e86c10fe21dc420f8369107500164f380048017007c02a4005800600ac00580230032007400a801b07460014012400b8016006401c400b8032000c01b80030016032c38988dc8017007400781f3048e217c00781f3003a072c0118019000611243b989b90056284435f8001001604845634023805a099c00a8d17004500b613380b50486005c01140198032059c00c802d0c92279c5e98373016a018405e80f30485006600c802d0006000403b402d8056000a00cc0b50416279c023800300320f4401682d48033006400180b5003a028401682ea8033015400188010f421ddc00781f3003a217c4464003816a003c0f98063102a010c05988d5041e00644b480031286017c324801d092e2e040e5866b01421dbc3ba87770ef61d1c3c28709000e005400f80550d5200cc353838d00a60b6c4b38105090e24c4163813d006a0f541548065029a054405d818b04e62de41304015816a090a001c003008602cc10b80b50032) (ReplayFast.packedGroup 5 0xcc4a7404d800a154a01ec0050d81005e01988e0801b00cc4944009801200cc00640098066005c00440358066244a00bc033002e0042018c0330099005e382803300d200d400b803d00660014003898b105a128c287806f0016123432c88e100aa0d9c30d836906de253c0c4867508d6014402d8aeb0c4224a41538031102608d441587b90ec215ec2be8a410ef2053c14d854f04450156019800511c2128c037865900ae04ac54789290796038c30f862b122601ac13584da802f00cc00b4035806600340198055006a00cc003801080ab00cc004870500660604034806f007a01540088005006623840058659021224a40e38095102624f43b088cd1366253c5058099111a0192034c0330069015e00280330fbe1e8c026c1c51225010601982770de6007a002c005006701a4000803318fa0134020807300e900ce0008c7d009a010403c803300820134589805700fa006400780230236012c542802e80fb01044d8804d0ae600cc0208b1300ae1be447e897b131a24ac2528a8511c501ee542801c80e70fd4220807280eb110432683f100e901461b9867507be11ac028407386be01ca03cc599136101d61af8c47093e03fc619839a80a32c4455040339122193401981dc808f029405180508047000c01485730002012401189b1003e194403a801d003200e4379827700f2046c010876f175a011c0174079801600940e2805b0212006c0098439005d008e2b98023003e000414f804c80ef12a415886de809300042b9804880eb00042b98075009326c40244075800215cc32880610046007c5f386310e4d01c60e28024804700a42bb802280df01c43548a8100dd018605580610b52026a038cd05003101be080801880db055471f89d880d31aac07b4067834a007a032cda30049018e33480cc80c30fe4201405f8d46117a02ec3f507b1016e35a80d080b3173405440578162007202ac527003d000600080a680a700041874051800201d2026c0010f9d012e0008bfc809300044de404780022c8a022c0010829010e0008a4e8083000418d403f800237e201ec0010db500e60008dfc806f00046e040358002133a019c001043500be00088de805b00044b5402b800220a2014c0011311009e0008218804b000448840238002263a00fc00113290076000893a803700044a64019800223e200ac0011185004e0008980801f00044bb400980022d42003c0010012001c5a840098b1228042c480070b8e188c30f8af303da016a003c0010b8e001c35887d1001e002404982e7002e1b6c0028dc1003e015400a80191252253c489897906d207f400940198e0a005600085c7000e))) (q (q (ReplayFast.packedGroup 4 0xe6c13c862b011e0a3c0718025025a046c031888d008e0be413d400f80d219d4006801f00de0004071811b004a0084123876f10fa2a42006c06900160024000800d002e173433980590d66052c15380950e0a01540288369001e019401a8c5d0065003e000800d002e0024013800e802f0034034800100de001c005800900721c14028806b0062015c254801900c20152006c06900020024017870500ae01a4000805b001a001c035846b0cea00240308a0b07be2bac02a8099006a0a9c28d806d002d00be2e684b30a5e0164536865f01b228e200cc51b00cd003e608803b0032049400740198a5e12cc32883f5195e049c4f0400f982200ec1fa86510a5e12cc4f0800f022e0172007c52f09661264328844313c1002600080090032003c02086570c2600fc00380e30092046c0178044807f00fc020c009001e00640008041000e012c02480770212046c017c02f012a01ea03bc0090082001c024804b0032003c01c8013005e01c4005801f028e20142898077047e0da408d805b00350106004804080ef05a403f4005800a01da033c005119900ce0198066802300cc0084039806600e203fc0050e6101f6002874c80f3001439d4075800a2afa039c0050aad01ae019898a803f00cc00f40658066231202bc03313050156019893c80a3) (ReplayFast.packedGroup 2 0xb2002c65f01b22752000c00d003e010c0348007004600a403780710056002c0048039002612a4007801b06d20bf403c807d00fe1dbc3f587610f8a00f40ea81d700be19440008429085a10bc0418061003a0ac400b83cb07ea001403a8015013e102402680730b7e0634027401780160da400380290952)) (q (ReplayFast.packedGroup 1 0x14bc25980690b9a000432b8a6d000a000432c800680170114000c06900de0024006801f000201640a580070212046c010876f163a0092003c01f0e16) (ReplayFast.packedGroup 0 0x1801100a6000401b80090016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398605 : (runProg 6 (evenMask 217) (s2398605,get4 s2398605 0) p2398605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1602 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h64 h82 h84 h89 h91 h94 h96 h106
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2398605 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3904,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1384,Z2268,(R Z2909 u128 128)⟩,⟨⟨(R Z417 u89 89),(R Z3986 u91 91),(R Z417 u89 89),(R Z417 u89 89)⟩,(R u65 Z1676 65),Z2429,Z3087⟩,⟨⟨(R u70 Z674 70),(R Z4065 u91 91),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1884,Z2642,(R u64 Z3275 64)⟩,⟨⟨Z1043,Z4155,Z1043,Z1043⟩,(R u121 Z2107 121),Z2762,Z3616⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3929,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1451,Z2325,(R u121 Z2931 121)⟩,⟨⟨Z484,Z4010,Z484,Z484⟩,(R u106 Z1733 106),Z2488,(R u57 Z3118 57)⟩,⟨⟨Z761,Z4084,Z761,Z761⟩,(R u70 Z1944 70),Z2658,Z3331⟩,⟨(R u7 Z1129 7),(R u106 Z2169 106),Z2794,Z3724⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3949 u91 91),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u32 Z1492 32),(R u106 Z2367 106),(R u57 Z2955 57)⟩,⟨⟨Z556,Z4028,Z556,Z556⟩,Z1794,(R u121 Z2531 121),Z3183⟩,⟨⟨Z854,Z4123,Z854,Z854⟩,(R u71 Z1994 71),Z2690,Z3432⟩,⟨(R (R Z1210 u84 84) u96 96),Z2218,Z2820,Z3792⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3969,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1583 u91 91) u96 96),Z2409,(R u57 Z3010 57)⟩,⟨⟨Z609,(R Z4046 u84 84),Z609,Z609⟩,Z1833,(R Z2590 u82 82),(R Z3258 u128 128)⟩,⟨⟨(R (R Z949 u84 84) u91 91),Z4139,(R (R Z949 u84 84) u91 91),(R (R Z949 u84 84) u91 91)⟩,Z2059,Z2739,Z3563⟩,⟨(R (R Z1319 u82 82) u89 89),(R u106 Z2251 106),Z2850,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3909 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1389,Z2278,(R u57 Z2915 57)⟩,⟨⟨Z448,Z3998,Z448,Z448⟩,(R u65 Z1684 65),Z2433,(R Z3100 u128 128)⟩,⟨⟨(R u71 Z717 71),(R Z4070 u91 91),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1892,Z2646,(R u64 (R u32 Z3279 32) 64)⟩,⟨⟨(R Z1053 u69 69),Z4159,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u106 Z2148 106),Z2781,Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3933,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1475 u89 89) u94 94),Z2329,(R u121 Z2936 121)⟩,⟨⟨Z504,Z4014,Z504,Z504⟩,Z1748,(R u57 Z2499 57),(R u121 Z3132 121)⟩,⟨⟨(R Z786 u96 96),Z4088,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u70 Z1950 70),Z2663,Z3351⟩,⟨(R u71 Z1144 71),Z2181,Z2801,Z3739⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3955,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u32 Z1538 32),(R u106 Z2372 106),(R u121 Z2976 121)⟩,⟨⟨Z566,(R Z4032 u84 84),Z566,Z566⟩,Z1798,Z2561,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨Z863,Z4127,Z863,Z863⟩,(R u71 Z2002 71),(R Z2698 u84 84),Z3439⟩,⟨(R u57 Z1225 57),Z2222,Z2835,Z3823⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3973,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u32 Z1589 32),Z2413,(R u57 Z3014 57)⟩,⟨⟨Z616,Z4051,Z616,Z616⟩,Z1842,Z2594,(R Z3262 u128 128)⟩,⟨⟨Z977,Z4143,Z977,Z977⟩,(R u57 Z2076 57),Z2748,Z3569⟩,⟨Z1346,Z2255,Z2858,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3920,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z1393 32),Z2303,(R u57 Z2919 57)⟩,⟨⟨(R u106 Z460 106),Z4002,(R u106 Z460 106),(R u106 Z460 106)⟩,Z1696,Z2465,(R Z3104 u128 128)⟩,⟨⟨(R u71 Z726 71),(R Z4074 u91 91),(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1902 u69 69),Z2650,(R u64 (R u32 Z3283 32) 64)⟩,⟨⟨(R u70 Z1086 70),Z4163,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u106 Z2158 106),Z2785,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3938,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1479 u89 89) u94 94),(R u106 Z2356 106),(R u121 Z2942 121)⟩,⟨⟨(R Z526 u91 91),Z4018,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1754,(R u57 Z2506 57),(R u121 Z3142 121)⟩,⟨⟨(R u1 Z798 1),Z4105,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u7 Z1965 7),Z2675,Z3376⟩,⟨(R u71 Z1152 71),Z2194,Z2807,Z3778⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3961,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1545,Z2383,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨Z575,(R Z4038 u84 84),Z575,Z575⟩,Z1817,Z2565,Z3211⟩,⟨⟨Z903,Z4131,Z903,Z903⟩,Z2011,Z2716,Z3501⟩,⟨(R u57 Z1235 57),Z2230,Z2839,Z3835⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3977,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u64 (R u32 Z1602 32) 64),Z2418,(R u121 Z3028 121)⟩,⟨⟨Z625,Z4056,Z625,Z625⟩,Z1851,Z2619,(R u64 Z3267 64)⟩,⟨⟨Z1022,Z4147,Z1022,Z1022⟩,(R u57 Z2083 57),Z2752,Z3575⟩,⟨(R u32 Z1376 32),(R u106 Z2260 106),Z2888,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3925,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R (R Z1423 u84 84) u91 91) u96 96),Z2311,(R u57 Z2927 57)⟩,⟨⟨Z474,Z4006,Z474,Z474⟩,(R u106 Z1724 106),(R Z2484 u128 128),(R u57 Z3111 57)⟩,⟨⟨(R u71 Z732 71),Z4080,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u70 Z1935 70),Z2654,Z3320⟩,⟨⟨Z1110,Z4167,Z1110,Z1110⟩,(R u106 Z2165 106),Z2790,Z3718⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z3945 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,(R u32 Z1484 32),(R u106 Z2362 106),(R u57 Z2948 57)⟩,⟨⟨Z551,Z4024,Z551,Z551⟩,Z1780,(R u121 Z2523 121),(R u121 Z3149 121)⟩,⟨⟨(R u65 Z837 65),Z4109,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1979,Z2681,Z3390⟩,⟨Z1163,Z2207,Z2812,Z3786⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3965,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1575,Z2394,(R u57 Z3000 57)⟩,⟨⟨Z580,(R Z4042 u84 84),Z580,Z580⟩,Z1825,Z2579,Z3254⟩,⟨⟨Z916,Z4135,Z916,Z916⟩,Z2042,Z2730,Z3512⟩,⟨Z1293,Z2240,Z2845,Z3841⟩⟩,⟨⟨⟨(R u65 Z396 65),(R Z3982 u84 84),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u1 Z1659 1),Z2422,(R Z3050 u91 91)⟩,⟨⟨(R u70 Z661 70),Z4060,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1869,Z2626,(R u64 (R u32 Z3271 32) 64)⟩,⟨⟨Z1035,Z4151,Z1035,Z1035⟩,(R u121 (R u106 Z2100 106) 121),Z2758,Z3589⟩,⟨(R u32 Z1380 32),(R u106 Z2264 106),Z2895,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3905 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1385,Z2269,(R Z2910 u128 128)⟩,⟨⟨Z421,Z3992,Z421,Z421⟩,(R u65 Z1679 65),Z2430,Z3088⟩,⟨⟨(R u70 Z677 70),(R Z4067 u91 91),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1886,Z2643,(R u64 Z3276 64)⟩,⟨⟨Z1045,Z4156,Z1045,Z1045⟩,(R u121 Z2109 121),Z2764,Z3620⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3930,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1453,Z2326,(R u121 Z2932 121)⟩,⟨⟨Z490,Z4011,Z490,Z490⟩,(R u106 Z1736 106),(R u57 Z2490 57),(R u57 Z3122 57)⟩,⟨⟨Z769,Z4085,Z769,Z769⟩,(R u70 Z1946 70),Z2659,Z3335⟩,⟨(R u7 Z1130 7),Z2170,Z2796,Z3733⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3950 u91 91),(R u70 Z274 70),(R u70 Z274 70)⟩,(R u32 Z1494 32),(R u106 Z2368 106),(R u121 Z2973 121)⟩,⟨⟨Z559,Z4029,Z559,Z559⟩,Z1795,(R u121 Z2532 121),Z3201⟩,⟨⟨Z856,Z4124,Z856,Z856⟩,(R u71 Z1997 71),(R Z2695 u84 84),Z3434⟩,⟨(R (R Z1214 u84 84) u96 96),Z2219,Z2821,Z3803⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3970,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1584 u96 96),Z2410,(R u57 Z3011 57)⟩,⟨⟨Z610,(R Z4047 u84 84),Z610,Z610⟩,Z1837,(R Z2591 u82 82),(R Z3259 u128 128)⟩,⟨⟨Z973,Z4140,Z973,Z973⟩,Z2060,Z2742,Z3564⟩,⟨(R (R (R Z1320 u82 82) u89 89) u94 94),(R u106 Z2252 106),Z2855,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3910 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1390,Z2291,(R u57 Z2916 57)⟩,⟨⟨(R u106 Z451 106),Z3999,(R u106 Z451 106),(R u106 Z451 106)⟩,(R u65 Z1685 65),Z2434,(R Z3101 u128 128)⟩,⟨⟨(R u71 Z720 71),(R Z4071 u91 91),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1895,Z2647,(R u64 (R u32 Z3280 32) 64)⟩,⟨⟨(R Z1054 u69 69),Z4160,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u106 Z2152 106),Z2782,Z3654⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3934,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1476 u89 89) u94 94),Z2332,(R u121 Z2937 121)⟩,⟨⟨Z507,(R Z4015 u84 84),Z507,Z507⟩,Z1749,(R u57 Z2502 57),(R u121 Z3136 121)⟩,⟨⟨(R Z789 u96 96),Z4089,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u70 Z1951 70),Z2665,Z3372⟩,⟨(R u71 Z1146 71),Z2191,Z2802,Z3763⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3956,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u32 Z1539 32),(R u106 Z2374 106),(R u121 Z2977 121)⟩,⟨⟨Z567,(R (R Z4033 u84 84) u91 91),Z567,Z567⟩,Z1799,Z2562,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨Z898,Z4128,Z898,Z898⟩,(R u71 Z2003 71),(R Z2699 u84 84),Z3470⟩,⟨(R u57 Z1229 57),Z2223,Z2836,Z3828⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3974,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u64 (R u32 Z1591 32) 64),Z2414,(R u57 Z3015 57)⟩,⟨⟨Z618,Z4053,Z618,Z618⟩,Z1847,Z2615,Z3263⟩,⟨⟨Z1004,Z4144,Z1004,Z1004⟩,(R u57 Z2078 57),Z2749,Z3570⟩,⟨Z1347,Z2257,Z2859,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3922,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1395,Z2304,(R u57 Z2920 57)⟩,⟨⟨(R u106 Z463 106),Z4003,(R u106 Z463 106),(R u106 Z463 106)⟩,Z1705,Z2466,Z3105⟩,⟨⟨(R u71 Z727 71),(R Z4075 u91 91),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1905,Z2651,(R u64 (R u32 Z3284 32) 64)⟩,⟨⟨(R u70 Z1093 70),Z4164,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u106 Z2160 106),Z2786,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3942,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1480 u89 89),Z2358,(R u121 (R Z2945 u89 89) 121)⟩,⟨⟨Z527,Z4020,Z527,Z527⟩,Z1763,(R u121 Z2516 121),(R u121 Z3143 121)⟩,⟨⟨(R u1 Z811 1),Z4106,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u7 Z1968 7),Z2676,Z3382⟩,⟨(R u71 Z1153 71),Z2195,Z2808,Z3780⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3962,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1546,Z2385,(R u121 Z2981 121)⟩,⟨⟨Z577,(R Z4039 u84 84),Z577,Z577⟩,Z1822,Z2567,Z3237⟩,⟨⟨Z905,Z4132,Z905,Z905⟩,Z2017,Z2721,Z3508⟩,⟨Z1269,Z2231,Z2840,Z3837⟩⟩,⟨⟨⟨Z368,Z3978,Z368,Z368⟩,(R u64 (R u32 Z1603 32) 64),Z2419,(R u121 Z3036 121)⟩,⟨⟨(R Z627 u69 69),Z4057,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1852,Z2620,(R u64 (R u32 Z3268 32) 64)⟩,⟨⟨(R Z1027 u5 5),Z4148,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u121 (R u106 Z2093 106) 121),Z2753,Z3577⟩,⟨Z1377,(R u106 Z2261 106),Z2889,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3926,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R (R Z1426 u84 84) u91 91) u96 96),Z2317,(R u57 Z2928 57)⟩,⟨⟨Z477,Z4007,Z477,Z477⟩,Z1725,(R Z2485 u128 128),(R u57 Z3112 57)⟩,⟨⟨Z739,Z4081,Z739,Z739⟩,(R u70 Z1938 70),Z2655,Z3321⟩,⟨(R u7 Z1124 7),(R u106 Z2166 106),Z2791,Z3719⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z3946 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,(R u32 Z1485 32),Z2363,(R u57 Z2950 57)⟩,⟨⟨Z552,Z4025,Z552,Z552⟩,Z1784,(R u121 Z2525 121),(R u121 Z3150 121)⟩,⟨⟨(R (R Z840 u82 82) u89 89),Z4110,(R (R Z840 u82 82) u89 89),(R (R Z840 u82 82) u89 89)⟩,(R u71 Z1988 71),Z2684,Z3401⟩,⟨(R u32 Z1168 32),Z2214,Z2817,Z3787⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3966,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1576,Z2395,(R u57 Z3001 57)⟩,⟨⟨Z590,(R Z4043 u84 84),Z590,Z590⟩,Z1826,Z2581,Z3255⟩,⟨⟨Z924,Z4136,Z924,Z924⟩,Z2045,Z2733,Z3515⟩,⟨(R (R (R Z1316 u82 82) u89 89) u94 94),Z2241,Z2846,Z3854⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3983,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1661,Z2424,Z3052⟩,⟨⟨(R u70 Z664 70),Z4061,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1879,Z2630,(R u64 Z3272 64)⟩,⟨⟨Z1037,Z4152,Z1037,Z1037⟩,(R u121 Z2102 121),Z2759,Z3591⟩,⟨(R u32 Z1381 32),(R u106 Z2265 106),Z2897,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z3906 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u32 Z1386 32),Z2274,(R Z2911 u128 128)⟩,⟨⟨Z424,Z3995,Z424,Z424⟩,(R u65 Z1681 65),Z2431,Z3098⟩,⟨⟨Z686,(R Z4068 u91 91),Z686,Z686⟩,Z1889,Z2644,(R u64 (R u32 Z3277 32) 64)⟩,⟨⟨Z1048,Z4157,Z1048,Z1048⟩,(R u106 Z2145 106),Z2770,Z3627⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3931,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1468,Z2327,(R u121 Z2933 121)⟩,⟨⟨Z493,Z4012,Z493,Z493⟩,Z1742,(R u57 Z2493 57),(R u57 Z3123 57)⟩,⟨⟨Z772,Z4086,Z772,Z772⟩,(R u70 Z1947 70),Z2660,Z3339⟩,⟨(R u71 Z1139 71),Z2174,Z2797,Z3735⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3951,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1534,Z2369,(R u121 Z2974 121)⟩,⟨⟨Z560,Z4030,Z560,Z560⟩,Z1796,Z2537,(R Z3205 u128 128)⟩,⟨⟨Z858,Z4125,Z858,Z858⟩,(R u71 Z1999 71),(R Z2696 u84 84),Z3436⟩,⟨(R u57 Z1220 57),Z2220,Z2833,Z3805⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3971,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1585 u91 91) u96 96),Z2411,(R u57 Z3012 57)⟩,⟨⟨Z612,(R Z4048 u91 91),Z612,Z612⟩,Z1839,(R Z2592 u82 82),(R Z3260 u128 128)⟩,⟨⟨Z975,Z4141,Z975,Z975⟩,Z2061,Z2745,Z3566⟩,⟨Z1344,(R u106 Z2253 106),Z2856,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3912,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1391,Z2297,(R u57 Z2917 57)⟩,⟨⟨(R u106 Z454 106),Z4000,(R u106 Z454 106),(R u106 Z454 106)⟩,Z1687,Z2435,Z3102⟩,⟨⟨(R u71 Z721 71),(R Z4072 u91 91),(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1900 u69 69),Z2648,(R u64 Z3281 64)⟩,⟨⟨(R u6 Z1063 6),Z4161,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u106 Z2154 106),Z2783,Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3935,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1477 u89 89) u94 94),Z2337,(R u121 Z2939 121)⟩,⟨⟨(R Z521 u91 91),Z4016,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1751,(R u57 Z2503 57),(R u121 Z3137 121)⟩,⟨⟨Z792,Z4103,Z792,Z792⟩,Z1958,Z2666,Z3373⟩,⟨(R u71 Z1148 71),Z2192,Z2805,Z3775⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3959,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u32 Z1540 32),Z2379,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨Z570,(R Z4034 u84 84),Z570,Z570⟩,Z1803,Z2563,(R Z3209 u94 94)⟩,⟨⟨Z900,Z4129,Z900,Z900⟩,(R u71 Z2004 71),Z2700,Z3477⟩,⟨(R u57 Z1231 57),Z2228,Z2837,Z3830⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3975,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u32 Z1595 32),Z2415,(R u121 Z3026 121)⟩,⟨⟨Z619,Z4054,Z619,Z619⟩,Z1849,Z2616,(R u64 Z3265 64)⟩,⟨⟨Z1013,Z4145,Z1013,Z1013⟩,(R u57 Z2080 57),Z2750,Z3572⟩,⟨Z1348,Z2258,Z2882,Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3923,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1417,Z2305,(R u57 Z2925 57)⟩,⟨⟨(R u106 Z466 106),Z4004,(R u106 Z466 106),(R u106 Z466 106)⟩,Z1720,(R Z2482 u128 128),(R u57 Z3106 57)⟩,⟨⟨(R u71 Z729 71),(R Z4076 u91 91),(R u71 Z729 71),(R u71 Z729 71)⟩,(R u6 Z1915 6),Z2652,Z3317⟩,⟨⟨(R u70 Z1099 70),Z4165,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u106 Z2161 106),Z2787,Z3696⟩⟩,⟨⟨⟨Z161,Z3943,Z161,Z161⟩,(R u32 Z1482 32),(R u106 Z2360 106),Z2946⟩,⟨⟨Z548,Z4022,Z548,Z548⟩,Z1773,(R u121 Z2519 121),(R u121 Z3144 121)⟩,⟨⟨Z814,Z4107,Z814,Z814⟩,(R u7 Z1971 7),Z2678,Z3384⟩,⟨(R u71 Z1155 71),Z2196,Z2809,Z3783⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3963,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1547,Z2388,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨Z578,(R Z4040 u84 84),Z578,Z578⟩,Z1823,Z2570,Z3251⟩,⟨⟨Z907,Z4133,Z907,Z907⟩,Z2028,Z2722,Z3509⟩,⟨Z1291,Z2232,Z2841,Z3839⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3980,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u64 (R u32 Z1607 32) 64),Z2420,(R u121 Z3037 121)⟩,⟨⟨(R Z628 u69 69),Z4058,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1860,Z2623,(R u64 Z3269 64)⟩,⟨⟨Z1032,Z4149,Z1032,Z1032⟩,(R u121 (R u106 Z2096 106) 121),Z2754,Z3578⟩,⟨Z1378,(R u106 Z2262 106),Z2891,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3927,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1428,Z2323,(R u57 Z2929 57)⟩,⟨⟨Z480,Z4008,Z480,Z480⟩,(R u106 Z1727 106),(R Z2486 u128 128),(R u57 Z3116 57)⟩,⟨⟨(R u32 Z745 32),Z4082,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u70 Z1940 70),Z2656,Z3323⟩,⟨(R u7 Z1126 7),(R u106 Z2167 106),Z2792,Z3721⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3947,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1486,Z2365,(R u57 Z2951 57)⟩,⟨⟨Z553,Z4026,Z553,Z553⟩,Z1786,(R u121 Z2528 121),Z3155⟩,⟨⟨Z847,Z4111,Z847,Z847⟩,(R u71 Z1991 71),Z2685,Z3417⟩,⟨(R u32 Z1181 32),Z2215,Z2818,Z3789⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3967,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1581 u91 91) u96 96),Z2399,(R u57 Z3002 57)⟩,⟨⟨Z596,(R Z4044 u84 84),Z596,Z596⟩,Z1828,Z2588,Z3256⟩,⟨⟨Z937,Z4137,Z937,Z937⟩,Z2051,Z2736,Z3519⟩,⟨(R (R (R Z1317 u82 82) u89 89) u94 94),Z2243,Z2847,Z3858⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3984,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u65 Z1670 65),Z2425,Z3076⟩,⟨⟨(R u70 Z668 70),Z4062,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1880,Z2639,(R u64 (R u32 Z3273 32) 64)⟩,⟨⟨Z1039,Z4153,Z1039,Z1039⟩,(R u121 Z2104 121),Z2760,Z3593⟩,⟨(R u32 Z1382 32),Z2266,(R Z2906 u128 128),Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3908,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u32 Z1388 32),Z2276,(R u57 Z2914 57)⟩,⟨⟨(R Z443 u42 42),Z3996,(R Z443 u42 42),(R Z443 u42 42)⟩,(R u65 Z1682 65),Z2432,(R Z3099 u128 128)⟩,⟨⟨(R u71 Z714 71),(R Z4069 u91 91),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1890,Z2645,(R u64 Z3278 64)⟩,⟨⟨(R Z1051 u69 69),Z4158,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u106 Z2147 106),Z2780,Z3652⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3932,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1469,Z2328,(R u121 Z2935 121)⟩,⟨⟨Z496,Z4013,Z496,Z496⟩,Z1746,(R u57 Z2496 57),(R u57 Z3124 57)⟩,⟨⟨Z778,Z4087,Z778,Z778⟩,(R u70 Z1949 70),Z2662,Z3341⟩,⟨(R u71 Z1142 71),Z2177,Z2800,Z3737⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3952,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u32 Z1535 32),Z2371,(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨Z565,Z4031,Z565,Z565⟩,Z1797,Z2541,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨Z860,Z4126,Z860,Z860⟩,(R u71 Z2000 71),(R Z2697 u84 84),Z3437⟩,⟨(R u57 Z1223 57),Z2221,Z2834,Z3806⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3972,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1586 u91 91),Z2412,(R u57 Z3013 57)⟩,⟨⟨Z613,Z4049,Z613,Z613⟩,Z1841,(R Z2593 u82 82),(R Z3261 u128 128)⟩,⟨⟨Z976,Z4142,Z976,Z976⟩,Z2064,Z2747,Z3568⟩,⟨Z1345,Z2254,Z2857,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3916,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u32 Z1392 32),Z2299,(R u57 Z2918 57)⟩,⟨⟨(R u106 Z457 106),Z4001,(R u106 Z457 106),(R u106 Z457 106)⟩,Z1693,Z2463,(R Z3103 u128 128)⟩,⟨⟨(R u71 Z723 71),(R Z4073 u91 91),(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1901 u69 69),Z2649,(R u64 (R u32 Z3282 32) 64)⟩,⟨⟨(R u6 Z1067 6),Z4162,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u106 Z2156 106),Z2784,Z3688⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3936,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1478 u94 94),Z2339,(R u121 Z2940 121)⟩,⟨⟨(R Z525 u91 91),(R Z4017 u91 91),(R Z525 u91 91),(R Z525 u91 91)⟩,Z1752,(R u57 Z2505 57),(R u121 Z3138 121)⟩,⟨⟨(R u1 Z795 1),Z4104,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u7 Z1962 7),Z2674,Z3375⟩,⟨(R u71 Z1150 71),Z2193,Z2806,Z3776⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3960,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u32 Z1541 32),Z2382,(R u121 Z2979 121)⟩,⟨⟨Z574,(R Z4036 u84 84),Z574,Z574⟩,Z1814,Z2564,(R (R Z3210 u94 94) u128 128)⟩,⟨⟨Z902,Z4130,Z902,Z902⟩,Z2005,Z2704,Z3479⟩,⟨(R u57 Z1234 57),Z2229,Z2838,Z3833⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3976,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u64 (R u32 Z1596 32) 64),Z2416,(R u121 Z3027 121)⟩,⟨⟨Z622,Z4055,Z622,Z622⟩,Z1850,Z2618,(R u64 Z3266 64)⟩,⟨⟨Z1019,Z4146,Z1019,Z1019⟩,(R u57 Z2081 57),Z2751,Z3574⟩,⟨Z1375,Z2259,Z2886,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3924,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R (R (R Z1422 u84 84) u91 91) u96 96),Z2306,(R u57 Z2926 57)⟩,⟨⟨Z468,Z4005,Z468,Z468⟩,(R u106 Z1721 106),Z2483,(R u57 Z3110 57)⟩,⟨⟨(R u71 Z730 71),Z4078,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u6 Z1918 6),Z2653,Z3319⟩,⟨⟨(R (R Z1105 u82 82) u94 94),Z4166,(R (R Z1105 u82 82) u94 94),(R (R Z1105 u82 82) u94 94)⟩,(R u106 Z2164 106),Z2788,Z3716⟩⟩,⟨⟨⟨Z163,Z3944,Z163,Z163⟩,(R u32 Z1483 32),(R u106 Z2361 106),(R u57 Z2947 57)⟩,⟨⟨Z550,Z4023,Z550,Z550⟩,Z1777,(R u121 Z2522 121),(R u121 Z3148 121)⟩,⟨⟨(R u65 Z830 65),Z4108,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u7 Z1974 7),Z2679,Z3385⟩,⟨(R u71 Z1156 71),Z2201,Z2811,Z3784⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3964,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1553,Z2393,Z2999⟩,⟨⟨Z579,(R Z4041 u84 84),Z579,Z579⟩,Z1824,Z2573,Z3253⟩,⟨⟨Z913,Z4134,Z913,Z913⟩,Z2035,Z2725,Z3510⟩,⟨Z1292,Z2233,Z2843,Z3840⟩⟩,⟨⟨⟨Z391,(R Z3981 u84 84),Z391,Z391⟩,(R u32 Z1608 32),Z2421,(R u121 Z3039 121)⟩,⟨⟨Z633,Z4059,Z633,Z633⟩,Z1866,Z2625,(R u64 Z3270 64)⟩,⟨⟨Z1034,Z4150,Z1034,Z1034⟩,(R u121 (R u106 Z2098 106) 121),Z2755,Z3579⟩,⟨Z1379,(R u106 Z2263 106),Z2892,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3928,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1450,Z2324,(R u121 Z2930 121)⟩,⟨⟨Z481,Z4009,Z481,Z481⟩,(R u106 Z1730 106),(R Z2487 u128 128),(R u57 Z3117 57)⟩,⟨⟨(R u32 Z758 32),Z4083,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u70 Z1941 70),Z2657,Z3328⟩,⟨(R u7 Z1127 7),(R u106 Z2168 106),Z2793,Z3722⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3948,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1488,(R u106 Z2366 106),(R u57 Z2953 57)⟩,⟨⟨Z554,Z4027,Z554,Z554⟩,Z1789,(R u121 Z2529 121),Z3158⟩,⟨⟨Z849,Z4112,Z849,Z849⟩,(R u71 Z1993 71),Z2687,Z3427⟩,⟨Z1193,Z2217,Z2819,Z3791⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3968,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1582 u91 91) u96 96),Z2401,(R u57 Z3003 57)⟩,⟨⟨Z599,(R Z4045 u84 84),Z599,Z599⟩,Z1831,(R Z2589 u82 82),Z3257⟩,⟨⟨(R (R Z945 u84 84) u91 91),Z4138,(R (R Z945 u84 84) u91 91),(R (R Z945 u84 84) u91 91)⟩,Z2054,Z2738,Z3521⟩,⟨(R (R Z1318 u89 89) u94 94),(R u106 Z2250 106),Z2849,Z3859⟩⟩,⟨⟨⟨(R u65 Z412 65),(R Z3985 u91 91),(R u65 Z412 65),(R u65 Z412 65)⟩,(R u65 Z1673 65),Z2427,Z3086⟩,⟨⟨(R u70 Z670 70),(R Z4063 u91 91),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1881,Z2641,(R u64 (R u32 Z3274 32) 64)⟩,⟨⟨Z1041,Z4154,Z1041,Z1041⟩,(R u121 Z2106 121),Z2761,Z3596⟩,⟨Z1383,Z2267,(R Z2907 u128 128),Z3903⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398605 ok2398605)
