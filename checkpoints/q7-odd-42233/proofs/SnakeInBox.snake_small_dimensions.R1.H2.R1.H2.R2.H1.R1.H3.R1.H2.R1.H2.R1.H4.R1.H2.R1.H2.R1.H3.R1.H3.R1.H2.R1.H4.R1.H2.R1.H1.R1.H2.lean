import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s2358505 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 15704580202) (lf 548869) (lf 548869)) (lf 129205167022243) (lf 7315628109) (lf 1007667)) (node (node (lf 927837191354318982) (lf 12214730806) (lf 927837191354318982) (lf 927837191354318982)) (lf 12148170915) (lf 52232641470535) (lf 3219847)) (node (lf 10404368998033204142098) (lf 9224227824150620029082) (lf 1004422578034032798) (lf 3195197)) (node (lf 6641602578041397330052) (lf 47833655337027) (lf 15638012073) (lf 3187075))) (node (node (node (lf 172037) (lf 12483436602) (lf 172037) (lf 172037)) (lf 12684992683) (lf 5302214727) (lf 2023543)) (node (node (lf 82814444134824463330082835) (lf 128656283091016) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 828761849185206420) (lf 66526426882121) (lf 3293453)) (node (lf 6241361941) (lf 103916399665325) (lf 15772475619) (lf 3178833)) (node (lf 100617059377319) (lf 127007486173379) (lf 9224444023324234498250) (lf 1187845))) (node (node (node (lf 9740061023700435124228) (lf 1187964) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 91277957943850287122169894) (lf 62127843434569) (lf 1693419988264484952)) (node (node (lf 1482901) (lf 14630748250) (lf 1482901) (lf 1482901)) (lf 9076626847213796245654) (lf 8191345281055680184474) (lf 3195163)) (node (lf 12819095707) (lf 12819325087) (lf 108203214782563847118798918) (lf 3162467)) (node (lf 57728185999397) (lf 99135754527527676485861384) (lf 130307833036972) (lf 15435874309))) (node (node (node (lf 253969) (lf 102266661453876) (lf 253969) (lf 253969)) (lf 11216124826914660876304) (lf 1728707) (lf 16846250203)) (node (node (lf 7896026205551422750854) (lf 1032316) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12416622761) (lf 1826911) (lf 3211569)) (node (lf 12013854883) (lf 13624713411) (lf 9076870068535266164902) (lf 3408241)) (node (lf 8560118009301034123428) (lf 120410282221763) (lf 131407411994831) (lf 11275395112)))) (node (node (node (node (lf 1204357) (lf 1106040) (lf 1204357) (lf 1204357)) (lf 1417261) (lf 15906480331) (lf 13651140118577370775602)) (node (node (lf 663569) (lf 109963645616186) (lf 663569) (lf 663569)) (lf 12282388627) (lf 103367511432038939215151174) (lf 3416479)) (node (lf 120407060603027) (lf 1548349) (lf 14899970256) (lf 3277119)) (node (lf 30239724216359) (lf 56630687899719) (lf 59930565173291) (lf 3416479))) (node (node (node (lf 1351813) (lf 14362484822) (lf 1351813) (lf 1351813)) (lf 12684992677) (lf 14027448523) (lf 8121147447)) (node (node (lf 10403111059) (lf 13422805064) (lf 10403111059) (lf 10403111059)) (lf 34638441930791) (lf 52233044189211) (lf 3244303)) (node (lf 12684861589) (lf 851282596235411612) (lf 15772442787) (lf 3408215)) (node (lf 127005338427555) (lf 8486430125394151096454) (lf 9224435015574619766954) (lf 11275378728))) (node (node (node (lf 237585) (lf 100066832859176) (lf 237585) (lf 237585)) (lf 11745452199) (lf 14027448525) (lf 1693419987324829752)) (node (node (lf 47832447049751) (lf 15436021862) (lf 47832447049751) (lf 47832447049751)) (lf 31339772813353) (lf 9224371956382669815962) (lf 3211559)) (node (lf 14966841503) (lf 105015911309471) (lf 128108608643271) (lf 3342691)) (node (lf 89464347826474012186542088) (lf 128106595147913) (lf 69826572574823) (lf 917509))) (node (node (node (lf 647199) (lf 126455917625396) (lf 647199) (lf 647199)) (lf 11879686313) (lf 14430134419) (lf 1711436586065690716)) (node (lf 10067542152) (lf 34638576115739) (lf 69825364451407) (lf 3391797)) (node (lf 29139809902627) (lf 15235342531) (lf 62129454243913) (lf 3359091)) (node (lf 1400875) (lf 129206509461699) (lf 62129856946281) (lf 12214919222)))) (node (node (node (node (lf 1335431) (lf 1106046) (lf 1335431) (lf 1335431)) (lf 7315234859) (lf 15906480325) (lf 2023603)) (node (node (lf 1204243) (lf 128655343566906) (lf 1204243) (lf 1204243)) (lf 1482805) (lf 103367511432038389123694614) (lf 3547567)) (node (lf 120409073901723) (lf 68723570860077) (lf 6913024035) (lf 3162439)) (node (lf 56628540137507) (lf 98531217785703672605851654) (lf 109411845445267746617638954) (lf 3359103))) (node (node (node (lf 188423) (lf 15436226662) (lf 188423) (lf 188423)) (lf 1433647) (lf 13893198023) (lf 7986798679)) (node (node (lf 29139004465171) (lf 14362214486) (lf 29139004465171) (lf 29139004465171)) (lf 93696104730989123407855638) (lf 104576584825608357357895706) (lf 3358995)) (node (lf 1302559) (lf 69823216705567) (lf 15637979301) (lf 3359067)) (node (lf 8486285992611741450374) (lf 57729796874311) (lf 62129722712141) (lf 12214902838))) (node (node (node (lf 9887797121271134814212) (lf 119858042454056) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040452263) (lf 1728595) (lf 8389615707)) (node (node (lf 12282159251) (lf 15704457322) (lf 12282159251) (lf 12282159251)) (lf 12416639157) (lf 1567303803656044572) (lf 3424553)) (node (lf 2885984291) (lf 1548465) (lf 135805324288199) (lf 3457383)) (node (lf 92919941079177) (lf 1044949476249731208) (lf 69826572574767) (lf 1015813))) (node (node (node (lf 1433745) (lf 12080611380) (lf 1433745) (lf 1433745)) (lf 3959857203) (lf 14765670596) (lf 14093884496544902529118)) (node (lf 12349243528) (lf 94905178124557991190806554) (lf 12913148743045081579550) (lf 3408183)) (node (lf 99517145063587) (lf 13490495683) (lf 57731273269289) (lf 3252619)) (node (lf 102816082665643) (lf 1053955576194228418) (lf 13577312605488510992432) (lf 13422878792)))) (node (node (node (node (lf 1597603) (lf 12080783412) (lf 1597603) (lf 1597603)) (lf 7315234853) (lf 5436465227) (lf 1859795)) (node (node (lf 5570207763) (lf 12483280954) (lf 5570207763) (lf 5570207763)) (lf 11363464594523139899412) (lf 1108007568553951382) (lf 3178765)) (node (lf 1286173) (lf 11658617006051033448476) (lf 1892579) (lf 3490121)) (node (lf 88859811120685952352403462) (lf 118211393167559) (lf 131407546245323) (lf 3473791))) (node (node (node (lf 1237127) (lf 1187952) (lf 1237127) (lf 1237127)) (lf 4228243499) (lf 16040714439) (lf 16577781943)) (node (node (lf 10537312403) (lf 126458467762266) (lf 10537312403) (lf 10537312403)) (lf 135802505322663) (lf 121510733373595) (lf 3211543)) (node (lf 4228112407) (lf 11732696719070832541726) (lf 129757540286628) (lf 3277149)) (node (lf 1384489) (lf 99135754527527676485877828) (lf 68727060930637) (lf 14362001413))) (node (node (node (lf 1417373) (lf 11275272232) (lf 1417373) (lf 1417373)) (lf 62125695688745) (lf 6107586627) (lf 8523833403)) (node (node (lf 14429905047) (lf 1015920) (lf 14429905047) (lf 14429905047)) (lf 1515703) (lf 14832853197) (lf 3244331)) (node (lf 6644129827) (lf 5570617411) (lf 9076870068535266394310) (lf 3457387)) (node (lf 128104984289445) (lf 12175256455500821782594) (lf 69826438324271) (lf 1187847))) (node (node (node (lf 1695879) (lf 117659958689846) (lf 1695879) (lf 1695879)) (lf 3691405347) (lf 14765555860) (lf 115457101795695841518534718)) (node (lf 50029859659795) (lf 105015911276699) (lf 14967038159) (lf 3391803)) (node (lf 99517413531813) (lf 13758963909) (lf 66527500509225) (lf 3449251)) (node (lf 129205167038635) (lf 7315497035) (lf 1007735) (lf 14630838362))))) (node (node (node (node (node (lf 286739) (lf 917511) (lf 286739) (lf 286739)) (lf 837765199746654370) (lf 14027432139) (lf 811091)) (node (node (lf 1187857) (lf 12214796342) (lf 1187857) (lf 1187857)) (lf 12148170899) (lf 52232641470487) (lf 3227907)) (node (lf 102815008792731) (lf 9224227824150619963546) (lf 1827037) (lf 3277117)) (node (lf 1368103) (lf 56629748359235) (lf 128108541313192) (lf 3219847))) (node (node (node (lf 303109) (lf 13422362641) (lf 303109) (lf 303109)) (lf 15906218155) (lf 6375989319) (lf 8523817079)) (node (node (lf 10134659219) (lf 13422690376) (lf 10134659219) (lf 10134659219)) (lf 846776247694688404) (lf 189124053770312) (lf 3326221)) (node (lf 6241624093) (lf 103916399665309) (lf 15504007363) (lf 3211601)) (node (lf 127005338443943) (lf 127008023044291) (lf 9224444023324234498218) (lf 1089553))) (node (node (node (lf 9740205138888510980100) (lf 1032209) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11879702699) (lf 62127843418185) (lf 1693419988264484920)) (node (node (lf 12147990677) (lf 14630764634) (lf 12147990677) (lf 12147990677)) (lf 9076653869361651826838) (lf 9224371956933029675162) (lf 3277083)) (node (lf 14966579355) (lf 12819292335) (lf 108203214782563847118798886) (lf 3195235)) (node (lf 89462576903014139050622984) (lf 128106595147973) (lf 1957999) (lf 15436128358))) (node (node (node (lf 385041) (lf 109963242962996) (lf 385041) (lf 385041)) (lf 97318524526761) (lf 1728659) (lf 16846250171)) (node (lf 10134659209) (lf 1515689) (lf 52232909938767) (lf 3309873)) (node (lf 12013887651) (lf 15235326147) (lf 9076870067985174806694) (lf 3441009)) (node (lf 8560118005452542083208) (lf 129206375243971) (lf 131407411994799) (lf 12080021511)))) (node (node (node (node (lf 1335429) (lf 1015815) (lf 1335429) (lf 1335429)) (lf 3288703019) (lf 14027432133) (lf 2056439)) (node (node (lf 1187977) (lf 117660227125306) (lf 1187977) (lf 1187977)) (lf 12550824099) (lf 103367511432038939215151126) (lf 3449251)) (node (lf 120409073885339) (lf 33539064504365) (lf 1859683) (lf 3309887)) (node (lf 56628003282983) (lf 56630687883331) (lf 61030076801099) (lf 3441021))) (node (node (node (lf 1613957) (lf 14630469649) (lf 1613957) (lf 1613957)) (lf 15906218149) (lf 14027448519) (lf 8523800679)) (node (node (lf 12013756563) (lf 119861129461846) (lf 12013756563) (lf 12013756563)) (lf 34638441930775) (lf 51133398278171) (lf 3260687)) (node (lf 14832345237) (lf 1564735) (lf 15638225093) (lf 3424599)) (node (lf 127005875298467) (lf 8486466157489704943750) (lf 9224444022773874507946) (lf 12080021509))) (node (node (node (lf 368657) (lf 102265856147496) (lf 368657) (lf 368657)) (lf 12819226795) (lf 14027448521) (lf 2056315)) (node (node (lf 10256632915856606773254) (lf 15436054630) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 66524279136309) (lf 1810525) (lf 3227943)) (node (lf 999903581552459926) (lf 860289795624386718) (lf 135805726957799) (lf 3359079)) (node (lf 89464347826477860678582280) (lf 936859236700815496) (lf 62129856897103) (lf 1089648))) (node (node (node (lf 647215) (lf 128654940913716) (lf 647215) (lf 647215)) (lf 797232803100295312) (lf 14698569923) (lf 1711436586065690684)) (node (lf 12349259924) (lf 94905178124558541550665770) (lf 69825364451359) (lf 3424565)) (node (lf 29140078370853) (lf 8338874188302428700867) (lf 62129454243881) (lf 3391859)) (node (lf 10994520702001000833058) (lf 129207314800843) (lf 62129856946225) (lf 12482723847)))) (node (node (node (node (lf 1597575) (lf 11274616849) (lf 1597575) (lf 1597575)) (lf 4094042157) (lf 15906611405) (lf 2056419)) (node (node (lf 1543675923) (lf 12483166266) (lf 1543675923) (lf 1543675923)) (lf 11363464596172608782372) (lf 122609976533143) (lf 3383707)) (node (lf 120409073868947) (lf 68723570860061) (lf 7181459523) (lf 3211591)) (node (lf 56628540203047) (lf 113812943986883) (lf 109412288176133265261412394) (lf 3383707))) (node (node (node (lf 319495) (lf 15704342545) (lf 319495) (lf 319495)) (lf 3288719403) (lf 14966972619) (lf 7986798647)) (node (node (lf 1243008891726479364) (lf 14362280022) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 93696104703966975552176150) (lf 104576584816600607743361050) (lf 3195157)) (node (lf 2080595991) (lf 69823216672815) (lf 129757943185604) (lf 3391835)) (node (lf 8486322021408760414342) (lf 44535120453641) (lf 62129722712109) (lf 12482723845))) (node (node (node (lf 1679505) (lf 126455112319016) (lf 1679505) (lf 1679505)) (lf 16040583343) (lf 6107619411) (lf 8389615675)) (node (node (lf 14429642899) (lf 15704490090) (lf 14429642899) (lf 14429642899)) (lf 101717107974313) (lf 1810651) (lf 3457321)) (node (lf 6644080675) (lf 104466222612656) (lf 135805324288167) (lf 3539303)) (node (lf 97318121824393) (lf 1663051) (lf 69826438324327) (lf 1089660))) (node (node (node (lf 1695889) (lf 12080627764) (lf 1695889) (lf 1695889)) (lf 3557187619) (lf 14765670548) (lf 14093884496544902529086)) (node (lf 1269787) (lf 105016045559963) (lf 14967070935) (lf 3424567)) (node (lf 11342749859) (lf 13758931139) (lf 66528037642313) (lf 3375481)) (node (lf 129204361732267) (lf 1053962173398221003) (lf 13577312605488510795824) (lf 14362001415)))) (node (node (node (node (lf 873787397950718084) (lf 12214255633) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315365933) (lf 5436465223) (lf 1859763)) (node (node (lf 1812127763) (lf 117661166649416) (lf 1812127763) (lf 1812127763)) (lf 11363464596172608667668) (lf 1108003719927611542) (lf 3195149)) (node (lf 4093878299) (lf 12685107381) (lf 1925347) (lf 3162443)) (node (lf 96218610196643) (lf 127007486189767) (lf 138004616011947) (lf 3539327))) (node (node (node (lf 1368199) (lf 983057) (lf 1368199) (lf 1368199)) (lf 4228243495) (lf 16040845519) (lf 16577650871)) (node (node (lf 12147925139) (lf 128657491050586) (lf 12147925139) (lf 12147925139)) (lf 7010591510958326464662) (lf 122610245001371) (lf 3227927)) (node (lf 6375596055) (lf 11732696719070832476190) (lf 129757942939812) (lf 3318163)) (node (lf 31339370061863) (lf 99135754491495030974873608) (lf 68727060930605) (lf 14362386518))) (node (node (node (lf 1679517) (lf 11275305000) (lf 1679517) (lf 1679517)) (lf 62125695672361) (lf 6107586579) (lf 8255266907)) (node (node (lf 118208171532435) (lf 1032304) (lf 118208171532435) (lf 118208171532435)) (lf 12416639145) (lf 14832853149) (lf 3309867)) (node (lf 11208532131) (lf 6644359235) (lf 9076870068535266394278) (lf 3285391)) (node (lf 128105521160357) (lf 12175328513094859710530) (lf 69826438291535) (lf 1105937))) (node (node (node (lf 1433759) (lf 119858981978166) (lf 1433759) (lf 1433759)) (lf 3691405331) (lf 1761367) (lf 3162371)) (node (lf 50031738740763) (lf 105015911211163) (lf 14967038111) (lf 3440955)) (node (lf 11611218085) (lf 1646789) (lf 15638257865) (lf 3473785)) (node (lf 102816082649251) (lf 5436448837) (lf 974947) (lf 15435874311))))) (node (node (node (node (node (lf 548883) (lf 1106032) (lf 548883) (lf 548883)) (lf 1053937981860438178) (lf 13758980293) (lf 811059)) (node (node (lf 139273) (lf 12214829110) (lf 139273) (lf 139273)) (lf 12550856883) (lf 47834326425623) (lf 3293443)) (node (lf 120407194837147) (lf 9224218816401005428890) (lf 1827025) (lf 3162431)) (node (lf 30239321546787) (lf 47834058006599) (lf 1925227) (lf 3375485))) (node (node (node (lf 1122437) (lf 13422960712) (lf 1122437) (lf 1122437)) (lf 11879686309) (lf 7449731143) (lf 8121147495)) (node (node (lf 10403094675) (lf 13422755912) (lf 10403094675) (lf 10403094675)) (lf 846777897163456660) (lf 1794139) (lf 3162383)) (node (lf 10537361557) (lf 12685058221) (lf 15504007331) (lf 3342673)) (node (lf 127005875314855) (lf 127008023109831) (lf 8781713157805590528170) (lf 1187973))) (node (node (node (lf 13490266249) (lf 1187966) (lf 13490266249) (lf 13490266249)) (lf 11879702695) (lf 12396576851988690042896) (lf 1693419988264353848)) (node (node (lf 1237015) (lf 128658296356966) (lf 1237015) (lf 1237015)) (lf 9076653868811560468630) (lf 9224371956933029609626) (lf 3227941)) (node (lf 12819095703) (lf 12819292319) (lf 108203214755541699262988326) (lf 3228003)) (node (lf 89464347826477860678582308) (lf 110514274869385) (lf 62129856929895) (lf 15704342533))) (node (node (node (lf 647185) (lf 117659824472116) (lf 647185) (lf 647185)) (lf 11879702701) (lf 14698602707) (lf 16846119099)) (node (lf 12416376981) (lf 1531963) (lf 69825364451415) (lf 3326257)) (node (lf 8338730055520019054755) (lf 13624729795) (lf 1908841) (lf 3457393)) (node (lf 8560118009301034123400) (lf 129207314784459) (lf 131407344681134) (lf 12080701492)))) (node (node (node (node (lf 1597573) (lf 1106044) (lf 1597573) (lf 1597573)) (lf 3020251173) (lf 15906513101) (lf 2023651)) (node (node (lf 1450129) (lf 119859250413626) (lf 1450129) (lf 1450129)) (lf 12550824083) (lf 103367511405016791359471638) (lf 3482023)) (node (lf 102815008776339) (lf 33539064504349) (lf 7181492323) (lf 3350935)) (node (lf 56628540153895) (lf 56630687948871) (lf 109412288176133265261609034) (lf 3473789))) (node (node (node (lf 1105927) (lf 14630920282) (lf 1105927) (lf 1105927)) (lf 15906349229) (lf 14966989007) (lf 8523800663)) (node (node (lf 7748434236364146507923) (lf 126458199326806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 34638307581975) (lf 104576584825608357357961290) (lf 3293455)) (node (lf 14832607389) (lf 69823216705591) (lf 15906709701) (lf 3490135)) (node (lf 127005875364007) (lf 1646665) (lf 1941613) (lf 12080685108))) (node (node (node (lf 630801) (lf 109962437656616) (lf 630801) (lf 630801)) (lf 16040452267) (lf 14027432137) (lf 8523849851)) (node (node (lf 10256777031044682629126) (lf 15436071014) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 66524279136297) (lf 68725718605901) (lf 3309863)) (node (lf 1335331) (lf 1564857) (lf 131407277777095) (lf 3408231)) (node (lf 89464347826477860678565896) (lf 1044945627757707400) (lf 62129856897071) (lf 983045))) (node (node (node (lf 9961593105864873607174) (lf 12080513076) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1466419) (lf 14698569875) (lf 1711436586065559612)) (node (lf 101165137297544) (lf 94905178124558541550665754) (lf 69825364418639) (lf 3522869)) (node (lf 10773096719422698307588) (lf 1613893) (lf 66527500755017) (lf 3424627)) (node (lf 10994736874783114616866) (lf 129207314768067) (lf 62129722695761) (lf 12483354682)))) (node (node (node (node (lf 1335443) (lf 11275477032) (lf 1335443) (lf 1335443)) (lf 7315267629) (lf 8707854109071898132676) (lf 2056403)) (node (node (lf 1812111379) (lf 12483231802) (lf 1812111379) (lf 1812111379)) (lf 11363464596172608782356) (lf 1108007568553951430) (lf 3178761)) (node (lf 837756402579759250) (lf 68723570810925) (lf 7181459491) (lf 3342663)) (node (lf 88858040197222780681601030) (lf 118210990497987) (lf 109412288176132714901618730) (lf 3408255))) (node (node (node (lf 581639) (lf 15704662122) (lf 581639) (lf 581639)) (lf 3288719399) (lf 16040714443) (lf 7986667575)) (node (node (lf 12147925139) (lf 14362312790) (lf 12147925139) (lf 12147925139)) (lf 93696104730988573316399126) (lf 104576584825607806998102042) (lf 3227925)) (node (lf 4228112411) (lf 69823216672799) (lf 129757943185572) (lf 3440987)) (node (lf 8486322024707362447494) (lf 48933166964745) (lf 68726792478797) (lf 12483338298))) (node (node (node (lf 1417349) (lf 128654135607336) (lf 1417349) (lf 1417349)) (lf 8781505959783715651750) (lf 5839151171) (lf 8523833451)) (node (node (lf 12282224791) (lf 15704506474) (lf 12282224791) (lf 12282224791)) (lf 12416639157) (lf 14832853197) (lf 3162411)) (node (lf 2886000675) (lf 1597507) (lf 128108608413863) (lf 3391851)) (node (lf 128105521160359) (lf 58829979623499) (lf 61030076833839) (lf 1032197))) (node (node (node (lf 1302663) (lf 102266795671606) (lf 1302663) (lf 1302663)) (lf 3557187603) (lf 14094467220) (lf 14093884496544902398014)) (node (lf 17044376608787) (lf 103916399648939) (lf 14967070927) (lf 3522871)) (node (lf 11611185315) (lf 1614019) (lf 66528037642281) (lf 3408249)) (node (lf 102815948431523) (lf 1679437) (lf 13577312605488242360368) (lf 14362402902)))) (node (node (node (node (lf 1089541) (lf 12215001142) (lf 1089541) (lf 1089541)) (lf 11879686315) (lf 6376005711) (lf 1728691)) (node (node (lf 5570224147) (lf 119860189937736) (lf 5570224147) (lf 5570224147)) (lf 846777897163571364) (lf 1108007568553853078) (lf 3244301)) (node (lf 6241361947) (lf 12685107373) (lf 1859779) (lf 3195211)) (node (lf 100616656707747) (lf 127008023060679) (lf 138004750229707) (lf 1105925))) (node (node (node (lf 1630343) (lf 1187960) (lf 1630343) (lf 1630343)) (lf 7449468967) (lf 8781650092566125297862) (lf 135805122822326)) (node (node (lf 12147990677) (lf 14630649946) (lf 12147990677) (lf 12147990677)) (lf 9076653869361651925158) (lf 120410684874907) (lf 3277079)) (node (lf 6375858207) (lf 12819325111) (lf 1892455) (lf 3342687)) (node (lf 31339370061861) (lf 99135754527523827993837576) (lf 15906726093) (lf 14630469637))) (node (node (node (lf 1679533) (lf 11275321384) (lf 1679533) (lf 1679533)) (lf 11215841098488869093392) (lf 1761491) (lf 8255266875)) (node (node (lf 118209782145171) (lf 1015928) (lf 118209782145171) (lf 118209782145171)) (lf 12416622761) (lf 1810637) (lf 3457327)) (node (lf 11476967587) (lf 6644392003) (lf 8781695141208057757862) (lf 3342703)) (node (lf 128104984289417) (lf 113813212455107) (lf 69826438291503) (lf 1187975))) (node (node (node (lf 1695903) (lf 126456051843126) (lf 1695903) (lf 1695903)) (lf 12282405043) (lf 52232775721031) (lf 3187075)) (node (lf 50031738707987) (lf 7010609527555859234970) (lf 122610245099727) (lf 3506491)) (node (lf 12148088997) (lf 1679557) (lf 15638257833) (lf 3506553)) (node (lf 129204361715875) (lf 6241787981) (lf 1007715) (lf 15436144742))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 983047) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1053944579064430763) (lf 14832738507) (lf 679987)) (node (node (lf 401425) (lf 12214845494) (lf 401425) (lf 401425)) (lf 12282388643) (lf 52232641372183) (lf 3350935)) (node (lf 102814874558611) (lf 9224227823600260169882) (lf 1810641) (lf 3211583)) (node (lf 56627600613411) (lf 56630151028807) (lf 61030211084331) (lf 3391869))) (node (node (node (lf 1220741) (lf 14362001425) (lf 1220741) (lf 1220741)) (lf 12685025453) (lf 7449862223) (lf 8121147479)) (node (node (lf 12013707411) (lf 13422788680) (lf 12013707411) (lf 12013707411)) (lf 1499191) (lf 52233044189259) (lf 3211535)) (node (lf 12684861595) (lf 12685058205) (lf 15772442819) (lf 3359063)) (node (lf 100617059360931) (lf 7896134315035445444742) (lf 9224444023324234301610) (lf 11274616837))) (node (node (node (lf 7379454313395251101828) (lf 98967321215016) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12819243183) (lf 12396716465226540220432) (lf 13872496543862660726840)) (node (node (lf 47832446984211) (lf 15435956326) (lf 47832446984211) (lf 47832446984211)) (lf 1515577) (lf 9224362949183415074970) (lf 3309861)) (node (lf 14966579351) (lf 105015911309487) (lf 108203214782563847118569510) (lf 3309923)) (node (lf 89464347790445215167578120) (lf 128107132035271) (lf 69826572574827) (lf 15704563818))) (node (node (node (lf 385055) (lf 119858847760436) (lf 385055) (lf 385055)) (lf 11879702697) (lf 14430134467) (lf 68726792364093)) (node (lf 12416360585) (lf 34638710399003) (lf 52232909938719) (lf 3375413)) (node (lf 1351717) (lf 14161600707) (lf 66528037642343) (lf 3482023)) (node (lf 8560118009301034107016) (lf 120410416439491) (lf 131407076245678) (lf 12214255623)))) (node (node (node (node (lf 1204359) (lf 1032199) (lf 1204359) (lf 1204359)) (lf 4094009387) (lf 14832738501) (lf 2023635)) (node (node (lf 1712273) (lf 126456320278586) (lf 1712273) (lf 1712273)) (lf 6863008549520194945170) (lf 103367511432038939215052822) (lf 3514795)) (node (lf 120407194820755) (lf 68723570860085) (lf 6913024067) (lf 3547567)) (node (lf 56628003266595) (lf 98530627489893313900199942) (lf 109412288176133265261609002) (lf 3539325))) (node (node (node (lf 73735) (lf 15435874321) (lf 73735) (lf 73735)) (lf 8707709976289488486564) (lf 16040730831) (lf 8523800631)) (node (node (lf 1220629) (lf 128657222615126) (lf 1220629) (lf 1220629)) (lf 93696104730989123407855654) (lf 104576584825608357357961242) (lf 3326223)) (node (lf 990895282651873428) (lf 69823216705583) (lf 15906709669) (lf 3227993)) (node (lf 6715398561535624495238) (lf 48933703852103) (lf 68727060930667) (lf 12214255621))) (node (node (node (lf 630813) (lf 117659019165736) (lf 630813) (lf 630813)) (lf 12819226791) (lf 941365585509941392) (lf 8389615723)) (node (node (lf 10671546515) (lf 15704391786) (lf 10671546515) (lf 10671546515)) (lf 66524279119913) (lf 68725718605853) (lf 3375401)) (node (lf 2617548835) (lf 1548473) (lf 131407277777063) (lf 3424615)) (node (lf 97318121824421) (lf 1044949476249747592) (lf 69826572574799) (lf 1089656))) (node (node (node (lf 1302673) (lf 12080578612) (lf 1302673) (lf 1302673)) (lf 3691421747) (lf 14832672917) (lf 69826438225983)) (node (lf 12349259912) (lf 94905178115550791936065562) (lf 69825364418591) (lf 3359031)) (node (lf 95119098552483) (lf 13490495683) (lf 66527500754985) (lf 3473779)) (node (lf 10994736881380184383522) (lf 981897982156300482) (lf 13577312605488510992464) (lf 13422362631)))) (node (node (node (node (lf 1597587) (lf 12080021521) (lf 1597587) (lf 1597587)) (lf 4094009381) (lf 1695823) (lf 2056371)) (node (node (lf 3422724115) (lf 12483264570) (lf 3422724115) (lf 3422724115)) (lf 11363446580124630417428) (lf 999917328870719638) (lf 3227913)) (node (lf 981871590655615122) (lf 68723570810909) (lf 13060772241828601151522) (lf 3457353)) (node (lf 88859811084653856798556166) (lf 127007083520195) (lf 138004750246123) (lf 3441023))) (node (node (node (lf 1122439) (lf 917521) (lf 1122439) (lf 1122439)) (lf 4228259887) (lf 14966972615) (lf 16577781975)) (node (node (lf 1220755) (lf 14362329174) (lf 1220755) (lf 1220755)) (lf 105015642841239) (lf 122610379350219) (lf 3277077)) (node (lf 6375596059) (lf 11732412989545260630046) (lf 127558517031076) (lf 3490139)) (node (lf 8486322024707295297670) (lf 57730333810761) (lf 68726792478765) (lf 13422862408))) (node (node (node (lf 1679493) (lf 11275206696) (lf 1679493) (lf 1679493)) (lf 1450033) (lf 5839151123) (lf 8523833435)) (node (node (lf 14429708439) (lf 983152) (lf 14429708439) (lf 14429708439)) (lf 12416639145) (lf 14832853149) (lf 3195179)) (node (lf 6644097059) (lf 5033746499) (lf 131407143297191) (lf 3441003)) (node (lf 97318121808009) (lf 58829979607107) (lf 69826438324303) (lf 1089662))) (node (node (node (lf 1433735) (lf 109963377180726) (lf 1433735) (lf 1433735)) (lf 3959873587) (lf 120960373522580) (lf 14093884494345342271550)) (node (lf 50031738724379) (lf 103916399583387) (lf 14967070879) (lf 3359035)) (node (lf 12148056227) (lf 13758963909) (lf 62129453998121) (lf 3424633)) (node (lf 129204227498147) (lf 6241755211) (lf 13577312604388730732592) (lf 14630469639)))) (node (node (node (node (lf 73733) (lf 12482723857) (lf 73733) (lf 73733)) (lf 11611234469) (lf 7449747535) (lf 1126035161941164210)) (node (node (lf 5570256915) (lf 126457259802696) (lf 5570256915) (lf 5570256915)) (lf 846777897163571348) (lf 9076798001593970114710) (lf 3260685)) (node (lf 4093878293) (lf 12685107357) (lf 1859747) (lf 3342667)) (node (lf 127004935774371) (lf 118211393151171) (lf 131407411765419) (lf 1089543))) (node (node (node (lf 1122313) (lf 1015825) (lf 1122313) (lf 1122313)) (lf 7449600047) (lf 1712209) (lf 66527500640313)) (node (node (lf 1286293) (lf 14630715482) (lf 1286293) (lf 1286293)) (lf 9076653869361651925142) (lf 9224371956933029675210) (lf 3162395)) (node (lf 10671579287) (lf 12819325103) (lf 61029942616103) (lf 3514795)) (node (lf 26940786647049) (lf 99135754527527676485877768) (lf 15906726061) (lf 14630821978))) (node (node (node (lf 918828892453732484) (lf 100067638165556) (lf 918828892453732484) (lf 918828892453732484)) (lf 11216124826914795126800) (lf 1794259) (lf 8255135803)) (node (node (lf 118209782210711) (lf 1032312) (lf 118209782210711) (lf 118209782210711)) (lf 1515701) (lf 1810589) (lf 3178801)) (node (lf 11476983971) (lf 13356277955) (lf 9076843046387410583718) (lf 3375473)) (node (lf 6789194545579406164104) (lf 129206509478091) (lf 110620845065368920025317422) (lf 11274616839))) (node (node (node (lf 1695919) (lf 128655075131446) (lf 1695919) (lf 1695919)) (lf 12550840499) (lf 52232775720983) (lf 3195139)) (node (lf 10404224882845128286226) (lf 9224227824150620029098) (lf 122610245099679) (lf 3522875)) (node (lf 12148121765) (lf 1630279) (lf 128108608430249) (lf 3539321)) (node (lf 129205167055019) (lf 7315529805) (lf 1007699) (lf 15704342535))))))
set_option maxRecDepth 524288 in
private def p2358505 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11da504c06d01961aac3ad86bc940f09c41494a058c9a19a24f5c08f01160dfc1c489ea9407030414f40bb81760a7a37ac70f0de9280626982e693ff195433940ab815604524fec51913df09f430f49e38c76271e06c849893770b1c07748e98c6e27ba369c9470ce11a264e0867085d3067c2ad42e7908a014c41688410ca20b9c174845d0a0602340388073099620f43698831138e1a2440c89bb0c861dd43bb87890ef21e1c3cb86690cda27742d68309104220e42f385c913da249c41a832b0a36198c2d0835307de0d841b2847501ca125a344c83d0996140c17486d31062271c42088e90c1a184431d881d13b2190c3ba87890f0e19a433685ad061211742818689018211d429882a28d1311743d287dd0d1214cc29a849706ea05dc069801a938f15942b689c691d31b4c22e849508ba278c1af88e893c71f7403983a912270dec47446d3907a210436989e310311b4e22e8637092a0e8c489878b0ef21ddc4dd86d3107126ee4ec89bb1039244e3d287dd13ba20844898839069e27b441a49f586560af2344c7dd00e624d44ba8532869f146c331861e85d32114311883c85cf20a4173862710790b9e422883d105220b4420865108a613944ff88250942132c41c89fd13ea190441a87750eee1a243c48779069e1e1c399879705d219b425786750cc60b9c41049ff926a27fc2b285810ce220f440a87970ef21ddc32189e3059e20624ffc9350af620c44f8c5c910710ba64148841105a132c41c883d13fa0ba432186410942278c4128819126a0b3c4f842e98ca21dd417487890b5a1e1c33449fd8aca15cc4e3c9351049162e4a3864285d3139422987750eee1dcc3c487790f261ccc3cb86570b1612bc33a826d01e60cac17489c6926b023c04589348ecb1d9c3b249fb88ba12524fcc51902fa15f429b49838b920e244c18670855b0ab42a346a98d5201b24fbc389091927d62b989ed12aa19024f9c5790c9127c62c088148da7190c47786d30ae620c4414882513df117447f49ed8c9e16bc33449eb879620924f4c77511dd279e1ba85330a9a0daa4f2c5ff0915278e04589e181820b7c07849dd8ca60c3c33646d38c4e023c04586d30c8612842b289dc93bf063415949dd926a20924edc74b0f091e462f786938f221e4c3af46898c9a02343b987750d261a243c887870cea19b4195830906a5276604582c7059620644ebc0c101e127564c2866c93a7261433849d18b8a273e2868540939b0a1417f49cb81760a8a4e4c0d91259271e1808820936719544d949c5831a150a4e1c2af0f2e1bce3bc86f293831e5c3a7c7790e9d26fe06c89bd85b203ba4ddc08b058e26e22c5c6570e621da43c884ad0c1219c41e9850b0b16170c2d088349373036407749b792fe1dca4dac0ef0d260314393848a9367171c33849b18c26182c4d7c1ab0ac526b60d5855e9357174c2a049a98ba6150a33fc7830cfd1a9e353806c8d3309bc15845958b2a163c1fc83d88cfb1a64028467b8cfa19ea4d3c38909111c6e3c0871a934b117c26149a38c9a19b43c286930f2224024d0c2d7034a07924cfc40d081614ca4cec2d70579266e3e189998a3214da4cbc2e301dd26561cd855893270dc429b4991833a0b024c7c61d057d26363cb868b0c811c5e3b387169317060c2b1498983560b024c3c669130b25143c2498392661222395c7790e55260606080ea92ff1e4c393497d80da0cdc384c6ab0eb61c22380c7830e0125ee313850d0ace25e61c4854092cb10744b2497784ce0d4a39ec27f06360a72357c73d0d0f01b434386ae92eb0d7c1d449738c56176c338497184de0a5a368c7790da125be47b866c92db0dec29948f791ee1baa4acc33d12b125ae0d2855a92a3008c010895092d30e742ac4967849e02024b2c41f0ce11ba63c486e892c70dec29b468b8d161dda35fc7810d7d258633a84270ce51b063c186c092bf1474230837507ba0daa4aec489084a19c24adc5cf0ce1256614282be8da7189c322468d8d1a1b4a4abc66d12ab1dd44a9c7890f0d25461388296929f138424c493b92761b4a4a6c5c30ab51bb622f84d309851a4634886ec9297172432489498ce6251e3b989458f261e424a1c74b0ee525062fa893f8eee1de43b1493d8e2e24ee3b3877a8d971dc4365493985d61bde34986f6926f0b44160493586f60f4238cc77d077a1a3e347871892671cac3bc879692630dec29c492f8c62114c271838d091124b622e849a92432484374492b84e20c3c149474b8f261d2a119c12d081e017a0f5c23303d5249621c8924925308042d549278c4619ca492c2530101248e28f861e92431e243ba491f8192031c48e47518ece1d4248ec191032623ee47d800692370a4c48cc1670a71245e18081490985245608984c292270a2c146801a9223168c2d5822d0812017a353c6a70d370144340c6810d35243e2e285428cf719ec003490d8a4e0fb42d4490b800e014433d87810d31242615787730ddf1e4c377490784fe0c6c18049058ace1902481c61b0c2223b2480c62f065a19ca47fc39d092923f6318854091f701b433f87830d4d23e6353806c91ef1a2c3c548f586c60d842d048f3833e157a478c0d9093523be2b386250c8523b60d2855e91d705c415048e9818211d2473c8690ace21b2472c877094221e2471c027014a049408a806f00bd) (q (ReplayFast.packedGroup 6 0x6344d44ab38042008c14b4ab1926619c2557c32d05612ab621c83a6955711841ba836a95530cc419786a6954f186c15f4aa581fa242a416c82d0026003c0088742953b2a7407f4aa38cb2197c46146bb8d761aa2550c28703612a7e39f8794953b1b0447c4a9b88a6122a54cca99059a0b3c42f4a99908e0b2c4244a978cb2195c4464a9584ee0aba216c42d086e0f3a549ca2106d2126a548c201145d2a3e0618327053d2a3632086230c52221a545c24d04a20592544c1a90ac52a1e03f8433150b16ac3ce82029507194c32788909503288c3204a7f886e10cc1b54a21807a00e424d4a1f886e0eaa4d4c50d0c5626a24a5c811110226cc43f48e38b8a1632408c62f065a19d2406c029004e0a82404c529100b0a0430f48018ca6193444c47fd88c2149c30f47f986ee0f2a3fac5230ab11fc604580468fdb1f3c41e805e8fd3117c28d837507da11dc2d0879d098e16f447147e58032058c1f785aa8fc300ac1ba87be8fbb11d409584708fb70a0c231861e8f8f037415f47bf851e00e401d82ba8f7700f401d8562890b121415947a58a721e4e0ae87928f3b168411185aa8f27087c0c0478991ea146c1be83ef0b411e0e3128a1e8f03159c4a5401b8f96006a3bcc7bb0ef11dc63d887708edf1f4c3b7476d8f9e1db23b5c7d70ed51da63e387688ecf1edc3b3475b8f5a1d6a3a4c7c30e911d1e3d487468e8b1ed43a247438f7e1d0a3a0c63914411cee3d287408e1b1e8c39d4037804a00da016c79f0059020600e870c808f0094023401f810a007a020c0850081007e017801e808300bc020401380260202008c0110101003e00780808037201400d47798fea006a3b8c7e900351dbe406801a8edb202400d476b9022006a3b4c80100351d9e3f8801a8eb71f9400d47498ffa006a3a3c7e100351d163f6801a8e871fe400d47418fba006a39dc7db003501de03b801a80eb01d400d403d807a006a01dc03b003500de01b801a805b00b400d470d8f3a006a03cc079003500e601c801a80a31c3402846e58e1a1b92036c73b00d9001e39d80068d3f1d6c34f46858eb61a12355c7710d551a0e3b886828e5f1dc439746c58ee21b1235dc7710d751ad63b886b48d2f1dc434b45178f06145a38ec7830e391b5e3c186d68d671e0c35946b18f021ac2382c7810e091b563c086d48c131de4304473f8f121daa399c7890e651be63c486f88e631e4c3a040a18f260282387c7930e611bfe38786fe8e6f1cfc39b472d8e7e1cb2120c767048118263b686088e831da430446dd8ede182228bc7430a2d1ac63a085168d5b1d2428b46ab8e8a145a351c7470a2d090636e824081431ac4050406d8d5a01b234fc6ab00d9014635180508d3b1a7402846858d3e0142003c685000d1a0e3418006925314a43318928949f18b45274a458c5a2912384c5c90e1128be3318a2e943f128450f47778c621dda4f3c52313cd247e018891e9297188c4a5491d80662472393c62d0e4d28763178a1c94df146c537497b8b8a25ea53dc6230c850d2601e8348858715ec1614a21850e2882514c63914f5285631c8a2893fb0b6450a49018c7227f2066c0310199097e043825e84c3021c13040b3804202ca222c65912010976043825c82db008c0b640cb8062032a0cbc033032d06560198194833300cc0cc438f806a0e3a1c8c0350721010e0448444803f007c0214041803e0102223c089088d29f6326892694730b7451c4975807a25d21d5c03d07550e9e01e83a6875300f41d44047806e011a227c08f089d09ae046826a83d7082c0f54925807a24920dac03b036906be01d81ae81c300e407041b3807606ca0dbc03b036d06c601d81b0921b19844864181805206021f8c40507e129ee1428a2894f301140774a7787d612fa53ac3eb0a4217842d047598ece1d623c3c7870c8929ce270850894e3011407849698c6e25a2375c7790dd51d563c4875494df16f42d084050a651e1e3c3877494db050c1804a6b824219b2352c6a500d929a61118204939f0e244e74a67862e19b2532c23f047a0aba531c12105291a86028873b0d4129862728a5f88a6122252ec5ad0a71296e3278a598b5e19aa519ca330bdd295e4d9898513d92956326866a8cff19fc003468184ba014434086e094a708dc11a82ae94a307fc17f4a4f8b8619bc247837f0ab905860b0815f05fd293610282fe94971a4c2f84a49808a0f423c3c7890f0e19aa523c21f05fd29163938640948718cc0c885110a8529062268508947f185430584988e13172c2e6806d0e120cea51ec5d30ce128ee10082fe892f183c24b4a3982fa1cf251bc9430c811dde3bb854093cb0fa41b547778c061232393c7730f261c9c3bb87790f2e27943384a358be228ce3358a3192a61d82517c30705fe049c4884a2d8b5a17da388c7810e2128ae33085a29453069415e4a2784ee0cb41764a25944a18bc31a88b6944b21e431688869447189c3148878944306ac16242c38a320e6c2af42bb8586184415d496b8c7225aa50fc56d071219044db848e943b0cd4277867494371e4448049ad8a4a18e44d64349869224922fcc5f90c02191450cc9210525285e20d8488942b0d1406a82be8ed71dac3044a1382e614d24b3c03b12cd2846013802b08e9283e138826f10e9283622e84728d4b1e0435243f186c20fc2505c0270056) (ReplayFast.packedGroup 6 0x24ac0b48ab7156619640cc87970f2a1a2c4a98b5113ba19ac41d88bf061a133433e86850daa1adc58a80b283330cbc196892b02d22adc138830f052a196433889b30b92173c4aa84530dfa1b240cc8737163600d40188807092226dc5a84737810a021c41d857516a224ec0e546fd8d661b5c0f68ad705de1bec37e86090e6e145c1ae84b495af03f407b80b292ab24ac0b48ab704e20c3c14a88bf15ae2d44186895495af0cbc1988659117e1fdc4158b5116361dd437c8ad69693235c5a48b6b11612b2616c8ac896d70b3c187827108ba2dac14a80af16d311cc23a84cb06f62774451878b0af22da25a4c2cf061e19641388b6b12560a545a48167015e19d435787970f2a22f4345895308a629ec33586090aca16b4285853496d70b3c32c86e70d2225143c7877f0ce2277453d85c3099615e42b788a312d2231a5a4c2cf061e20dc3e4880304e224ac14a8167015e1abc45e8b4911460dec23c8475099618644ee85370f1615945b4c68b14f52d2622982cf0cb215e42508a7b0eea1dcc4a9897f128a27742448671024213341c4838516911abe22f84d308e513c635784f096cf0d9421883a696cb19c44d985c9118908f611e885a96c713ec27c8ad896c3022404385f496bf19641978b598ba219ca5a9c2c9137e220a5a7c37d089d2c9601a803109192c0e34a801e9373143439f496986f62be428c857b13322aec307815b0ab51f4e28c8968847b2d3c3f8865904e2202c41f88dd11b22d4c16787750ef61dcc37486f90eca1bbc4a28ab70fa626e445a89bf110a0cb41588a95088a06144b0813b047a171c03686bb0db6026c59249b989c20b3c46c85750cb2139446089b90ce6171c46989e58cc2117c26984bf0a120fac1f2844e9373139446084e10dd209c4195832d0cde221416c84d301e21424057843f16ae0a523e9cb530ee625144bf88d90fe2196433a88110ce226cc44285c30b92173c16c87d3137222d23e9c885119618e441f832f10160cc434f86bd11a6148445388dd0fe21284581837f0ac606b40d588410fa603c407780b701aa1dbc56c846106ea27925a7cb59169d2d7622e8af896b713945aa88bc96b3138432c88dd11b22d4c16787730dde25145ad86730b86171c2e488d3119614845ac88b50c6e0e742b1849d0306036454a888496b71384195832d110a0b645ac898f11692d662728b5511812d5e2fa830904ae0d4a5aac4d308be2be25a7c659169e2d5433a4b4f969e2d563cb868b16a7237446c82cf16a315d43214b4f8cb219c42e1832f065a0cc419583ad04e2202c41f88dd11b222141678575136617242e7864311a6232c35487750ef6148431c86970d961ba4346801f05b2053c12b835306120a54057857b01d6156c2ac80d103560e5c3b74b4d8a82180c2444b2d850e2cb2188c311169716ec3354b49865e0cc432c868715521d7418885df0b6e19aa0c3c511030e150a58bc57b162d2b7e0b38ade968b0e045a24b4788ba11c2593c237039516260ac858896031a8436d830f04e22c023f0c51b08be198423984710c3e02dc14387e0961723e42e38b2691ef23dc14a4b0192562c2c5804b4588aa12225a1c25b0b7617c25a0c02100460a6259fc5770bdd2cf6395849096770d741ed4add83d2170c2e881ed0db61a844198add105d2c06177816903d90e461ad8390861709c41858b00965f2cbc25f495592aa277259cc46d0512187a4e4c63b139116c622185b10bdd2cde1438b358a52187a599c4af07ee12d2598c39109212cbe0a184c6965b069c15e430d84e20c32595c63709312ca64408afd116125a62bd8968931f18ec06c898f13c50c361868a62964f1b5c0f64b2583da0bc2591c169052d2c863bd87510a8d2c7e17781e914552c76188866b04220baa58dc331065e23e2212c965084a0efa557c277155d206640c800f002600443ad4b198eea1dcc37c894505da12a433a4b178a3225b258ac6f901312c4e16c8b1181b218ec15f4b0f8aca14d2586c13301360402585c13515e1026604a809905de1cfc11c8588927309c418789dd0cd6100449c8b09023a048417682950dd61bea584c4d10d0a1ce2583c0110e8d2c16008876c927309c449c4b03891e122404e80ca960305ac14c4aff8c76036415f892d05760a1c144847106be00ea3f4c66108be20f43e78afb0a361fa405f80b708e228ac3b6837d03ee017a2c4c58903d92bf631d89c695f7117c2394af986f611c257bca07156e2bd60b4890a95e70dd42384af184e22adc14a8685012a1b0c0804939956e084449c86e68dbb1d4436e495d89da2572577c1ed05dd2bb643685c910d12bae43585c710d92ba60af820295cf1bc43ca82b10cea253e062894e95cb0a1c144876a95c318ec2328ae10356127c27e8ad895c70e7424d4ae183560e9456c41cd810a021c0e646bb8562299435d80cc95bf0db429c4add8a4228aa56dc52903ee28aa56cc013001e00ea56bc6c10dae07b41778ad5812a0402569c51b0b7e14e2568c43307e12b3e28888fa959b171c2224ab784e22ada565c5c908892b2606c80ea88b7116c34148f18c7623c2563c82f0ff61a9a4e3c45d138d2b162898ac388b21cfa560c18b030e23ea369c6d30c852afe0b38534957b0b3c3224abb8a6e14cc11581809573036415f4ab7861605ac149414f839a072c0a78198956b))) (q (ReplayFast.packedGroup 6 0x213c272885110ae0c2c335878b0d162d5420d430b90ae16bc1ad885483830c3c138830b0fbe1e9c409830f0cb2277433583110b72070418684cf0d2221443bf8b5514f615cc42641bd82a605b2065c85910ae06f4163832d10920cac32c80cb0f161e1434589450ce226cc2e185c910aa214c20d87a9102a106458b84df09ba16fc02f441b8fe221344df85730836213a20cc7a9083225a4427884d0ae6106e25086408197216442b81bd058e0cb4424832b0f520c3c32c827105ca27743358311099616b42dc85af10aa128c33887970832213c06586eb09a1032e32c86710f321d943ca87330f2e1a2c395832f065a0cc43ef87a71026133c34d86b90dc2097406587ec8833117457f40cb88a6161c31f85f50836106424884b501fa032a2c3c641125e15cc4298b171099134628d84cb0f4e204c4288b090fc22d5409086390b062afc14c44a389960cb4424832b0fbe1e9c40982e50b92173c42987ed0c721f8442841bd861e09c40de830b8f161bac345829314f623bc0b385650ae6214c426851912c506f63ef87a710260c3c32c827113ba19ac18885ad0b5e215428d81bd0ce21e5c375868b052629ec0b38b0e837b16e42e785e9155229ec490830c83330c3c32c827112a61be44ee866b062212a417685b901f7047458440998cb21bec3cb8198808f08f404c80fb037a20f4270830b09460b1c164888309a213944598b53131e18ec4f180d9008e0d141a1846908ce12743b683990021134607d81bd09c20c3c32c8271117e13443c286f7128a0bb433980f30b8e234428bc6610dd9134645f830f0cb219ac2d7835b11a1128e18580fb037a20ec40387cd061e196413884a309d213ac254878b0f0a1bac37b894512562adc1758b5f0ce605a458544a989d613a4187865904e2277418884a9099a133c176869b0dfe23e43cd8b5e894703ec0de830f04e222fc251878b0dd60a5405786ae894703ec0de883b0f9a196449c430b81f606f4270832b065a220c18582c7131e22cc27280fb037a128c3c687650cde138445f84d30a1210fc1ad8b5511a222942d78b3e894720ec40387cd061e1964251430b81f606f441d88070f9a0c3c32c830b0d221e3c251c9dd0cd60c442d784a3117e13a43f644a391a213841adcb5513c90c2e0de832d11061384187830b09ca2bf4459430b84e20a5405786af117d07063428aa90e7213a426841bd861e196413882cf0aea2d443ba877b0ee6254c37486f90eca25144ee866b06222d041498b5f061a16b42dc85af02d206f417582ed0ce62c6409b85c915e22b7441541bd861a09c41878b410cb219bc5b0867d16021b542548aee83330bac2c3867281f7235c16788370f920c3c32c827101f6066437386910dee1e3c17689dd095224e20ccc8d7059e0c3c1388295015e0b3c35788bd09ca22c422e8b6881f70b3c3e584e1065a220407d86910efe29ec2b285790ade228c4638b5b0c721464458839d093a12542af89ad01ba119c01d40fb859e09c41878295015e0cb427086af117a13945944099847a0c3c32c82711692026407d86750f2e1e54375868b12a61be44ee866b06220bac17685ad0b7216bc0cc82cf059220f445988d111062d4c28d8047159202bc14c81671261066608e8271061e2d04495829516a205a441d867d0d0a1b5435b81ed00ce2b5c57840fb86560cb407d82c7059e1f3c41e88b311062d4c31d80d9008e0afc15d861d050e0a2424d8395007503ee18782710d920a5405780fb0f2e1e54345895316a2277445984cb141903ee138830f0d920a5405786590ce203ec41d882716a21dd422e895308e6132c4ee40fb8b92170c19680fb1166220c46487d3029f1fc44df40fb8b9e172455b827115660cbc196830f0cb215d45a887750ef6254c34689dd0cd60c342dc85eb0d3a2aa4365802f029d026611e8b49061e19641388199059e0b243e688071076026433a87970f2a254c37c89dd0cd60c4417582ed0b72047434d867d0d722c24395845301f603f430480cb02b212441ad867a81330664167883b100e1f34187865905ca02643738691128a1e3c33889b313ba19ac18885c30b9e234426585ad0fda1fa445f409986560664167883b100e20f43e682c7061e196413882e50e6e22fc229830b0f2e1e543cc860912a61be43b2850b13ba19ac18884cd099e16b43f6867d0d0a173c36a86b7037a0a640598003013106f60b381c1037a14e42fa837b08822292185c453065e0cc432c8671136617242e786a90e5e0c2c05780f101d6011c06283ad0946122c394895313ba0c443f6430b96360c3c32c827106160a640b487ed13ba1e2c3c286090e1e145c1ae84ac8fdb13342678aa88e6f0b3c1648883058e1abc22f84d3015e02fc05b84710532059c5aa837506fa1db43f6851f0e6e1e544a9866b0b5a16bc29a88d10b0618e43f047378ce226cc2e188d10b7e1fa20ccc6c903311bf637f878e8d930c3c32c82710dce1a4437b89450f1e1dfc33a867113662774335831116a2170c2e788d10b5a16e43e688071076146c55484cf023a2c7c45f4199861e19641388ab3052a02bc35781990cea1e5c3ca868b12a61be45a889dd0cd60bac1768807107622fc265830d099a16b42d781e901fa12ac239847911a22bdc30486190c2a11841be850f0b52168c46485e107dd0666138830f052a) (q (ReplayFast.packedGroup 6 0x1dfa31fc0090c7d08ce004823293cb002456c49b980122b824d3c009152101de004807680eb002403a4039801200e23dfc0090f7d01e600480788077002401d499b8012288201ec00900791eee00487ba92cb00245494931801228ba02fc00900bd24460048910901b195c27286708faf10141f747c38012184430d803b007a15942b387c28f9f15d40be87468f97087c101479f80121e7a3e1c55f0e911ed639f87750c8d1ea6165862904de28643214587883a161a3d1c5210c72158a3cfc5c30b921eec3a447818c6e158a34ac155032d08f616b833d145104ce16b82ba80ab198c29085e31261011e09f8116808313944d9402b89da25ca014c45309ca122a013c6950081009632b84e50ce9007625f843b0b41003616c800b81b22562004c7cf001600240068029003a00ac01287c30a3214e42d681330e8e20343da87d7137229ec3ba89530cd61dba00ec00d00160024099801d004a1f0c014802b0f52009c18482a30eb6146429c80470ed21dbc1878745067a198c17f805503fe09ac02bc2d906a5011e02a80570b0a1702012c7cb13361e04312800d001600240998747101a2d443bd87510eea254c3da802b005200942a0850b0a7216b43b7823d0cd100963c080470c4a0034005800902661d1c4068b510ee6251454287b5005600a41bf80250d9216b43eb85390ce21864270847d134d00961bf802b004a00340058009087e0ebc1e58766808f011c3c0c9b90fad1c2e16c82bc808f1894006800b001204cc3a3880d13ca1d6c5a88773128a1dec3a887650f6a007415387a30f3e00ac01487d70b92011c3c08671027a282c4b283370d921c2c2d6806d0a72108c285854094171894006800b001204cc3a387b5005600a411d82590a8617c42858a5c93cb00743d4802700520b44150480d8f520b1c167880c9373003400580090c9a1dba4b2c01d054e1e8c3cf892712ca19c409e897c933717243eb490f8c9e26e247ec309060123de362816c8fc3108c2a047b782d62bd23d8c4ed070a12223d6c5c713fd17a633a896109e1175e2328742803b00743e7409991ee19aa00ec0990f52009c014801d0f5a0c6c151401d8f621f5c006800b001204cc3a3801d0edd06162eb86a4803b1934165826f0c5e1e8c3cf802b001a002c00e800900521ed453d87750ef61dcc4a98765128a1bbc09d85e90f86266428c857b0a721edc00d85ad0d7619a433584cb062e06142e78a6511f21a6c2668a0b0e8517a616587b514f61dcc37789450ef61d443ba89530c9a09bc31787a300560034005801d001200a40c682af13520ccc3b4851b0a7216b4334866b00360c5c18a85c90d9219c42a383fd0bd11ed601580290aca15bc4cd413b8c5e0cd4158813b0ce91b9e04a80fe8d770c545a541858ae6193431787a30f3e00743388a7d0bde04f4199844108861a9a099c2e311f90266004800b001a1dbc3da87cf0f6204cc3d687d713ca196419682770c5e1e8c3cf86bb0c8a1dd43b9868b12a61be44a286ef14fa20444b082b1055e299409d806d0db6196413b832d163a18bc3d48027001a002c004802905420a8c16e83090e8e19ac1758185013207b235dc62f005600a435d87730c86159450886190a6d1aee32c832d04ee18bc3d48027001a002c0048029128a1bbc40882b1055e138423f80c50ef2117424c863705421d2416e87e082671f5c32c832d04ee18bc3d1879f001a002c00e8009061e243c3b68ab702660a5437386eb128a1bbc37b878b14fa20444b082b114ca0bb458e89dd0cd604ec3528401023a19f2099c30f0cb20cb413b862f0f461e7c11e89dd13461e2c3c286f3128a1bdc158881112c20bb4049813308fe1aea11ec4cb04792ade1878659065a09dc31787a3003a1e1c322877512a61ba437c89dd163a2c6418684011611282e22f8a0a95530b7c15047038d0a1c0c18c4a858c1e2842398c7310ee527963d482c70596203640687ac938f17bc32083af0a81269e24a877892d30c3c3c3495583420d0c15d493986662994493493183fe168a490c64d0b9228d2487c2c711fb009c01280f08fd30e243cdc50d0f351f860c687468fa710cc26347a98c3a28423d3c631134d1e6e2e288fc8eff16fc2de805e8e73063428782b3018e1a0a39bc36708560eaa397c38b071a23ea394c35f07551c3e1808221060d1b262f7893f0c851a460be85348c7f05f42df85bd053a0a84094805e8bd300d434d85e88bd7148c29287688bd3108c2c3c13d11f1145e158823b0565134622a8381091908ce239823308e912a62c080450799128e286890e8837185c30d8a8488330044009803886b713a44b940e786f62be423c860f0c3a039c07182be861715e453d423d804e00ac23c4159811202141e08822819708f4023885701960562106c921052905660ac88588333054410681ec82b31f7c3d38813061e196413881590cea2d7c339896109c206642e385c90eea2154429830b0f161e1437586f705d60bb407981370d521b141ad8a990c72271c42784e50a2e21421adc29302a208340b6430b8fbe1e9c409830f0cb219ac25485e910a229ec5aa841b1531056618782710f2e1e5437589530df22774335831105d60bb42dc811d0d0a1a8458486b70d8e12ac304815902da070656b82988197216406584e1065a21241958857061e19640e082c7131e) (ReplayFast.packedGroup 6 0xcb413b82b4819f033c03a49d38c9a281431789d29603067c0f14aff8e7e1e5433c4af789de19d409c849095eb218413b885e95e302a408a441980a6003c20c4aef81ae1262574c0530022004c007876e95c705144924ad7808a079a563c25110892b1606f8498908b014c422498b84ee262a560c29101950f7629383dc935718ac4d549658c1a25923e3c2890f8d1586029812500bd15762b0855c931718bc4c54a19862e2862065c1b9019525a632989688e5f00d43974abf8522032a55bc0331581252e32c894a88b718c422d43dd87ba2b5a4aec62d12b91ca62b6872895571f045634aa18c4619c2188c6530621196e32d8ac4950f10ec54349ab8a1a26aa4b2c61912c9279e23089e6904b194c41247e98ad21fa254fc5d3157d00963168024805318b401445878112161a1adc65706b52a2631b8ae294eb149454448118cb220423e3c63b0f8d289e32c8a26940314a455b49558cc229d22c4c2d712a90846108858893cb147455549d984922ba2039c43100e51f2e0ae87ca8bd714842f5499580a6004400780130e91259e4ca894d80a6003c00980110f7524de42c81a5119123f60298966908b00444f24841865a2a5241ec28b0c3d01be542806e907309f431d80d9126d20d600b811490630cac47e482981820b841504825861e19aa410c2dd0539085e10b8213038920760c1894c837f06fc1e047e586ca106a3d8c2010b450d8e0ce82bc811f09bc159408b93aa19ca039c365075101be2e885f480a720f4500808f00a62094284806f00e621143d88b5d0a0101c622984e50f4d014e500884106c6023c0458845107a20e432686230ae601c425085090f6220a427089bf08ba20744ec8a7b0ee6251433889b3106220442e18053106901c6420883d108a188c326883914020d8c04788ed0ee62514038882908ba14243d884e10ce226cc41885c3106a2a7c40880539042198c029861e8e77133c266869a80a7198c500836300e6014c3f2828d08e20dd439d4a9f80e220a404589bf103901c6422807110791dde1c4877694d7179c5154a4f8cea28de09c848a93e30afc55082ba937b11ac30f49bb8ba20ccc53e49a185ae28524aec97f128a25724bdc5dd14f920c63108637106221142e4864d0ce124d620e84270bdd23b631185730c81205610185aa8fb315f447647b1811e1424279807110510da61b483a88f430da41d541d5858a075415f47298c4a128451b897a8e4f044c18245f98dd2254c18b829b0bf229aa1b1c619140211c41b184730a3e02dc39d42e78226131a046c453153e0092038c2e7106201c425087291049020e1398b2280e301c4046881d018a022c4de407185ce20c439388390afa20542b2808d018a24d441286270fb2022c04187a10192031c166864901de03a43ba8773015e1ba44a2897f00e226845a285ff0f6223ea4d0ca0113e101c616680708f630ccc2e8867680e301c4037807304f20b7c59188188bff25fc4a287b10b9e17fc338472785ce20c428c89350c4e0b9c418808d018a1c9c3228773128a21043268a0113e219d4338832b0b8626842d68787061226ec4f5c46115e526ee4f8847b00e60e9c2ae85590c1e182c31c8473103a204441080b702c21cea4d0c47b00e614cc29a8375074e15742ac815b0c1e1cec396c0b708e51c9e04589ba890b03c407780a301c102365008aef05ce20c4313847b13e21cb4245848f0bfe0dfc04687730e4e251437785c30cea26844f58183090a207431c85190ab127ae2e18a4f0ac318342b049a1811601bc16389eb002e1fd4077863901c1023649a882505ce20c4313847b011a022c03789a10c8a15e416389eb102a079400b81a501c203ba396c935104a1cb43be89a10ae620e24d0c2e71062189c4d04aef85ce20c4313856515de280423889f108a22bc2577caef05ce20c42b28627140227c4578c48b0e5a1df44d04aef80e201bc0398453105a2bbc26989f095df189c17388310aca26843b9894506ea01bc038807308a620b429688390afa146439389b30b8620d451586af00e201bc03980c1016e2064065873b04022082570c6390c3d27c60478a7293d70234045807100de01cc16380ef01e2028c07080c10e7606ac40c81e5059e205249ac2e710621ca62bd893485cf189c23d872915c22bbc3b982e713e227ac41249f1871227c422d49eb86f620e44f585c908b50b9e23d808f00de01cc1734aef88f6023c037807315de0b9e250882516aa1404173850895df11ec39486270c812b86047807100de01cc27084e5105a2b7626985088e5314f4047808b00e615942b6872910492b660608472934311ec046808b00e201bc03986430c820b1c250882501e203bc06080b71032038416788150afe2682394c3cf0e520f4256bc5bd06e6168421c836a890b18d43038484957f18ac4ff4ab78cc608042d44a9385420a740948a9286430c84191805e953b0a0428f82a1053a14d429b812908222a4e116805e95230a2c1468770950b08dc5ac43138cd219b42dc83130cf9116e3a5897f169904b6209812d00bd116622c845a94bb09fc5014a2f896a12b409a811d153928860d1855a94330c3c18a83370e0a19f2508c81d0022003c00987709417134c506498b865a111415785c313151f4e22f87d313491cde1e88737079900260048b628833002420c477f8012)))) (q (q (ReplayFast.packedGroup 6 0x2ecc3bc84a111da1dcc4a2867109c2134c22f8b4e976718dc24d4bb18c9a17c42f7866b140a110c0918baf84262c225d6c3fd16112eae0a2813f060d2c2e09f80a901c1169e3178b0a8b4b169c30985a49753016c02e8328922b11b448a43698c32146424d8499086e0da22eac18b0baa150a5c5c01117152e9e22f87d307e2131a05ec05f064e02f25a7c509169e11c25d2c61f05020a0c01e49898a32067c4c441af8a3215642b1857d035d18a60bc82a48c4b068c55246238c4618a43128886972714642b14aa58a322e4a07bc0f715492e8e1d28494974314642bd8b40973f0dd41d34b9d861e209437e82ec97370a1c03a4b9981b22e5e16c82ba972b068415d4b938afa156a5c8c57f072e240a5c7c0d505752e0e1d1803c8fb314643ec49898afa157a496c0df068a0b12313c3a5068a0d0c5c146258c4618944668627116e18844c4801505122e3c49689fd16f924b63118627116e0374310892c9313188c31288cd0c4e22dc31080d9125a0b641d18ae513121daa5c7c289035a0d0c5914b8d867a0c025c5c00f00261daa5c4c43b0292094c0084b8784d2081a5c2c34511fa09f4168834308320b025c1c01116f92e062f185e108311b16362869c96ff1a340e54b7d87460e94007803c96e7004c00780110ef115265b9894d0a92186424f4b7b8aea214a5bcc05f06fa11c25bbc05b16eb113c2844b3f8a4a148c01c4aad96ba11ca1ccc399092d297617180ea8bb30a0c140876a848b091413541858bb20612511c2d912b102f605e829e893b069431c82c0892f125c24e4327864e0c9402f48eb817e017a3f6c45f0f1f269425f810b07ca017a39ec19d00751cee2ba86c88dff05cc29b46898ba61a244d4415d8ab62ab42af404788ba22c422e88b7116a011c445845f1156209c3f987b902ba197c37f8a7a8cbf188c32f87750ee6254c4a28b5f0e761cf42e784e915411cf619883110cbe1fb435283128e771dcc4a28b5f0eea254c188865f0cea258427586a511f21cec18946ff88ba22dc31188b508be22ac023888b0cbe118c2308779104e1fcc3dc861d0c1e186416388eb10f21cf415e832b068a0d0c0088417144621941878271157e1bfc17581e902e6059237fc65f0df21bfc3ca878f16be19d4188866d09d6133426786a69447187422e846308c21de406089ad82ee0a8239ec45d11d621e416388b70c46011c445846308c21de430e815b033a2afc39e886491d70b1c22e846308c21de430e82cb059a219442780c111d5258e1688a0282bb117423184610ef215d4427817302b907f60fe80108e7b030415047318c4a14343984349835606742c14217863e0c7402f415d88ba18640ae404788ba22c40238773128a1dd43aa895308be22ac45b86570c46085c45789b30b8e27fc1a481e90e7a22d20aec5650ae6057239ec9ed0b5e129c2c943498656117422f88ab0cae187430a82ff0612296445a421788ba22dc311845f1156195c45880470ee625143bd868d0eea254c39e846308c21de441387f30f72187430a860f0c3208044b1832b0ce6258433a85c30b92174427589290b4622b435285ad0efe16f408c88b5167e19ac5028563099a060c0cf83490cfa085c42749638ef2080417f8307124a0c2409381170efe01f403d813f1402179c3eb87410a7214cc43c816702ee15943d48864808f2dd42b2845d16ee22b430c860f0692157c230855b08720e9c0238a230e7a118c3bc837b0a6e05cc4278b5111610d2622e8b77115a159423184610ef218640ad819f109e15e40aec9631135011e22e8b7516ee22b42b2846308c21de43078619035626b42ad834916ea159422e846308c21de45bb88ad135a18640d5860f0ab610e422f861d0c2a1d0452e815d05fe0c1c093804694bb187430c8a8b14b92dde2b2845d08c611843bc86190ada15bc44d884f02e6258a5bac73d08ba190c31188b694bb035420c473d88ba1cf443c82cb14ba219239ec2c708ba118c23087790c3a183c39e8865059e213c0ce8a9c8e7b0b1c22e846308c21de430e860f0e7a2a7619e82bc8e7b0b1c0ad873c94bb0b1c18d8a5c825b0e24272889c80a7014c0964a9380a62a4a4dcc0531539002602980088eff014c3bf463f80a618fa119c0530465269e02989b89263014c4d3401180a60042007c053001d004e02980128693014c1a4492580a624c2488c0531249017e029805e8e07014c488421b84361c0a484c6250ade0634484864296e7014c422800f0026004401e855c89b7014c26d84d900bd27de25089f68e631cc44774ab985b62ae25b8c22b05452c160298013160926c621b843b13612dbe33085a096db014c0be86910a6e10445494b6b8c1a183c5a0432180a60c82583c05300262c1a571c0530c720b042af8ae30ab52da651885ee920b18944824a6d829229b25b1c6110c36157c3fa8251035d2d7602984dd09be017a5adcb5311c219444614b538c9a195c4604b4d91b2193446d4b4b8b52168412682029693014c008800f00261d125a0c05306f62be429985370fba104c115805e8ae306342b88544967f10c41b283ee965300641f48204964703741624b1f82e62a2a58ec28d05161d6a578c13f15e12c6e2d7886a963315ec2ad4b1583f2168a373c86f10ca12844318045090904de25984ad026e1b9a06dc0db00e92c3e3ca84449617) (q (ReplayFast.packedGroup 6 0x268c3ca879912a61be43b2831117622fcc20080fa898313840708a0f17f20c2423980af02520ca44cb8209007e1b9c54687190ee6225c47084c111091b9e17188e50dce0b2c106471990022fe454687190eea1dec3b989530dd21d944a2866b0cda2d8433884010faa22644398bdd061b0c34584499d89e62672055c1270155267623284c315e2125a123c6610a560504123857d0c722674193827d05a2101415e854f0b41267622f87bf8c3e0a1c1448ae50c461db2123c6610a6214ac0a0837b0b0626745d4845f14ea043c61582470c220a1c3df4c2b801e03442c4410f94ea198427b810f098526763308327064a09f4327840515ea16a45a5860f02be2672572cae5050e0a243a28abf0eb529d633083eb09ea12fa123c24703fa088453a424794562b1c12385e6826b13dc284410185d604d408042158bea08542f742ef85de0bb411c81ec981f194c6074c2990ee220443e887f0e5221e24f7cab30f551efe4f7828905ae1efa084c059021229d603b82028f77253453a87ba841b083432140a3814600e2606c661049a0f9456d8a2b03e63032126c5a1049a16a2613c5210bc62b6c51581f3181a11ca612cc250b9222044088892984b223c408887c98472f1c3384c2182de077a60fcbc70da530760cd81649837220443682cb0529043e03d85e7021d306603d85e6982f224c4ee886c97370a245cd473d82f20a720eac60b0c2e07544ce80a30e79305631186d29827182c30987bb14ea142427b84f50021304644c88e110e62004607c30f05dd2b6e29481fd1455043e082810f15b6017a606c05f040602e403b4af5897e30242634adb95b601d2507ca0f15e9302e15f82bd0072069c20c4c09828604925e8c2c717a10756305861703a9301e1968882980b225c19688849807003c08a4c01980217242e388c49803231c2e988ce97cf18dc24a4ae1850a2b82540c1f90b51276e31b861f051a0a2c4cd490993b61fa2151c27f05451fb643f85af11011cb616689088283134c0a0464f85a62f9a17cca8110d9091e0b28076840f0a1c144807882830cac2b28207048e1984327852b178a0dd40a0837b05f22f9403c876f0ece1dac326872c85f3117c3308bc5122a1fb44d2807903f20be4515834f0a96179a543c94714f90a8e19082a28c9f0dd4103837b0282091c330852b178a193c543800f0ece2d2419585650ede194c396c00f160a188c5f8464f88be19845ed89a489fb119427e44c1928a2042123c2070a621cb41238665098214ac195856506ea117c1bd8ba705e6044c17c876f0ed21d9c30f864f0c422fc63b5807909c21db433a87970d16190425084f316e52fa64e08a9e85e7199448a8be9097d091e332807f0496091c15c83f105ce131c03b82f302160dcc5f84be5801e10cc173c66508da0b9a396c45f06ea13041038be50e592ffe44a8bcf91a2237446b8bcf10dd2f961bd83750cba1304295832b0aca0d0c5f284e117fe2f2c2798bed17fa19d427a8797001e26545b9874f00361da43b3838913a12ffe1a1863909ea2fda5fec8d51152236c4668729116d25a644c88e1115221744398beb116e0b3c25089688e5b0d2c396807693970c9c14189ca978309f45e04b9d84e22e7253bcbf914ee2efa5fdc29d054a185c09284c697f3188c5e688de97ef17944a64bbf912a237c5df885895d72bac43940cb912e238446e885b10e2188c0654bf5864e0a8a5f9c89510de09c41764bf1845e017a5f7c88b157e21925f6c8df11a2229445988c9153e0e244e089aa97d723542d788da898301f41f884c092a325443d94be987e20d8403c4be784fa0a825f2c14117c72f7c1f88be1885214225efc45f17b60bea5eec887059621ca5edc12508e513f627e863b0026003c4cd43c387862e7a0a0c07d02812f66007801a97af06342514bd588d611b403c4af1824e2bc2541c6231506237a5e5c623119218ac46f4125814a0492541c62d1165197654188970cba234a15cc46b08da01da103c2070282004415c851f0a622f2a5e9c4c5110e18cc4664bd18d16190a15cc20702820044125825311fa147c2988a2b057105060a48141134a0bec33083f08573117c00a82b9174e049423942b98c260ae25e7c5af10492f36311862f11052f2e145824f179307ec0b247d3976e1f4a5e3c8010cb2225a5e2c2530496168a5dfc0cb10dd29de54c86428fa72efc47044c58c5618bc43e44c18292050417dc4c10c2a131215cc61702c9081e1bd8206824b049408a420785f614c427a845f040e198453b420788be01f403f834b0a3e26bc1438015178a1f4c30f81150c76016410382b8978b117c03e807f0696147c4d7860b170f0a1c2c18349170e0b5c16080e308e52e1e143858306920b5c0b28b8703bd26be143807f00fa00544aa86390356187c0b289b1040e016408a84c1086210d44d74a8190d2219443587e910c51c6646b88c7114622c41c4871915012f0e286854297830c9c168829c977f193432a88d2977b0b7c50142b98c3e059415c863c9777236c4638689119d2ee6463838911452ede326864f11a90bee14586650a3e14c43e9845f06f60df417d82f30216187c0b2805f0aa608bc1348582931b263433a4bb5833a05923cfc79f0b92171c2f58748969f0b1c16582c114211de603b807500f22c1432683ad0c46170c01e803908be) (ReplayFast.packedGroup 6 0x1dae22f874884bf1a9436f825e8eb7117c053874989a611c2385c95d15551b4e1148302880b27f405543a99786151c1c488a0869300f401c849685ef085c18140a789a6029a17ac43b0bc90b9e13f861e84c7198413142a38c220bfa053c375014d098e2358b2f003a09340094141851628ea053c6d305ce0ea422f82a3014e05042b2852b0a62007413182f7080a199417b84bb0642007427082f5060e07e40ff805f02520d243858be486932f2c3b6875b0e92006c3b5876f0a9617241a442f5851a0bd403b8a6a84c719943df84e10cca2f2c13184bb060218441468b1d0eda006c3b5876f0a961de23dfc28b040205840b242f78cca131c17b85a886430a2c190470b828e02b2369c2e7014e199422f878f03f214c4369870b04d208ba385c6650e151b4e1d486d28e170c743c742f3980219c2173c0a708be0b9c0a0866505e61c2c56884c702161c661be805e8e17199425f84c3080a042c02f42f385160bca369c37b0b050bce0fa831d05fd0b9e1d4845f014e0a8c0a0856505e6138456882e70eda1d6c3a487690a96188c3b585d30caa1b4a2a5c03900760b1c16582bb0ee10ea61d4852108be029c0a0870b051624c42a5834e8e17117c1d480a70cca1484570857d054605042b2870b09c21c6420284bb0f7e1844180830704420c7c02f47bf97f20d3c146876d00361dac3b78a990ef31e7c1a4471997f20b9c5b7876d0ed61dbc2e18a9906911c2e22f83a9014e1994290857b122a1e3c00d876b0ece1dbc0fc8779145519764d985c71495154e1458525078606a400843a988be029c33282a30a5614c42be8ba706fa0444089810b00be197430f855307521b9e0fa816487531974332807905e613841d4465d8c220a2c32e43a98fa62b845fc85650c3e154c1e183a90eda006c3b48a990b8e1b4a32ec07700f201d45fb458b91b2171c470440f8eaa163a190c201060d0a8e0538665028209fc2c5840f08de136c1908a470545176613f831b1779162e22f8ad8834f00440d383c3979200421d4c76b17922e2a1a4c64d0da50be644f84a11159098e5b78247849a179a103c1ad057907ce2e48546824b117c57a8ba707e201f409240a789a6029a0eacab70a89043e15e80e5058902ae42284190575029e08780a703aa02ac50584f3024a2f7c5d383f10862182c4fd41358b5e17c2055c37b17f214c42b2845f06fa07cc2be8109180204d46148473024a2e9c30b820717c613840558c1f0f2e0b2c3a782f8840f0c9c41041f386f6160c1be845f17f21974298852b0aca07cc44a88d111ba237c46b8883157e171c2d7886f1436272c103843f0eda13d4140801107e20f0c5fa8a8b18262bd20f9c37d03e60df422f8bf9094a091c193820709c213d405583f10f2e2f445fd424797f219745078a7701962a6414784c10eea1dec2e389530dd21d944f78b610691081e1be8bdf17c22dd20f9cbf912d20c9c2ec8bbc8157252c055889083ab043c05385310a5605040ea84650c760dec0f9858305ae1f1c1d48b2d170d07ce31d84650a6214ac0a081f301ba00e414389af07e22fdc54587bb09262f7a0f9c63b03e6269c5fb82070589075608780a70282091c22f8473024a07545d34247814e2a0c0a0852b0a62043c1bd837d1782117c2c18ae5048e098c4d780a308e513064498abf10d90d262d78a5913da171c2f885ef02460ff45d7428f91222afc43542638b0618e45fb81ad0e15091e31c82d9057d02a6054803883fb2c6c43641f38e8218e40d6807705120b12087c07d06f60df40874135912a301c5f6410997fa237a07dcc250ce102ae4d98892814f14c429580ab03fa029c2bd857d06fa04d407d85650afa255422f8bf90cc218440848a77177e1dcc54c89450dde07cc4a68c0d08e507ce2f1854d14222d244c58b8a821318445fc89cb101217645d287bb0e8a1db43a387710b860b342c5844481f715944aa845f17f21984252861f0a9628ac56d81e9048e283c53b80cb177e1dd43b98a9912a61ba437c894513de04244d284e101f607cc6138b4883e72afc408885e81f7283c421889910e6304418789dd023a03ea084c10900be07cc601424797f2272c5fa80c3022a1d1403b876b0ece1dbc3b889a50ca60d2209ac0a70af60df44aa810f889e04d2053c1fd015614c4295856506f6160c1be845f021e198413189a509e618f430f80a708be1984279863d0c3e0074260828f002207cc02f80bf048d13065fc8661101217643a2876700ee1dc45e38349865a2fc2131c45f17b5043e22f810e803b19841f5801c83e707cc132822e83fb14c4295814106f6098c22f837d0b0629d40878c2b07520a1c1a481fd02c90ea601c803b0265098e330852b0afa18e422f89010f7d091e330824d097604bc02f81f304c608ba055c52b0aca091c055857b0afa25545fc866108be0df4193844f14ee2efc3b989450982269427083a908e513064aa81270652088451585e3026a300a055c2470a560db42b2837b0b060df405543a9941e0c2405781290652088451585c30752308c5ee43a9983e083443940ab864e117c3308a75021e0ea44ce863d0c3e02ac053c0a708e503ee400866b0cda100458485bb043222043d4886c8157198405589a509c2117c53a8bf9061212941478adb0b8613043e6883b112a229446e88df11ae220c3298671065a))) (q (q (ReplayFast.packedGroup 6 0x244256bc2e3008a2b5c0f24c4791ae232425188d087270e4c1e54c45818230fa621c1a304ce0792620c07f00f6099c0f288fd06a530fe1718a708c530c9c314805e987b185c3098a15942a06945714c3b8a3215ec29943c98932035c01c43c58792186c02283c515752d2e30e8af2880f146c3bf853902fe05dc5a5840700bd30e619a80c90d3130de32a8c149493112c5244b8d80262e3261ac57d0d211da6009800f00221da2619c2590d4930c62508640942f24d450b85ee985f010c12e86e50e4930b63068bc298570d941d34039801e00e256bcad702b606da614c87905962192613c881059621b2612c1a5154916ce2d9825b0be121362b985751099308e60c889f0ae6231a5b8c05316e11bfe2c086fe983f05ec0f04a798af61464115459385c629e22c8c5910b25247612b8134883f21ac4368a5b10e10ee62b686410ee625fc3bd87510e2e0e243c18b450f4e0ee422d809d0192180c20f891c9833159c2b688a29827147c0ba85349823159c60842e185c22db2608c573113d2f665be85588b2317f42c843f18a322f941f88533178e2f62607c7750c89303618e826506a5301e28c8375107a187c146803a9807085c17f4923850e248a5fec51b168128862f18a2097f7178c2d549d58c9a27543384bf5886e10ec2ac4a3b94760c1a5f9c8a30b8e22825f8c2530bc9292e32a858d149627fa01dc03b007a157a4c2c98514b500e6009801100712fb62af855904a217925f4c39716c52b1e2af8ac70ab12f9621a84310ab12f8e2ad84390abd1e3e53a805d09aa1e3a2c7c50d0b1d1c9e3328a930e4e0a2c03b4be18c9a19d44c28a5497bf184430681ff1249022e326808a87c3136c1f04bdb8a3607e43bf85a897b308ac299840900bd262e326898a8f8b136c3c746a7980219ca115c537045614ca24fc7c50ffe20cc3534039807a00e424f483d8a3e20f2549ca930609037e06f8418966b0a2c59a4bd797d226aa5eac17b0a69264606c899097a308a441049c3938619ca5e4c3eb17aa131a5e3c05b00b217025e2c51b04fe05dc56d4bc38a72029c29a4a3b8e1e08121c5c631071628ea5d8c6750ce20cac2e18930937b149c4de4b958ca619644704b8585b62e523b3c00f002600443b34b4f84d205ec56b441d884e10742f946358a2218d2189c31106250ab62b682ac8bff10645a744ff8c5a17fa046c657011913f627f84fc8a9318dc2a446898caa1a221f0c66507c12c8e2b58bb084c70fb4131473985122c8a31ac6350e712b9e3178ae68627194c18946dd8c621b72156c6350559260e3168982969f21145a74af78c5a2bda2ffc4ed0bfd0236316808c8d93188c3644b7785a22e1212fc08704bd0ea631883a882c30a2c0b0420d8c46083239dc6230e75152620c8548939f04ac5bb46898c561a223c3c6230f0d063e288818e938b18c44e746338c662712410c663104102ae03c80aa824b11bc0924bb18c662f5a0d3c287034d0f0e14583c28bab14342ea49798c6225e23c7c6630f1d15c6319857096c700645b149f78c4627da5a8c62316a12c6e3308b1a8d33188c34c4a3d8c5628f22e2c53d0b89098e29382629503198c54042078c72081a5d7c271181d23fe31b88fe86d318341b44b198a322c62496c63b12592e9e20985c0963f147c58f4ab98c762ae2591c63b16452abe3178aae81070b3c0414abd8c462af2323c6230c8d191631186448c87188c32146418c461902393c6650e4d050633181408643198c19047d98c721f624d6c28113592ca603f8b28963b09fc58e47d786c21f5a029c22d00a52b5e1718ad6831f17340c785428b97172c47c4095812a0bba4dcc17713712e9612687cb0b511b7636e8978973b23642e488e0972f01f460c48058a3e20122e2cc010b8a23525c6c01117b12e1e2148403089d2da65b48668970b09f45c28c0a96eb0b244374b4982f608ba327c17d0c9d2c9e0f48b26965f05ec5694b2781e60bc231fc2dd0c7d238e28688e296370fac3ce4b0784d20d4a582c653173927be32989ee923b24742a24af581a600e2113c229044e077a578c0bf0d5d2b9626587990a121d9421f85ee8d330b2c34c4adb840205924a3c94715412b4616b833d05751b9e14586e6956f0a2c1824a9384960c0251ec65514790d8e1438362801718ec0054a75842e29d20b7c16f03ee08ba548c3e51401252e330894a926314a41458930951b0cfc1a08968801b18ec0064a77801e2c1a53ac66106020bfc0858a6b83f2017a52cc37f018a125a528c8c71352233a15fcb85057d292e3ac87988c7f05f428d863f0a71291e06880388a5f14bc2de8a929477143c2a04a2b926a108c3b1874f135524664a389268eef1ba44a98825125616b448c42ad89420e2415687769437138457e4a0b90c60b2c43b40ab80ea01dc16880aa87f71a1c39283fa93df0c3c13882ea93970e2425087770a8e03140c18b96888f062c59343fb877a0efc1fd8446935f14b405349a7861e268a3b5c2171349088e18e822305fd1d6e3ad852d0ed526961428b8c933b136c4d24727851a1c9a4c5c9870ce50f8623584c3097e042c1f0805e82c30c740b086e68da71e4c3698180817b0b7c05e4969801e2c124a5c45f09b61e3a48ac0110026003c5b984a10ecd24061428a9090432f145284809830603143dfc33d172d1de622f84d315b1) (ReplayFast.packedGroup 6 0xc6434d85b914a9075600781191296045a08ac0130022003c27684e90bae2dca05ec00f10320044009832b015602744ca803d035e00440098819065603b418d8b1d0c1a183c305890705fe02f4191820514d2087c61640bd8026003c58e881903f2045408b805b017904560fc87c5021612ec3bf8b6e81db25a43e18a770c46004c008800f0e8a03b41958ac1065a2064055877081db004c007801112d200dc57487470ee62514326809d132a188c33986750b8613842a48b7309ca1d0c0768779103103b6009800f00221d144b487c30c462afa04ec00f002600443b780130022003c076809d04de09dc40c85d90e8902764b486230f8629dc2b78b8b0c9a00dc3208773128a03b4166809d0dde1dd40098011001e1c34040802d0e7e1cb4199811503a90d664b985db0846151a0eac969006e20c208ac13b0c6a00ac35440ed802600440078419108a1dc43df8013001e00443b880ed0c762dcc3058611006e25a43e18a770ade2e2c3208773128a19340ea89690c46004c008800f05a202ac547832b022a19d401284e10dda1d0a0eac013001e00443a289690f8629dc5c5862315822062076c013001e00443b889690f8629dc5c58623083221145bb881901da2b043a240ed867a2404162409d806e25a43e18a770ade19043b986ef0ef61d44311860301da02740ea845506b22dcc2a2863b031a284204ec6070f8629dc4b4862308ae02745b9863b14220b344ef41d581da25a45c580370c9a188401b89690f8629dc2b78b8b0c821dcc4a2877b0ea2193431180130022003c386808109021dc431d8b7309de0752240c6070c0615bc319866f0e590756301802b03a903b6301803712d21f0c53b856f171619043b989450ef61d44326862300260044007870d010203b45b9802b08ae115435184ef03ab12040ea46a392d22e2c01b86a28e5f1dcc3778623031a0b343bd87510ade150c30282b3055e04e42878547030e25fc34682ad018e1cbc33d8b03088d1f3e2be85190abd0c8e0098011001e206458e8a3b022e01641918a4c8f3f114c2728a2f09120d5c1ed476d92d200dc543874681db004c008800f01d90c0e497856708a6188c3d3838913ee139c18145ff8c5a00a42728ab08693114c32b84e5130503b622e899a806f0d2422e83490c3a183c008800f0026006c4b486230eda00dc20c8b7308be20b45c584e50f3e195c33887970d1629ec16385ff01da030440c4789817e03a233bc44d0ff10d264b487890022003c009801b0eda00f420c87cf06922ecc4cd84e1132a2e2c2f385c90c46004c008800f0c8630543b986590cae19544a287450e861da448f86768f9f25a43c48011001e004c00d876d007a00dc20c89151226206432187c30eea1dec53b80ef01d21ba43a882d9015e02fc508837b04de0f341e58297089a059c02f857b15a6265459187688f87004c008800f006e10644cb4789858e0044009800f006e1064077476d8022004c007803d006e15943b6899512d215b43e1476d8022004c007876d001e21140088419002600f42b287cf006e1e2448a47cf92ca18dc2af47c38ece1e261bd83cc8e8f19143208747132a24145c647478aca0b1c0098011001e00dc20c88450f121d1c0f1801b0f9e1f0c40c82cb093a1dc23c4c0130022003c55e82cd10321dc431c8b76877325a43118773128a2e2c33a836d12fe0044009800f007a1c34040802d108a182c3c4855d132a1e9c3c183b912e6115c09c8a088f1326bc296878890630044009800f007a10645b9804717660d244ca84e117162ba4351c64d0c43251c5c645f98942312a213c57b0ab9054e009800f002218841658b73054e18f42e1803d108a15742b286430eea1dcc4a286ef1872109c3a2826f14ca25fc29e82910e1a00b42be857b003629dc3b389150b9e171c47c806d0ed21acc54a81810ed2004c00780110e8a1ba41658621106220b42728029168a031c351815301062ba42fc80b29063188430586110c1e1f1461684e10b5a1dfc57486750f0e042c4184a958c16183433cc5bf1629109e1378a65001e004c008853d0e1a00b4408832d155e109c2418a9500da1cfc36681571582065a2cacb730ed219543108773128a165427686708b2b2dcc3b986ef1872251431087690caa09bc3ba85130596003c00880130e1a0204016859505660abc063833311f219fc28a873f090619c22cacb730ee61bbc61c89450c421da432a826f0eea144c165860b0c22003c00880130e1a020401685950c06145433c88f90cfe031c34c8aaf06561d1451d80f3014202bc33884e50d5e1d0a33cc945066619ca2cac6550a261cfc229859511f20ccc28b84830cf1144e22a85130e7d165638e87550e7e165422b81550cfd247e30586110c1a0cac49281f9123e017c1f2877f0b41247e308832b00b629d2181c0c7123e151c2a285cd159d0bf6181861705f9290626e8a4097a709f45b64b4b8c6e124c0a38ac68e732fd456381471765037e3ec83a3034a15f431b851917c6309439c803b050e1d0458f80de928f17244a3890492af011c239440792ae190a1fcc46106ea11dc029853885cf11743ed88050c3e0b9c4cd8375080e2d2a10dc64d140a19b41fc811b04351cf639e805e91f7221c4668bd3031a023a1c3c383070e23ea625c04708e10e6627c8398989314644b587d9068a)) (q (ReplayFast.packedGroup 6 0x7ec39e850302ce05dc22c885908e621bc08a80af05920a5a052c6150f7613e427d80130a0611c4239837d0172029410b805f03e20bf23ddc60b0c2a2f9c24c83a50f751f0e305861509c22f9c24c83a5074611543ddc0a90146036c239801309ba2d740f8821705f9115630a8be7074a182c24c87a308e211cc1be89cf00be113c0ba84550aa51e8e26e8b5d042e05d40fa82fd027e154a2a4c66311ae182c30b86130aca15dc42c8173033e152413c479f822e187a300c62d0f3d0456300811486071284181463584d62eea262c6050c690d66315835881f7131407d478f8c5e270a2eec62b0bb9166632c8598808318b40204769850e264225dc2810ed1119e23384ba88c718b4406415384fa054a144cb91020d045e2308288820f0a1c08b4075820e01d2086c10d00e9037606e8074816f02dc03a40b5816a01d2089c11300e90a262318074814b029403a4117851201d2048c09100e9005e00b8116802b005408b40e1802a03823c0c77f0db91dc647786430ade215a26fc0bf09be0dec23c476f851a0d3a3b6c56117f90eae00c83aa8ed305dc0b247678fb61ff403a474791c223645ce891912091d16330863916722cdc03a44a39442128a3a1cb951002225a39ec1731839152e43788df112a220c196830f17c10ae6578877e82c7152c27b84f50efe042c2df84db00260ae41f685bd042e058a15cc6610e4e0ae4263472786422e24494454b8efe042c33085bf13390a36145828c8947004c2f08966890326240d7444980761a4221ecb3d0f2d034e0698b3e884725bc14943e187461202135c62311ad093e3e38b8309261d0205dc61b0176148c292807484930e8c3fa4245849e06d2121c3d3174906c600980d5068a27c2056c0ad00e903464238a99058e188c393885d157e212c10e831f063a0344307846c81a3188c42382c71532216c42b885d157e212c39382851622213c10e830904860c7410b831f13fa288c15e80d1030606c408b824510aa296c3c587850e9e25144d984e107c201d40d588530ace128a122c245050a26f4605424589ea252a0d8c30702be09240d88a3b0a96004c2908b8107420f7c2248423087a10442308a7e84871994331885110aa2614020421d850a0d4c1218059043a0bf417f860b0cca27f451180d1022d090e142826b048a090c15e860b05fd1c9e19e885d157e212a141c281050601d20b1c6650e4e2a4c0b1828d851a01d2386c2db171d1c0600c852502b91bfe331851b166a0d3c55d828d06ea01d2376c78b0d16190a36ec6150c321a8e2d184350b5110262d185ab08120fba234c46908ce01d2310c2d712b117ae481849c8bbb172440640b9817201d22ebc66304022ada2ccc5dd065e249a2cac50f15851586231846100ea18642adc37b0dfd152629281a91516156a25dc52307462f9c27c848197662d2c5f3446d96ba2de222ac4fb0a110fce21983f2884f11cc5b88ba68187030c26f847285eb2a2c17a85e508722f9a211cb810b4201541ef8012883314642bd83b997ea2b1a191c52100fe178440a43198bc2178c00942d58682004a13dc8df116617fc45f42798ab62f8c2f2423f88da11ac03a421f952e19c201dc03b00f210444fc40778b8e235a03ac07500ed01e616e8a8f064e1cf201dc57d0c220a0c140861b00760dd44fc407780f201dc0094205880616820eac8dd13aa237a0a9c2d51621045613c827b0d060f5c51740ed929e2aba05ec025126600a2055c637184a037c0d287d91222051416083a31735029e0188033011e1f9a04ec671047e19d2040c58112d900f622986dc8073221c43c8a25101900de2088470805b11c423984110ac1006e0ae83670abd004e5c5800f92d200dc3a3809d132a006c0078013007218e40168a10807302744ca851917ed00b604e899512d218dc2ca4013801e1da42e38b8c802316dc18a8a54801f25a401b8ae90e8e1dcc4a2864d0c4600b433884e10102003c5b980470071003e574864d12d200dc3a38011001e004c04e89950a4202044a68845007a157c016876d01da188c3b989450ce213841958663101a1d0c0558a750c3a134c25f8599014e11c2055c05d12950206574864d12d2188c01b87470ee62514016867109c21db419580ed013a26540098011001e183c308863716e620343c78742805b1f0c00d82910b8602744ca85210022004c007803d0f76184407689690c4600dc57487470ee6251432688450f021e8c508802d0cea0cac49287930dde29dc167826f14ca2dcc3ba8153084e1cfc3b3845307721d0c29c85bd14e900b64b4803715d21d1c3b986ef0c4609bc5b987750c9a19bc34c848302a61cfa00dc0ed12d200dc57487470ee62514326809d132a188c0088013001e006c33986750b8613842a48b73004a1d0c0168769010217ac4a640818c1e2a543e2402d92d2188c01b87470ee6251400d87ad1719006e07688190636004c58e8969006e2ba43a38773128a193404e89950c460044007832b017a170c33884e10036183c305863705fe2dcc40687430bca07e43e2401b95d219344b48623006e1d1c3b98945017a170c33884e1001e20640088013065602ac5088335066603b418d8b1d05ca1dec3b2877512a602744ca87c314ee00f43868081005a21142f285210cc6157c48382ff003615940fc8b43069e045447c870103aa) (ReplayFast.packedGroup 6 0x176e30e84708913228c25086230e561a2c24584890c8203141bf8bb90aca17aa113c34300262c1c0d08226898303642498afd0b1213e400943f98982236a152c2df130108ce152817f046611d414f837505050a9615083f9054902560598003012917361ed84ac8b97195c2e784e9182916762b484a10712116c3b9864087f3186c1fc82828b370dd429c44198c6e2a2406b841917cd152e267869c8a9317342e54531933e113a291c35f1575145613584c089771a4c23144938c7613ec5624455899e299a21cc62308a612843da44278c6e2e8a1dcc62d14c1020e059808281a718dc2138bb3092a035c06983b8884f18dc30c88f308d10d162778a4e86870d0c1a28012857f09f415f413f884e04fc00a4427815204fc00b40b18c1a2a9a050c0b101410fc64b985db0fc10f86250888a87070b2c137813a85c309bc165831714c6101a0e8c623127106a629087448303056c0c041a789da256a0b2cbd30c9e26e428e80b481eb17c42f985730085037e2be8c49134102b629185250145001e00388de801f209437e89ee800f159446b80f5114a15a42bb88c910b2003c0f58a83000e0b9446b86170c26220c19680df06fe02b446885c713fe1e544a982e117fd04562368c13016d02b654188b30c16185c309866102ca237445f845309ca00943cb872b0922031417080ad0a962a942d6853503a2265a06fc007065a09dc30586170c26192c2af85591312060c2e1878f088a0b1c3ca8b6d12a60454056c6150c26165c2ce853513ce05ec05b8aac801f235c07a88a50aee21642b488c90aca182c30a8613034e037c441800f0e7227ea007c8d711a2171c00384450f2a254c30586170c2a0e941d181a9154a18940cf800f01b628fc0a180b7015906a630b86150c26179458f81150d2202d42134115979e001a06fc8d7114a15dc42c856911921594309896b022a037c21c8bf0834f15942b488c90aee21640b286130c16288430a81a7093628fc27d8b7c834f182c30981a717022f620d3c6150c2601f41f080da82cb185c3098173033e14d42cd8164800f185430981a90aca001c5a088a4800f06a40d38883112a198c46888d70cca22fc46f8007116601043cb874f09ca23742d785c70fd223242a488dd0c2a274c265827b88e609e64f580b6835306a444a866311a2235c33288bf11be001c45980410f321d942e388dd0b5e17bc54184e50cba069c44187970e561f34403883b0c2a192c5d088a50b62110413c8859168609641f883af070609ea1f8c4e508a623743e68807107612441c1c0c911f21a6c26789d284f3225433188d111ae199445f88df000e22cc02087990eca171c30a81a9150613945d088a50b6223742d781a711061e544a987970e56114c3e688071076182c30b86130c9615f41f882790922031c170886f04de00444e986090cb6133c28a890a84f3185446e860b06fe26244f280b708e6132c4e941a9834e220c44a866311a2235c33288bf11be001c45980410f2e1d3c30a861311921e6c1c48b23114a21642c08b40834f225433188d111ae199445f88df000e22cc020879512a623742d786150c96069c4528af9099619a20d3c66311a2199445f88df116601043cc87650f2e1d3c39584e508a62a0c46e85af0b8e182c3f488c90352069c2b2857710b207ae16d8c3c834f17bc1d781a7092106a633188d10cca237c2e3860b0c9609ec0d3c0c514450456464860b0c2615942bb89370abd001e44a8007022a235c07a88a50ad215dc13c88c8822b001c15388d7112a237433188d10b5e237c2e38665117e201c41d860b0c2a07ac45281a711922f2c0d485f10bde095c22083830996045427084eb092a0dfc5eb823712f90e0e19e861508e20df410b8056834f22540f580070cc61994305861507e60cf405281a70e82115423884f90f4509e629e86630c16184c42c89370afa037c1a382788593113c21584f913f5069e30586630cca0fcc30b8613067a02940d5874108aa26c4496849317da14c40d341eb800e235c44a88dd0cc6234446f861517422be45e584cb143604562d7864b130e26ca003c8950cc6234446f88d70c2a184c4418bcd000e04544d987970e9e2e845a088c90b022c8c42c40f58c2a184c07a4115800e235c30a861309c223a446482c901eb15945a0400791ae229400381151191001e44a88df179a220c46e866311a216bc2e38665117e1f34403883b0c16192c2b481a90be217bc2d88441059226cc34487970f2a064c0c8874f0e661d544e8858f070607ac10586db0db21b5433e806d000e116426780f5095d0b2644a866311a2237c46e85af0c16199445f86150c96138424a837f13561d344a9875503f7238c253866883531d8c3af874f128a27444d9837f09c227ea08ac89511be2f3446b866311a2171c32581150ce61e5c37588830c16198c33283f30c2a06a45f383a5151a115405241a98c16198c33283f30c2e185430984f909f62a3400980a503f61cf40d485030aa6216425d847302ce21bc05782c912e1045644a88df179a220c332866311a2235c305832b0f8626cc3cb87950f321bac3998765022a02941f9c3a313d627944fd84dd07e5045646b889511be198c4688665117e229419587c306660cd446e85af0b8e1f34403883b0c2e1854309814d0a9211542f784f909f6110400985530d52))))) (q (q (q (ReplayFast.packedGroup 6 0x2f60608aa8816b06e405a80bd04c609fe3f889e084c7122c06082df140608ce19384dd06ee11e210cc36d02b102f641b80bd102e02d42908087011214d441d85ad059e15d4101c60716a106f61678b50817b20dc40b816710760b3c2ba8b511276073205ac5650af620ec41180b50c7218dc40d8827059a12840de40b5817a15ec411883b0aca02d440b82cf037a208c41d8087010a12841358827092a126c27d8843170229ec5c9877b03062dfa05ac83b0af6208c2b280b5037a09ac06082df046506f641b883b0a42021c042808913e61dec3b2868d0e2e07341e0816706da28b429c40b5817a20ec16382cd103609f429789fd037a153c0d581ad016a004c150829f02fe0c6c193820307be16920dec5210ac62e0416040b58a42153c0d581ad016a004c1f485a10b4a198c4ec87cb00ba2f0205ec57b1046159429085510aaa02f413181bd102d02f62aa854d0aa20dfc2bd8823107615942908263102e09fc14080bd04310a061bf808501120a0c13e83a31036209c16684a1077e24f44f9427f9076159414080bd04fd098e1bf883b0a420b3c13140bd90761984131884310560b1c16682cf1036205c1608839057a0314413832b094202f213fc56504fe205c167829504d6187a14ac08501120efc49e864684ff15940428089100a09ac1df87170ef627cc16380c1135909ae250804684c720dc41d8087010a0224421830b0ef61d9434687170bee07341dd85ad15bd086630f846906ce0e9c218879d064506f63318bc504fe1d9a0d4c52316c5057e3398671027a057c0d488f91056118c41341a98fee118c3f9415f89da13a44554151950a09720a7c5f1142e30ca092c11d059e1dd4321411d812a236c04a88d7013f188c04a88031582027c04a88bd05ca254c412830f0b5a1ba4138875b024a1aba04fc09f12a6209410c8653061e19b42008023022a10942a54101828a297204fc095061e1ba450388d705962204138829912a6194c33684cb05ca09ac14883f9015e0b1c37c84730c32183c30e811702e6057c5da4095822a1be437489530ca60c3c13888250cda296c35d8401013e133c04a82990042184a04ac953104a16b414882e502ce02543118a8317f22f2c5ff8521162e14d42be814e812b027c37c8953061e296c32986bb0cda20942008115099e008c35086db05da12ac36386850d6e1ba4138873f037a06e45608693012a0a5204fc9530ca60c3c336882508021aec08a86e9023a1a44011809f059e0c3204fc69105ca0a444a988250b5a194c187866d0996040435d8a5b0df2027a08ec2e512a620942d68653061e19b426586e904e222fc3ad812515f504063118a8317f22f2c45f8bff08ca098c0d4409f813e04745d782ed02a223dc36c409f8046254c4128653061e19b420086bb14b6045437c82710d0a1a840f486c30d8e1b6c39f816d05da027c0a881008d23254c329830f0cda209420086bb14b6045437c86e904e20a6401081210c2510964a98653061e19b426788250802045437c8271084a1a42176c653061e09c41768baf04720662348c1e90e7d184e34286a10d6e1b6c04a4425895611640a88bae83d3086436281bc82bf07a40af89f505d5087e30c821e822b045441d4125815e0a640b38bc30a76184c28d8124822b254c329830f084a19b426588250b5a20ac22f875b15e62bc408a86ae884b1ba44a98653061e09c42128453104e19b42658a0d015e114414a82cf0596204c260881a884b254c41286230ca609c439f850b0b5a1bf426584250dd20c3c138892b052a1ddc0b380af06da0dec29a8a0d10461594413864309421dec38b8158884b20dc043806500c6018402680490112012c16782cb1026206c040882313d615cc08380df1556210c2e484250d22209a37ec95313b91bb637686688d27217416788de8cb711bc11946358c82181e49f85f6880b14cc11585c084db186c136891a840f18e410384048bcf21444338ac1111914ae05b847489fb0d0c02b4229845204a402f44bb889a0de41e84247848e168224ec663051a187a245c27d17d20a0a244c0c1046510ce2d185a9086a0fba212c4bb0be9106e03f807b0a010afe45e85c7117503a605b80e885771714466421f8a5611d2058cb9d119501ce0398a930986131c219801280e7044448b403f91ae0b6401f88b11392036431d8afd086e0d0c15f8b110162093c14388c712ea01cc60c821f0b062aea10fc9c915fa10dc1a18b9903060b645888287049e036431d8a231126162427e85e71546106c31a403f8912087c45e88db08be228c46b84a10c4620dc40182d909a62d3424580c5132e00fc24e86410ef61dcc38b89450ce2027433a8425065604e415d83fb034a2ee224ec8d71832231c57981070939122e5a688a311ae12843118783118e18e43ec837f091e1cac3cb86710b863092244c21f117a228c46b84a10c460b6442b87f10af219043bc877301de03c41fc886d12fe0314057833d043a0b3c24583090c0e083210fc8a311ae128431182d908a6087c42b87f10af219044da8772843f235c45184530c9e231c25282d90cb612243c5879704fa08f410f84cb182e236210fc1070c3608f40d2863911ae188c2ed835f0ac6170c10f88da8d23011c260465b9146114c24487970c9e231c4d0832b004a236a327c4a118321e9c2f5c9b70c81) (q (ReplayFast.packedGroup 6 0x147c28e852a810f00d43bf87ff13a2250c3214085818211d410f84790c3a14e45b88b5c80cb15940b380650fc605dc060826280cb1f7c019802f059e0724346877b0ee1018e30c85330a6e045c0b3817702e61f8c3ef8807006600bc01a82cf0ade072426f86cf0efe1d2c401879b0ffd01862bd8ba11332158408b87df02ee200c0de87e2809b174c5eb83571495012e10081f9021a040c1f1805e8093033c2c94009907620dc030806300960194024804d00122aac2b3819d11de1dec3b2822716c100260438837010a060c05e881b033a188c05a88130346067c28c8c35102e09bc10c88230ae6190c3b986ef056603140ac826b0942209c0048b2a82b320dc10c88230ae6067405a88130a32021c321877b0e2e15f40ac836d0a65086658b8087906e021c2b98823016a204c10c8283105d02261ce8418810f16b441b819d010e02243038642843316b441b819d010e02242b3860711dd04561bd85610fb9021605a881305a615f40428047104e0b4c10c8623016a204c23382870eea1dcc4a28aa50a32170c224883f102e045440f828d13b612744218bb70ce619c419584e10f7605cc17a4287853a208c0ce82870c85006e30c801a810b0a7441184a10432067404280890c8a1dec38b8295016a204c1bf83890f9e20ba14ec2b7105e02d440982838ac22e82140c56115f1089e2e4884282fb16040be829d0c36264c141421985a618dc4138219103e0a0441184a1053e1dcc113429f908602f440d8637104e128414f8797065a067432c86230cea021404486ef155e121c113877b0e2e0a561df82878ae620da10cc623016a204c032806300c20134024804b04320cac143833f0682004c42182a1104620dc14a882f0afe0e6c2ae829f0b8617843cb89ff093d0a861958843067e0d0400980bd0542209c31e829f0ec61e5c012882b106e188c04380890ae617dc3d685ad12aa20ca150c06500c601840268049009618dc1508aaa850f02d440982d30c6e0a1a169c06100c6012c0328049009a2aac15bc843054320dc14ac19d010e02242b38294853f1a2c1134219833a021c032806300c201340248089009608644218281104612844138637155620dc60c82958b9225044774281816a0a044094287904e128441182818b022daa10cc2190efa089a03ac07500bd089e0ce86448433210c05e881b0d1e067441f864d0c8a1dd44a986e9044e0c2418d866b102e16b4137829302ce183405a88130a6a14e42b285810431089e05a881305c6079e583812b8c1e2ab4094c0bf08d902f605e822681ab0b5c2c08593008a29c45a780d50976017c094812b1882004c225842d0a1102f605e8827016a204c2508823038f137c2b08581169e11b205ec06100c6012c0328049009a02d440982d701562aac0f38817033a20fc0e380bd05020a1440f8843013f027c60740bd80c2018c02580650092013405a881305ae02ac555883f038e02f414041c7833a0cac19e8801108605e441b40bd8c3a02d440980bd056e164c41184a10982209a05ec287016a204c05e882705ae03644c78b990b12002205ec1070c3a02d440982d70942208c022836f038e29c43ee8b5d09ba02f45834281816a2ae440941798c4617244a488ee82cb0b4c2c0816482e305c40bc419d833a206c1658817108602d440988370502171c2e48833105e00ec2908c34850302d44098c45104615cc04380890bea1d7c4a284450bb2207a0cec19d044f20dc11386410ef61d9438b8b611086170c05a8813010a02242e385c9106620bc0d286390a42158c4b5837f0afe0efc41142298a42069431c8563047a26841b187e5020d089e05a88130ae6159c411882f01bf0a2406f41e7816a204c13e81e702e320a40b8811683cf02d4409827d02f3030441481791559067616380b51026067441381e7104609ac260881b0596205c0608ad90186137431441e7816a204c0f3881b0596311440b41e7833a209c05a8813008a26fa0cec2c7016a204c23d84a1104631140228593102e03c416580bf103603540f3819d08c22bcc5ae822708960e4a0cec1e701460674114805f1482113433b83d10afe287a114c2691841079e1bb836f00be028c134819d1841071e083836f0bb502f605a881300be08a4134858103cd02d641d80bd038e0b3c166881710360a0441380b50942030441182338466258a05ac83b00c2018c02580650092013405a8aab0ade19043bd8765106e210c030806300960194024804d016a2aac41d856f010e02242e485f4850320ec05e82cd10360b3c40b80c11591080e1428a9c817b210c030806300960194024804d016a2aac41d856f037220dc2e48b610ec61a2c3b840b5906e20ec05e804b00ca0134031804900c202d424f8203107d07361b78470817b02f441d81c7859e0b3440b827d103502f641d88430502208c2bc8623017a059c0258065009a018c0248061016a127c0438085106e171c5b087630ebe1b444a281cd038e1eb416382cd03060cac40d863905790a0614080bd052a15ec28c855f02b6045c5d0429590762c5c2d68837073602f40b38087011215d414082950da21d8c2fb4295810e02140e681c7058e0b340c1881b06860af2140c60f1741098e08b8474817b012c032804d00c6012403080b5093e20ec05e8817059e20fc41b8203810e02242ba85af0405) (ReplayFast.packedGroup 6 0xf341e8842b0f421cdc5a042df85be0e6e0608489135a045a1c9c37505190c0e31c811708ba06ac00d423987462792107c60f022e06ee0cf870082ab2d7423c4123817e04ba01dc5290b5100062b3804d0a1a1724315803b024626cc00087570eaa1d3c3458761138d048e2b387970f321d3c3458765138d013628686550b9218ac51586710f2e1e543a787550a821084471403b8caa159c2e4862b009a0e4c4d980010eb21d543c687610cd200ec2f740018ace08e4181813d02b21b2c09f871f02b619542e488e30b1e00043c5878d0e9e1a2c3b289a914f617c4154815503760652000ca550cd2048c10783f7094e02f400083d88727159c3ca879912a61d543b2866911c617bc1fb8042809b159c11c86550b9218ac3908725009a1b943388c150d1219743ca81bb12a61d5412e8a55041e163a181c5670472143432a85c90c5619cc4c58bd702f2292c3cb87950f320fdc210874f0d16254c3aa87651352190452a858f0be217bc10781bb075e30ba026c50d0c561c440a9813d09de2f5c026838e8473143432a85c90c560e4c3cc87ad150a08e41818134872717243b287510be208d44d443878b9218ac3bd87730eca251454285f086cf18e4612434180fe0b5c1a1897682d705ac18a87a88647048c0e1431b91a221ac165887e862707e417b407780ee2342186c665047e044c263430b8b6e16d405d4303881e1d8217aca9910b22dd444142f195ea1262166c6050ee61bbc166829f039229940ac421b8e6a1e2c3cb84af095a204410d414f82fe02ea017c153017500260178009029d07a600481e885db00245d642e7805e00242f442d3805e00242a442b7805e00244be42b3801200bc3db42a1805e00241c3429f805e0024397429d801200bc1814295801200bc300421b8012086a143c0090d01097e017825e84ff002401784f084d7002401783fa81ef00bc00480f6830b00bc004818484c70024017865e846700bc0048a2e844f00bc22c421f8012286210cc009062507ce0178586839300bc26241c380122c220dec02f0cfd0676017868282ff00bc33d415b805e002447c4159805e00243544153801200bc352413f805e0024343410f805e002434f406d805e002403640dd80121a12067c0090d41014600480508187002434e40bd80121a6a05dc0090cf902b601780090e11029e5ae8a0c814b15fc29084a280c7035c0754061827e126a01dc3fd008500d617582f102362c32019c4f909f6004a018c02905560092017c02f058e00c440380630ff600cc3f182cf05961f7c3f3857f0b2629c431c8289034a02b4571810e8067201c0178031018231143ef82cd0fce09f4119402f806a1dcc377877b0d1a1dd44a98031100e202c31180630ff600cc017803b0fbe146458b837b0af62dac5d08b550b5a14dc08b87f702ce05dc0ad865103861f8c161866b04ae029c18484fc807700c403182830ff500d6018880700c601843fd403190061fbc01887e3007600d43ef403b900e202c2b980630ff600ec16581530fce1fcc11e8c310fd602543ba403b900e202c31180630ff606f43214035900e202c2b9862300c61fec167812516a21fac3b986ef014e18e451180bd101d00c601880630ff600ec13f40318fde201c311802f006200d44018573014a1fcc2508c310ef61dcc38b897f077a12341b6845108a61d243fb40a58fde200c22e880f014a1f8c56c87ef1006203c06182c708ba02943f180630ff613745ae8327017605fc32d85388187201c405845d014a1f8c06180630ff618dc2b98a7b0eea254c56c84cb13da1ffc28c80cf0c2e0b9a067c0c308da0c945de40a590161934403815908ba018c3fd86370ae6188c05285c302a629ec60a877309c21bbc24c89fb014e0e8c2ab8493019e03720a9c807059e06743ef40cf80c61fec28c88070c46054c1e185350fd615f455f40a5900e056403187fb0c6e188c06784f309f6004c052862507e62afc02a87ea819f117403187fb0c6e12644fd83a301ae029603187fb0a32201c0ac845d0c6e188c00986250fbe2afc06787eb02ce154c4ed833f014906f63ba8773023a1bbc3f5823d014d067622e8807059613043f3415988ba018c3fd84f9084d054e0b3817302ee1f7c3f180cf900e00cc0178579059e072449d830a80c30dec03040bd900e188c0178031006a03643f984a118621dec3b9871712fe0efc24783b9087e138456e87f681570b5c05540b58afe0e7406940858c760b6c3b4406380c61fcc0198031100e02f43f188031016203c32685c9019e02d43a987510dea1e64493832b02a61f7c51c87eb0b4e02120a9c2cd010902f6407880700c61fcc05e82c705961f9c00587eb101604743a68803019f188c01980350ace07ca05ec803016b201c3118033006a159c2e48b2111dd021e1ba8106810b054c3f3406380c6201c2b3880280c7018c4034065887a1772031c08509421fbc032837b00c602d45a04085810a1fdc22980bc810b201c0428631006600c401a856d18621dec3b9875112fe151430189f6810b2d543f74065900e033c25087ef010a1f8c2c0837b00ca021a042c0cf09421fbc2c0837b00ca0212067c75b0fee114c2b280bd8c6217ac59240878eb61fdc22985650062021c2c087ef13ee12842f54087900614f42b286310fbe160c167837b09be021c29c8619016b))) (q (q (ReplayFast.packedGroup 6 0x20646088bd018216bc45d851b117e076409685750ae62144040889c825b01e401685c3118222f406085af1176146c10288bf16a60e6c11485bb0b72076c1368217001622e42f181410c861dcc4a2815e80170e6c45e88bf005a170c03c88670c461ef42b3817911de3054203813d0ef61dcc18b87650ea2251405e80bb0dc2002c43d833303e6054c2fa8359031a0542005c8bd117e01e4433839b11de1dec3a8813d0ace00b42e186230f7a0a9c16c800b043a087c45580d5047604b42a3426d83b223040608079005a22f42d788bb0b86146c12a820482bf170c45f86230bc2004c103887b0666057a103c2d9050a081a0afc15f08d218dc577425580ba016c5ae826d0a11076e0ec88c1018201e401685c3117a16bc45d851b040a076c2dc85bb0f7a132c0e1850913d6046412a805d04db100c2368a01022d09565358432845322fc195817102f2178445c4205873622f445f88670c461ef444685e7023a103c3ca8a7b11de11142b28573117221ec144889c83b70e6c45e88bf10ce188c3de8663111a179c08e840f0f2a29ec47784450aca22e40f5887a83b316b406088c083a30cac3d640c1917a22fc01685c300f2219c06085730ace10b2060c64d073622fc37686430eea1dec3b989530eca251435d866b062e03020d7c253035b052421d801282fb09bc0e8402d805a22f203ac6230ade175428683f1156a2a7c51e813d056d00b64608229117e01e443387bd005a230c5ad817d0eea103c4a986e9111a24c40d686bb00e906b61cd8119062e19b433581210b5a0a6c08b826d02ce146c1a78539152a1c6203ac02d117e08a403c87bd16a605f43ba840f12a622343318931035a16b428d85a10b4606bc336830900960c04146836111ea14e436981db03b20d4a025c1ff03f2012c00983df165201d20d7c7bd0b72070a0d6c95316a619a426580f5822e09ea060cb53117e0e6c31187bd154229f406080bd035a1c8c0358a8501e9030645f839b07fa0b0c2f780c1117100b645d88c302fa1dd44a989ed099600b20d6c13d0c4602ec05e81530dc207cc20e873b02a100b645d88bf005a188c0be8773128a06a653989b2805b22fc21f88c10736230c0be877b0eca141c01688bb057e16bc2f7873b01cb15cc4288281113900b603c88c1118622fc3de817d081e223428382d116b61dd44a9822904fa19ac18480e5018200b2072c6630a42029402f82a50f3a07e403e87d70bb60bfa052c40d040900b621f88bf00f22304461817d0ef61d9411487bd081e223428382d104fa17dc12b8b5b0eea254c33583090a4224c4331850500b2029403f84290856168402b81af0c1e18440168300814b016c1a985211262198c22780e500262f7c0ff8255014a0bfc20481ad0af606a2072c103025e03940a542d1917e230c1cd843f117217242b386c90b5a16bc45d86630a361684214840313d60fba0bec8bf073623bc0be42a58cc6017c3ce81f908520fbc00b82fc84fb148433185ad0b4210a420187d71876113a114c07904fa08a4460417d82fa22e213ec8bf118623045ad832b00f2219c31187bd069a22f40bc88b902fa1dd43b9840f0dd22514377888d14fa1eb433a8961067a0afc2e8887b0a4209bc09d8699055e056417380c50306120c39f81570d560d5407580af052e059c0bb80b682fb22f445f8a7b16a215cc4288283113905c619f82d4818315cc0aa889c80f322f416880c110f622fc46088c3073601e445c817d14f61dcc3778aaf018a0a920b2c93504fd030613e8171018101e646088c3117e0e6c3de88ef0b92159c34582dd10f609f4060816500f222741f488ba85bb22fc46188c1073623bc3b9894515960b462ec888c82fb22fc2ba857310a2227416e817c81830b4413e8a0305a20c945ae83270182275c23c83770fe10e6e163839b0453219c45f82cb10f60b3c42882c70c462d6c21e88ab04520474446833d145222e445e8567083622741c484a118621dec3b98751128a230c0d385c9128e29f44bc854709de144411d8194883722fc165887b059e03544284229887a2d6c3ba879508b2106c1144459887a22ac45f84591172118406a889c88c315b46184459887a22ac45f81a508a2227422488bc88a301142bf81151482089402f44498ae630c2114c8bf0c46138446186710cea170c19588bd057e172411488b8887b117426044318476151a216c89d02aa22e2161c8bf11de1dd44a985670f7a172450286c907fa0c8a145c5810ed90606288819c82ef0a2c56d41558af614645a0817706f629e40aa41778af614644b68177017e1dfa0bbc60f0ac20dec53c857b133205dc0c08b190586117422f85190bca101420d8a4082ef0dec08b81771331109628f855a884305cc2be8b008833051c2844393822e11c423983770172017a136c39304d9103e3ba809504c6219a1fdc06d0dc50de6042846884a3198c5ed424597ca30aa0dac093056106ce0d981b5048a0944498417d82fa27e41bc832687f3043418043f78ba206243c743f38086014439243618a3a0d8429943e98ec61e2c09a85b113da296c1098322878728c433641fb8b5e19443ab878b03f50b5e221828685130b5c1448a1487832bb4231422583c608940f243bf8b9e056a1dec33316b10eee4988116874f17f44bc419582b21b2c0ca40798c7e0df403c439d86f6) (ReplayFast.packedGroup 6 0xbcc112820900ba05ec5838309042e08b41108a0f10ea10ec136832f10fa000418d8b2f057e132c1f5846f13ba13a4075878b0f0a01b40878af50dd61bdc36386db0d6e05340b681c105dd0afe284844f08520a6c2d24225857e11b20f2c31d063e11b2025c8870032221442f88830eea254c35d8773128a047409e862305ea06e40258a8502a20cdc38286de809719bc442885f0eea047443a877b0eca04f427088830656012417c8573058e17c42fa85ad0fda110415b82310476012c0f1c35304aa085a025c88510be1dd408e88750ee625143bd87511106012417c85730c460bd413483510282012c43e854706fe0e2417d846902561252025c51b0afa198c0a081e30026178402585a1060218445f241e382c6119c01c847908e906de16d845d033718dc0198325079103c61ef84128093012417a82c7008a03c44cb819b0b020b040f181730145066e17a8045058e079422680f1078e0894475404985ea0b1c0f2844b008a265c0cd801301ae01241e783ab036d012617a8045132e079422582c70336004c1ca857f033e0f341b78048872b0bd40228997058e0f440cdc0450335079617a8045132e0b1c0f283cb033701ec0cd848515ea0e5416043cb808a265c1e58147006612121e5c04501e20f2c1e783d1884a06da1e7c045016a067c1cb80490909079602280f103ca09a42c084bb079e078c1e8805f02e60d7c05c41e58b0207921e5c0450a1211bc1e5448f8ad6159c42c448b87d60f5c57c4291918e16bc46540d185220b3c068448989ca251a04ac8cf012a22421cec58102aa01141ce42bb8576236a243c56107ae2294231856913822712240c3d50226103a23cc3ed07de017a099c1a5026511d61ea811107f20c0430e840e88d7108c46e44658a3e284a22fc51d06ea14ca22ccbf91506093e16c89c915fa189c127443b8a3215f45ea443387a6104a217c4131812002a216c52513b5109e42688570af2228a211c8d10b5e235a1b2c4950ede27ac1b2825116b9107629985390b021e4a1c7c453071d0ffe2f883ff0be90986311898c825b00cc096415182a209821cdc0190735087619e821c809706d402540018b5e00021b0c62506c10c9627c832484a30164128441b894a140200ac4a50029005e25280168017131c0054413897e002a207c4c30015044e089800a881312dc00543e787ce002a201c4b900150416082800a8217042c00541118222002a1fcc4f700150fde27a800a87e313cc00543ef89ae002a1f6c4d500150fae269800a87d30fac00543e587da002a1efc3e5001508fe11f800a87bb119400543d788be002a1eac66500150e9e330800a852b195c14a42cd8bf60b321cdc74711b905f6165817c87270ccc1fb43458c5a0d121c7c3ad0c9d087616c821c86f3306c46b41b185b206c21bbc5af0cb9012e331804a834f18b40d343718b9216721b0c36709010ace01182b286ab195c2ff42078686081a107c45d041d0c9e317884083d3008c0f4401b8c1e006a192c45d084d0c4e2c08b4e861b15f46244305867e303217fc52117f506d633181b4849318dc12442fb985222ca17cca0b11490bce5ee88de85bb0be446442db91ca220a16ac8e710dd0346068885885830dc425441a18992002a042c0d9010a11a44f188f1006606845c282c10496094c30d8617020e0d942d542c18c76036416d82c085a3159c2a142b98cb219d2114c521045109161228558835f04743ba41ad8e9e1a2c3218c4680331f4c00c8b5a82c70a341fc404b8b46012c2d04073827202b201dc13f0eb900760c181768033192c3a1803b00320a3408982010a5200742d5892507d605c200ec03b0e860064089828d0222042c15c8163140212f42948a91003a017c0098bd1151500ee00c87430c960a3401d83050bae07e411f84db00e500ee01d8743042e0f9449481ae80771d0c146864b00760fac2cf8171060d00ee3a1864b035a132417d823f040200ec02985d6835b192c3a1828d035a1c9c26d830c835b07e4387830504a608b42d48619035a132215cc7430c960ae41688112857312e43a1864b04020ae401d4019803206bc3a1864b05a30444085846b07da149c0b18bdb049a017c1ee8012835f1d0c32582d109b606bc26c831285a308fc3a1864b098e0f941f6828d042e01ca161c65709690afe05f80a6854b0d740ce429b887610bc284406183f2198c17f82fd0c360a34540890d06ca018201bc413006d0a262728864835f117c331817117920fac26c84db0992085c0fc81af060a186c58d41778a5205da13ecbb105e5053e1eb83d5029d06d629487b0812f025c0da426d8a3a166a135c275033908a631b8558840b1a5401a41db8a86151c287838e83b308ec15b41cd866625ea0afc2010db9025604a89e881cb17243b989450ef61d441d380e4825b0de44f140e58b92069c1c489790183151c2888194804f054c013826a8103045c0e68392805b07fc28d8924801722fc01685c3117a002c27088c30a0623045a9839b182a15d4072400b8016230a03cc5b91269002e45e802d0b8622fc03c88670f7a07644608b53073603042d785bb0b7222ec28d82050452076c1368217001622e42f0820710f609bc09680bd010229f43cb86f30d161a6453d8b51018a15cc4288593113904b628d8119062e017c2038423150215940b387d70a75)) (q (ReplayFast.packedGroup 6 0x7f411289eb141a017405b81f7057d016e2658b5d1346022c430832b063a0d4a029c049059621cc43882c700a6132c5ae89a3060a2182029c049059621cc4388c31008e0bec1d680190c460b1c029805d0449014e118807f0f56017c2278209060a1424507886109c20fc4196881113462f8426784cd0f2a02ec37c86d5144e0bac10884ab15fd012e22085cf0f22069a005c10b0bae04bc11f80b907ca002a007c04514e2164c21080a3072e0b02003c2f5000e071c17c4007875a0bd402480070596003c18d804b058e309c4398871178e0004434857d0a32083c2368269045a307c1158353033e0dd447e8145016e03aa007c04b05ea0b1c2de877f0b7e045405f844f16ba029c20c80ea800f237400c88d717f20bcc437804b0b5a0bd416380070026099c01b879500a60d4c19587ad001e1dfc4684053858e16b4437801911ba0124025800700260bd413380370f2a235c5fc82f3045a014c44a8329065a003a029c2f30b5a237402982c710de0064025800700260bd413380370f2a235c5fc831f042e1dfc20681a9063500de4a9811d0cd62254184833f06a5003e33a867309c2170c2e488c90afa0bbc3128c43034622cc307860b008a15742728b6707de104a003c04910de237400c88d717f20bcc137804b0b5a0bd40dc813101c2001c1848a550f161e143798945006e16f43bf8217024e2254196800f05722d7c565896109c205640a586cb018a1a5415a403785e616b446e8007061229543c28945045a014c46b8bf9063617044d9840d14e5001e17a8049009621bc1798bf911ae006446e80e100f60b1c58380070efe017c18d8ba70822071c02d8036800f0b1c024886f05ea012c1798bf911ae006446e80e106a6095c03d85ad178e001c0818795020a00cc06b89cf00c504164598105088a118c44a83ef08e9040e4378953023a281444a84cb0206048a082c11902621f342e485d10b9e23240ad81050f2a254c08e86bb140a225405e84cb099a11d2082c57d0b8622cc28d8105065a19bc44a810317620c040b186110fea2a941cb8b9f039e14da082c675004a13841f78105081e04bc0a5823f01c61082070c13104de16b419581710292225408e830f104a2c14007879517c21e2c3d6867312c22d7c56586eb11a2170c087815b11921dfc36186d705de04640cc88b30532139456a40d781ae164a025cbf905e601f402482f5058e012c1658c2710e2029c3bf831b038e000417c88690afa0c94107886508da1124134822d0ee60d4c4a281d0814f016405f80a7155a03ac070811680972fe4179807f00920bd4163804b0efe0c6c0eb803791921dfc03b88dd0032235c2d681c7114a15a4122846d006e09a40e0852d036e11c4265898a848b117424388b28383232402e8269183e06dc0e0818309c21a220ebc2f30efe01dc46e804917f216b417a82c70afa075c02e831304d2307c0db819f1316132c107827a83af0bd42be877f00be2e9c2088a4900b715f410784708097012443788d717f20bcc03e85ad05ea0b1c02d80590096095c2e088dd000e0914459848504ae01140ee81d703a6229416b88c90b9215a449085f1061e1d7c44a894502ee17741b742d78a3604ac5f1406589ca114c1c48064848b0bd446e801900922fe417984f901a623242e4824506560cb444a8217028211a411242458ce6262c3cc84cb0eca142421f85f281a715f41d280d2800f235c2d68663074e165c0038895065a0474187879517c2248401284e111920bbc459404b858e012402d886f05e606dc02c811904de235c3e68bf90b5a0bd40dc80190b82237402585650b0215f445288c90b9219cc3cb87950f321bcc3a789530eca1aec2f885ef08860a1c0c98547056a0dfc1c480c5116613e424b404b858e012402d886f05e606dc08c87cd17f201fc17a81b9075622cc0258ad7119222942b485c9071219cc3cb87950f321d3c4a987650a8e1aec2f885ef03260b5a025c51b00b2012c0958bf480971784459851b00b201f417a82c7090a01141b08795004a0fbc1d383e9009609121b0c5e105ea254c50284cb0a1210ac0958360875701fc27c81c10bc20bba0e0cad7119222942b485c90ce62b944c541b786560cb41a982171129012602488808097183c2094049910e012c02482f9110615cc311885f05ea006444281c10f5a29f433a831b0b861724270851b10fa15f40db8775023a21d433182ef05f61394122860f152a29bc23c836580be042c2074245848a06ec3ce823f08f2104a177c57d049218dc552819f08d20bc20dbc04905f2220c17a8c310c820bec0db86370c490706442888300920be42b9885f05ea0b1c3cb87950d160474618864110ea0bec02381e5044a2c1c1828171036e00cc43e800106360d9412884351529012e441888500320cac02482f90ae6217c31182f5058e012c0e086410eea1dcc4a9811d128a25fc43a82ef160e0d4c12b826705e60ddc550809d0636173c3318141056e04c409c801306de00a41cac2fb008e08921b7c479047e0d461f4832f87ee104a177c88500320bd4184866b0b5a1fb428d8221842e07941be811702e614e20e0c88300920be442f82f5058e0b6c2508047044a0bcc02e8b07042e08b443a843b023a1e5407d404b9106221400c832b00920be42b9885f05ea06e416384e1027a012c61882fb008e) (ReplayFast.packedGroup 6 0x23242be804908762d7201bc00f114a235c00382f500aa132c01b85650ad22324024c20f08e610ec094403780aa132c5fc82f3001e237400c88a511ae21bc01b83150d7616ec3c28a33128a10fc5398670806f132c5fc82f3001e237400c804910de09bc3e6800705ea06e416380e10f2e1e543cc86f3023a1d9444a8037020617bc2fa846b0b72095c143851b01720ccc11a82b5018a27ac110812b14ba0d4c24e80b702be05c201bc00f11ba21bc1798bf901c21e5408e88950f321d943cb86f309960064003804905ea0b1c21f84410886018c07589eb0a120a3401b846b0a3602e43318221104204ac5368033093a106c08b829b036900de27087cd01ba1b0c061811d0e6609bc0dc85f104ae0a1c01b8067066608d401982b51166031422980c7011a297407f80b70586053415240eb801e1f340e1406383720c5c26780eb00c50386265800f11ba0064437800700920bd416383bd0ce219cc22284e1066a2254070843f0a110386270832b020a1f3408180e0820b132c1fa84cd042e0f54583812b13d60f5c41e848082070c5c2678a3301d7029c23540e1817a056c27481c281230ef433881f30ce5018e3358a350f0a25141de867302a20cd41fd4055801e2294031800f009223741798bf911ae001c17a80e100aa15942b485ed1192274c232809080ab003c46b82f317f20384221844111ba0064024886f04de1f3400382f5058e03ac3388a5703aa1e5c3ca88d1062a0c5c3a7873300aa030c0288a430b2a1c7c11385cc81d7003c46b82f317f2038421f804910de23744d38895000e0bd4270850901d6040605c8b5c80ab23242be805481d7003c46e88d700920bd4163831b08d627b44c5878b0f1a0aa43a78765188e17c42be809104ae022a070c4430882003c024886f11ba269c44a8019000e0bd40dc82c707aa029c18d846b13da295c4c5878b0f1a13841558333066a1cac3a787650eb204fc036827f0e3e1b8c3f488c90afa038409a825704ba06dc045820b07da08fc219859081c30edc1d884d1091a0f64301858c80c7003c024886f11ba0bcc4d3889517f2006445288d7000e0bd416380630aca15a4464851900aa0c6c23589ed13161e3419587650be6095c1108352811705cc0cf81e080ab232446e89a7112a006413787cd0b0a029c02a80d7012219c40ea89d30f2e1e5418a83170b721ccc06e80510d86022a06bc173033e05da045c71f1192024404588b308a612b4257860906ba0f6c3568069000603fa045c0330115024627084e51166022e23484670c6e0bc2031c9a7112a1f340dc8b6908d6029c05c808b00c61e543cc89530eca2d5c3364063877a19c427584e900c5022e5b4846b0a36269c44a86630b5e16ec2dc826f0f9a0cac0b886730116105c3cb87950f320c5c379874f0e661d9405e80dd018601442fa86b90d861c7c143823500ce0ad43518201012216842f088c9031e1654113819d07b6026c259409187a62ca404880ff019a12cc24184b0817309a418e81f91691029e28d807d02e2029c18e8b06814f198c23c80a307be085c005805e8147198c1268a01002608fc1fc841280fb198c1f4825114020dba031cb690b7616e4036815b0dc602f412e8317078617d2029ca590a8d01162e883be80631384209400f801e0be402482cb008a2184438801900c6014c18482f5058e309c03f835304ce00c417d8047033500c616382f500a60c2402482cb00c60064438804510c2003c17c8c2700fe2c1c5ae835304ce21cc25084490ee625144bf803107aa11d4009847b00fa0a6c24281dd03a6083c2ae837f16ce10dc1dc841280ff15cc439832b02e20c9443284a1089209843b984e109ca25141eb83d507d629f420983e915d5003e17a8063058e003a022c04904ee0bd41658873065a21c400c8063000e01fc53e88110b862bac270852105de219402280250df60f5c1f583a7081e2c9c2d1407f80a60bd40318309058e1e5c022845d0c6e0c9402d826706a6094c31240458d161bcc02482cb184e09dc17a8873065a018c31182c710ca112417c80450b2612140628147056a060c228406385ea0124165887315da21a403f806300be006408a80bf05f2028c3bd87730ea225144bf8927055a0e52051c46116ba255a031c049059621cc61388690146018c18d40a38a3601241658873184e2bb416a886900a60c243d58623003221c4051877b0ee61d444a28a4315960734338892710c20cac154833502820b442a3835902b2143c1bf819d01220dcc1f1836b08d20a2411f40a380920b2c4348c2705ea241403f828b06fa0be45ae85f880ff0bd40298309000e0b1c134817b045e01fc18d816f03f209b405b8353049604041a5407f80920b2c4398c2710d2018e000887080b700cc1e4405380a60bd402482cb10e6016c2be8aec80b7014c02482cb05ea21cc003845f08ca045c05b8aed08762ab2029c0490596188c00382f5058e014c2b2845f08ca045c05b887100b611ca029c0530ee625143bd87650eea254c17a8049059621cc3118007058e1114430801910e219c4493805b09c20cac284843f184e107c2fa825703c5014e17a8049059621c431182c700b6014c14082f880a70b1c17a80490c460b2c438805b184e00641d68c3105f6011c031803309f6029c029405b90e62d74134805a80c7001c284843f1466)))) (q (q (ReplayFast.packedGroup 6 0x21d444c89bb01f60ba42e4827f00f20242053c3f101370f744f1407587ca104c0d0847907de20d45cb879c80c3052c17d8012804f0b94118802d056e170c12b401f90da009c143801f00c222c4463886d01a21dc43b9897f128a1dd442b87c90c4601c4497845300ea2204137872d04c203ac1664075843a079446d811709ca09f2038c3d707d60f540f2827b043a18f441e4061918e21b401380d10ee21dec3a888570ade0a1c006888104de0634396832b08ba08940f28123007f01640fc85bf00c2198c1514027803e21b44638027000e0b2c06a8c23114619043ba877b0ee604743a8894512fe224c00688db116200ac0fe819b0016233a013c02711b5002e1ea82e3014e16fc3bf8479063e002a013c86d003e19143ba811d11261dcc4bf86ef128a1dec3a887170dd206e446381c71846228c01f8881059207341748071116200ac5dc802680e321b444082e9039a0b8c0dc835708ba0d6c11281e500da043c58386c70d6e0cac1a2403f9146224c153800d067a00fc45884e109da01c40cd83d7011a233a00fc8db118e21b40a780d10ee21dcc37789450ef61d4434687750e661ba414382e510ae15bc3e4862300ea233c0738881036609bc0c6816b0e5a0b240e682e9011e0b04087815902b6097c35e8697017a072c0e2801f076a059c25085710a8e05dc06686030cde0c2c04d827681cf003419e821d11620c7c10b84a10efe137412a88a313d6039c50f8676829f053c1a88006857313bc19882b8829f0d4c0a788da86a722c4250839d1145053e1a882e310da231c311845d038e0894611814f00ba01641348a7b1126085c1a9877306562514155877f01710d5e1ea83dd07e20fac112814b0a12104c182842900250d4606a88a3087a128445840f187ba03c21a5c3b30be90d1e2c186fe850f231c44988570ade049213cc2791419024605e8287012217d21a2c88104de001c3118097055e0de44b88191062a05b219fc00710d2217c4368861065a05e2197c3890861029628d833d050a24940fc8663021616f41f6837d07be029420a410b82161daa0bec17d06010ca61f0888886071394033408782aa146431c83031246187c0438aba829f04743ba8a7b0ada053a18dc88f111622240fe89b708c108b61ee863707aa0fac60384708443254c3aa822d0442132c2194313823a1e543788271065a015409d8a6505cd0c3e3ba877b0ee604743a88945111e212c03a889086170fac1eb827a830b20f413d417d82fa0ba40c2815309d2094a180c30b01761334116414f829e21da0cdca9f147a066c4d442ff867a273217cc94512fe069c59841ff8cc614841eb83eb02960bec18c801302e22f7c0ff82f885f70e9c1a842f985fe0f9424e42f787f605420a7c11d0de2015429f8326803300640a741cf8032073a0c0c0190301024600c809085eb00641de414580320512025c019009501fe00c807e85e7006422a427d803209f20bec01902f90bc600c8392834f00640d34075803201d2177c019070d086e00c821a85d700643764151803205420bcc01902f100d600c803485d300641c142e780320b9a170c01906890b5e00c84388593006417042c580321652160c01906b10afe00c8406813b006404e403d803200f215ac019128d0ab600c851281f7006407d42ab80321a9a154c0190f1d0a9600c8bb08543006460a429b80321cc214cc01915ed04de00c8136851b0064550428b80322a1204cc019013104ee00c813a8513006435d402b803200aa140c0190f0d09de00c8b3284e700645b2426b80322b9a133c0190c11098600c873e84bb006450e42578032249a129c0190ce1093600c8672849700642574235803212b2119c019096508be00c84b4845b0064334422180321632102c0190cd5023633183eb042202341f283df03fe0812108c3d707d60e9c209420b803225fc4a283450e1508161468c0283fb1284038411f84de25c408f829280df006403741bb803216e426686ec81db1bbc4a2832d01da0ae20a5c3d5037500ee00c897f128a114c272846312ba0d1404e803a81b7036c0a541f7803201ac542816e83e7001c06f80d083c7297456480c50562220a0f0c27104de2254006888283bb0064277826102721e0a090c019062e101c090820c83330fc40cc41d988b22f2a0a7c50d030e053c2c641d78cb22b2c1938aaf04ee0cb4102408d811a103c088801283ab21fc42a86331189074e476890501aa227a0e7c865091221a20cbcac1032e0c9a0e0c0c7005106062ca81810e7d06ee08883f9081d06de28a88da825b0a1455c8347025906a6042884a833704f40ec419782ae065a0b7c3ff02dd06661ee88fe8327110c20085f68217042c02f416f87e617d201dc03b0bbd058e11f848082bf0a145d582c4829315f40dd414784e609aa0a2c00506ae08ca098c63717ce12641d1842d15e904be28c8ae0822b0454012865702f222b2094c87307822192093c4430d91048e52888da823319243b9897f0c46172c45488b7070a138c52f411591b60094458410588160b22081c3e7065d03ae09e8a36812f025c05940e188922222046c3e90825019e08e832d0f2a0ae2031c52505d1015608e8b0e800f0bd40e38006806f07e4540817108060bda007ca43001e143c0ce400f9486150c2a081930541001e00788d7000e0bd417980370b92) (q (ReplayFast.packedGroup 6 0xac172801f0c46159c47787750ef61dcc4a986e90e661d444a286ef12fe0a2403a81bb05e601e404080210176030c048871b012e114c1c5814703020a6c13080a50126000c0e480388007000c01080c3028e037435b80cf0d8e02f43838623109205b4063802312e1024e00180210186051c06e86b7019e1b1c05e870705ca188c0dc816d052e024c4fb8023073a21da04dc39d1151025e1728079116d008e04b851706750086010802312e21eba048c075005601ac00f82e500f222dc04088ef0eea254c179856703760a243b986ef017a0b4c048888710ba032447d40918122007a040c2e500f223bc3ba895305e6159c0dd82890ee625fc3bd87510eca1ccc31182a7050a0cf445b87d508a602f405d80c30e0e1b5438d809b10ba02041c58187028e067414d81ef014a0ce405684e302b609640c58240815b114c3ea85670c460e3c056838d0a8e202424840ad82b609640b740a588a601a427380f907b608ba040c5c30b8a0b4c498851b09ce24941c781f911522d74040409b91de1dd44a982f30512159c0dd87d5019e1b1c06180bd08a61dcc4bf877b0ea21ba431181b901220e2c0a38181000605b414b809301aa27dc454409185a6139c1c781c7115101e6477877512a60bcc2b381bb05121dcc4a2877b0ea21a343b287330dd2188c00085c902f217742e58253027a1ee405e80bb019e030c383815b0d7e1c6c36389bb05de063c11d80fb044e0b440b686050a1e0a4c14b83db0cce04da03ac07500d601c4015407580d600ac03a863d07aa0f5c1f5818480eb007c015806b00ea23bc3b98567067a22dc1eb83eb15f20424454808d014a12841c484e10b86116a03ac1b911de1dd44a982890ee625143bd87650dd2159c31185c902f201cc13781cd05922acc04885b905d60bb42f740738c4600040dc85670ee625142e48253027a1384195877b0ea20f5c1f5808d15f222bc45083a904760392035c01f00e601d4035887d119a01bc5bd801f00ea01ac039887d119a048c037c26f14f606ec2e581210eea1dcc4a989450dde0a244dd82e9155501ae015807500e611ec172801f0c46159c47781bb0eea1dec3b989530eca1a343a886ef05120bcc037807910ba23ec3ea8887031a02f413782af0e0e1c4c09c833b015a01ac52984470a8e0d2c0ed407991de1dd44a982f305121dcc4a286e90ace06ec31185c90b96094c275807904de0734559802e80f323bc3b989450ef61d4434687650f5e212405e870701f501be477877512a60bcc14487730dde1ba42b381bb00de11740f281b90c46025419587d5110e033c06e826f0d8e1adc1578097032205b44b8406f837223bc3ba895305e61dcc4a2877b0eca159c0dd82e50c4600042e481790b96094c27084eb00f221fc15b82ef00de16b421f81010a1101e6477877512a60a243b989450ef61d943748078812b11741718b07044901d6039847b0056007c31183dd07e2025443e88cd04de01d406688530ef61dcc2ba82f10eca251437782e905ce0cac046809a806f0f5418e80370282058a04dc8cd118a09cc1488164812b0fc41ee802b07aa01cc00f88ef0eea01d404d885d110e0254137872d0656023204dc8ef0ef61d442b380010b9205e419583f107ba0f5404683eb044a075413d81750a16058203ac0750055025615d8beb11aa1434110407984de2acc075407585c60d5a039c00d0057007c311802b0f560b544348873067e218453d8aed02f2098c3bd877306561d444bf807310ca0f5c1f58af91396218a039c02b003e21cc16a8aed0542138453d87ab10c2098c04d833e8057007c3118075005603343ba87730dd204743778951111e212c4458079141e21d40c6872d053e01cc0474079854e0252015c075003e188c015817711de01e43ba877b0ee6283c374811d0ea225fc1628951111621d414e81c7111105de447811d0eea19140e382dc80f30a9c03a8095003d00ae0dc8075003e188c0bb802b10fa223c46688ad023a027c19680670de211fc34c402b941e188c2b388ef00f2025409087750ef61dcc4a986e9023a1d944a286ef0512254444c802b027603ac2e489bb05ee0ffa0bbc2a7012a223c466809f029f035416e40958c46159c47787750ef61dcc4a986e9023a1d943a88945051225444458899034e17240bc82a109de0adc145823b05a2151c3028389024205ba03ac01f0c46025406687750ef61dcc4a986e9023a1d943468751128a1bbc1448951111e212c2b3807505e606ec05e814f141e21d40c6872d011e226409c835b05e2056a0a7c567037602f438382a7113203ee2b386230b9205e415084eb066e01bc0c581f7088e0ecc2a34075819a1dd408e888f0ace212c3b989450ef61d4423d88990b9205e4150813d00ea283c43a818d05e20b0413f407587e20f7431d8074819b2d44477885280eb1dd408e8899061e146c1d3861f00ea041a04ac01f0372033404a80fb111e04743ba86430247071c60840fb941e159c47781bb02421dd43bd877312a61ba408e8765128a0a244a88875113203ae2b386230b9226ec0484095803e0254447811d0eea190c073c0d5182102564778775023a22644778775023a06e400081a9012903360dc847b003e188c0538079119a21f4189888e80f3283c311856711de04843ba877b0ee6254c374811d0eca2514377828912a2) (ReplayFast.packedGroup 6 0x1dec09e833309da13943a8815900160e2c521819d11a6115c14d40278002007c45a88e100062364465856701aa229c22484a10e5207743b98349073613fc011c02711a5007e00088e100062364465843d000e05e4195800f88ba079404a4003800223840008897000622d446c88cb001e001c6028178801f06e415380d50086229a001c00111b2232c21e8007110a23bc3b9894515962382000c001119a0004001800710d2034421e88ad054e007c31180d5029e308c44f81d30eea1dec3b98953023a1d944a2897f09fe223c142833d001e13942298025013a01e2007c7c10c46002c01188c504e60aac09a85b114b613bc145821e8003000c003801f001e21cc000886b0a3600ac142833d0cc600b4432806b0942218c023837b09be122c10e877f042e079420e8a410f020c1c0a1841a80d7003c001801f0ace21cc000886b005600b44328aed000e241415a81cf0ee613bc2768945004e29f2023c86510e6002c06a81cf0942218a015c00f003e21cc000886b0a362bb43d585670006188c430802b10ca011c423806b0252073c27284530f2e1e54250874f12a61ccc431838b030e0c441bd84df0efe14e403984cb099a2be407b861504860b0a039c219049603f40bf406b8a3621cc1eb83eb09160bec43185830a6229cc1b8404790ca001c15381b90086035443140438ace188c22484a10ee607744a2859901c900ae007801f10e600044358003000e0b1c31d8085137e03643f88399068606c45898b2d0c3a0f14478400f803e159c00180070c460344007802b0086003445b845300d603543bd8773021222a43a8897f071227dc0628ad10c42060c2a385c3152a04aa021c003000e00ac00780d1003e0b1c0218001067a0a1406a804709ca0dc4450806f8a36198c039860f00dd01ce1b1879e808f00044578047069e01be0f281e68087000c016c00d000d00ae00180d1003e159c003802b005a010c3ba806b916e035461888a88087047444c402d887a0342015c00f00060b3c068801f0ace001c15382c70c46172401580430e9a1d843ba87950c820a342ee835b09d6222c06a85991136054c36f806b075e00b2035c21502a217d2021c0d1023a035418d402b8b9200042b382a70c4618ec015811d0e9a1e541468a7d0b320d6c27084eb06560d8c234849506fe00b2015c1a91121003e00180d1000e003c015812d00160354084402b8006001c007833d01a2007c2b382a700020034015804309c201ac61883d7038e0234450406b8b921dcc039894504ad010e1ea833d06e20f5c1f581c703ca27ac45089a50282044a015c00b115d003e00180d1003e159c003800f113204743ba80a7116e30c404d400f80060b3c068801f0ace001c153862300021724007804300d613bc276806f0c8211f403a874d0f2a151c2a08a7d047600aa03ac0d1000e047406a80e080df034415386230eea1dec3b9811d0ea2251406a8a7d11120cbc15b406b8b92188c12987970f2a1a2c08e81c701c1010e0688007111622bc06a811d0f2a0a3427083d707d6084428482fb07be113a016c5470a8200ae0ab8194801f029c0034003803e00ac00187ab05aa21a44398a7b15da00040bc87750ef61dcc15089530e661d943a88945027a00b409481bb0b96003442f81cd1486056c0ac82270e3a01ac00780bd0c66133c28782bf07b6046c119400f94f61dcc4a281cd02a61c8436f815b0e3a05643bd87511486089c0dd87650eea1ccc000862301d6054426785f5057e010c08d800f046600141ed406b8b7617c41098204805b000c434801f10e605e416a8aed054204f453d800110d61eac015802d09da009c42f829f0016211a013c6630a361dcc4a2832b05ca0a9c1428027056e0bbc2d68074805b05e4195800110d60a84270886507ba0232001c003005a2332034c4530c4601a427380c915361244250839080c31ea40f48204805b01840358003115a007c272806f005a2dec150406f80c201ac00188ad09ca114c3e0802b05ca007c31185d10b9e01bc06688530eea1dcc2ba89530e6625144bf81bb05120bcc08a80511556082c09c8715053212840a282f880df000c00f806b00c200ac1728081038e21f4611806e8103173c2e888ad08a60a9c0a781d30ee625144bf811500f30b8415b406180d6000c456802b003e2334030887d0c7a09bc0498079019a214c3b9857502d60bc44a281a704ba2aac2dc809105d6300426583d715f20d1a03cc01f0006018443e826f0126233403588ad005601e401684ef09da02040488aab0b760c54140809905ba02bc61f40938242122c60840918b720f5c1f58af91846049c44f408193760ccc3cb86f30d161a6423f864480f323340058c0080c3000c466802b07aa01ac45682e5003e0a9c142833d0046018406688530ef61dcc2ba8765128a0a840d38a7d09de0adc11b82310be204d42d688c50a3601d603e824700260f7c088876a80c300ac00188cd050a0cf4011806b003e00b42708075029e074c3ba89530512018418b8a5b07ae02344624075867a0a141ea83f5042e042c17f817b04460fac0fa826d02c501863e080bd0dc2039c0dc88cd050a0cf401183d50c4629ec3bd87730eca25140a881350be223142d6851b00fa02e412383df021500b609182a08047170c6008931005a146c11f892500c207e423c400380d6))) (q (q (ReplayFast.packedGroup 6 0xc45a800111b22384004857d02aa083c45384490ee6251402180250082301402288d2801f000c46c8001016a229c2b986430ee618dc4708009110a15f4311845d01da225c007822c801315f428c8639015606941b3830d0fb2037c0f588b517c6006c2e1813316ce2e7c453822b018a15cc2508355148a11e401840038002005c0018007001221cc46d88b703e60344454823d089206bc44c40098006001c00b800910ca004443687ab000e0b1c000862302aa00d443188610892098c02c40118002069411e88650c7214642be8367061a1f6406f81eb041e2f8c2e1813316ce2e7c431822b018a12845ae8355085e11da004c003000e005c00081f300260342001c02d002e188c01080030f5621b44398865108e114c2728b510aea0a843b9868b04c62bac4a28861054a00a408b827b10be132c10d400380061f5446d802d10ba2d443ba8953051200842ba81bb05e6037436180c30d6a02f438980bb0ee625fc377877b0d1a1d9439981251132005c45b8453000214f431181551152128408c8035110e09bc130806902b6299428b8a530312002406381c501fe0acc059835d041a199c1194003804200b40008017002201240aa842700061ebc01c40498c4600b455f8021002e00a616c800102aa109c3f880ef0c8603143b9897f006a188c5f7832900510046010802d0002005c29e86230f9222c40db80351102055421388a30c8612843ba877312a625143778010806b18e416c8959040e087410182170356291c1d0895e804300844368873002e2194016884716a21dcc4a281a700021dd4024885f04ba188c17a815b0dae1b0403588630dde1be428c83d707d611cc13d80bf029a11b41048175006a0f5403f8160806b217c4368a0f10c20cb45668aaf03da00d2024c0010c460b640288052804300b400080170042236c45b885d16a215d409287750ef622644a986e90eca1c5c0288289110e01ac45484a111b615d4164812511321f541eb83eb03fe11cc2388beb015e0db417589710386064c1fe81be804300b400b805b00c201ac21386430eea1ba402482c90ee6251431182f50dde0ba4010895305121dec38b87f1157e000428c83d707d611cc238827b015e02fc1b6837d12e2017c0b3807307aa052c0b0834d090901ce213862317de212c444832909fe056c05e85b9088606fc31a4049884e190c3ba86e90042254c144877b0eca188c55f800105b621dc024887480d70554000406180b600b40008519002e06dc1ea815507ae0fac3f8827b029620f4242812b02ea0d340b0405b8c4600b455f800105b2014428a884b16a201663b9894500a7145431c83d707d609ec4f581ab1246041c1d382bd03a20a3a028c2d90c722564103821d07aa080c10b81ab07da291c11f8102809315cc0ff87ed10fe0bac14085c7008f16c4191402d8002005c3118283002600b43d5886d10e6219442f8863089212842b987750ee613fc399894512fe0bd412e813f0e3e011c0dd8263008200940e08294808f000400b803a805b000400b8283002606e429e8623005a236c3ea88a9110e22dc2b9826f0892128409087750ef61dcc4a98733023a1d94377897f051200ec22981bb02320b5c03080bd00a202ec389871f0d7e01a40ad8a650a2e294c06385f1026a03fc3338b3b046500b600080170506004c0168043008e000414182e30afa188c10781e5008a00bc2658b5d08762c1c2d6832b05d6262c2b98bf2805f15f410780450a3200ba022c0d704f62d742df843a8073190c00181bb0eea1dcc43c82db12a625144bf845305120bcc01c82e1017a0112023c623009215cc00187af008d012643b889b06062222023c6430006098c43a4043800200ee14182e30afa083c1f5827b0292022c134812a802715f428c8639047a06941b3830d0fb21c340ae8be306be0c64009840517520d02016c0010a7a188c3e483531162191404f87750ee6224c4a989450dde08f44408043002300ec008802c808700041a9809f11260a0c005857d0a32083c1f5802f84f611c4024819f02e61b9c1be85c0802f000400b801f849e001a001c26f0c46190c09087750ee6254c37489450dde0a240108002802f007c000802f002e010c3d5887310c615cc3218263001e2182021c001002e00bc00f8027008622a42b986430eea047444c800f864a00540b8800e80070bd417480028087000431b862302aa0c9422e822500b608241188043002a109c55f8875141e1ecc32181210ee6000c4a286ef0275010e13282e30afa068c60f402f800218dc0cc83f107d62d1c0828508805b0bcc311817c803f009c44088db005a000400f8015036d005e22e8088802b18dc0aa832508ba08940f287f102e2016c02c81f100f60bf400a8017015203a200fc88110da000431b82e301a61174112801f00b60c14449402d90da000423d86230626224c015c3d507e20f740984027849e0002011c3dd0c6e1464076889707aa20f44ed813104f2102411c401f84de0474196826a8007172c0dd802e8003007c172800111b221c400180d1019a1dcc37789450ef61d4442d88cb0ace1f4431180b111c20a8412b84e1027a009c45a84e5034e0a7c0cd80231109009e0068885031a014c047401f8002032c001c00300022364465856710e21f4405888e1003e22d40138007110a23bc0bc82a104de) (ReplayFast.packedGroup 5 0x1dc01083d511a2235c3e688dd02aa0f5c1f588a5004a13842098b870a1100962bb89b314ae0ddc3ca879904b6254c3b2804714b5008e011803b001d008e007800111be006403b802b0043000446f886f11ba2efc44a8055110602ac009c0df0025006600781ff00020064459800f0a7a237c46b886f11ba2efc44a81b904e20474378879505722d7c0d3806d021e1b3436180211106019c557819703ae120c13386fa80430d9c18681a50e1a0c6200cc00f0002237c43788dd08f600645df889501560c4c441401b87da146c2de83df00fa028a00cc3f10a36006402e82510b7e0f941f48171006d006633183dd07e211e40788364801f000446f800f1166006c00580178002235c464848f10b222cc2e4886f0f9a237403885dd08a613943cb87950e9e254c399875505120bcc00e88a5002e108c468890f04ea006200ec5dd0f2e1d3c2e4838900ca151c0628183031a1efc44140178cc6146c26f837b0efe10742d486a30a720f4c0b882c301e60c84369400b800222cc00d88d710de071c45288c90ad222cc46f85c90042220c31e826f001623442868245007a0fac1ea818480170e242b485c90016005c2ee806516ba1e5c06289eb0e9e297405b854702e60072010c5690b92237419e802111a209143f481e50e9e015c3b1891c80430cf414282e300dd006e46f88d71192172443788dd177e22540dc81c7023a0154452874d0f2a15a41c4897905722d7c0d380c0801f000446b88c90036123c42c845d001e079423d88df0b9221bc46e81e1001a0894441818d05e20aa41958335007e108c46881ad009a1a240fd827e8037003c00088df11ae23242e4886f038e04b4008c88304de004200bc5bf01710046096888308ba07941718225012a09a40bd8305065605c4019824d05521e5c0c186f303be078c0718369092e1b9c1cf80b6801f000446f88d71192172443788dd177e225402a843d11050026331831f042e1c0c3bf837d0f49000e331833d077604ba000c001000621c446c88e1001e001c00480d0801f000c46c88e1001e216c5a88773128a004445a81a710e21bbc00b888505d2188c17a815b0e3a1acc0ac897f0eea1ccc3748abf00021f440aa88a70942006c2728025008207045a28295033a013c041401b800600040aa88a711b22384007885b16a21dcc4a28011116a069c43886ef002e2214174862305ea056c137877b0eca1dd4374857501961f441eb83eb07aa07fc469858b186e0ab42d885b309c202f4207811f01e605a40de8457018e028200bc003001e032c01a80008023000c46c800f10b62d443b9862311c2009c44280cb00020054011400f801e)) (q (ReplayFast.packedGroup 4 0x87418482170036108c468890914a9002e5e5800b000b000c0038001087a0012004c00111be2f2c001800701aa2efc0068016800b00345df400383b2006400088df002a22cc272801110b2008400788d710de1f3446e8155114a15dc00484630f2e1e54379895305120bcc001842311a2012c32e830104b2054c01a888304de032419a82b08007000446e886f1166118c3ca895305e6235c14487330f2e1cac0aa88a509ca114c172853d0b0a000c441826f04ce00144e982350b5a0f4c1288a0116ba03d2002c4530f9a237426584cd01ea02ec0a686bf0d6200141c0835d092208bc06480fe8007198c31c833d0006021c09783190a9e045c100815e8013004400781550fe2000446f8015004214642e18077000600240128b5d004603d2012c6630cf1008e0da85d70efe2c2c3c44015801e006401080150023008400c800f0002237c46b88dd002222cc0aa802508c61e544a9802f0046132c4f688d0804b01dc011c57d041e0112008c00111be003c010886f004602d411e8010804718dc2be85c300ee092411480630c4a0e945be803302e2043406d40218032003c00088df10de23745df8895023a1e5401088b309ca118c03385c306ce220a010c8dd023a1bc42be85190c6e02ac4418055103a0c9a00cc0010046216400788df0032) (ReplayFast.packedGroup 1 0xb7c0008009150600140018007002600d45df4009800a007c00140059796000446f88c90006001c46b88dd001222942b480051166002c42c8bbf003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2358505 : (runProg 6 (evenMask 217) (s2358505,get4 s2358505 0) p2358505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h58 h76 h96 h106 h112 h114 h128
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u80 := (R u112 (R u96 (R u76 Z784 76) 96) 112)
  have u32 := (R u96 Z1587 96)
  have u42 := (R u106 Z2117 106)
  have u108 := (R u112 (R u106 (R u76 Z2262 76) 106) 112)
  have u48 := (R u112 Z2435 112)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u112 (R u96 Z3300 96) 112) 128)
  have u126 := (R u128 (R u112 (R u96 Z3306 96) 112) 128)
  have u124 := (R u128 (R u112 (R u96 Z3309 96) 112) 128)
  have u120 := (R u128 (R u112 (R u96 Z3310 96) 112) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2358505 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3970,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1048,(R u6 Z1925 6),(R u57 Z2925 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4073 u120 120),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u121 Z1251 121),Z2181,Z3320⟩,⟨(R Z602 u5 5),Z1477,(R Z2434 u127 127),Z3599⟩,⟨Z892,Z1748,(R u114 Z2689 114),Z3866⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3988,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1091 70),(R u7 Z1971 7),Z2999⟩,⟨⟨Z391,Z4108,Z391,Z391⟩,(R Z1319 u122 122),Z2231,Z3378⟩,⟨(R u6 Z651 6),Z1512,(R u121 Z2525 121),Z3689⟩,⟨Z929,Z1784,Z2747,Z3900⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4012 u126 126),(R Z162 u12 12),(R Z162 u12 12)⟩,Z1132,Z2017,(R (R Z3073 u58 58) u64 64)⟩,⟨⟨(R u106 (R u76 Z463 76) 106),(R Z4138 u126 126),(R u106 (R u76 Z463 76) 106),(R u106 (R u76 Z463 76) 106)⟩,Z1372,Z2324,Z3443⟩,⟨(R u71 Z726 71),(R u96 Z1563 96),Z2615,Z3765⟩,⟨Z966,Z1825,(R (R Z2803 u120 120) u126 126),Z3927⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4049,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1189 u32 32),(R u121 (R u106 Z2098 106) 121),(R u121 Z3148 121)⟩,⟨⟨Z526,(R (R Z4167 u126 126) u127 127),Z526,Z526⟩,(R u76 Z1415 76),Z2382,Z3546⟩,⟨(R u65 Z832 65),(R u65 Z1673 65),Z2645,Z3827⟩,⟨Z999,Z1883,Z2844,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3974 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1057,(R u70 Z1941 70),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4078,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u121 Z1258 121),Z2191,Z3331⟩,⟨Z613,Z1481,(R u112 (R (R Z2483 u80 80) u108 108) 112),Z3610⟩,⟨Z903,Z1754,Z2707,Z3875⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3996,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1100 70),(R u71 Z1988 71),(R u57 Z3003 57)⟩,⟨⟨(R u65 Z405 65),(R Z4112 u127 127),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1327,Z2280,Z3385⟩,⟨(R u70 Z676 70),(R Z1532 u126 126),(R u121 Z2532 121),Z3718⟩,⟨Z937,Z1795,Z2751,Z3906⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4033,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1148 71),(R u112 Z2039 112),(R (R Z3078 u58 58) u64 64)⟩,⟨⟨Z493,(R Z4155 u124 124),Z493,Z493⟩,Z1377,Z2328,Z3500⟩,⟨(R u71 Z732 71),Z1572,Z2623,Z3774⟩,⟨Z975,Z1835,Z2811,(R Z3931 u120 120)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4057,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u96 Z1200 96),(R u121 Z2106 121),(R (R Z3179 u58 58) u64 64)⟩,⟨(R (R (R u76 Z575 76) u80 80) u108 108),Z1440,Z2396,Z3564⟩,⟨Z847,(R u65 Z1682 65),Z2653,Z3833⟩,⟨Z1004,Z1890,Z2860,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3978 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1067 6),(R u70 Z1950 70),(R u121 Z2938 121)⟩,⟨⟨Z368,Z4085,Z368,Z368⟩,Z1269,Z2196,Z3339⟩,⟨Z622,Z1490,(R u57 Z2503 57),Z3642⟩,⟨Z913,Z1769,Z2723,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4004,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1110,(R u71 Z1997 71),(R u57 Z3013 57)⟩,⟨⟨Z427,(R Z4128 u120 120),Z427,Z427⟩,Z1345,Z2300,Z3401⟩,⟨Z686,Z1550,(R u114 Z2583 114),Z3733⟩,⟨Z947,Z1805,Z2756,Z3910⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4039,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1155 71),Z2064,(R u57 Z3111 57)⟩,⟨⟨(R u76 Z503 76),(R Z4159 u124 124),(R u76 Z503 76),(R u76 Z503 76)⟩,(R u96 Z1402 96),(R (R Z2351 u42 42) u48 48),Z3510⟩,⟨(R u1 Z798 1),(R u128 (R u96 Z1628 96) 128),Z2628,Z3789⟩,⟨Z980,(R Z1851 u108 108),Z2815,(R Z3935 u126 126)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4061 u126 126),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u57 Z1223 57),(R (R (R u106 Z2164 106) u108 108) u122 122),(R Z3232 u64 64)⟩,⟨(R (R (R u76 Z579 76) u80 80) u108 108),Z1454,(R Z2404 u48 48),Z3574⟩,⟨Z873,(R u114 Z1722 114),Z2657,Z3854⟩,⟨Z1032,(R Z1901 u69 69),(R Z2881 u64 64),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3984,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1076 6),(R u7 Z1962 7),(R u121 Z2942 121)⟩,⟨⟨(R u1 Z377 1),(R Z4089 u127 127),(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1294 u58 58),(R Z2219 u108 108),Z3372⟩,⟨Z633,(R Z1502 u32 32),(R u121 (R u114 Z2516 114) 121),Z3658⟩,⟨Z924,Z1777,Z2729,Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4008 u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1124 7),(R u71 Z2003 71),(R u121 Z3040 121)⟩,⟨⟨(R u106 Z454 106),Z4134,(R u106 Z454 106),(R u106 Z454 106)⟩,Z1366,Z2311,Z3424⟩,⟨(R u7 Z703 7),(R Z1557 u32 32),(R (R u114 Z2592 114) u122 122),Z3746⟩,⟨Z951,Z1820,Z2767,Z3919⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4045 u124 124),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1170,(R u57 Z2081 57),(R u57 Z3118 57)⟩,⟨⟨(R u76 Z510 76),(R (R Z4163 u120 120) u126 126),(R u76 Z510 76),(R u76 Z510 76)⟩,(R u96 (R u76 Z1407 76) 96),(R u106 Z2360 106),Z3521⟩,⟨(R u1 Z811 1),(R u1 Z1655 1),Z2641,Z3806⟩,⟨Z990,(R Z1874 u5 5),Z2821,Z3940⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4067,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u57 Z1231 57),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3237⟩,⟨Z593,Z1466,(R u112 Z2413 112),Z3591⟩,⟨Z882,(R u114 Z1731 114),Z2667,Z3861⟩,⟨Z1039,(R u6 Z1915 6),(R u57 Z2919 57),Z3962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3971 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1051 u69 69),(R u70 Z1935 70),(R u57 Z2926 57)⟩,⟨⟨Z315,(R Z4074 u124 124),Z315,Z315⟩,(R u121 Z1252 121),Z2183,Z3321⟩,⟨Z609,Z1478,(R u128 (R u112 Z2464 112) 128),Z3602⟩,⟨Z898,Z1749,(R (R Z2698 u120 120) u124 124),Z3868⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3991,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1093 70),(R u7 Z1976 7),(R u57 Z3000 57)⟩,⟨⟨(R u65 Z396 65),(R Z4109 u120 120),(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1320 u122 122),(R (R (R Z2249 u12 12) u42 42) u48 48),Z3380⟩,⟨(R u6 Z653 6),Z1513,(R u121 Z2528 121),Z3690⟩,⟨Z931,Z1786,Z2748,Z3901⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4013 u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,(R u71 Z1139 71),Z2023,(R (R Z3074 u58 58) u64 64)⟩,⟨⟨(R u106 Z466 106),(R Z4139 u127 127),(R u106 Z466 106),(R u106 Z466 106)⟩,Z1373,Z2325,Z3446⟩,⟨(R u71 Z727 71),(R u96 Z1565 96),Z2616,Z3767⟩,⟨Z972,Z1828,Z2806,Z3928⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4051,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1190,(R u121 (R u106 Z2100 106) 121),(R u121 Z3149 121)⟩,⟨(R u76 Z555 76),(R u96 (R u76 Z1418 76) 96),Z2393,Z3550⟩,⟨(R u65 Z835 65),(R u65 Z1676 65),Z2646,Z3828⟩,⟨Z1001,Z1884,Z2845,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3975 u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1060 6),(R u70 Z1944 70),(R u121 Z2935 121)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4080,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u121 Z1260 121),Z2193,Z3333⟩,⟨Z616,Z1486,Z2488,Z3611⟩,⟨Z905,Z1760,Z2712,Z3876⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3997,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1102 70),(R u71 Z1991 71),(R u57 Z3010 57)⟩,⟨⟨(R u65 Z411 65),Z4123,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1328,Z2283,Z3386⟩,⟨(R u70 Z677 70),Z1534,(R u114 Z2570 114),Z3719⟩,⟨Z939,Z1798,Z2752,Z3907⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4034,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1150 71),(R u112 Z2042 112),Z3105⟩,⟨⟨(R Z495 u12 12),(R Z4156 u126 126),(R Z495 u12 12),(R Z495 u12 12)⟩,Z1379,Z2329,Z3501⟩,⟨(R Z735 u80 80),(R Z1586 u127 127),Z2625,Z3784⟩,⟨Z976,(R Z1847 u108 108),Z2812,(R Z3932 u120 120)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4058,(R u7 Z297 7),(R u7 Z297 7)⟩,(R Z1212 u120 120),(R u121 Z2107 121),(R (R Z3180 u58 58) u64 64)⟩,⟨(R (R (R u76 Z576 76) u80 80) u108 108),Z1450,Z2398,Z3566⟩,⟨Z856,Z1687,Z2654,Z3835⟩,⟨(R Z1025 u5 5),Z1892,Z2863,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3981,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1071 6),(R u70 Z1951 70),(R u121 Z2939 121)⟩,⟨⟨(R u1 Z370 1),(R Z4086 u120 120),(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1291 u58 58),Z2214,Z3341⟩,⟨Z625,Z1491,(R u57 Z2505 57),Z3644⟩,⟨Z916,Z1773,Z2724,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4005,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1113 7),(R u71 Z1999 71),(R u57 Z3014 57)⟩,⟨⟨(R (R Z443 u12 12) u42 42),(R Z4129 u124 124),(R (R Z443 u12 12) u42 42),(R (R Z443 u12 12) u42 42)⟩,Z1346,Z2301,Z3413⟩,⟨(R u7 Z697 7),Z1552,(R (R u114 Z2588 114) u122 122),Z3735⟩,⟨Z948,Z1806,Z2757,Z3911⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4042,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1156 71),(R u57 Z2076 57),(R u57 Z3112 57)⟩,⟨⟨(R u76 Z504 76),(R Z4160 u126 126),(R u76 Z504 76),(R u76 Z504 76)⟩,Z1403,(R u112 (R u106 Z2356 106) 112),Z3512⟩,⟨(R u1 Z802 1),(R u96 (R Z1634 u80 80) 96),Z2629,Z3792⟩,⟨Z983,Z1852,Z2817,(R Z3936 u126 126)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4062 u127 127),(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 Z1225 57),(R (R (R u106 Z2166 106) u108 108) u122 122),(R Z3233 u64 64)⟩,⟨Z580,Z1457,(R u112 Z2409 112),Z3575⟩,⟨(R u114 Z875 114),(R u114 Z1725 114),Z2664,Z3858⟩,⟨Z1034,(R Z1902 u69 69),(R Z2883 u64 64),Z3959⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3985,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1077 6),(R u7 Z1965 7),(R u121 Z2943 121)⟩,⟨⟨(R u1 Z379 1),Z4103,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1295 u58 58),(R Z2220 u108 108),Z3373⟩,⟨(R u6 Z641 6),(R u96 Z1508 96),(R u121 (R u114 Z2519 114) 121),Z3661⟩,⟨Z925,Z1778,Z2735,Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4009 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1127 7),(R u71 Z2004 71),(R u121 Z3041 121)⟩,⟨⟨(R u106 Z457 106),Z4135,(R u106 Z457 106),(R u106 Z457 106)⟩,Z1369,Z2317,Z3425⟩,⟨(R u7 Z704 7),(R Z1558 u32 32),(R (R u114 Z2593 114) u122 122),Z3756⟩,⟨Z956,Z1822,Z2768,Z3920⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4046 u126 126),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1176,(R u57 Z2083 57),(R u57 Z3122 57)⟩,⟨⟨Z513,(R (R Z4164 u120 120) u127 127),Z513,Z513⟩,(R u76 Z1409 76),(R u106 Z2362 106),Z3524⟩,⟨(R u65 Z821 65),(R u1 Z1656 1),Z2642,Z3823⟩,⟨Z992,(R Z1875 u5 5),Z2823,Z3941⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4068,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1232 57),Z2170,Z3317⟩,⟨Z596,Z1468,(R u112 Z2415 112),Z3593⟩,⟨(R u114 Z884 114),(R u114 (R u106 Z1733 106) 114),(R u114 Z2676 114),Z3862⟩,⟨Z1041,(R u6 Z1918 6),(R u57 Z2920 57),Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3972 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1053 u69 69),(R u70 Z1938 70),(R u57 Z2927 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4075 u126 126),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u121 Z1255 121),Z2185,Z3325⟩,⟨Z610,Z1479,(R u128 (R u112 Z2469 112) 128),Z3606⟩,⟨Z900,Z1751,Z2700,Z3873⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3992,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1095 70),(R u7 Z1977 7),(R u57 Z3001 57)⟩,⟨⟨(R u65 Z399 65),(R Z4110 u124 124),(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1321 u122 122),Z2276,Z3382⟩,⟨(R u70 Z664 70),(R u96 Z1518 96),(R u121 Z2529 121),Z3696⟩,⟨Z933,Z1789,Z2749,Z3902⟩⟩,⟨⟨⟨(R u76 Z187 76),(R Z4014 u127 127),(R u76 Z187 76),(R u76 Z187 76)⟩,(R u71 Z1142 71),(R Z2033 u48 48),(R (R Z3075 u58 58) u64 64)⟩,⟨⟨Z474,Z4153,Z474,Z474⟩,Z1374,Z2326,Z3491⟩,⟨(R u71 Z729 71),(R u96 Z1566 96),Z2618,Z3769⟩,⟨Z973,Z1829,Z2807,Z3929⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4053,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u96 Z1191 96),(R u121 Z2102 121),(R u121 Z3150 121)⟩,⟨(R u76 Z556 76),Z1428,Z2394,Z3551⟩,⟨Z840,(R u65 Z1679 65),Z2647,Z3829⟩,⟨Z1002,Z1886,(R (R Z2856 u120 120) u127 127),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3976 u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1063 6),(R u70 Z1947 70),(R u121 Z2936 121)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4081,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 Z1261 121),Z2194,Z3335⟩,⟨Z618,Z1487,(R u57 Z2499 57),Z3613⟩,⟨Z907,Z1763,Z2721,Z3877⟩⟩,⟨⟨⟨Z88,Z3998,Z88,Z88⟩,(R u70 Z1103 70),(R u71 Z1993 71),(R u57 Z3011 57)⟩,⟨⟨Z417,Z4126,Z417,Z417⟩,Z1339,Z2297,Z3388⟩,⟨(R u70 Z679 70),Z1547,(R u114 Z2579 114),Z3722⟩,⟨Z942,Z1799,Z2753,Z3908⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4036,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1152 71),(R u112 Z2048 112),(R u57 Z3106 57)⟩,⟨⟨(R Z496 u12 12),(R Z4157 u127 127),(R Z496 u12 12),(R Z496 u12 12)⟩,Z1384,Z2337,Z3505⟩,⟨Z792,(R u128 (R u96 Z1620 96) 128),Z2626,Z3786⟩,⟨Z977,(R Z1849 u108 108),Z2813,(R Z3933 u124 124)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4059 u120 120),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1216,(R u121 Z2109 121),(R (R Z3181 u58 58) u64 64)⟩,⟨(R (R u76 Z577 76) u108 108),Z1451,Z2399,Z3570⟩,⟨(R Z868 u50 50),Z1693,Z2655,Z3837⟩,⟨(R Z1027 u5 5),Z1895,Z2871,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3982,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1073 6),Z1952,(R u121 Z2940 121)⟩,⟨⟨(R u1 Z373 1),(R Z4087 u124 124),(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1292 u58 58),(R Z2217 u108 108),Z3351⟩,⟨(R Z627 u69 69),Z1499,(R u57 Z2506 57),Z3651⟩,⟨Z919,Z1774,Z2726,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4006,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1116 7),(R u71 Z2000 71),(R u57 Z3015 57)⟩,⟨⟨(R u76 Z450 76),(R Z4130 u126 126),(R u76 Z450 76),(R u76 Z450 76)⟩,Z1348,Z2302,Z3415⟩,⟨(R u7 Z700 7),Z1553,(R (R u114 Z2589 114) u122 122),Z3737⟩,⟨Z949,Z1808,Z2761,Z3912⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4043,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1158,(R u57 Z2078 57),(R u57 Z3116 57)⟩,⟨⟨(R u76 Z506 76),(R Z4161 u127 127),(R u76 Z506 76),(R u76 Z506 76)⟩,(R u76 Z1404 76),(R u112 Z2357 112),Z3517⟩,⟨(R u1 Z804 1),Z1640,Z2630,Z3803⟩,⟨Z986,Z1860,Z2819,(R Z3937 u127 127)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4063,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 Z1226 57),(R (R (R u106 Z2167 106) u108 108) u122 122),(R Z3234 u64 64)⟩,⟨Z581,Z1459,(R u112 Z2410 112),Z3579⟩,⟨(R u114 Z878 114),(R u114 (R u106 Z1727 106) 114),Z2665,Z3859⟩,⟨Z1035,Z1905,(R Z2884 u64 64),Z3960⟩⟩⟩,⟨⟨⟨⟨Z35,Z3986,Z35,Z35⟩,(R u70 Z1086 70),(R u7 Z1967 7),(R u121 Z2944 121)⟩,⟨⟨(R u1 Z383 1),Z4104,(R u1 Z383 1),(R u1 Z383 1)⟩,(R Z1317 u122 122),(R Z2221 u108 108),Z3375⟩,⟨(R u6 Z642 6),(R u96 Z1509 96),(R u121 (R u114 Z2522 114) 121),Z3663⟩,⟨Z926,Z1780,Z2740,Z3896⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4010 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1129 7),Z2005,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R u76 Z459 76),(R Z4136 u120 120),(R u76 Z459 76),(R u76 Z459 76)⟩,Z1370,Z2320,Z3427⟩,⟨(R u7 Z706 7),(R u96 Z1561 96),Z2594,Z3757⟩,⟨Z962,Z1823,(R u114 Z2785 114),Z3921⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4047 u127 127),(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1184 u32 32),(R u121 (R u106 Z2093 106) 121),(R u57 Z3123 57)⟩,⟨⟨Z516,(R (R Z4165 u124 124) u126 126),Z516,Z516⟩,(R u96 Z1412 96),(R u112 (R u106 Z2366 106) 112),Z3540⟩,⟨(R u65 Z824 65),(R u1 Z1659 1),Z2643,Z3825⟩,⟨Z996,Z1879,Z2824,Z3942⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4071,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1246 121),Z2175,Z3318⟩,⟨Z599,Z1475,Z2419,Z3595⟩,⟨(R u114 Z886 114),(R u114 (R u106 Z1736 106) 114),(R u114 Z2677 114),Z3863⟩,⟨Z1043,(R u6 Z1920 6),(R u57 Z2923 57),Z3968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3973 u124 124),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1054 u69 69),(R u70 Z1940 70),(R u57 Z2928 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4076 u127 127),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u121 Z1257 121),Z2188,Z3328⟩,⟨Z612,Z1480,(R u128 (R u112 Z2475 112) 128),Z3608⟩,⟨Z902,Z1752,Z2704,Z3874⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3995,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1097 70),(R u7 Z1978 7),(R u57 Z3002 57)⟩,⟨⟨(R u65 Z402 65),(R Z4111 u126 126),(R u65 Z402 65),(R u65 Z402 65)⟩,Z1322,Z2278,Z3384⟩,⟨(R u70 Z667 70),(R u96 Z1519 96),(R u121 Z2531 121),Z3716⟩,⟨Z935,Z1794,Z2750,Z3905⟩⟩,⟨⟨⟨Z190,Z4032,Z190,Z190⟩,(R u71 Z1144 71),(R Z2035 u48 48),(R Z3076 u58 58)⟩,⟨⟨Z490,(R Z4154 u120 120),Z490,Z490⟩,Z1375,Z2327,Z3495⟩,⟨(R u71 Z730 71),Z1571,Z2619,Z3773⟩,⟨Z974,Z1831,Z2808,Z3930⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4054,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u96 Z1194 96),(R u121 Z2104 121),Z3178⟩,⟨(R u76 Z567 76),Z1431,Z2395,Z3563⟩,⟨Z845,(R u65 Z1681 65),Z2652,Z3830⟩,⟨Z1003,Z1889,(R (R Z2857 u120 120) u127 127),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3977 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1065 6),(R u70 Z1949 70),(R u121 Z2937 121)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4084,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1263,Z2195,Z3337⟩,⟨Z619,Z1488,(R u57 Z2502 57),Z3620⟩,⟨Z911,Z1768,Z2722,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4003,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1105,(R u71 Z1994 71),(R u57 Z3012 57)⟩,⟨⟨Z421,Z4127,Z421,Z421⟩,Z1344,Z2299,Z3390⟩,⟨(R Z682 u80 80),Z1549,(R u114 Z2580 114),Z3727⟩,⟨Z945,Z1804,Z2755,Z3909⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4038,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1153 71),(R Z2060 u120 120),(R u57 Z3110 57)⟩,⟨⟨(R u76 Z501 76),(R Z4158 u120 120),(R u76 Z501 76),(R u76 Z501 76)⟩,Z1390,Z2339,Z3508⟩,⟨(R u1 Z795 1),(R u128 (R u96 Z1626 96) 128),Z2627,Z3787⟩,⟨Z978,(R Z1850 u108 108),Z2814,(R Z3934 u124 124)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4060 u124 124),(R u71 Z301 71),(R u71 Z301 71)⟩,(R u57 Z1220 57),(R u106 Z2161 106),Z3231⟩,⟨(R (R (R u76 Z578 76) u80 80) u108 108),Z1453,Z2401,Z3572⟩,⟨Z872,(R u106 Z1721 106),Z2656,Z3839⟩,⟨(R Z1029 u5 5),(R Z1900 u69 69),(R Z2880 u64 64),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3983,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1074 6),Z1958,(R u121 Z2941 121)⟩,⟨⟨(R u1 Z376 1),(R Z4088 u126 126),(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1293 u58 58),(R Z2218 u108 108),Z3353⟩,⟨(R Z628 u69 69),Z1500,(R Z2511 u50 50),Z3656⟩,⟨Z921,Z1775,Z2728,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4007 u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1118 7),(R u71 Z2002 71),(R u121 Z3039 121)⟩,⟨⟨(R u106 (R u76 Z451 76) 106),(R Z4131 u127 127),(R u106 (R u76 Z451 76) 106),(R u106 (R u76 Z451 76) 106)⟩,Z1360,Z2304,Z3417⟩,⟨(R u7 Z701 7),(R Z1555 u32 32),(R (R u114 Z2591 114) u122 122),Z3739⟩,⟨Z950,Z1816,Z2762,Z3916⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z4044 u120 120),(R u70 Z276 70),(R u70 Z276 70)⟩,Z1163,(R u57 Z2080 57),(R u57 Z3117 57)⟩,⟨⟨(R u76 Z507 76),(R (R Z4162 u120 120) u124 124),(R u76 Z507 76),(R u76 Z507 76)⟩,(R u96 Z1406 96),(R u112 Z2359 112),Z3519⟩,⟨(R u1 Z808 1),(R u1 Z1653 1),Z2639,Z3805⟩,⟨Z989,Z1869,Z2820,(R Z3938 u127 127)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4065,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u57 Z1229 57),(R (R u106 Z2168 106) u122 122),(R Z3236 u64 64)⟩,⟨Z590,Z1462,(R u112 Z2412 112),Z3589⟩,⟨(R u114 Z880 114),(R u106 Z1730 106),Z2666,Z3860⟩,⟨Z1037,(R u6 Z1914 6),(R Z2885 u64 64),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3987,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1089 70),(R u7 Z1968 7),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u1 Z386 1),Z4107,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1318 u122 122),Z2222,Z3376⟩,⟨(R u6 Z650 6),(R u96 Z1510 96),(R u121 (R u114 Z2523 114) 121),Z3670⟩,⟨Z928,Z1783,Z2742,Z3897⟩⟩,⟨⟨⟨Z141,(R Z4011 u126 126),Z141,Z141⟩,(R u7 Z1130 7),Z2011,Z3072⟩,⟨⟨(R u106 (R u76 Z460 76) 106),(R Z4137 u124 124),(R u106 (R u76 Z460 76) 106),(R u106 (R u76 Z460 76) 106)⟩,Z1371,Z2323,Z3441⟩,⟨(R u71 Z723 71),(R u96 Z1562 96),Z2601,Z3763⟩,⟨Z963,Z1824,(R u114 Z2786 114),Z3922⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4048,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1187 u32 32),(R u121 (R u106 Z2096 106) 121),(R u57 Z3124 57)⟩,⟨⟨Z519,(R (R Z4166 u124 124) u127 127),Z519,Z519⟩,(R u96 (R u76 Z1413 76) 96),(R u112 (R u106 Z2368 106) 112),Z3545⟩,⟨(R u65 Z830 65),(R u65 Z1670 65),Z2644,Z3826⟩,⟨Z998,Z1881,Z2829,Z3945⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4072,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 Z1249 121),Z2177,Z3319⟩,⟨(R Z601 u5 5),Z1476,Z2421,Z3596⟩,⟨(R u114 Z889 114),Z1746,Z2683,Z3864⟩,⟨Z1045,(R u6 Z1921 6),(R u57 Z2924 57),Z3969⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2358505 ok2358505)
