import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s1529854 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 132506789224625) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628003282983) (lf 3359083) (lf 56628003282983) (lf 56628003282983)) (node (lf 69823350956079) (lf 136354475212896) (lf 69823350956079) (lf 69823350956079)) (lf 1810525)) (node (node (lf 1695903) (lf 1720445434923434046) (lf 1695903) (lf 1695903)) (node (lf 1053944579064430763) (lf 15704563818) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55530236715075) (lf 141302345490653)) (node (node (lf 101715094462613) (lf 3326211) (lf 101715094462613) (lf 101715094462613)) (node (lf 1482805) (lf 15033171985) (lf 1482805) (lf 1482805)) (lf 7181393987) (lf 136904835916005)) (node (node (lf 86441664369572614550798358) (lf 3424567) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 136902151184537) (lf 117659958689846) (lf 136902151184537) (lf 136902151184537)) (lf 14832672917) (lf 8855504637150434525356))) (node (node (node (lf 1122437) (lf 2040023) (lf 1122437) (lf 1122437)) (node (lf 127005875298467) (lf 3252619) (lf 127005875298467) (lf 127005875298467)) (node (lf 140200686117047) (lf 138554169589866) (lf 140200686117047) (lf 140200686117047)) (lf 16980386013)) (node (node (lf 1234000593027235859) (lf 70927023841393) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 12684992677) (lf 12080021511) (lf 12684992677) (lf 12684992677)) (lf 56629748359235) (lf 7315726437)) (node (node (lf 50031738724379) (lf 3211535) (lf 50031738724379) (lf 50031738724379)) (node (lf 1396149973103861798) (lf 92369177608216) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 15906513101) (lf 132506789159081)) (node (node (lf 53328528777241) (lf 3506497) (lf 53328528777241) (lf 53328528777241)) (node (lf 105015911211163) (lf 126456320278586) (lf 105015911211163) (lf 105015911211163)) (lf 1540282755446259734) (lf 69826438324303))) (node (node (node (lf 79791760533807327459983364) (lf 13872528070709319761976) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 89464347826477860678582280) (lf 3383707) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1581121) (lf 52232909938767)) (node (node (lf 12147957909) (lf 70926621089857) (lf 12147957909) (lf 12147957909)) (node (lf 12819243183) (lf 15301640199) (lf 12819243183) (lf 12819243183)) (lf 8486466154191170060422) (lf 61029808136231)) (node (node (lf 981886983818403986) (lf 3473689) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 66524816023607) (lf 98967321215016) (lf 66524816023607) (lf 66524816023607)) (lf 14966989007) (lf 15839617194)) (node (node (lf 8265006124671624773776) (lf 3342667) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 95509714816837451367415836) (lf 139650862661696) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 66526963769369) (lf 140203773485263))) (node (node (node (lf 1417373) (lf 8389369917) (lf 1417373) (lf 1417373)) (node (lf 32438613270563) (lf 12482723845) (lf 32438613270563) (lf 32438613270563)) (lf 141300197728441) (lf 122610245099679)) (node (node (lf 118207768879251) (lf 141304224555201) (lf 118207768879251) (lf 118207768879251)) (node (lf 62126769446957) (lf 11274616849) (lf 62126769446957) (lf 62126769446957)) (lf 128107132035271) (lf 62129454243913)) (node (node (lf 12684894365) (lf 3227943) (lf 12684894365) (lf 12684894365)) (node (lf 101717107974297) (lf 102266661453876) (lf 101717107974297) (lf 101717107974297)) (lf 114912858317001) (lf 132507057873101)) (node (node (lf 99517413499043) (lf 3318163) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100905971885) (lf 131955757547606) (lf 139100905971885) (lf 139100905971885)) (lf 123709622395033) (lf 111225898279995991730552880)))) (node (node (node (node (lf 1204359) (lf 8892402629997261095088) (lf 1204359) (lf 1204359)) (node (lf 56628540137507) (lf 3539307) (lf 56628540137507) (lf 56628540137507)) (node (lf 69823216705591) (lf 128658162139236) (lf 69823216705591) (lf 69823216705591)) (lf 68725987057741)) (node (node (lf 139273) (lf 1720444884026638398) (lf 139273) (lf 139273)) (node (lf 4094009387) (lf 16912449541) (lf 4094009387) (lf 4094009387)) (lf 112713432342723) (lf 123710025179297)) (node (node (lf 101715094446217) (lf 3514795) (lf 101715094446217) (lf 101715094446217)) (node (lf 103916265447573) (lf 15435874321) (lf 103916265447573) (lf 103916265447573)) (lf 663629) (lf 132506789404873)) (node (node (lf 14966595743) (lf 3391803) (lf 14966595743) (lf 14966595743)) (node (lf 9150449853405433594008) (lf 126456051843126) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 14497120404) (lf 1957999))) (node (node (node (lf 1105927) (lf 2089143) (lf 1105927) (lf 1105927)) (node (lf 8486322024707362447494) (lf 3449251) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 105015911309471) (lf 139654083887216) (lf 105015911309471) (lf 105015911309471)) (lf 16980353229)) (node (node (lf 84672462880915) (lf 70927023808609) (lf 84672462880915) (lf 84672462880915)) (node (lf 3288719403) (lf 12482723847) (lf 3288719403) (lf 3288719403)) (lf 56630687883331) (lf 13134568226422339960868)) (node (node (lf 87421711769747) (lf 3326223) (lf 87421711769747) (lf 87421711769747)) (node (lf 1396149973036613654) (lf 105563317338136) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 1062970472298815684) (lf 8855486620552901755048)) (node (node (lf 87046200935750735069642768) (lf 3195205) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 103366643761306) (lf 138550948364346) (lf 103366643761306) (lf 103366643761306)) (lf 14564384919) (lf 110621361578709332567638062))) (node (node (node (lf 7379382255801213173892) (lf 16712016089) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716168335497) (lf 3506559) (lf 101716168335497) (lf 101716168335497)) (lf 35738222010417) (lf 69825364418639)) (node (node (lf 17044108140563) (lf 141304359002353) (lf 17044108140563) (lf 17044108140563)) (node (lf 16040452267) (lf 15704342535) (lf 16040452267) (lf 16040452267)) (lf 44535120453701) (lf 13208364209916567142438)) (node (node (lf 6241361947) (lf 3277083) (lf 6241361947) (lf 6241361947)) (node (lf 35737953542185) (lf 109962437656616) (lf 35737953542185) (lf 35737953542185)) (lf 16040845519) (lf 68727060930667)) (node (node (lf 1306066984232058915) (lf 3359063) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 106115557187741) (lf 125357748158536) (lf 106115557187741) (lf 106115557187741)) (lf 16711885015) (lf 8855513644349823500462))) (node (node (node (lf 253969) (lf 141304224522429) (lf 253969) (lf 253969)) (node (lf 10994520702001000833058) (lf 13422362629) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933595545776) (lf 9371954918371161129118)) (node (node (lf 7896026205551489900678) (lf 141303419248833) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 91882494649641645491191824) (lf 12214255633) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 128107668906181) (lf 57731273269289)) (node (node (lf 14832607389) (lf 3424553) (lf 14832607389) (lf 14832607389)) (node (lf 136902151184567) (lf 119858847760436) (lf 136902151184567) (lf 136902151184567)) (lf 123709085556937) (lf 130307900350637)) (node (node (lf 125905692598437) (lf 3473761) (lf 125905692598437) (lf 125905692598437)) (node (lf 9298023808194401697948) (lf 123159932829786) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1794139) (lf 132507192107217)))) (node (node (node (node (lf 1597587) (lf 1024121) (lf 1597587) (lf 1597587)) (node (lf 96218610196643) (lf 3309935) (lf 96218610196643) (lf 96218610196643)) (node (lf 69823216672799) (lf 139653278580836) (lf 69823216672799) (lf 69823216672799)) (lf 139103322218715)) (node (node (lf 1187977) (lf 141304358756543) (lf 1187977) (lf 1187977)) (node (lf 4094009381) (lf 139271) (lf 4094009381) (lf 4094009381)) (lf 15369543875) (lf 141302345441441)) (node (node (lf 6789122479188201341064) (lf 3227913) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103366442524820) (lf 16107044881) (lf 103366442524820) (lf 103366442524820)) (lf 5436448837) (lf 136905372803301)) (node (node (lf 12819095703) (lf 3309885) (lf 12819095703) (lf 12819095703)) (node (lf 34638710399019) (lf 138550679928886) (lf 34638710399019) (lf 34638710399019)) (lf 52232775721031) (lf 62129856929839))) (node (node (node (lf 581639) (lf 1144050660230742198) (lf 581639) (lf 581639)) (node (lf 26940786663433) (lf 3187075) (lf 26940786663433) (lf 26940786663433)) (lf 140200551833775) (lf 53332690034775)) (node (node (lf 10182836931263069331460) (lf 70927023611969) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 3154468903) (lf 13422362631) (lf 3154468903) (lf 3154468903)) (lf 113812943986883) (lf 130307497435301)) (node (node (lf 120409073885339) (lf 3178773) (lf 120409073885339) (lf 120409073885339)) (node (lf 855785096552431766) (lf 123155503644696) (lf 855785096552431766) (lf 855785096552431766)) (lf 6376005711) (lf 1925227)) (node (node (lf 123705863954585) (lf 3342663) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738222026797) (lf 119859653066816) (lf 35738222026797) (lf 35738222026797)) (lf 53332287348809) (lf 132507192090799))) (node (node (node (lf 630801) (lf 141303956185273) (lf 630801) (lf 630801)) (node (lf 128105521225897) (lf 1187845) (lf 128105521225897) (lf 128105521225897)) (lf 96718788228420168508112928) (lf 140202833862875)) (node (node (lf 47830836387863) (lf 141304358969569) (lf 47830836387863) (lf 47830836387863)) (node (lf 8781505959783715651750) (lf 16643981319) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 99135754527527676485877828) (lf 15638257831)) (node (node (lf 4093878293) (lf 3178785) (lf 4093878293) (lf 4093878293)) (node (lf 66524279119913) (lf 125355600674856) (lf 66524279119913) (lf 66524279119913)) (lf 62128917192783) (lf 68727060930661)) (node (node (lf 93469629776035) (lf 3490135) (lf 93469629776035) (lf 93469629776035)) (node (lf 139100906021045) (lf 136352864600136) (lf 139100906021045) (lf 139100906021045)) (lf 119311441666201) (lf 1974385))) (node (node (node (lf 9961593105864873607174) (lf 140754468700348) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204227498147) (lf 14630821978) (lf 129204227498147) (lf 129204227498147)) (lf 9445602263833815416992) (lf 53332555735073)) (node (node (lf 31338296188951) (lf 9482770506746634698944) (lf 31338296188951) (lf 31338296188951)) (node (lf 132504104607919) (lf 12885426193) (lf 132504104607919) (lf 132504104607919)) (lf 8560226109437932765320) (lf 66527500738633)) (node (node (lf 2214846487) (lf 3326251) (lf 2214846487) (lf 2214846487)) (node (lf 106115288703145) (lf 128654940913716) (lf 106115288703145) (lf 106115288703145)) (lf 8265082710607389065360) (lf 132507057823949)) (node (node (lf 8412490009117514285188) (lf 3391845) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564735) (lf 131956025983066) (lf 1564735) (lf 1564735)) (lf 1558297154291458074) (lf 132507192074417)))) (node (node (node (node (lf 73733) (lf 1024053) (lf 73733) (lf 73733)) (node (lf 127005338443943) (lf 3457393) (lf 127005338443943) (lf 127005338443943)) (node (lf 106115691405487) (lf 138553901154406) (lf 106115691405487) (lf 106115691405487)) (lf 14832853149)) (node (node (lf 1204243) (lf 140203773386943) (lf 1204243) (lf 1204243)) (node (lf 15906218155) (lf 10200743943) (lf 15906218155) (lf 15906218155)) (lf 15369609413) (lf 9445746397716005126304)) (node (node (lf 7969822190145161576584) (lf 3260685) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1499191) (lf 16912449553) (lf 1499191) (lf 1499191)) (lf 7315497029) (lf 136904835899561)) (node (node (lf 35736342749209) (lf 3375425) (lf 35736342749209) (lf 35736342749209)) (node (lf 1414163272302936090) (lf 117660227125306) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 1540282755513507910) (lf 69826572574799))) (node (node (node (lf 1630343) (lf 8658034745) (lf 1630343) (lf 1630343)) (node (lf 89462576903014139050622984) (lf 3416479) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9371810785588751548574) (lf 69825498701911)) (node (node (lf 10537312403) (lf 70926889525345) (lf 10537312403) (lf 10537312403)) (node (lf 7449600047) (lf 14630469639) (lf 7449600047) (lf 7449600047)) (lf 127007486173379) (lf 129757741613220)) (node (node (lf 120409073868947) (lf 3277079) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339772813337) (lf 131951596797976) (lf 31339772813337) (lf 31339772813337)) (lf 909391) (lf 1630363545496281130)) (node (node (lf 123708011454621) (lf 3490121) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738221977645) (lf 128655746220096) (lf 35738221977645) (lf 35738221977645)) (lf 48934106505241) (lf 140203907735759))) (node (node (node (lf 1286289) (lf 2072701) (lf 1286289) (lf 1286289)) (node (lf 8560118005452542083208) (lf 11275378728) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197744825) (lf 140202833862863)) (node (node (lf 47832447049751) (lf 141304224751841) (lf 47832447049751) (lf 47832447049751)) (node (lf 62125695688745) (lf 17046683655) (lf 62125695688745) (lf 62125695688745)) (lf 99135754527527676485877768) (lf 66527500755045)) (node (node (lf 10537361557) (lf 3391779) (lf 10537361557) (lf 10537361557)) (node (lf 66524816023577) (lf 136350717116456) (lf 66524816023577) (lf 66524816023577)) (lf 62128917192777) (lf 110016824868412175078228012)) (node (node (lf 88255274414894044026257412) (lf 3440987) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115557138589) (lf 123159664394326) (lf 106115557138589) (lf 106115557138589)) (lf 16711885001) (lf 62129454063665))) (node (node (node (lf 1302663) (lf 70927023726655) (lf 1302663) (lf 1302663)) (node (lf 129205167055019) (lf 15301910628) (lf 129205167055019) (lf 129205167055019)) (lf 581699) (lf 106390194929471084095471648)) (node (node (lf 84628054252196339615170568) (lf 3187075) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 132504104607913) (lf 14362001425) (lf 132504104607913) (lf 132504104607913)) (lf 6107537475) (lf 66528037642281)) (node (node (lf 4228112411) (lf 3244337) (lf 4228112411) (lf 4228112411)) (node (lf 136901614280873) (lf 139650057355316) (lf 136901614280873) (lf 136901614280873)) (lf 8855446076609772716176) (lf 139104127590605)) (node (node (lf 1368103) (lf 3424615) (lf 1368103) (lf 1368103)) (node (lf 69823350956091) (lf 125359358771296) (lf 69823350956091) (lf 69823350956091)) (lf 122060556427418) (lf 141303419347121))))) (node (node (node (node (node (lf 1204357) (lf 141303419117745) (lf 1204357) (lf 1204357)) (node (lf 56628540153895) (lf 3391851) (lf 56628540153895) (lf 56628540153895)) (node (lf 69823350956063) (lf 138553498501216) (lf 69823350956063) (lf 69823350956063)) (lf 53332555817037)) (node (node (lf 1695919) (lf 1720445434923302974) (lf 1695919) (lf 1695919)) (node (lf 1053944579064422562) (lf 16107217008) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 55530505183301) (lf 123710025212065)) (node (node (lf 119309428007063) (lf 3350935) (lf 119309428007063) (lf 119309428007063)) (node (lf 4094074917) (lf 15033573472) (lf 4094074917) (lf 4094074917)) (lf 1486237360290627650) (lf 128108608659657)) (node (node (lf 10805829787) (lf 3473719) (lf 10805829787) (lf 10805829787)) (node (lf 136901614182553) (lf 119858981978166) (lf 136901614182553) (lf 136901614182553)) (lf 14765719748) (lf 9298240007368015970476))) (node (node (node (lf 1220741) (lf 2039991) (lf 1220741) (lf 1220741)) (node (lf 6715398561535624495238) (lf 3375481) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 140200686117039) (lf 139653681234026) (lf 140200686117039) (lf 140200686117039)) (lf 15101304989)) (node (node (lf 10134659219) (lf 70927023841377) (lf 10134659219) (lf 10134659219)) (node (lf 15906218149) (lf 12080701492) (lf 15906218149) (lf 15906218149)) (lf 47834058006599) (lf 7047258149)) (node (node (lf 50031738740763) (lf 3244303) (lf 50031738740763) (lf 50031738740763)) (node (lf 1396149973103861782) (lf 98966247473176) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 14832738501) (lf 136904835670185)) (node (node (lf 53330676293661) (lf 3522881) (lf 53330676293661) (lf 53330676293661)) (node (lf 104466222637226) (lf 128655343566906) (lf 104466222637226) (lf 104466222637226)) (lf 14967054551) (lf 69826438324271))) (node (node (node (lf 79791760605864921497911300) (lf 17249018089) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 89464347826477860678565896) (lf 3408255) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 35738356228129) (lf 69825364451415)) (node (node (lf 12147990677) (lf 70926620958785) (lf 12147990677) (lf 12147990677)) (node (lf 16040468655) (lf 15301927012) (lf 16040468655) (lf 16040468655)) (lf 8486466157489772093574) (lf 1612349146718330950)) (node (node (lf 1286173) (lf 3490073) (lf 1286173) (lf 1286173)) (node (lf 31339772715033) (lf 100066832859176) (lf 31339772715033) (lf 31339772715033)) (lf 16040730831) (lf 15973834922)) (node (node (lf 1335331) (lf 3178833) (lf 1335331) (lf 1335331)) (node (lf 95509714830349899516968988) (lf 117661166649416) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 66526426767385) (lf 140203773485231))) (node (node (node (lf 1679517) (lf 14020102025498287898684) (lf 1679517) (lf 1679517)) (node (lf 58827831877675) (lf 12483338298) (lf 58827831877675) (lf 58827831877675)) (lf 106115557105825) (lf 140202699612367)) (node (node (lf 118209782161559) (lf 141303956250849) (lf 118209782161559) (lf 118209782161559)) (node (lf 62126769446953) (lf 11275477032) (lf 62126769446953) (lf 62126769446953)) (lf 128107668906183) (lf 62129454243881)) (node (node (lf 14832378013) (lf 3309863) (lf 14832378013) (lf 14832378013)) (node (lf 136901614297269) (lf 105565196386356) (lf 136901614297269) (lf 136901614297269)) (lf 123709085573321) (lf 132507057873069)) (node (node (lf 125905692565667) (lf 3375457) (lf 125905692565667) (lf 125905692565667)) (node (lf 139100905971869) (lf 136353804124246) (lf 139100905971869) (lf 139100905971869)) (lf 136904298930329) (lf 111225898279994892218925104)))) (node (node (node (node (lf 1335431) (lf 9445818464107209818288) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 3244397) (lf 56628540203047) (lf 56628540203047)) (node (lf 69823216705583) (lf 131956697071716) (lf 69823216705583) (lf 69823216705583)) (lf 12839492372788972978204)) (node (node (lf 270353) (lf 17249067247) (lf 270353) (lf 270353)) (node (lf 3288703013) (lf 16912523388) (lf 3288703013) (lf 3288703013)) (lf 13490495683) (lf 141302345490641)) (node (node (lf 119307280490633) (lf 3547567) (lf 119307280490633) (lf 119307280490633)) (node (lf 101716973625493) (lf 15436226662) (lf 101716973625493) (lf 101716973625493)) (lf 630853) (lf 132506789404841)) (node (node (lf 10671579287) (lf 3440955) (lf 10671579287) (lf 10671579287)) (node (lf 9150418326558640242840) (lf 128655075131446) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 14765555860) (lf 62129856929895))) (node (node (node (lf 73735) (lf 1892567) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 3473785) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140200551866551) (lf 138555109113976) (lf 140200551866551) (lf 140200551866551)) (lf 16980353181)) (node (node (lf 1220629) (lf 70927023808577) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 12483354682) (lf 3288719399) (lf 3288719399)) (lf 56630687948871) (lf 130307766132933)) (node (node (lf 120407194837147) (lf 3358995) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819308727) (lf 109961363914776) (lf 12819308727) (lf 12819308727)) (lf 1695823) (lf 9150634525732254580904)) (node (node (lf 87046201075363972919820304) (lf 3342661) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 104466155389082) (lf 139650460008506) (lf 104466155389082) (lf 104466155389082)) (lf 14967038151) (lf 132507192090855))) (node (node (node (lf 7379454313395251101828) (lf 16712016057) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128105521160359) (lf 3539327) (lf 128105521160359) (lf 128105521160359)) (lf 96718788228421268288241712) (lf 69825364418591)) (node (node (lf 30238247673875) (lf 141304359002337) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819226791) (lf 15704580202) (lf 12819226791) (lf 12819226791)) (lf 40136939708425) (lf 1612349146650951718)) (node (node (lf 2214830101) (lf 3522845) (lf 2214830101) (lf 2214830101)) (node (lf 35737953542169) (lf 117659019165736) (lf 35737953542169) (lf 35737953542169)) (lf 1071978771065200838) (lf 62129722712141)) (node (node (lf 11208532131) (lf 3408215) (lf 11208532131) (lf 11208532131)) (node (lf 139101174472891) (lf 126457259802696) (lf 139101174472891) (lf 139101174472891)) (lf 14564384921) (lf 9372026984762365821102))) (node (node (node (lf 385041) (lf 139104127525053) (lf 385041) (lf 385041)) (node (lf 102816082665643) (lf 13422862408) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933595545760) (lf 9371954918370892693662)) (node (node (lf 7896026205551422750854) (lf 9482770506747171700960) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 97318524526761) (lf 12215001142) (lf 97318524526761) (lf 97318524526761)) (lf 128106595131529) (lf 66528037642341)) (node (node (lf 8117414157133615939732) (lf 3457321) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 101717107875993) (lf 123157382692916) (lf 101717107875993) (lf 101717107875993)) (lf 132505178579145) (lf 139104127639757)) (node (node (lf 125906229469349) (lf 3490145) (lf 125906229469349) (lf 125906229469349)) (node (lf 9298023808194401632412) (lf 125358956118106) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 6376104027) (lf 132507192107185)))) (node (node (node (node (lf 1597603) (lf 991333) (lf 1597603) (lf 1597603)) (node (lf 100616656707747) (lf 3375473) (lf 100616656707747) (lf 100616656707747)) (node (lf 96111964126363120197550110) (lf 128658296356966) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 123709890977949)) (node (node (lf 1319057) (lf 17114718431) (lf 1319057) (lf 1319057)) (node (lf 11879686315) (lf 1187847) (lf 11879686315) (lf 11879686315)) (lf 13758963909) (lf 9445746397716005191888)) (node (node (lf 7969714099905612644488) (lf 3178765) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 101167217803412) (lf 16107315312) (lf 101167217803412) (lf 101167217803412)) (lf 6241787981) (lf 132506789388489)) (node (node (lf 14966579351) (lf 3277119) (lf 14966579351) (lf 14966579351)) (node (lf 34638710399003) (lf 139650191573046) (lf 34638710399003) (lf 34638710399003)) (lf 52232775720983) (lf 69826572574823))) (node (node (node (lf 1122439) (lf 2039929) (lf 1122439) (lf 1122439)) (node (lf 57727649128487) (lf 3219847) (lf 57727649128487) (lf 57727649128487)) (lf 140200551833759) (lf 69825498701915)) (node (node (lf 99516071190675) (lf 70926889590897) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243499) (lf 13422878792) (lf 4228243499) (lf 4228243499)) (lf 118210990497987) (lf 129757943210180)) (node (node (lf 102815008776339) (lf 3195157) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515577) (lf 125354526933016) (lf 1515577) (lf 1515577)) (lf 7449747535) (lf 7449976939)) (node (node (lf 123708011454623) (lf 3375433) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738222026781) (lf 123158187999296) (lf 35738222026781) (lf 35738222026781)) (lf 66526963769431) (lf 140203907735783))) (node (node (node (lf 368669) (lf 141303956054201) (lf 368669) (lf 368669)) (node (lf 6789194545579406164104) (lf 1089553) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691421881) (lf 123710025195679)) (node (node (lf 47832447000599) (lf 141304358904033) (lf 47832447000599) (lf 47832447000599)) (node (lf 1450033) (lf 16644104312) (lf 1450033) (lf 1450033)) (lf 99135164195684672269221896) (lf 1071984270166769830)) (node (node (lf 6241624093) (lf 3211553) (lf 6241624093) (lf 6241624093)) (node (lf 66524279119897) (lf 126455112319016) (lf 66524279119897) (lf 66524279119897)) (lf 53331750395977) (lf 62129722662989)) (node (node (lf 1351717) (lf 3539287) (lf 1351717) (lf 1351717)) (node (lf 139100906021037) (lf 138551887888456) (lf 139100906021037) (lf 139100906021037)) (lf 15101272265) (lf 62129856913489))) (node (node (node (lf 1302673) (lf 139104060407996) (lf 1302673) (lf 1302673)) (node (lf 129205167038635) (lf 15033171973) (lf 129205167038635) (lf 129205167038635)) (lf 1597507) (lf 106390194929471084095537232)) (node (node (lf 31337759301641) (lf 9482770504547611443392) (lf 31337759301641) (lf 31337759301641)) (node (lf 106114751766697) (lf 12886089792) (lf 106114751766697) (lf 106114751766697)) (lf 8560262138234951729288) (lf 66527500738601)) (node (node (lf 4228128799) (lf 3440943) (lf 4228128799) (lf 4228128799)) (node (lf 106115288703129) (lf 131953475846196) (lf 106115288703129) (lf 106115288703129)) (lf 8855378520966094717072) (lf 132507057823917)) (node (node (lf 8412526037914533249156) (lf 3424613) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738356244535) (lf 136354072559706) (lf 35738356244535) (lf 35738356244535)) (lf 122610379350171) (lf 141303419347177)))) (node (node (node (node (lf 172037) (lf 827445) (lf 172037) (lf 172037)) (node (lf 127005875314855) (lf 3482023) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115691405471) (lf 139653412798566) (lf 106115691405471) (lf 106115691405471)) (lf 139103053766861)) (node (node (lf 1543675923) (lf 1153061708313116862) (lf 1543675923) (lf 1543675923)) (node (lf 11879686309) (lf 10201653272) (lf 11879686309) (lf 11879686309)) (lf 8412634141899923931268) (lf 9445746397715736690848)) (node (node (lf 7969822190145161560200) (lf 3293453) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 34638441930791) (lf 16912621692) (lf 34638441930791) (lf 34638441930791)) (lf 7315628109) (lf 128108474212521)) (node (node (lf 53328528793625) (lf 3408193) (lf 53328528793625) (lf 53328528793625)) (node (lf 1414164371814563866) (lf 119859250413626) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 1540282755513507862) (lf 69826572574767))) (node (node (node (lf 1122313) (lf 8121032793) (lf 1122313) (lf 1122313)) (node (lf 89464347826477860678582308) (lf 3441021) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9371810785588751483038) (lf 53332690001951)) (node (node (lf 12147925139) (lf 70926889525313) (lf 12147925139) (lf 12147925139)) (node (lf 91277957943850287122169894) (lf 14630838362) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 127008023044291) (lf 1062977070777794724)) (node (node (lf 837756402579759250) (lf 3375385) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524279136309) (lf 136349643374616) (lf 66524279136309) (lf 66524279136309)) (lf 6375989319) (lf 15973843179)) (node (node (lf 123708011454617) (lf 3539273) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738221977629) (lf 131954281152576) (lf 35738221977629) (lf 35738221977629)) (lf 66526426882073) (lf 140203907735727))) (node (node (node (lf 1417361) (lf 8658067565) (lf 1417361) (lf 1417361)) (node (lf 8560118009301034123400) (lf 12080021509) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691323553) (lf 140202833862815)) (node (node (lf 84022336846697872777953286) (lf 141304224751809) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62126769446959) (lf 17046757502) (lf 62126769446959) (lf 62126769446959)) (lf 99135754527527676485861384) (lf 57731273498697)) (node (node (lf 12684861595) (lf 3178789) (lf 12684861595) (lf 12684861595)) (node (lf 66524279021593) (lf 138549740404776) (lf 66524279021593) (lf 66524279021593)) (lf 101553310987325458780586000) (lf 110016824881924623227781164)) (node (node (lf 95119098552483) (lf 3490139) (lf 95119098552483) (lf 95119098552483)) (node (lf 139101174472885) (lf 125358687682646) (lf 139101174472885) (lf 139101174472885)) (lf 14564270233) (lf 111225898279995991999184976))) (node (node (node (lf 1433735) (lf 70927023595583) (lf 1433735) (lf 1433735)) (node (lf 129205167022243) (lf 15435874309) (lf 129205167022243) (lf 129205167022243)) (lf 13356277955) (lf 106390194929471083827036192)) (node (node (lf 84628054252200188107210760) (lf 3195139) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 7084346957107568115856) (lf 14362484822) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 7181393997) (lf 62129453998121)) (node (node (lf 4228112407) (lf 3375413) (lf 4228112407) (lf 4228112407)) (node (lf 136901614280857) (lf 102266795671606) (lf 136901614280857) (lf 136901614280857)) (lf 14832836805) (lf 139104127590573)) (node (node (lf 30239321546787) (lf 3457383) (lf 30239321546787) (lf 30239321546787)) (node (lf 35738356211759) (lf 126458870415456) (lf 35738356211759) (lf 35738356211759)) (lf 122060556427418) (lf 132507057660081))))) (node (node (node (node (node (lf 1335429) (lf 9445818464107210014928) (lf 1335429) (lf 1335429)) (node (lf 30239724199971) (lf 3441003) (lf 30239724199971) (lf 30239724199971)) (node (lf 34638576148527) (lf 139653010145376) (lf 34638576148527) (lf 34638576148527)) (lf 68725987057755)) (node (node (lf 927837191354318982) (lf 14093889002892771967038) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1417261) (lf 16643981317) (lf 1417261) (lf 1417261)) (lf 11953832472922519257092) (lf 123710025179345)) (node (node (lf 101715631349909) (lf 3449251) (lf 101715631349909) (lf 101715631349909)) (node (lf 11363464596172608667668) (lf 15301640209) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1486246156383649858) (lf 128108608659625)) (node (node (lf 10805829783) (lf 3506487) (lf 10805829783) (lf 10805829783)) (node (lf 7084382990303170461848) (lf 123157516910646) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 120960776175764) (lf 9298226494919463764140))) (node (node (node (lf 1351813) (lf 2089191) (lf 1351813) (lf 1351813)) (node (lf 8486285992611741450374) (lf 3408249) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140200686117023) (lf 136355548954736) (lf 140200686117023) (lf 140200686117023)) (lf 139103322218701)) (node (node (lf 10403094675) (lf 70927023841345) (lf 10403094675) (lf 10403094675)) (node (lf 15906349229) (lf 12214255623) (lf 15906349229) (lf 15906349229)) (lf 56630151028807) (lf 7315693605)) (node (node (lf 50031738707987) (lf 3260687) (lf 50031738707987) (lf 50031738707987)) (node (lf 1396146674501730326) (lf 100065759117336) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 15906480325) (lf 9150666052579048063176)) (node (node (lf 53330676293657) (lf 3547567) (lf 53330676293657) (lf 53330676293657)) (node (lf 104466222637210) (lf 131953878499386) (lf 104466222637210) (lf 104466222637210)) (lf 122610110881943) (lf 69826438291535))) (node (node (node (lf 110512261243017) (lf 17249018073) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447402149) (lf 3441023) (lf 128104447402149) (lf 128104447402149)) (lf 35738356162593) (lf 52232909938719)) (node (node (lf 6641530511650192507012) (lf 70926084087873) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11745452199) (lf 15435874311) (lf 11745452199) (lf 11745452199)) (lf 8486466157489704943750) (lf 1612349146718330918)) (node (node (lf 2214830107) (lf 3522841) (lf 2214830107) (lf 2214830107)) (node (lf 66524279136297) (lf 102265856147496) (lf 66524279136297) (lf 66524279136297)) (lf 14966972615) (lf 1941613)) (node (node (lf 2617548835) (lf 3211601) (lf 2617548835) (lf 2617548835)) (node (lf 106115557187765) (lf 119860189937736) (lf 106115557187765) (lf 106115557187765)) (lf 15101272279) (lf 9372026984762366017742))) (node (node (node (lf 1679533) (lf 141304224653533) (lf 1679533) (lf 1679533)) (node (lf 58827831894059) (lf 12885426181) (lf 58827831894059) (lf 58827831894059)) (lf 141300197728433) (lf 140202699612319)) (node (node (lf 6715326495144419672198) (lf 141303956250817) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 91880723694654925561987088) (lf 12080021521) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 119311039013061) (lf 66527500755017)) (node (node (lf 12684861589) (lf 3375401) (lf 12684861589) (lf 12684861589)) (node (lf 106115288719529) (lf 109963242962996) (lf 106115288719529) (lf 106115288719529)) (lf 132505178595529) (lf 139104127639781)) (node (node (lf 125906229436579) (lf 3408225) (lf 125906229436579) (lf 125906229436579)) (node (lf 7084401006900703232156) (lf 138552827412566) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 136903761928345) (lf 132507192107241)))) (node (node (node (node (lf 1597575) (lf 9445818464106941382832) (lf 1597575) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 3342701) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823216705567) (lf 136354743648356) (lf 69823216705567) (lf 69823216705567)) (lf 15101305051)) (node (node (lf 401425) (lf 17249067231) (lf 401425) (lf 401425)) (node (lf 4094042157) (lf 17046683653) (lf 4094042157) (lf 4094042157)) (lf 13758931139) (lf 123709890896033)) (node (node (lf 119309428007061) (lf 3383707) (lf 119309428007061) (lf 119309428007061)) (node (lf 103915996881045) (lf 15704342545) (lf 103915996881045) (lf 103915996881045)) (lf 761933) (lf 136904835915945)) (node (node (lf 12819095707) (lf 3522875) (lf 12819095707) (lf 12819095707)) (node (lf 9150449853405433495704) (lf 131953610063926) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 120960776175764) (lf 69826572574827))) (node (node (node (lf 188423) (lf 1892535) (lf 188423) (lf 188423)) (node (lf 1384489) (lf 3506553) (lf 1384489) (lf 1384489)) (node (lf 140200551866543) (lf 139654620758136) (lf 140200551866543) (lf 140200551866543)) (lf 9298167940976811278492)) (node (node (lf 29139004465171) (lf 70927023743073) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228259887) (lf 12885426183) (lf 4228259887) (lf 4228259887)) (lf 98530627489893313900199942) (lf 130307766132901)) (node (node (lf 102814874558611) (lf 3391763) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416639127) (lf 117657945423896) (lf 12416639127) (lf 12416639127)) (lf 663631) (lf 9150666052579047833768)) (node (node (lf 123705863954589) (lf 3162439) (lf 123705863954589) (lf 123705863954589)) (node (lf 1548349) (lf 109964048269376) (lf 1548349) (lf 1548349)) (lf 999917878962077846) (lf 140203907735787))) (node (node (node (lf 237585) (lf 16711884985) (lf 237585) (lf 237585)) (node (lf 128104984289445) (lf 1105925) (lf 128104984289445) (lf 128104984289445)) (lf 96718788228421268288241696) (lf 123710025195735)) (node (node (lf 47830433718291) (lf 141304359002305) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040452263) (lf 16107044871) (lf 16040452263) (lf 16040452263)) (lf 57729796874311) (lf 16040927463)) (node (node (lf 4093911069) (lf 3440927) (lf 4093911069) (lf 4093911069)) (node (lf 66524816023605) (lf 119858042454056) (lf 66524816023605) (lf 66524816023605)) (lf 1712209) (lf 62129722712109)) (node (node (lf 11476967587) (lf 3424599) (lf 11476967587) (lf 11476967587)) (node (lf 103916399665325) (lf 128656283091016) (lf 103916399665325) (lf 103916399665325)) (lf 123709622509769) (lf 9372026984762097385646))) (node (node (node (lf 647185) (lf 140754468831452) (lf 647185) (lf 647185)) (node (lf 129204361732267) (lf 14362001413) (lf 129204361732267) (lf 129204361732267)) (lf 9445602264933595480224) (lf 9371950412022486253726)) (node (node (lf 1253401) (lf 9482770506747171700928) (lf 1253401) (lf 1253401)) (node (lf 132503030849709) (lf 12482723857) (lf 132503030849709) (lf 132503030849709)) (lf 128107668971721) (lf 62129454227529)) (node (node (lf 1302559) (lf 3522857) (lf 1302559) (lf 1302559)) (node (lf 136901614297257) (lf 125356405981236) (lf 136901614297257) (lf 136901614297257)) (lf 132506252353741) (lf 139104127639725)) (node (node (lf 125906229502117) (lf 3514795) (lf 125906229502117) (lf 125906229502117)) (node (lf 9298010295745849426076) (lf 126458467762266) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 6241869851) (lf 141303419363561)))) (node (node (node (node (lf 873787397950718084) (lf 991285) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127004935774371) (lf 3408241) (lf 127004935774371) (lf 127004935774371)) (node (lf 96114251527134608588390430) (lf 131956831289446) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 14832853197)) (node (node (lf 1450129) (lf 17114718399) (lf 1450129) (lf 1450129)) (node (lf 11611234469) (lf 1105937) (lf 11611234469) (lf 11611234469)) (lf 125907840344261) (lf 8302034753247350751392)) (node (node (lf 7969822190145161576596) (lf 3195149) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103366241058964) (lf 16643981329) (lf 103366241058964) (lf 103366241058964)) (lf 7315529805) (lf 132506789388457)) (node (node (lf 14966841503) (lf 3309887) (lf 14966841503) (lf 14966841503)) (node (lf 1414164371881812010) (lf 105565599039546) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 48934106488855) (lf 62129856897103))) (node (node (node (lf 1237127) (lf 8658034793) (lf 1237127) (lf 1237127)) (node (lf 57728185999399) (lf 3375485) (lf 57728185999399) (lf 57728185999399)) (lf 7084410014100092207262) (lf 53332690034719)) (node (node (lf 10268876947) (lf 70926889590881) (lf 10268876947) (lf 10268876947)) (node (lf 4228243495) (lf 14362001415) (lf 4228243495) (lf 4228243495)) (lf 127007083520195) (lf 129757943210148)) (node (node (lf 120407194820755) (lf 3227925) (lf 120407194820755) (lf 120407194820755)) (node (lf 35737953558581) (lf 126454038577176) (lf 35737953558581) (lf 35737953558581)) (lf 647239) (lf 7315742763)) (node (node (lf 106113677893785) (lf 3424585) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723839311931) (lf 125357211287616) (lf 68723839311931) (lf 68723839311931)) (lf 53332287348761) (lf 132507192058063))) (node (node (node (lf 630813) (lf 136904835801273) (lf 630813) (lf 630813)) (node (lf 8560118009301034123428) (lf 1187973) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197744829) (lf 123710025162959)) (node (node (lf 47830836371475) (lf 141304358904001) (lf 47830836371475) (lf 47830836371475)) (node (lf 62125695688749) (lf 16912449543) (lf 62125695688749) (lf 62125695688749)) (lf 99135754491495030974873608) (lf 1908841)) (node (node (lf 85837127663781805736280084) (lf 3277089) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35737953443865) (lf 128654135607336) (lf 35737953443865) (lf 35737953443865)) (lf 62127843418185) (lf 62129722662957)) (node (node (lf 55528894308389) (lf 3359067) (lf 55528894308389) (lf 55528894308389)) (node (lf 139100906021021) (lf 139651399532616) (lf 139100906021021) (lf 139100906021021)) (lf 16711950553) (lf 62129856716849))) (node (node (node (lf 1433745) (lf 1153060608667254972) (lf 1433745) (lf 1433745)) (node (lf 102816082649251) (lf 15033475168) (lf 102816082649251) (lf 102816082649251)) (lf 4765294659) (lf 106389051217826615441096736)) (node (node (lf 84628054144109948558278664) (lf 9482761497348356702400) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 132503030833321) (lf 13422362641) (lf 132503030833321) (lf 132503030833321)) (lf 8560262142083443769480) (lf 57731139051561)) (node (node (lf 6375612447) (lf 3178801) (lf 6375612447) (lf 6375612447)) (node (lf 136902151184565) (lf 136351522422836) (lf 136902151184565) (lf 136902151184565)) (lf 8855446076609906966672) (lf 139104396091597)) (node (node (lf 8412526040113556504708) (lf 3359079) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738356244527) (lf 138553095848026) (lf 35738356244527) (lf 35738356244527)) (lf 14899970267) (lf 132507057856721)))) (node (node (node (node (lf 303109) (lf 2089209) (lf 303109) (lf 303109)) (node (lf 100617059360931) (lf 3506545) (lf 100617059360931) (lf 100617059360931)) (node (lf 140200686117051) (lf 131957099724906) (lf 140200686117051) (lf 140200686117051)) (lf 139103053766813)) (node (node (lf 1812111379) (lf 2105473) (lf 1812111379) (lf 1812111379)) (node (lf 12685025453) (lf 11274616839) (lf 12685025453) (lf 12685025453)) (lf 1630279) (lf 9445746396616225063072)) (node (node (lf 1269787) (lf 3326221) (lf 1269787) (lf 1269787)) (node (lf 31339772698647) (lf 17046683665) (lf 31339772698647) (lf 31339772698647)) (lf 14027432133) (lf 136905372803273)) (node (node (lf 53330676293663) (lf 3440961) (lf 53330676293663) (lf 53330676293663)) (node (lf 105016045559963) (lf 123157785346106) (lf 105016045559963) (lf 105016045559963)) (lf 1540279456911376406) (lf 69826438324327))) (node (node (node (lf 40134926082057) (lf 8121032761) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347790445215167578120) (lf 3539325) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 9371810785588483047582) (lf 69825498701903)) (node (node (lf 99516339658901) (lf 70926889394241) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702699) (lf 15033171975) (lf 11879702699) (lf 11879702699)) (lf 7896134315035445444742) (lf 1892455)) (node (node (lf 981871590655615122) (lf 3408153) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35737953558569) (lf 138548666662936) (lf 35737953558569) (lf 35737953558569)) (lf 7449862223) (lf 130857723322538)) (node (node (lf 7084274890716363292816) (lf 3162443) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 68723839311925) (lf 136352327729216) (lf 68723839311925) (lf 68723839311925)) (lf 66526963769417) (lf 140203773485287))) (node (node (node (lf 1679505) (lf 8658067517) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034107016) (lf 12080685108) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115557171377) (lf 122610245099727)) (node (node (lf 87421443301523) (lf 141304224686305) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737416605737) (lf 10200743953) (lf 35737416605737) (lf 35737416605737)) (lf 119310502125765) (lf 57731273498665)) (node (node (lf 14832345243) (lf 3195173) (lf 14832345243) (lf 14832345243)) (node (lf 106115288719541) (lf 139649252048936) (lf 106115288719541) (lf 106115288719541)) (lf 101553901283135817486237712) (lf 132507057873125)) (node (node (lf 99517145063587) (lf 3539291) (lf 99517145063587) (lf 99517145063587)) (node (lf 139101174472877) (lf 126458199326806) (lf 139101174472877) (lf 139101174472877)) (lf 16711884953) (lf 111225898279995991999184944))) (node (node (node (lf 1695879) (lf 69826438225983) (lf 1695879) (lf 1695879)) (node (lf 837765199746654370) (lf 15436128358) (lf 837765199746654370) (lf 837765199746654370)) (lf 13289160899) (lf 106390194929469984315408416)) (node (node (lf 84628054252200188107194376) (lf 3219847) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8855301943827497320592) (lf 14630469649) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 6107553859) (lf 66527500509225)) (node (node (lf 6375596055) (lf 3359031) (lf 6375596055) (lf 6375596055)) (node (lf 106115288604825) (lf 105565330604086) (lf 106115288604825) (lf 106115288604825)) (lf 14832836757) (lf 9298240007368016167116)) (node (node (lf 56627600613411) (lf 3506535) (lf 56627600613411) (lf 56627600613411)) (node (lf 35738356211743) (lf 128657893703776) (lf 35738356211743) (lf 35738356211743)) (lf 14765744282) (lf 141303419314385))))) (node (node (node (node (node (lf 1597573) (lf 9445818464107210014896) (lf 1597573) (lf 1597573)) (node (lf 56628003266595) (lf 3457387) (lf 56628003266595) (lf 56628003266595)) (node (lf 34638576148511) (lf 126459138850916) (lf 34638576148511) (lf 34638576148511)) (lf 53332555816989)) (node (node (lf 1187857) (lf 14093889002892771967038) (lf 1187857) (lf 1187857)) (node (lf 3288703019) (lf 16644087928) (lf 3288703019) (lf 3288703019)) (lf 11953940561512599404548) (lf 141302345490649)) (node (node (lf 119307817394325) (lf 3482023) (lf 119307817394325) (lf 119307817394325)) (node (lf 103916265447589) (lf 15302008932) (lf 103916265447589) (lf 103916265447589)) (lf 1679437) (lf 136905372803303)) (node (node (lf 12819112095) (lf 3522871) (lf 12819112095) (lf 12819112095)) (node (lf 9150449853405433594024) (lf 125356540198966) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 14765719700) (lf 9298240007367613317292))) (node (node (node (lf 1613957) (lf 2089175) (lf 1613957) (lf 1613957)) (node (lf 8486322021408760414342) (lf 3424633) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 105015911309487) (lf 138554572243056) (lf 105015911309487) (lf 105015911309487)) (lf 139103322218653)) (node (node (lf 10403111059) (lf 70927023808625) (lf 10403111059) (lf 10403111059)) (node (lf 8707709976289488486564) (lf 12214919222) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630687899719) (lf 6778560549)) (node (node (lf 10404368998033204142098) (lf 3293455) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11437260579666835849238) (lf 102264782405656) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 15906611405) (lf 9150666052579048063144)) (node (node (lf 87045020344130017658339344) (lf 3178821) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 855787295844155546) (lf 136351925076026) (lf 855787295844155546) (lf 855787295844155546)) (lf 14564384967) (lf 69826438291503))) (node (node (node (lf 6198790635083801870468) (lf 17249018041) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318121824393) (lf 3473791) (lf 97318121824393) (lf 97318121824393)) (lf 70922862583841) (lf 69825364451359)) (node (node (lf 1237015) (lf 141304359002361) (lf 1237015) (lf 1237015)) (node (lf 12819226795) (lf 15436144742) (lf 12819226795) (lf 12819226795)) (lf 1646665) (lf 1612345848116068390)) (node (node (lf 4093878299) (lf 3244315) (lf 4093878299) (lf 4093878299)) (node (lf 66524279136281) (lf 105564391079976) (lf 66524279136281) (lf 66524279136281)) (lf 16040714439) (lf 62129722712165)) (node (node (lf 2886000675) (lf 3342673) (lf 2886000675) (lf 2886000675)) (node (lf 106115557187757) (lf 123158724870216) (lf 106115557187757) (lf 106115557187757)) (lf 14564384969) (lf 9372026984762366017710))) (node (node (node (lf 918828892453732484) (lf 141304224653501) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827831861283) (lf 12885991488) (lf 58827831861283) (lf 58827831861283)) (lf 7121298999747529801888) (lf 8265145767599913156766)) (node (node (lf 7895918115861830975622) (lf 141303956119745) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 91882494582086001678942224) (lf 12080783412) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 128107132035269) (lf 66527500754985)) (node (node (lf 14832345237) (lf 3408169) (lf 14832345237) (lf 14832345237)) (node (lf 106115288719513) (lf 117659824472116) (lf 106115288719513) (lf 106115288719513)) (lf 132506252353743) (lf 130307900350669)) (node (node (lf 99517413531813) (lf 3440993) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298023808194401697964) (lf 139652339056726) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 9150593986187843141784) (lf 141303419363565)))) (node (node (node (node (lf 1335443) (lf 9445818463007429755056) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 3285391) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 69823216672815) (lf 138553766936676) (lf 69823216672815) (lf 69823216672815)) (lf 123709890977997)) (node (node (lf 663569) (lf 17249067199) (lf 663569) (lf 663569)) (node (lf 7315267629) (lf 17046741118) (lf 7315267629) (lf 7315267629)) (lf 125907840311491) (lf 141302345441489)) (node (node (lf 101715631349897) (lf 3178761) (lf 101715631349897) (lf 101715631349897)) (node (lf 103366442524836) (lf 15704662122) (lf 103366442524836) (lf 103366442524836)) (lf 893005) (lf 128108608430249)) (node (node (lf 14966579355) (lf 3277117) (lf 14966579355) (lf 14966579355)) (node (lf 1531963) (lf 136351656640566) (lf 1531963) (lf 1531963)) (lf 1761367) (lf 62129856929871))) (node (node (node (lf 319495) (lf 1761463) (lf 319495) (lf 319495)) (node (lf 22542605918217) (lf 3539321) (lf 22542605918217) (lf 22542605918217)) (node (lf 140200551866527) (lf 139654889193596) (lf 140200551866527) (lf 140200551866527)) (lf 1826911)) (node (node (lf 10182836931262867980292) (lf 70927023743041) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7449485359) (lf 12886007872) (lf 7449485359) (lf 7449485359)) (lf 98531217821735768159698950) (lf 128108474179749)) (node (node (lf 120407060603027) (lf 3424531) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819292327) (lf 119856968712216) (lf 12819292327) (lf 12819292327)) (lf 5436465223) (lf 9150666052578913616040)) (node (node (lf 106113677910169) (lf 3211591) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738222026805) (lf 117660629778496) (lf 35738222026805) (lf 35738222026805)) (lf 1777753) (lf 132507192090831))) (node (node (node (lf 368657) (lf 141303956185305) (lf 368657) (lf 368657)) (node (lf 101716705222793) (lf 1089543) (lf 101716705222793) (lf 101716705222793)) (lf 96718788228421268019740704) (lf 123710025195727)) (node (node (lf 30238650343447) (lf 141304358969585) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040583343) (lf 16107233392) (lf 16040583343) (lf 16040583343)) (lf 57729259986953) (lf 15638257863)) (node (node (lf 6241394717) (lf 3490079) (lf 6241394717) (lf 6241394717)) (node (lf 31339638497305) (lf 123156577386536) (lf 31339638497305) (lf 31339638497305)) (lf 53331750412361) (lf 68726792478821)) (node (node (lf 11476983971) (lf 3473751) (lf 11476983971) (lf 11476983971)) (node (lf 103916399665309) (lf 131954818023496) (lf 103916399665309) (lf 103916399665309)) (lf 123709622509721) (lf 9372022478413690945710))) (node (node (node (lf 385055) (lf 140754468831420) (lf 385055) (lf 385055)) (node (lf 102815948431523) (lf 14362386518) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933327044768) (lf 1843297)) (node (node (lf 18143619768329) (lf 9482770506747171569856) (lf 18143619768329) (lf 18143619768329)) (node (lf 106114751783081) (lf 12483436602) (lf 106114751783081) (lf 106114751783081)) (lf 7969930299079227113608) (lf 62129454227497)) (node (node (lf 2214846491) (lf 3162411) (lf 2214846491) (lf 2214846491)) (node (lf 136901614297241) (lf 126455917625396) (lf 136901614297241) (lf 136901614297241)) (lf 132506252353737) (lf 139104396091621)) (node (node (lf 6641602578041397330052) (lf 3539297) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9298023808193998979228) (lf 128657491050586) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 6376087579) (lf 132507192074449)))) (node (node (node (node (lf 1089541) (lf 1024101) (lf 1089541) (lf 1089541)) (node (lf 100617059377319) (lf 3441009) (lf 100617059377319) (lf 100617059377319)) (node (lf 106115691405495) (lf 136354877866086) (lf 106115691405495) (lf 106115691405495)) (lf 16980353243)) (node (node (lf 1712273) (lf 17114587327) (lf 1712273) (lf 1712273)) (node (lf 12684992683) (lf 1187975) (lf 12684992683) (lf 12684992683)) (lf 15369576645) (lf 9445746397716005191840)) (node (node (lf 7969822186296669536392) (lf 3244301) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 846777897163456660) (lf 16644186232) (lf 846777897163456660) (lf 846777897163456660)) (lf 6241755205) (lf 136904835899593)) (node (node (lf 1318945) (lf 3350935) (lf 1318945) (lf 1318945)) (node (lf 1414164371881811994) (lf 109963645616186) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 52232641372183) (lf 62129856897071))) (node (node (node (lf 1368199) (lf 8658034777) (lf 1368199) (lf 1368199)) (node (lf 57727112241161) (lf 3391869) (lf 57727112241161) (lf 57727112241161)) (lf 9371810785588751548590) (lf 53332690001999)) (node (node (lf 99516339626131) (lf 70926889590849) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468967) (lf 14362402902) (lf 7449468967) (lf 7449468967)) (lf 127007486189767) (lf 127558718357668)) (node (node (lf 120409073901723) (lf 3162391) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339772813353) (lf 128653061865496) (lf 31339772813353) (lf 31339772813353)) (lf 778319) (lf 7449960491)) (node (node (lf 123705863938201) (lf 3457353) (lf 123705863938201) (lf 123705863938201)) (node (lf 33539064504365) (lf 126456722931776) (lf 33539064504365) (lf 33539064504365)) (lf 66526426882121) (lf 132507192058031))) (node (node (node (lf 9887797121271134814212) (lf 1153058409375531192) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560081976655523119240) (lf 10201636888) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691389105) (lf 140202833862871)) (node (node (lf 47832446984211) (lf 141304224751857) (lf 47832446984211) (lf 47832446984211)) (node (lf 35737416622121) (lf 16912539772) (lf 35737416622121) (lf 35737416622121)) (lf 99135754527523827993837576) (lf 62129454243941)) (node (node (lf 10805813403) (lf 3359011) (lf 10805813403) (lf 10805813403)) (node (lf 66524816023593) (lf 131952670539816) (lf 66524816023593) (lf 66524816023593)) (lf 62128917192781) (lf 68727060930605)) (node (node (lf 88253503491431971867082756) (lf 3391835) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115557138605) (lf 119861129461846) (lf 106115557138605) (lf 106115557138605)) (lf 15101272217) (lf 62129722499121))) (node (node (node (lf 1695889) (lf 2089087) (lf 1695889) (lf 1695889)) (node (lf 129204361715875) (lf 15301640197) (lf 129204361715875) (lf 129204361715875)) (lf 565315) (lf 106390194929471084095537184)) (node (node (lf 84628054252200188107210772) (lf 3162371) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 132504104607917) (lf 13422960712) (lf 132504104607917) (lf 132504104607917)) (lf 8560262142083443753096) (lf 66528037642313)) (node (node (lf 2080595991) (lf 3211569) (lf 2080595991) (lf 2080595991)) (node (lf 101716973658265) (lf 138550545711156) (lf 101716973658265) (lf 101716973658265)) (lf 8855446076609906933904) (lf 139104396091565)) (node (node (lf 8412526040113757855876) (lf 3408231) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 35738356244511) (lf 139652607492186) (lf 35738356244511) (lf 35738356244511)) (lf 122060556427418) (lf 141303419347153)))) (node (node (node (node (lf 565253) (lf 2040039) (lf 565253) (lf 565253)) (node (lf 127005338427555) (lf 3539313) (lf 127005338427555) (lf 127005338427555)) (node (lf 106115691372719) (lf 136355146301546) (lf 106115691372719) (lf 106115691372719)) (lf 15101305037)) (node (node (lf 1812127763) (lf 70927023841401) (lf 1812127763) (lf 1812127763)) (node (lf 15906250925) (lf 11275395112) (lf 15906250925) (lf 15906250925)) (lf 47833655337027) (lf 1876069)) (node (node (lf 50029859676187) (lf 3162383) (lf 50029859676187) (lf 50029859676187)) (node (lf 34638307581975) (lf 17046839422) (lf 34638307581975) (lf 34638307581975)) (lf 14832771277) (lf 136905372803241)) (node (node (lf 35736342732825) (lf 3473729) (lf 35736342732825) (lf 35736342732825)) (node (lf 103916399583387) (lf 125356808634426) (lf 103916399583387) (lf 103916399583387)) (lf 12617996333166656798742) (lf 61030076833839))) (node (node (node (lf 79790579942186610048679940) (lf 8120901689) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 89464347826474012186542088) (lf 3359103) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9371806279240076607646) (lf 69825498701855)) (node (node (lf 10537345173) (lf 70926621089889) (lf 10537345173) (lf 10537345173)) (node (lf 11879702695) (lf 15033491552) (lf 11879702695) (lf 11879702695)) (lf 8486430125394151096454) (lf 61029942616103)) (node (node (lf 981886983952629915) (lf 3424537) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 35737953558553) (lf 139648178307096) (lf 35737953558553) (lf 35737953558553)) (lf 14027448519) (lf 130857723322538)) (node (node (lf 8264866511433774596240) (lf 3195211) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 68723839311901) (lf 138551351017536) (lf 68723839311901) (lf 68723839311901)) (lf 53332287234073) (lf 131407411994831))) (node (node (node (lf 1286277) (lf 8389501021) (lf 1286277) (lf 1286277)) (node (lf 1400875) (lf 12214902838) (lf 1400875) (lf 1400875)) (lf 106115557171361) (lf 140202699612375)) (node (node (lf 100615582834835) (lf 141304224686273) (lf 100615582834835) (lf 100615582834835)) (node (lf 62125695672361) (lf 10201735192) (lf 62125695672361) (lf 62125695672361)) (lf 128106595147973) (lf 66528037642343)) (node (node (lf 10805813397) (lf 3227941) (lf 10805813397) (lf 10805813397)) (node (lf 101717107974313) (lf 100067638165556) (lf 101717107974313) (lf 101717107974313)) (lf 101553901350691461298487312) (lf 139104396091627)) (node (node (lf 125905424130211) (lf 3342685) (lf 125905424130211) (lf 125905424130211)) (node (lf 139101174472861) (lf 128657222615126) (lf 139101174472861) (lf 139101174472861)) (lf 136904298930377) (lf 111225898279995991998988336))) (node (node (node (lf 1433759) (lf 1720445434923434078) (lf 1433759) (lf 1433759)) (node (lf 1053937981860438178) (lf 15704342533) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1613893) (lf 123710025212113)) (node (node (lf 84122774184073) (lf 3227907) (lf 84122774184073) (lf 84122774184073)) (node (lf 8855301943827497287824) (lf 14630920282) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 7181393999) (lf 132506789404901)) (node (node (lf 6375858207) (lf 3408183) (lf 6375858207) (lf 6375858207)) (node (lf 136902151184553) (lf 109963377180726) (lf 136902151184553) (lf 136902151184553)) (lf 14564237461) (lf 9298240007368016167084)) (node (node (lf 30239724216359) (lf 3539303) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823350956087) (lf 131956428636256) (lf 69823350956087) (lf 69823350956087)) (lf 14899962010) (lf 141303419314353))))))
set_option maxRecDepth 524288 in
private def p1529854 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b8c0ea8ae703a61a9c6d98db90b5e17642ea85dd15ee2c0c56f86f5007a205c58d831301560c3c1ed8af306aa069407e8941120e26dc26b84a71b77207c585497d92fa290449d4db39b6636e62e48afa9b670dec56f837515e60d8c575885506661a7c2d780d30bb2175457b8b030dea00f40d280fb127625044868907139226dc2cd859d09b618e42538559163e2c2c6d98b129b6f231c4364dab83a602540488dab1616204c58b870d04ba0de46dac81b15cd23ee51988fa98e3068c4b8cc7100e1240e4b88503120627026d9c097012a017402d87b319461e144044dab961e36ac589878b0dae074c2d780950122204c40d86a7162e2b9c1bc85d90b9217541298af715f62c0c0fc84a70ab21b146d8cd4509a136be3ed8a1318cf29046334dab83a636aa6d6c79d1ae936ae04a80911026206c58b8ae70e3e36a61bc825c9b4f0254049834d067610845794da5875e1132651c097012a232465149139226015a47cc25b04362baa47bc8f911ed10862108aea9b4711c45794421884211ba4dec26304ce17c409081250a0213ec6364885915e0fe444243e9946226f21f3c3e900c20f9a673c8df1b42334c3ba8ce69b4321c4437862b1a3d34e62b68d3899a70f7c6694d9f8a4214743594d9b9b363676312877910d9366e674886d10de189c6694d8b9b16366c5a486ef1791366e37d86ed16a1362e6c58c0a9b27363c3bc877b1b25366658988ad163d365e35b8a789b2b363c3bb87751b2731d40338d9187be21c26c7c86d10de0f7463a4d8d8b922f9a6c5cbcf0dea2d5a6c4cd8917961bd45a94d898db61b745a44c758c3a31d26c3c3db0621361606085d70229360e2c084f69b030b3412d4d7f8546019a6bec21104b135ee50d89b69af310246964d778542019a6bac3ff110132ce65986c29ae724344e485989ae3331c51a4d6f921a27d43634d6d8e8a1f7a6b5c6391ad30ffc4414d678c7234b46b2ccaf0b31358e51489cc9ac329044e44d5f85420c4a6aec2e30485264e0388413124a283c4c94d5b818607b403387790c5221ca6acc1eb0e2a1ad26abc77707c221ba6a7c3e307c2353a6aac6df1aa7129c36145338a6214ca6a8c5810629337e1b88cde9a9f1dd40334d4d928a21044858a2e9a970f141874d4980e2240c4944d478ab219ea6a2c9f5148226ca6a1c1390bfd35063d2887e9a7f1dc40334d3d945e08fc4b6c90b12d91b2e3c986ca92d328a44b44d3b892e1aca69cc771101d347e3ba8d1e996732cc4fe4d378f261b0a69ac4a70d8d34ce3c986d70d8934c625385989a5f10ac1d24d2d8c72220a695c87f1a53331c4f14d2785960212692c90513cd348e24e86c28a6714cc43f4d21947227c268fc77700cd347663489649a3703f468cca2d128727b44a14d178f26220268ac79d0d95344e522890513020c82688c61f1a1f124c2c14d0d92fa342e52089989a1324145134d07944e28a44ce4d05832a10f2681c3ff064134062f6867699ff124423e4cfd9992220a67dc3db10e133e64868a3f110533de17c846e99eb0f441d24cf3861a1ae2678cc830d8d33be24c806692d7241c4b54ced891a160a675c87110de18a43158ce98ef6019a673c62910d928de51c8a3692f7331c4bd4ce5883a3182671c8a919c318cc4414cdf85f211c266ec3db19b70dc41874cd98c1a17e266bc37f05f2096a66ac76f101d334e1ee806699a312442c14ccf8f161d62666c4970c42160a665c8a70f2621044408cc99446331e5208a3e998b07ac1874cc38d8632745114cc1944e28a450b4cbf892e1ada65eca2b108132ee25286c2997326dc50d8a2a92c328844b04cb7919a21b265ac49709ed32ce26b8909921226e2658c76510dd32be4e68a29148932b63ce8880995718843b78ca991ba21b2653c64109561662652c35d1941328e3d9880c99430f6c2384c9f87b621ba64eca4113e9326e2918066993312642bf831507b2325e1eb806684d30aa41344c95937a28c44d34c938d6e1ad4292877300cd324613d8742991f1d1c39c4c8d8f561d0a645c89f110128065208a00991308ec4fa8a4112c9321e06c80d7190132164c18c83943627ea640c2090416316e62d800098ff0e940ca85f898fb04e42fc4c7b88360e9263cc0d3064531de10183209117222c4374c758c36019a639c3d518c931c6490891580ae23f647e891498df1e2c36248f791ee0002636c00100ae23dc518891298d70c845118c69948225f2633c9f50d8531963b6876b00cd318e33185f498c30f141d24c5f8812220262ec4b108f9316e03888fb1466248262cc92100e1315e5208a2298ab02ec2c44c5383ba0c4a628c0c10b1131366298bbb16fa313461b8345068e0ccc5a38b29102631445da4c5398a62e3460a834110821b5461986e50d66125c5e74c53989a0ccc1a0835706b20d345af8b43164a204c5c38c5183d6313e0608312989b210436a8c330dbe1bdc35984971795312e36a86df0dca1b9c5e78b571893125c623c1eb0d6d31165b786df16e530ee61d8c3898830d345be4c3b987631040f58b7d18870d5c5a14c4198760d141a081eb168d30fe2d78583092e30f661e8bd90b7a2f0a61ec5b30b6e2f1a61dc333061e30e661b8b7d069a2d7a61bc33b06822d8a61acc33181a305c36b8c24986730cc60386df181530ce36c86eb182930c65ed85b317f1) (q (ReplayFast.packedGroup 6 0x28945118a391482275c4e485f10b3214d404f84a700e22c2c49284c9141e237c49c8af31ad2036a353ca45147e28a452089cd144e278c2cc8841099b133433944c9915216bc04b809518ae1b5437f8841160e28945138a23147228a452089f113ce29144e4867310fe1664264878910161d143af86a70d51315e04b8095101e20343b78789160e21fc3788855947e315c4204421960616bc3008adf08422c5c2ec85c915ee2bec318881d1b46207c46b8b1f0b5e025c04a8b0b094e16644e789d1143627b44fd8a4910aa387c405875f1bba2c3a42ac8d7163e025c04a809300ea01dc3c487cf10fe22243af88b107e2203c579885508dd368e3188b131b32156433989e7145227346e94cdf894e33562cc89cf0a67286c4fd86c288432c0c2998b1f0842230c45f8af3162620544098ae7160e0f6c3b78dd69243025c04a86d51bed10862998b1f15be15ec58185af012a024c3008cd51626368c66f85c715f618c4490881514522b9c4f38677034a2bcc466842107b6210423886f906e22b8a6d1c5af1b4533562998cd5163d368e6d18df5904e2bea6d1ca23148227243188ded1ca533564648097012a337c4098b070e26335266fc833104e179a299cadf0af62c0c2d786010c6622a429985c715ee368c5148a27102a2b9c66f89eb13da29246fa4cdf812a024c71786771626069457988df07b611c466f833315c639ae37e88409beb22a43198da31452289c43f87891bea2c4c6f28813161e38145834df59c3e1b54420881306b62c1c38a8ae29b4722a404b8095012618044f38a451c5e19dc43f8883162606943c483f115e6237c6fa4533960622a4319883315be16bc57d85e7098e248451489e7148a14ca490c097012227345138599093a13c436a884110260d6c583871b15c514ce4548d2d0c6621fc15c8a93010e19dc339819b0a6601c4490891f146628c44df89c31b46288c52089c90b32142423c855d1bca14126d1c8a90cee069457986731a5a0fc443f8095012620547358ae715d60f6c1a3846d1082237c3e98b128b5316bc0398a970c02031c6d18b1f0c66110c56f85a915f603a4411859b162e27244e88a4113da278c5248e6a888718cc2d78a93010e180407685cb0bb6177457d8af7162e22a42cd89cb1392274451c8a4113da275c4f18a23149217c471786770ce634b443f8b13028a05bc29987890572387c03886d5124a2104507844312aa069a735c095012622a46968677102a0fc40d28ae715e60f6c1ae84669cd322a404a809311be2c4c37b8e2f13ce27ac51489ed144e2924420888306660fc42334df59bea202a733c76f1015398e20488831c160c8a6d1c6011cc62bbc2d48da29bd3069446186771a4b349442048f986b623e45714ca38daa1b9437b8b0b19462c4a6d1c82915f618c406385af15260254049808700e62a5c5288aeb01d2176c2ee81030b362bdc58b89cb1392274451c8a4113da26244eb89e3130a38bc58988c91bd22c3c4de8e67072a0c8c1d683411b45399e04a809307e20fcc732c46f15e5398e0398a971cc620744148827162e03ac0538cf51cb9398e06385af00e62a5c1f8841d08562bcc57585a915f603a431885dd0b362c5c4e8834113da26141914e6193da27aa72fc4ef15ed397640a8ae69cb7234471d4e359c6a3966049809106f6177471e4e57834a37b472ace4f0ced37e640e8b169be30d041ac8df915d62b7c06f80c11be1394e4148aea9c9f35844f14e339c662c6c71d881d1c9d39461ba8e349c6738cc03b80730c2e18843334e4f9c6601dc039866b0c1a19b2726c8211c75392e3c9887e9c6738cc7074e4990fe391e3ed8e45947e390e5208a129c831f3439d4e33904e38cc71fc811163538f6060811a9c77204458b4e398e2238de40b8b069c6b20645734e3380ee01cc30b86210cd138c63c586c29c5f22fc2ac85bd0ce538b605d831481c7024c048833306820d645758adf01c6172c08c4e2b870e03041c64e29834a2b7a483c9fb120e260c1904e2790262c1a712cdeb1c471c4440d8b069c430e945774e1f812e025440688651011387604b809511ae1c1c4064e1b905e2baa482c9f9120a291443f4e19834a19da70bc6d50e4638565718e1384061b12708c5590ce5383e4108b169c1b22bc1ff8d131ad1382e522898194522602704ca451c0f28a44fc4e058eca1cea701c75f0f9d3806049809101c60d9c08c4dff812a024c199834119422bca652c095012632926fec9d11bf727b44c24df981260244199835902322b7a6fbc80d101e1ecc3b78b0b0db22c1a210c09501260ccc1a384209beb21ac2364d259a4a289a6f9c2e3048137c6049809100e62a5c07380eb06c2046a6f7cd61144537b6069859a9bd7205458b490d81a624344e4859a9bd3025c04a87ad0ebe202a6f3c2e30fb937963c6887e9bc722c46b54de18c2e17d26efcd53161523e604a809106660d1c47c4ddd8daa1c1c6e78b0a9bb718444384dd9913a21fa670c3f919c1375e464886e9bab232443649a394961134485c90b1345374e2cd80d31ba3208c5754dcf894e37363ce86c29b9718e443f4dc9902e2c6a6e3c5590fb5371646285590fc5086e04a80910436094a6e1c79d0d8937061ad88409b7f1e2436246a78d4e36f64098b169b7318bc2fa4db381a636ae1f98322936f080c36346a79b56) (ReplayFast.packedGroup 6 0x35ac1ff8dd09ad722b404b8091103e2c2c36b87931ad6220c24e8a47143628643ed87dd0ab20b8c57b8ae30e4613d2353c6a71b07208457d4d6b8dae34dc70488828d4f39bc733862116062bfc4638b1f0c66236c57988d7162621a444e8421012e024c04886011cf635ac5228a43147e28a451c8a41139a275c4cc85f1023a1a9c7088af71c5212742d08599018e16d456f8119022621446c14e29913a025c049809109de13d42c0872315c60b8c2278851023638a2708c5b11c2135ae6b58dd09cf718cc7434e6f9cce18845818aff118e2c7c31988db15e6235c5898869113a1324210860110422bec7378e7b15ee16c42ac86731d0f27944f58a3913da275c52485f11a5a04743534e7b8666025c049809109de13d42c0872302362b8c1aa8ade9cdf2c1c24e881f16161b5c3c989051a6d39a656f8c4f15cd399e2648e5b9b922c1a726ce5915cd328e0898ade8993132458d8e4d194538863c488809bdf170c4204ca39c66025c210809300b20174264862d0d362c6c6518dd39cb62c7a651caff15f638cc04b84210126016402e84c90c5a1a6c58d86431022206458b8ae711ce39645798adf19462bdc691c7171969328e2dc8e6e944f1b5437b8cb515ed1a9e1f883f91c4113262108aff1c66025c04984c91d0e2c5c353889d19462c4c70f8e7b0dfe1c4c38a88c911be1b545818b0b15ee2b8c58f8af30b7a18cc1ab8841144e288c5148a41148a27244418e651a622bea651ce87162e110c6518af71ba62c7c7438b1708422bfc3008b03196a1b543818d231615374e353889d1d0e2c5c2108aff1c66025c04980911ba623345818af3092e32d427786d50e3612745718357104e2bec31885b30b32369e6f7884099473a1c58b86a7113a108457f8e33012e024c6d38dd3119a2c0c57985bd104e328a6d3ce87162e1f44353886915fe18046d38443160539961ff8e1a9b4f2c7c58b866f0b7a18cc73488f28d4f3a1c58b84c908422bfc71980970126180434d8b031cce2c4c45f8da7196a2bdc37b85591cca1a9c5718b1f0c66205474886b503d62b9a748c7450eca2c3c3c68e471bc932d604b80911969399e04b80951ccd369e36a8da716161c0c3828af715c6399604b80930d362c0c2de88bf012a1a9c58f86331c5e279c4f58a2913da289c524884111060ccc1ab83f11cc9369e04b80930d362c0c45f86a7163e348e3c98d228d4f025c049869b16060244413882915f62bac31885b31b4e210451186a714822bdc4e4849709de12742cc4d23917e025c048863310fe291451f8a29148227e44f18e2f15ee125c69184ee9d1f291c745c7e11d13286c50c4e87899238145878e791626108457f8e33012e024c048881d103e208c4108b1f16162bac57d878d0c863a2434d8b031b3237945228a29136a27e47438e8b09ee2bdc746c6e11aa53a2e36a87191c293a1e23f84971d0e2bda744c81d163e2bfc4108afb0c86207c58584c91c0a2c3c73c8b13113a219442188d91bca1acc5818a4508fe125c5148af7136a3a1e3708e858b6224a6253888b8ab21342264c07500ee24a42648b17103a207c3e644c9925201d403b84c90eca1f2c41287c8899324a4589878915fe222c58584c9163e229c3008621160618cc43f8a3f1482278c7178af71d071c0c69d44c991161322651cca30126025c6e98b0315f618c43538841102a37c45734dd391961a6a445c077125201d435e87cd0f922c4c2108aff0c0218845818dd311162bdc4138afb0c62129c740ce2f1c9e166273fc1eb1cb9222e02d8a55092e1acc35c871b1cfe07bc2c4830d111539fe0e687409ba716cc6fa49298f12108457f8e33012e024c300876f1ba61cc43d687ab163e2c2c73c8b171cf62c0c49485bd15ee39f63898d3a9cf7237434d4e798ede025c04a88d71cef1c4440749298c662a4c04a8091010e22a443f8a45148628fc5148a39148227e451389d713c619cc33b8e7710820ccc36286c30be207e429784790a1205bc28289c1132e24a4038820115c61c5412d4e778daa1b943598e75892e2bda6e9c76f0f12108457f8097012a024c04886011ba61bfc3d986b3101e2c7c44e88d711be237458b8af3160618cc24b858110fe2bdc5228a3f0b7a28a45208a2713c619dc0d28adf02360ccc42086fd102a2b8c1bb8ae69ba71dbc2108e33012e0254049807500ee1f3c464869b101e2c0c3888b171cba1dbc04b80951192203c3888b170e262bdc2de871515c61b546eb83db15e6230c1ab88411456286c4fd8dd31be939ce0f587050d6d377e1fc88808843377c58b85d5084139c640e8b1e9cdf37fc6e84e6d8f26129c729cd6510fd37fe069833f1bda0ffc6fbcdfd0645328604a809306ea32826efc4430841248649086df162537761918c870641369e1998da71bfe2b9a491c92300e1374e3c487b31bbd368e253859c994b1bfc3594c5786b20d1c1a98af315d6329457345a9818e0442221c8110c422c6a210c5af15fe024c048805900ba2c0c316857d0b52108408885cb0bb617741998afb15ee2c5c3188443163e328c3538841102a230c4f8cae706e62bca353ca23148227242cc84a70993209458544438bba2c5c2e58afb0c62176c57b80ed0b5e180422188a909922c4c37b8d251c5d132645486010b5e18c43538d2d02f621fc15c87891526021c70f86d51082))) (q (q (ReplayFast.packedGroup 6 0x24940384057923a015a48bc91700ad240648c80568003240400048ff91fe000276fc8a31dc532660138c98990f00b46434c81805e32026cac8df1b293ab645c8eac9be3038c6f84ca38ede328a74ac5d91d2935564558dac895f1e2c6aa42e987063ba2173c3831dbd0b9604682e88357023417341a78116069a0d4c08b035502be04581a88037006c05741d9811a0b9200ec01d03b1075e00e81d681b700b406d420d805e0832107c02f041d12b601884ac890b00c4257401f803e1212243c01f090d156e047855a80830064020403f803200fa058c01b0161157e047855e8abb023c2ae40438032010a791c3751a953c7604a8f1c9d970dc47654ca191b63282754c0971d5115de04b8576898b00e426244bd807212f2260c0390981130e01c84c2897f00e425f404b8066012a2bcc0970af115c604b85708aeb025c2ba4573812e15ca062c02301890bee04a82fa85ff025417f41bd812606f2023c033008d0126019804884d30a1c13441bf812606fa072c03501c9039e01a80e681d300d40744229806e08a2111c037044503ae01a80ea85fb025417e41f7804a07da0e0c0930381089e01b8226845700dc1154225806e089224dc027093507d601281f483e300940f841f3804a07ca0f7c02503dd3b460498ed09e4307740f3827e9e3f16ec6f64f1d85260bf278dc1a50696113278cc78d1d6d3c5e72288809e2b15242a0880c9e27201c2a1880e8f7f1efc39d4a1b867231e2503ca1b140d3c46022811a9e1f288c6638de49e1b0fa42814a039472280a785c15708d53c2631c8eee9e0f09ac1684495892a1aea782c18f07493c0e3b0876300cd3c0613983a2923f247c0384eff853209fa77ec54d0cf53bee26c84db08ea121a77cc2b9056e0c8231fc63f1105246e02b89e112353bde403852110193bd623f84d09de722842ac8e471b953bc6169825c9433286450d89e89ddf034c19c83251bfa167a4daca29136a136247dc8fb000123f6172805711fa25da776c2ad05560c82775c279074526a651989a89dd31c8c2f288569dcf153424e84f49dcb073c1d14ee39b963b8672287dc9dbf01142f281189dbb32bc6f64edb852a0e8a76cc2090d893b5e3ce887e9dab09ec1d14ed3878a11aa767c49d1d9d3b460c18157037d3b3e2a684ee9c871f6c4face4313e927e652287930dae27e2766c8e90ade2032765c1eb1a953b2624a86b29a7f1d143f1477f8ee634fa3bec77d00ca1dfa4d6ca31135927e651489f90d893b1e3778de69d8b10241cb4ec398be22046fbc3f916f9342e03180610f0110e60698df71d7910de21c807f086d272619f81a51bda113468589c89d83192c4414ebf9c8e317a75ec0d30b72167275dc53311013ae64fc8a291d6f29144404eb585c60fe42254eb38c5618a40334eb18c4a189c0334eaf80c601941f24ead8ab21e2c37087490fb53aae01386b69d5314842b84ea7867a3a961f983209d471ba4750c203120e1b0a693c0371a4d3a7e01180270b113a760c685fe9d3717242c34e9995a6021274bc81d1cb7209c5f14e3982b617f248fca31123d353e01181651a3d328e53c8d4f16d928fe01180270b1524e603880db124a283c49c49cd8842185c4e649fb9c2e16624f5c8db19422b9a4e6c4211636183458189cd114639c24e6c9fb162610843068b03163639bc40f8b0b0c0227342d785dd0bb22b7c57b8e39094e2c6c40e8b1f0c7228fc4728af3034a19dc4f589ed149235a46e84a3f812e02544078e971c6d273673889fb162618042108e6f103e18345818e5b0e222c2c2c78e9515ee129c2d88097012a024c04886391d2e203c40488e50f122bcc6e58a45147e1acc5148a410b0227344f1859f0cee031c0d28ca29d2f18e43ae8b0f0f3a35946e54e958e3a3852749c1f90d8d3a4617187e293f7207c5858e871cde207c7488b1b084218345818b0b0c0227ea72fcb0b0daa1b8470a8af69a47025c048849d094e397a4fdc8b9102e20645838ae71a46396457b8adf0b62156425386e113f61b0a748c81f1616176457b86e11cde129c210860d160615642ee8adf0b5e2c6c45c860113f61b842538e870d8527ee4fa89fb1482286c4f189b3139e13642ce80ef0cf93a1e3c98e709cf717646914dfb8c1a10824f9ca2913e524fe514893e8a6714cc52349b99bf626e2737cafb1c52383a733ca29136939263068b02930f26944c34cb999721342714ce3f1c47185c21044c98f162c3a210c4c9160e10846de4e1f8b02044a70bcc83139d385604b8091152e01dc27a84f709161312701ccc910fd36d604b80950f121e74405875f161d10862108e709ad73a244cf486b8ab23922353c9bd0e711086733862116062bfc31988770d4e132421086011ad62c4c6da881f161621ac57988b110fe291451489f91c0638546e84e03812e025403a80771c3e380c4074e158daa1c7c70a486b8842399c3538601099218845818d6b1626207c43b86a71cce32845738097012a21ac711880e90d70254049807500ee21ac3af84710f9e212c70f4db5812e02543c4880b1c3a1d7c585879d161d35ae5838d6b15e632846da4d6b915a2bfc3198d6b075a208c57583ff1ad2291451f8a29148227e44f189991c52215c410881f15f62c2c70887931c2e2bda714c333089a112c0d282e315be0e0c5714d6b95fe18cc583886f0e8a) (ReplayFast.packedGroup 6 0xfc26c4f798f363de27ffc40d081631627fec3f91ff13fee36a86f30dfa2db469d8b649ff30ed47fbc1a508992a465738009001a002c4eb40018a0a270402b8a9100013fd60bd817301f53fce00589a49fe3002c5074609929e0e5a2a9c6090aa53fbe17b846e9fdb254c62c81a71fd7153c33d4fe98b9217745964fe7892e1aea7f2caf51fc7125c2c14fe1813e166a7efc1730ced3f763248d651a813f6e37486c893bf185c436887113be17d27eccb730f262dba7ebcb710f1a2dca7eac87110de1dec63a4fd397f63f463ce8bfc9f9f1c4c4034fc3839e09f26c7cfc318ca363a7e6cbc107e62e4a7e5c089011a090a7e4cd0913153f1e3c98bb69f532ed47d487110f262eea7e2cc0b0f1a30227e1c61d1b213f06138873c9f7f0ebc0ce844c9f7b003400480369f771d743964fb98ed21ae27dbc03d09b53ec637f86b48ea71d4c2ab87da93bf0f7c66985250bfa3ec42c5460b80ae277c3054fb598ca21ba7d9cfad072d28fe30b887110da378451f81650bfa3ec60528f2e947f0a9430b8a3f0b16149471c80669f5f1e3462f4fad9296292a7d5cbfb0f262ffa7d4cbb50e022eda7d3c5590b7e19ca7d2c47509093e8e2ac878d0fb53e865848ac512e13e7e10081fd18b53e7630185538aa619ca7cdcd9f0ae13e66171844a841f090c12081c5041d2a561718a949f271d947c98eb310d93e5e1018dc29f2b30742ac8bcc9f271dec4378f91852e1d027c7c7010e223dfc2ac8c149f1b39843394f8b931627644de83949f1332bc43f4f879216292a7c2c7110d693e0e2048c769aff1adc3598ac70ef235fa7c0c2e30692112a7bfc7010e2e2f2a7bec38110ad3dee20483229ef30b643f04f77881a102c4b84f75950e2c5c7b78c1e98db04946364f738ab213627b8c08f011619ea7b7cf690c5618a46328cd310dd3db65fc8bdb0c622faa57fcaff001a0024005898c9ed70b8c540494d930e0c82353c94d14021a9a7b4c86d10e20f7c6324f67834e24044aa4f6596d218c45b34f639ec60d5c1a68b409ec72d1c1a88b629ec33d841a2835116bd3d865a0833b16853d7e7af8f6117d2190c5ec4f618c6618e45eb4f5f980a2f9c3188bf684db09b439f4f5d980218145f94f5b8a82151427a4f5987e60ed42254f57968e1bbc5dd4f558aae15444b84f5381860f641884f5181a6167a7a7cf4f16860d6c5924f4f868e0d145904f4d97161d3c5c34f4b86b600f41214f49980a18145fb4f47831206fa7a2c77f00ce126435c4f439e061cea7a0c0830e862a5c13e4f3f8a8a11f279ecb39166a3ab45954f3b832603a279cc5410aed3cde0d286789e5b37dc7964f3587f210245be4df791063cac6fb4f3398461d3c6084f319e562e346f28b8a9e5f063c09d4f2d972a35a45bd47518ea230743a78c0a9d5700947554f2b8812220a794c559007a1362793c5490f9a3c9603f866a9e3b009401183129dd301f403c866a9dc71fb43f9873a9b3737f41924ccb999634de69b85bd0b862cc269bcbc70b822caa665cc01167616fc5e84adb892613ba561c48b09dd2ade5618ab695af1bbc37c8c0c809702440254ad395a62d0c19f8b2095a70d5419e8b248ea31d243a88c08959f02fc2c34acb97f217045994ac395862f642dd8b30958f16240b38582954738cc30a8aa2958716cc2e08b2c957f28842d98a38957712345574a9f801e2a7a55bcc0117c616d459d4ab396d62d9c2d98b74955f1cec54b878695571ae4545c1cd15152a9e591836f16bd2a8e30c8a9700cd2a7e05d831306220a840f84a9b87e60cf42254a978e760a643a14a95834a0d542284a8b852a07ba540c3f3067a080c1908a719a1a112a535ca190fc5294e4708d9a949f1b7c6654a4d9146372a520c6d71a6d00565418014947329bc5204a3394ce28e2518ca5f146528a65458a30944329d45144a0f950e28824f6ca8f141d278654089ec93b729ac4f049d794ba276a4eaca5713ad274653e89d4937f29e44e849a594b226fa4cbca63134926365388996931329544c6497394a62622019c021006500a65278028802f005c4b94085857a3c72025c0210095011e01080468093008402440418112010201fc089007d010e0448042808300ac020403f805600fa021c02b0085003600680848017002c04240098012021200acacf0029290655b801494732abc00a4a33954e0052518cad7002928a655f801494432b4c00a4a0f95b600524f6cacb00292786559801493b72a8c00a49d7953600524eacac7002927465618014937f2a7c00a49a5955600524cbcabb0029263654b801493132a5400a407b80f6005203cc079002900e601c8014806f00dc00a403380660052014c029002925ce526801480fb01f400a4035806a005202bc99700ad00064cb800080e327840384919941e2462480ca0f120123fe51088fe92bf28844af4935944224d2488ca21122125be51989be92bb28cc4ae4933946624ca4acca3112dd24de5188936924b28a449241c994720722050ca390141255e51c89d6929f28e44c4492b948224aa48eca411239253652089d482ab26940aa494b934a26324a2c9a5128906064f68180925f27b44ed492d93da274215dc973057507264ac81c89257255c0e44181929e0602493c94d030105564a58154814324b40504925925e028248ec92b014101c649380709233)) (q (ReplayFast.packedGroup 6 0x45c08d90ef830a03aa531c007000a000c8728003000a001c8668007000a000c88789d714ce298c53a8a5f000e001400185b5222226343188dff103a2a3a531c003000a001c88690cc93af001c002800322362a1c8828a29221a298c0018005000e4414514911b150e44045478a5f004e008c2c48a75000a000c00389d70b9228e24ebc5af0796236c4388601000a000c00380251e46275c87791258bba295a877c639000e0014001833901a644444c6859b1396274c4c3832312ae43ba882c0050006001c0128a6322362a1c7919104a24703e44be8324a243080c88fc4a71ddd4476472871d10ad446e5318023004a205452e83c506291e863d0891ea233009c01286d50d6d445e2089115819e0c8a889c027004a1c5435d5111804e008c87cc6170b1543d6319888321df17c41f8811d0749263e480898e94c7001c002800321de28a453190f8a187436c507505d8bae4172531c003000a001c8778a2922022a3c52f90f513ae443453a90c30672298c887ca390b923a7a861ca570bba443a531ca63081218e4861510f8046008400183811042046c08b81af01d544362ea905c88a70c4c2298314a21711dc2815109930e0c92883d0cd13ad43e687c8a0ea18716d486150f9800a000c00390f8a20b20644eb4fdf8c763f7a881c0d90b35440687b8a5d000e0014001881d141e001c002800321ea43526cbc6d5004e00943758d96a1ff19942fa50fd894e3af287dc007000a000c4088a2921f343d486d50f7800e000c002881d21c943d6011802521e70f6c18a50f19e3a2972877c023004a2044543881914ba0dd418950ed902e28a2875c33304a53efe1fb8fbe8c7f103431f50e98c623842873c44f029a112a872c815141d438e466886ea1c343545074e538c92394a86fc631217d43764708870883f085c20f8330a1b720544eb50d99026283a86bc981148a220a86ac8111451434e13c873ca1a30b8c11d5071a0e203e2867c2e31535433640c8a28a197129c71850c98236045c0c281c0a18f1d7c39d50c59036275a861c0d3064626144968deca083410422650c1916218e479650bf918a384285ec5c50b0d42ee3b4876700cd42e61bd90b781820c4285ac59d2167385c36350b1894e1ba401e86c7215f351426c44458406034c25386e9007a3af44e789d312d625144c3824101f6111419350a98e3a13da6bfc4a90956316a675c3e107c6019a64dc86f10da0f841f18c9a9373207c411882117ce211c1998d7f214226e459f8383070233ac5e04d7790de21b435a81691aed33ae60d8b9316ba080c58f8a8f103642a46088bd5094e1ba436389ff130e33ac19049b9a14235fc40f8c1b10462e4c4108be7108e0ccc58f8a8f13722f0440d90a918222f54253843919d70fcc5d58ceb215b0f4c1ea8eb300ce149443650ab947e185c438886d07a60f542928066937335fc4dc8bd52153206c24b8c10a14f04c42fe49b990422f9c40f8c1b094e35fc23f882317260ccc1c0837f167e2d7406985b904061ba401e83251372135a852c56f09e911ee23d84c4a14715bc34e4d7fa142212c4268b1f151e206c6bf8c10a1432064617509f874a0a5c1d5509d876a3daa84dc3a507520b1c77f509983d61ad284bc2e30df21f821dfc3bf033e114284ac323210e0ff448f5093a0da4246306900e88bf18844368871054a424403385210d261a7422f8189831206f2848c16520b5423e21583a2803f142c00f508d83d61da43b3830f06260594033508b9606002c0048a20a11300c448a908881cb062c07250898a7605fc62c508786460ad4192449f893e1672677c5870b1205a46774c979ea6325a842c04509e5420e35686af0a514206005800d006941fe2e185b917c5329624c8ca4a0fb023c04484db15e941ee3218bdaa0f315b434e507785ee202a83ac8dd10e1394e3cc84a31ca541ce3758b50a0e325144e9506f854a0f92836c60d0b0d41ae3138870a0d31a5c34e85410ae5419e7038d529d5721fc6f287931825364647385df1c661c5c7558a530c4e36421eecf690c4e0f72832ce890fb5418e047808d0fc1418604980971cde1a6282fc79b110133a63bc8ce8a0b31d9401280270d7138ce7199058a0bb008c01386210b1938ce04980971c661a7282dc6210b0d0f767b48fb507ba3ac282cc093012e1a6a82bc54d0d3941561d6846aa0a70d441a48bbca0a31734666504f8ba641363068fe29ffb0d547fe4fa58b7e3e9215bc2df0fc50abe15782b704813a3e7478880a0970d540d2844ea09307f436250479266006a822d00b0b153fde1fc8ff6a087244448b5041921627ba81fd02f09a140f624f8598a077125c81cc5c70b0540de2e58586a06b0ab412050338c2e161a48cc6171fc502be48c80aea06328dc4bf45338f4a12942998d409eab023c7aa502f9ac226ca816c81f10462e227c0c3af1f0140ae1fc8882a05317647f150279d36402c2fb500da01a17d2812c6b920472a2c3a050218dfe1dbc35a50158c0e405280fc3f9203b0ebc78d501b8ab238440a7867aa0331d9460f50178aaa1d2c3ed5015824217c2809c50d0be1404601e84d6a01f402c2fe500d831e17f24aac1a7123324644aa45138cf6144c33b500b82b202940625009872e401e4a7899a9f4b00f426c8fa509b53dce018802b1ee62ac2802c76510e5400e3b286b8a003) (ReplayFast.packedGroup 6 0x45661e683cf00cd455e189830f0d6a1adc0b2852520bf0a9403342ad855a417a8aac3a5075605a414b8066a2a70de41bd8046925f24bc52451518b72337a8a7c5c90b054536293816900cd452e8a386271d62347c8a4c3d310dd451e438886d07aa347a8a2cc6507c621c28a1c58b0d620c528a0caeb001600240068a30a25744ac14b8742a27f237c17c880ea27b252c504513b8c1a42f289cd137177e22ac6175137913e22dc5e05135977e2ea47528b90a26702ec061813c93ab2b7c005800d00122752898c335064144be0b280c4a25b1e2c5b8512b939a3aca892cc7717b9326e17089708007000c64d50ab800642aa856c0032159325e0018c9699d7000c675508180064202674c00319d142ee00190ba9f6b000c7da4f6f80063dba846c003211935de0018d7699df000c677445f8006117a7eac0031fa9363e0018d8e9f7b000c7de49df8006277a7a2c0031e893da60018f689f27000c7c9407b800601ea774c0031dd13d0e0018f429547000c5514079800601e201ac003006901f6001807c8073000c01c4eb380063aca3bfc0030efd3ac60018eb09e07000c7814da18006368268fc0031a3d339e0018ce69b27000c6c94a538006294a669c00319a536560018d9498eb000c63a4c938006324a033c00300cd31960018c6498e7000c639511b8a4a126a88cc64310fd444e2ed80c4a223176c08950f1853a0bf282ec15b0275356e3108ca8806f000c4c483db20ba236c5078037061e0c444098d5b137d3bfe14a827c806f000c82e88e1144223344f688db141e2274878801507b601ec199837106e60d7422c89a513aa28c437c85c11082288c6639113132e44441d18873006e3bfa888c00319ea227403c89892222057409e83a318ea0a5418a5113881235e45278a3910562742888c00300f2059c30b898d027a18cc67a8f2b132d43ee74f8a0ea0bb0f6c438800307b641744c490fb1f6a43c44378ce90a4e1e04151830ea0bb000c1ed898921f60dd4507905d10dd43ee001898900c23acc67d50f187b6237c878877710dd43c646f83db21e221c287bc15f08d943c600189891d65436e0b181bea1b3057409e50d586660c5a82ecce91d3d00de01b8a0f0eca3a7a01bc003131231941f18037118e18ac438505986220c541bc81f0806f000c01b88231462262463283e30ebe00543b687650e8a01e403d803313da416421e8a3305fa22bc82e8311061e059c0ac81f110e233d412d88d9132e1b543868723144227444ed8793218b156475f505d87c60de40f880c3062941661f18e9f141e0dd446d88711e3b059c1884e9f902626fa1eec00307b9365e31c86729a83232c4364a8f8ad214a21eec8e107b929e606980f694bb1c7c42b40e78316039a011c6431bc900863f48698800f18c42cc400581a219142cd40038006001c002802314f243140018007000a29740118a7900420d8c86c4a878c923502541c225059a444253ec2d3089529d6321859a94cf159c4024a638c86220a52fc6310b3529760118a79000a000c0038f1d2189009e2fa80258a921cea011c007000a000c52e8a0f21aa001c002800314ba283c0118027004a297c6cb8a8294bf00844538829151d008e0118a8714bb208c0104a599c2e167252bc3630625008e0118a7d105a0082011c027004a008c3a286b88047001c002800314ae269488c8a59004628ac74490fb14ce297400a82e30fba1e2c4f0905921a9008e0138023108216bc2c44a5d800e00140018027004a1ae43b790d494b30ccc1a890f094af001c002800321b60084011802514ab0d7c18949d7856a0aac225402194aa008c0038005000600940108a5d21ee283c52b8a8314ea29e418a89d714b2444c65190d493af001c00180052236274453a8a7920ba297c87b8a0f1d3e16bc531911913ae21045118c6918ed446e53a8a7914ae2a0c01380250dfe1ada4ebc007000a000c87b8a0f14ea29e452b8a8313ae299c0138025116e28a46cbc76f0d7129d60038005000643dc86c497992c225e2297c52f0abd295e74f85af14c6001c002800321ee283c4eb8a671182365c4208a5714ea297c0108a5d20ba288c6348323004600941898315075a28bc485844b05c629641bb89d501a6171451c4a57800e001400190f7141e275c53388c120ba3a7c2d78a630042297401180251b2e0c4c18a8841075a28bc485844b089a0b8c0d28a5906ee295a82ec007000a000c87b8a0f13ae299c52f802114ba0fcc4cb905d21a943de74f802114ba008c01290e5909a0c4a82ec023004a29be1e8831494c7008452e83331e3900864eb8a6714be417453a90f7151e22c41ff8a6321ca29bc525890b004129be52f911b14de275c53390f7151e41746f18a74a1cb446c537905d14ea43dc54789d714ce44ac52f4a63800e001400190e514c64492895c981148a378a6d2c2e300bf15643f0402194be41745318a5713ae299c19a805f0046008419180c71b4a044a882c0c72209443e145844a9b4b065c0e081870306275c5338a5f066a001c0028003089a36941d6910ea253172c2c4511b94c6446c52b5127a08600fa88dc5cb1d3d4446162873ca21f0e944cb510d859e10f21fec33507fa03641914d079a0e1132251c64909461662882c1970225369619a83f31b4943363c68880a0bb298c52b8007000a000c82e90cca203)))) (q (q (q (ReplayFast.packedGroup 6 0x29c2fc4f1186ee176c0608f1093d7204c58b89eb1ce13a564668cfa9d27209458f4dbd87b62c6a67cc8cd10e127ae6de8cf915e6205c40d89eb163534761928d1d047d39d67038e928a37146c28a867c9c9b18f47f54db58c6621fa67cccf91026208c58b4cfd839607c267ccaeb19fa2b8c6da8cf91c3b0cf436e82030d8a37264ff89871a0536d66e48aeb19fa2b8c1ff8059160622c43c48e751496242c4098b171b6a2c2c70e8b1305c6412c56f881b1c9936d63c98b1311ae36d273ace7516162bac02c8b031bc620ac57d4e759b921e243c9879d1626431c5874e5f9302340a71bc78d1e2e3b1a6e9c8490b0533f604b809519fa2c4c6e9878910262c5c38f8e751019389e45886331ad1374e6de8aeb07fe016458188b11ba622026fdc75f10d9374e67e8b13148a1c7c410881f1616374c36d8e9515ed374e40f8b0b10422bec7038097012a02446a986c30d8a2bdc24e81f91ba533f657583ff00b22c0c4588097012a024467e8813162e208440f8afb161618e436b8887148a381c6a98a411a662bdc24e81f90e46374e27a884d04b533f63c98cf99616207c6de4c9b834a33e44f1867a812718e42da8c791bfa3d4202cc09315ee389c58b8059163639ec71b4c57a0ce2912049cc5700b22c6c6e980931bf6025c7138b170baa1a543178c5711c62c4c67e8c9b1f862bec43f8a45103e2c2c72f90669f87389c7074e3395be39642214cfd99fa315c4718b171c4f016471f4d5d8c8634c267eccfd0882315c02c8b1b1ba62c4c62b805910ee1e4c6dd88ec99fb315c02c8b1b15e6239c71d4abb89222aea62bc05918ae2c6a64dc0591636227462bce330baa38ea4c4c6f915c5192e1a083268b9f0b6c64d453d894e35cc4d9453181a2192c2cd44218df600f41aa8d5c843714c429e87da80b3025c04984210b9e227446c88dd11962c5c02c862f0d2a086c2e28afa8437173c46c8b17113a232c46e8059163e01d403980770c86086c57f492187fe31e22e7ce3319fa2c5c2e78c570bae2b7a2e7ccfd162e389c67e8b1712422c7c2e780970126108434c862f1c6616bc3b7876516262c3c4538de5148a34248bf4921904a173c4c4842119fa2c5c04b80930d3218bc7198b0b12423f0c583876f0eca2c4c587878b22d245f27e1cdbd19fb17547194a2787b623e22e7c42110d9086e2108db900b323845798b1f08422c4c03a807300ee204c583821b07e20ffc1fc8aeb15de01646f285cf161d0166210807500e601dc02c85cfa00a0f4447c44218c22108202cca471d122c7c589807500e6016c02c8b0f0f1a205457383d122c633d413f800f03ca04f4187861106be21cc57187450df2379a10dcb1f10262c1c4708af316260254048807500b601dc5138adf110629147038d090b9e0ccc1a08357069a2bac5718ae703d6097410d830f04a61b5458587cd10ce0f440fc8fc31b861cf458745cf8b9e2bec20785af0bc2210437b8af68b9f173c40a8ae70182416a513c8e115e60d6467e8afb0b8a220c5228d09144e41446f78af699fb2384579840f0b7633f41ac917f90821bdc8bec5d315ed45ee4658870a2eb425c171867108a145ce09c83a89c93108473785b31c9145a62db8cdea0c3320c5238a4c860b0eb41824e7591ae3722734c6e11b8d385609c85fc9be31b848a849f190362a424c4cafb0cae4182111cee50445103e6f88b0b081e16dc57b8e751c4d110e40c8a90881f37c4207844291f320545484443961620b4575440f9be22c2c4c48e270dfe2c4c3828ae30daa23e4063917315ee45a454980930122021c52880d301b2035c1a28adf108204645118cc718d235844f88443207a38542078c5a93e30d140fd8d03102a27c2207c40f0f36221a70acd61094526268b98af722d237c458588f9018e38547348a23198e2044409881516362c1c57391750d661ad424881e5131202ec2c39033084145d64098b0710222c6c8b487650ede2c3c5898e2922ea3792734c8111082204c40a8b1b0dee1bf45838ae716262b8c3b790989c2b024c0488e148147046c08c80a301d523e67148e6922ea166c8b98af722d2025c04a8d63125a291451688f90de21bdc5838b1310fe1e24404876f1c7d23e66f88b0b22d2024c0488841102a0ccc47c8ae71c7a2b7a734ce691c52160a734ce270d5e37c4585870515c61b548b48e2922ea166c4968a2d10822054199835b1cd145e66278adea2e745cc713517787e2220a8bac097012618bc31c8695160545ce6f88b0b1ceb1c0c65a4e158666046447c8ade9be3163c8b984431be2288c73a8e27209a385457b504d9ac234c270ac6bd0b1e385438984971626348c3c98c669ceb21dc2c78097012601cc03b8e749be321dc2c78097012601cc03b8df11ceb16cc2db8b0315ee204c583904d0cda108434a4df18886163c8b99169012a024c4098841160e204440a833316362b9c6f88af307b611c446f8b130f2633542538e751a4545ce35e8097012201dc36a86e522da2bda221c6391606024c317809708861a528b8c5f515fd45be0608586a2db13d423d84f6a2d701c44b1820ca2d322744548e331605123e3b3848f0e76151c23e5167882e45940ac8c60a2cb0d74188516387a20e8a8b0c8a710fd457e5bd8bab1f2e2e8a803c3f31536401c1ca515d84f61d0282fc313061e059482f515b861e) (ReplayFast.packedGroup 6 0x2c4c5878e5d8ab2208457d8519103e1b845854e29998227ac5838097012a38a438888e5101d38a666089cd162639745878e711c522c6a738c749056939766f5807700ea390440f8cc09c53236c4364e1b93d62c1c04b80951ced37ae40e8cc1962e38fc6608deb15ce36667118e94998327ac5838deb15ce2c5c079805b00ba2c7c66086b11c1e38145898b0f0f061bdc3c683db0f320ccc1874cc1962e2c7c02c8b03115227ac5838deb15ce16f44088b1b07b6388c43a88df16261bdc6608a451a12386c4208ae306663312678c6330c0a19ca660c9eb160e0f6c802805916062c3c8b8917915f51e6602c8b030b7a1d147078b130ab222fc3ed823199822102079c23115f603cc4f58b0700b22c0c35987451c1e38145898b0f0f322c5c45f86f71b322c2c7148e7322fa2b8c5158e8919e138a63cc8dbd9cba2c5a6ccc9eb160e03cc3598e0f16261e6458b86f700b22c0c45f85591c0a2c3c3a2823115f601d403980770f161f6c8bf8a168f33360c118c2311616207c3cc4519962601645818b1f1b3214623ccc059160627ac58380f30d66383c58985591c0a2c3c3a2823116162c5c45f86f7104a2c7c28cc78d1c8e45e2118c0f313d62c1c02c8b030d661d147078e0516262c3c2ac86e10f16432c7038a170fb622fc6fc8d9881e727ac58386d50f322bec0798b170e221c643808b1315c62c2c73884a700b22c0c2ac85b11526021c52888ad0c721e4c63389e3142626cc80d867b0fc21f6c26c84d105b20b8c16f8519007a08c448a86c91fda320c0b98a47110d03ce02c879915f61b5426389eb160e01d40398077106603cc38286ff162636f43568e7f161e3a4c58f840f0bce38a48c088f89d271ef439d4e7f95c601d4039807711f2016458188bf15f616c473f87491636386c5118cc71d2645e631c8de49cff016458188bf056a2c6c6788a171a12386e420833306ae0d6c5798adf07b642da6dec6d50f3203cc4f58b070e0a2b8c37f8b1300b22c0c45f8afb0b621ae43a28e05161e20545738cf1142e3424420833306b645e2678c05916063e8c74940f38f322bec41986d5098e27ac5838b0b19e22c4c3968dbd01e632748658b0f0d7238164f58b070e8a1d9470240f380b22c0c45f855915f6129c2d880950122288c4d9884109b20ccc40a825315ce07e462790b501e62b7a6deccf11066131c39689eb1cfe2c1a678c79915f62c2c2538059160616c436a89eb160e1c547078ae31b7a2bac1a28e1b163e39746788841116a230c58d8af307b6375a678c20319e228aa6dec6d50f322bec58589eb160e1c546de8e1b209b20a458f4e258b6234c270dc059160616c44548639108241345114dbd95c60ccc1a8835706b62b9c5798adf216e20446de4dbf8c72167c6578d2c8f3327ac583879916261c4438a8b1715c636fc1a28e1a9b7f1e6458989eb160e1c4437f8b0b0e2a2b8c36a8e2515ce36fc2c78e6f230303042c54dbf93d62c1c70786b903a601645818b170b7a2b7c01e8dbf0406386a6dfce0f012e025411f896512d632745158841113a36fc4054e258f3238945894e0f93d62c1c3a2876f1c091e6670786d500ea01cc03b879922ff342447c917d80b22c0c45f85bd144e2bcc42083330b1e39bc4f58b070b06172c56f835b15c607ac35c830f0e8a0f6c702c2b51635289e07188408f33016441987d10b1e39bc70287450f32209c479886d1c7d1e667028a450e8a289c71f463d8c7a1e648b04a2780b22c0c45f858f1cde27ac583807500e601dc8b88a27200945c62c78e6f196e2c7c02c8b0300ea01cc03b8b0f1bca4226319862f22e1381650b8059160622fc2ac858f1cde1b5403a807300ee0ad43ed87e316361e247029067161e1e3458f8e9511f1419e4f58b0700ea016c3b2873d200a1ae40e683cb04f938164f58b070f122bcc1718ae30e0a2c2c3c58e05161d3e8e37d8fa29d0f0164581881d1046208458f8aeb1bc62bea728c3b5219d38d6248858a856b204458b82b500ee01d403984430a2f27ac5838719012a024428b4dbb818236a61bb83128a2f07ac6d442b59c762b8c15a85171b7526d61ff91308a2f27ac58386e70dd22c5c1dfce7b15ed0ad671d8ae3056a36ec2e48afb00b22c0c4f58b071cf62bdc71a8adf0b7e00f42538517162615644da83be8a2f1af428b4d23a21227fa28bc9eb160e1c4404b809500ea01dc40e884522f90ad602c8b0313d62c1c73d8af715c638d456f85bf056a207c585851716261c4440e882110ae2c7c57d889d11ca208c31c84a715e62bac6b48caf1ea1145e02c8b0313d62c1c73d8af71c6a2b7c2df803d139a15641df8e671f6e136423f8d23229e2bea1dfc0591606156445c8a171d0e1f6a15ac84b0666016458189eb160e39ec57b8ae31c6a2b7c2df803d010e29448338b13117215647288af3034a0b8c7488a17143a287c4b48e671cc2242c12082431f6e136433e867b08a2113c1df82b50522145c844506793d62c1c04b809500ea01dc40e906715e6239440f917d901e20343ae87cea0cf2c7c02c8b0306662b8c4f58b071cf62bdc56f803d034a2064573836315d63a6c49d8cc71bc6360a74dc059160627ac5838e7b15ee16fc4e680fd01f602ac0698e9b15f541464728f7c9fd707340f8498f87a221ca1e0c98f07813f0e2ed85869c9316bc724916e9e2f)) (q (ReplayFast.packedGroup 6 0x3a243ee4b1f87f22d8a58dc5090ab92c5e0ce8f549627097c39c4b0f8f3a3872585c3351b552c1e40d8b9e9607029c09d4885867e0fcc4424afb80b200248404af796e644b45b74af38d861b7436b8b5684ab07e4169825495df05941f74aeb80b2002c006800914512b9e022825a95c70b3403ac05900e911162dc844495bf11048604a93867e24822e8c5c10ba1294645691788f8f01640ac80668f8b1f1404187c6939316d44e44445867a1112519c0311afd289e0178f9e93d71b948b449cd8f1637c24dcc5b9216126264588ffc92ab22c47fb4885917a3fe23ccc08b12a91e3e53d8fa08ba30d646f445a79176394228bc771194913264609096895f22c480f441f8a923d02207c6fd1e950efe37090ca856b0d9420f40f38b8a416a00fc477003d039e40e89b881cb073477f4097814e039204ac0590016002400689d0812301640058009001a28ca043c0a701cd01de02c8d2680eb002c7de405993d62c1c0438af700b21322039c3cb10e1016603b807500e6016447c405d88fe1aea02dc4970b15016602c805b162e0244571805d06ae2bca02ec05b162e01640488ae3068a2bac826805b162e021c57b809115c6017457d805906b62b7c2ed840e81230164199808715ee27ac5838095012207ac38d825c80bb016c58b8059010e2bdc1a2835b15d62b7c2e88e0080b727ac583808715ee1c5c02d8af319420ad202dc51715c60164411833d15d501664f58b07010e2bdc73d809715e6016c58b86d5095e016458189eb160e021c57b8713162622fc4208a23198e01746cc8e3e80bb2c5c4f58b07010e2bdc3818b0b00b22c0c3898b13117e01d403b8b1f0f9a1e4c4e683bf15f645e45268b0f1636388c833405b962e021c57b89eb160e016c58f849700b22c0c1df8afb0c7222a425789eb160e1acc0798e0f1c0a21045898f0f161d016e04b8af313d62c1c02d805d139a1acc7078e051b321e0a15ac2b516350efe2c78e6f010e2bdc4f5903b160d038e2048320812f025c58b89eb160e021c1df4097895e025c5228d0901c627ac583808715ee016458188c31082125c079c9eb160e1acc35b8e0f03d6262458940e3810e2bdc4f58b0700b22c0c36a8717162e230c4204097895e27ac583808715ee016458180f315d63a1c58b88c3110a39bc3c78b1b012e1b5438d87130e0621045718b13161628ac51782e31d12242c0718798812f221457d808715ee025c04889cd09ee169c27849cd810e2bdc4f58497160d22167438b171c7e221402c8b031d0e2c5c46180f315d612bc4f58b07010e2bdc24b8cb51c46162c35986b70bb602ac70781eb15be2c4c57181a501a61be46a680f6910b01645818e87162e230c0798aeb095e27ac583808715ee1b5438d87130e0621045718b13161628ac17182031d1225ac11d80e303a6217e24b86b88f3321cc1d683d1219e2bba3c7ce871c750ad615a8745010e2bdc4f58d3b160d12be0438af713d62c1c25784c99cf62c5a257c059160617047248ade81e7208c58b89eb160e021c57b849700b22c0c4618829105e2c7c57d8811163603cc7078e05162645e458740f3905a2c2c4f58b07010e2bdc35987131626110402c8b03105220bc58f84af15f618e43c983d1110a2bba071c7451c0a13243ee408781e62c5c6e880e3163601d403980770886330457980f3162e145c571833d010e291449f80591606396456f81a5007a3a6a043c0e3163603cc58b80871c1e386c4678b1f012a025c4f58b070e2220243c480591606330457988bd149a22047328afa81e738fc071c0871c1e038c58f8e231ba9038e02c8b0319822bcc4f58b07010e39e458b88c31c1e01d4039807701e6038c5118cc70f1e388c43983d115de4224815478f93d62c1c0438e791b7914661ff8203226103ce4f58b07010e39e458b8e0f00ea01cc03b86d50dfa1e3c57140e380b22c0c6608af3118616f40438e0f13d62c1c420881506ae2b9c6ac8ae2810f021c0718cc100b21464711886d11e6207c5898087163e2c2c3c986e101e6016466080e30a32388c43688f31606156423f87991b06129c2688c6713651e6602c8b030b62360a28cc059160601d40398077163614642de85bf1c662c5a28ccb131636021c58f85190f262c2c40f8e3a8a33021c58f8b1316360ad4660805916062bcc462855910222c5c28c887f1492217c7c64519963e016458186391b0512be02c887310de273447940879bf2038c0438b0f1d262c2c58986f700b22c0c2de8cc115e623142ac80f308fe209c57d8829094e32e4626408781c62c4c7388b1b010e388c43940879626038c7388b1b0f322c5c37b85190e961d3402c8b030b7a27ac5838cc115e6156403a807300ee0eb42578b0b010e2b8c382878fa13223e2043c05916062314549808714a20b8c1ab8841145628bc744890b212e11443c8878f033a31c2257c059160616f42ac80f308fe37d437b84ae8f3327346db451980b22c0c6608af3162623142ac85bd104a2c2c3c587db142e381c68490cb144e2bea071cb131c0a2c3c6f58b1701c6209c07986f700b22c0c2de855908fe2bec4128b0b095f12bc2538db081c72c4c6f58b170dee3814587874500b22c0c2ac8cc115e62c7c28c878d15f6038c3cc4deb903a3814587874500b22c0c72e8b12998301645818cc11bd638a43a28e0f1c0a) (ReplayFast.packedGroup 6 0x22ec45c8bb2a4272dfc5c68b8b17123ab45c2521190222dd2907ce6f184e30ac45f8c02a41b30ac905c813181d48261ea8066a40f20447d0520599020c82901c81115d548060068aeb23ff205c4df51fd8e7a1d847818d4d9d0e35320c5c2cb0879029e0c580a701d50fb6031806507d947ee40c8b78a3f310142038c58a0d707ac1b8831694a723848358a52a3ef08043cf86c4a38b002c8e2507991d241e28fac6171faa21b471c8ce8a3e7202c40282bd05261c5417d5137a26e2ef44528c2c8913122423e519d80ce46648ce51f18a4646628f7c6310b6616628f6c5d323bd47ae2e5916ea3d3172c8f280c10b0e148c7598ceb23cf079c18b512783460694893441580e2265420a51e5818244a258bcb17089d478e46085bd04623712636c12118d93e6646083571f3147864649192a3bf1c0c6f451dd903626fa8edc87107be33a28ecc04904a5475e6848dee8d031a1c3408582a3ab12ec01c51c785ba471a8e9c81318214746730867aa39f1a7432a8572a39b105c1d251cb99a621d28e4c8b31851460e160880aa0eb21b48c19074a38f06542a482cf238b002400689ec85bb15240ca82cf00150a4614882dd0485470e5e088c1185147064068805053e0bea8dfc95f122d46f63d988d511352c4e58983a2a3770034004800b147146e6461809098cf1d2463351b787663d528dac90f008546ce2938066a36335fc2e2869a8a5f135c29784da85fb096c12c829b05f946be03384990b0546b61ad803d1082346407c4d3d86b600f469e8840a357446c2c551a98bae39242c351a783ca0c4a8d2c1ed20be1ae28d1cd2b0cf146863c98cd48f470a641d147a18f461e828cfc79d13d5467605e8310a3371ffc3f982a6a3330f641eb806686df1494033436d86de0db40234f0187a63c028bdc62122f5465e1af905ea32b46545948341164946561ac834716f927265f18b3b17e630945de8ba7171e30041f98631118a27220c4c69d03121a4a8c9cda123064646437886d0c5233aa8c7c3db061e21bc67d82a30a4e1e028c4c8c5231146360ef86b6920b1e744828dc2a317236c7b7518985c6412a8c3c1dd061d4616438886d23071dd4675517f90322d9a13bc277001545f63108d4084430884109872ca2f31ff434b413d8752063409e51718c0a43d28b4c3c9078e019a8adc87322b30f548abc3d300cd4556438886d07aa33a28a9c71b197d453627d8970a297452c6d083d31d65452e4649088a28f0c3c7158314a11b2374846510f894e190c5e242918522443a8a2c33d03f6340a89cca43129e3b12896c13d00ce06341e990d984de0e8a865c81710322db2860c33306263d8285dc7af0f620022379c6f316a21b9c60346f38db21bcc5a9405980b24532858c05922a542b602c9154a0bf016482f50ab80b2456a84bc0592289423602c914aa11301648a3508180b2455a1eec05907b9000e02c8002a0cf0164855504d80b242b2675c05919d533a602c8ce8a03f016485d4fb580b23ed27b7c0591edd406e02c908c9aef01646bb4cef80b233ba22fc05908bd3f5602c8fd4947f016451f4d8f80b2363a4efc05913bd3d1602c8f449ed301647b44f9380b23e4a7a1c0591e85002e02c800a80130164004400d80b20032759c0591d651dfe02c877e9d6301647584f0380b23c0a651c0591945353e02c8d4e9b4301646d04d1f80b2347a673c05919cd364e02c8d9294a701645294cd380b2334a6cac0591b2931d602c8c749933016464c4c9380b2324a023c059008d012602c804880cf01640334c6580b23192639c05918e53ff61d483a3031a43627fcc0590c3218540334ff78c6234c27f9c161216d3fc61ac85bb1081368e2db8da2992f030464b4fed80b233ac4378fbd85460c527d0c059001a3fc274cc0590cc6199474c4f9f8c623a5a7a5c05903d6426435b852520bd3d0661483ff17753c3e5c2820317f53c161ff83229d771e4c3708eba9dff1a5c34d851f0ae53a6e7188c8506453a1e02c9158992f016485b8313192e0a8473fc16907d539ee15282a3062d39e602c8c650e7900863f380209cef01640068ff29ce30d644204e6f9cde22cc45a8bfe9cdf300445c8c249ccb22cc45b8bba9cbb0654782454f894a153c26c4e59a07e1672728c5870b16174c24d4e4980b2187c31180669c7f221c71dce090d8938ce30a85fc9c530ffc4434e238e821cec164827c9c3701640058009001a265a44ac8950e7537761f983411bb9383e02c861b0c3a33ac7da4e0580b245144364e01a27230aa6fccb9511562e9a6fac05911b6363a6f5c0590ede3b246bb4dbd86fe207c5b7882116ce36f45b2872310ae236c5bb881716da37a602c84971fc61acc35b8ac70a4e0a8c0334dbd903a2de452e8b73094e1e4c37086c300b20dfc40e8b7914ba2dcc3c98c83148e36f442b871916da205c5bb8dd116d618842c1886d10e214946694dd193fa24b42d886391a6136f647388db16d629345bb4db78c7239b26d8c2030dd21b1a52ec37f11ca29726ccc4a70b720efc6c1ce170b3d2c0e0c58b028fef1a5c3fb86949aff057c0de4d4d82620ea2694c2730e79349e3ce8b7095cf1c845734cc196da205c5bb4cb9868e2d7a2aacd291a59120e2aa848309a132d6390880e994b065434c424f80b2093c0234ca188120ca206ec0dd00f131c624e8cd498cf))) (q (q (ReplayFast.packedGroup 6 0x946128928d11762f02961c4a71d7502de05b80a8a4c330b460f8bd117c6305c65684a71c12373291dcc230e9230a24dccaeb10223a621cec3af072d07ce0629273258617f409c839d026221cc2fa81f3083210744dc925325a619ac77485490a82122c2468067103e210c83b922d0e52432c900c1e7247526e632e920083e74b0c06285fd027217d4317839d10e604c41d0927307e24b2496a843d221a020c160807b0916123403382a725ae494c40f884303e61ca40f3925683e71b5438f880b03e6153485c925d25b249845f28b9117a630645ad8b3d040626e2930d261114a291496352db8f3a222296cc883148a26049308bbf17ca2e445498b3ca5af193441592b7104223bc4058724a5ab10b46319200a5a7193c90052c3a4e64b4c43985fd10da49fc22a90330bea2244343843b258610da969d273257e17d49699253259b175496652d3a4e64b2421f80830cd6208492952cba59617da968d2a11855349e6938b6ea59f30845c88b7717ca306459e879d1436382c4445207a40e2baa961c08325854b362fe92cba4fe161a964c82324a54b1e44492c597721e745db52c3905e19aa94ec817173e2ed46088b5117f22ccc94e902aa58330843ce8c18a57f225c2fa4d999b324a8a90ad215177622f45ff4d99a46e205c5e48b871812301c5ed8d9916654af640d8c0ea5772e7c4098ba6a5730ddc18852b789ce14742b852b58f3a337a959c009002931061018c6e986f30dc5c78335177930de61b8c40a56322a45ff52af9852301445f8c2ca55b417443952a982b62c0a8e4d1c9185a2284612527f814a49fa94bcc27177e231460148b9917230bc61388ad18054956031806507d50316062927300164a5c92a86af2525495694b80c524e6002c2fe839d10e604c416082c7059e49549549256a55730bc61388af177d4aa640f801310864a948c387290926019c953c1e1054d4a9638e880b0a3a126a92ad255252f0314939800b058e01dc94b86af03a14a8e5e98c2118322f946138b3d1b322e42890cc1516ae2f3c5c68b3922422f828e4c89f239136660698d98a54320645ba529f85c62ed294ecf8713114a6e409881516d94a2e3a8928b181d4a6640b8c2ea52f01fc009800f0bfa04ec93f806309364a562748586a5270b2c948c27503a14a3e216842f00154a364508250a51730843a38c26a51321cc1ce85fca50f2d446038c09170e32b4942ce091f2d0bfe441888105fe1e4c22d5283859e0b1c39e5273832a06342fb40c5818a49cc2748081001e17f493f8586a503499406181e100cd49fe0ac813aa4e70204062808318c610fc21d92730d5e12649329267105a17d432e864f0a921cec918927d8e2249ee9169279903249de5b78b6716d62de45b98b651ba249aa918d211246149d661e8bd117c616c46005211903248427e9c4eb185a3f4c617527381020314009800f0936018c09d85fca4e32dac4518b78a4df30bc6108905183149b640d8c0aa4d72dbc5b38b71077e2d92934c1d1105208a2787cf0f169d499e6698872a4cb4664931c35d061d3f4e45a8c049b9f2044616432f90e6115443640c5810603142fe83a11b9e1abc38a86ff065d373e2fe839d10e6031400983f10daa495438e871f0e0e126c032851d22ba318c2fa862f0cba193c6e781f72172208c92e8fd317a62f945ad8b91167a3064253834308713f4e7e992619c0e497e40b9258a4bb48e46174dcf8bea19742a4862f22ba17f41ce88731b9e496e7919257a19648d27e9ca45110622244518fd29b9f1c1c38f871d01060fc436a82fb10162274428830f24ae220c5228e0721962f4c5f28c211b9e306292ccc0917b6301c6e78bc8a4af432c61752558bfa0e744399253a49a482e408920a89d749442758c2aa4a3227c4548c02a49f0dcc85b4e01a26e3802926cc0d2497205c615524998121e7460352479ec62102922cbd317ca467c6105243985a48fe4088c2ea46330ac913c81516ed474e8e98c2c89d7228c60042f3985a088640a8b78818b020c11085fd0742207c06286af0e32489a062c221103e17f41ce887302620e84631800f07e211fc36a85f50c5e1974327915d247e13a427587230926161c03380c503a60784411923524621d4491282f31d5629144f986a91812301c5a88b872483080c482523f8e5248b4865918786f2461a916cbd3245a309a91ecbdb180e0efc5e4523b86f20c3a91cc817182148de40b8c0aa46b303c919c81b16ed48c66148c15183a309c5ab8bff171a1e7410188a31c7d48be6178be50c72300a90ed21d17b5116e5fd863917b90bfe6148be10c722ffa062c08301020a9c17f845708b6105c79180a3018927364e68be6a45b30bc5f28c21180630646e883bea4571e7466a5229982a129c5e749cd97aa30a46118c1b139a2cfa913c82304520742912cc112447206c5bc48b985e630a44518bfe85e72284179432f83a20cbc11442f391723012128cc29114a2eea110cc630102094435785fd092e12641d0839d0262074403386d10442062c15382f30e5948865f186391801483640a8b7284a317f41ce887302620e84910849300ce4834911872703b60a9c12890ab2195488e86581e124314886392872f042a07440ee90cb2419487e439886d079623ca90ec63917f1486e60588131849486636881d0a42f2f8c4098bdaa42b) (ReplayFast.packedGroup 6 0x4aec89c8f30a6cb2e1c4098b8ea6c70dc418953618e760b243a0535f86760d4c592535d973e317c5c3535b8ca217d29acd3590f262e347958ba4a6b32e847958b88a6af076c0e8535580fe1f347e0426d8f8609b209ac13500f14d4e0f3830ea6a323b434c818303794d3e40b8b86a69b20645b54f2f8bea17f47978586a69730349a4c81b16e94d1e5ca83ff16f54d1613b873c9f8304ac09a8fc100cd372e5e08baf1b962eca9a1c5f51e5e17f27e0cfc100f14d065f28c191a622f4a991cbdf17fa4c8c6964a9fa4a6185c2fa8a9f267f13a4990533d9f0e2552990c5fd20663cbe0c7927e953f494c30b85f50c5e4c8406286d5093617f4031887319ce04747978b0310da0eb475780a5113a40cc2d7933d153e1c2c2d18830953f2a7c19991d31e5a29145218d09129e21045d38ec5171d4cf6416872b06be29541228330a67738244445339965a16dc595533788122e3a99acba908122e42877c11b153e43bc08b533397522f4c60c8c2b17222f9459e84091aa60d1c6428c78a66313a42738692a65f2ea460c8c2117221e7462f532d8bee1a540c192caa6572e7c1fc8bb4a653126c29185f4a64f2b7c5f2532597520fe45df532397460fe45dc5321a4a6185c6ea531f85e2202a98ec00902754c661f98bb4818b03142489318a5f34be43c9878d18254be660a879d18390b3e1ba8310818b0b3c06292f9086a3fe297cc0c50a464be498b82cf26321abc2c081f3103a1c0430b860d0e2e4c6e410927aa633031429192f9059e160430b92571d0e212c18853178e221c7424d5313984e23045df531180f610f297cc0c50c2e1604167852325f21abc0f99230a5fb4bb46018c2b11862efa978c6630f82152a976d2ed177a22f460052ed916a22dc5d9445398ea0f4c7ea443584e61d02167c0c507e24bb435782cf086a1c4438087170c1a160430b88b9104610dc410845325ba206497852dd96f22dcc5b78b6525862d9a88fcb9d16f62d145d58b61172e2e845cc8b27040618e42d8911e886b0b3c97686af018a160430b843526214aae5268b98859f2254167518382ba17fa52bca5723062ffc4578bb2a30722b44588bba94af301461488c51781225e45588a71775184e3098066859f0b3c0ca80c525da1abc30684970b02185c44b91830e022084335927d14ae4bca8c1c897018a185c976860d059e06543578523230619ac04192f325ca10ea8c1c8972556031430686170b024bb424b82cf0d5e148c32e92b7262e065496e9182a557225c062860d059e0654415866b105a4bca44bc897059f03141d082ce84a3094495552f197a62f9460c8c27258630ba96fc16702d20c52167d2ed0d5e0314291860d092e18642c0857b0c2e0b3c96f93130e024bf421b92f308a612fc978927ca5fb1c0445c84970d5e0fc497e927d25e2127498c8bd31832309c75d8c2ea63347ec40c8b7316de3aec5b252fda4ca4bf2989c6170b02125c357852326264c5e3969315259a10da979c08125e54c5652a9230a627185c2c086af105a4c4696e8436a5bf0b3c06286170b024bb4357871124624b7c2298436a5bf185c2c08435a4620cac18942cf90520b3c413881d104a03147fc86170b024bb424b860d0d5e148c36a872d086a4b366269230a4d72e640698b269d3b49ac5b94e9b98422f4c5f28c19077e309a626d19920d510d693a920f1d3a0fc421a82c705820a9c2ff83ad07ce0474189833306ee313460f8be317a2305c5c78c251676129c0698e9a989b31345128811129e0e5c5d442cf818a4bb44148e9d0c2e160430686af0e220b3c95b808325ba10d2167cff9059e108c96f92cc859f3a7421a82cf0582223c40544c1904e1302987c1d100f5364e4668d92a61b300461288c517794c2e93f85fea6134c247328c2511762ef2984cbbf18562304613530786c20c4a982c2710e814c0e3d6873aa603432c9165183887623bc1679182a5db4bb406286170b02148c97c925725fa0dd497fd19906214bf64118436a5f74bec60188b1177d4bee45288a317654be606292f78c2e494a97ac8e520ed4bce041843ea5e316b458185fea5df00340048aeb001647fa1d0c01107414bb6062861725d7207492952e9980616cc5f252df91aa1ee483b52cd9d3a00241d0c5ff02ba063409d41f39d0e0c52062c0c5074207ca876d0ed137d0e862fe83a10e814a2640c8b72865f002487040c5865e07cc93985f5018a009400440c5818a07cc93985fd02760184711432fa50607ce1979289018a07cc19783f10daa12442fe85f50272225c87087110e021c6441189ed946228a44f689e1002a26944e888a118824afe7048caca51b318c903432fa51a0cbc946927303e61abc06292bf0922125c24c92df104610fc041807b25ce4ba441092cd0cd54ba638092cb1042175493e52e7a33238b2972d265246132ce60f8bd1182e2d645f18b3b0f3a129c01e8cb2a5c730845c88c191f2e2d6a96fd273251a07cc35792df0bf94b868fd8c2ea5bf49fc96ec4532461457e5d0915f16894b6640c8aeaa39347246178c2b114e309a7ebcfd716f14b5e5d08793174944965c0912516954b565ff8bfb17fa2e146208b4ea5a7466418a528da4e64afc21b843b010617d4946886d0bfa49fc417866b0d0e40ca963c397174d4a3693992bf086e07cc3578823065617f493f83132461)) (q (ReplayFast.packedGroup 6 0x11fc36a872d259a49d44088829177e2e4425f8341125335ec65e44bf98322f946138c0312522f4a110c60d02ad085e732931282af2a7c0ab821710da088437f9057097d467e4168b8e85e73e1c6ef422182ae0bcc54f821710da21cc1d6889d04422e9c60f8c17185a1e7424c85fd19a604748cf8bbca55720bc5c7422182ae0bcc54f821710da21cc1d6889d093217f46758cd3023a088440a8b6116c6349c8cfc3f91f66377a82bd33f042d0cbe32685f485e72a7c10b832f0dfe1c141798b59184a0f9c43983ad10da22745de82e3174e20b43a08b8f1aff097c80342f3865e2a7c38286ff02ae085c43682f3097f23cc1f3c49924cd0bce43983ad10da2274470849919d60bcc416881516e62d845b18b4116be0b8c86790071332097c663873d0f123b0a197ca9f02ae085c4368873092e227419787150932009c66984bf11e60f9c6bf8ba717a2305c6168c25177a2f8c1fc92c29aff21b44398cd311e6009c25f83e719d622741108d7f102a2d8c1fc92dc9aff20545b044eba0563f1c43f432f90da125c771872c842f055c54f847f0daa085c806832f0e261bfc38a92ab09d635fc7e9924325ca11fc2758d7f1fa6490c4088ea1a5c6382499744eba4863a84275919f21753a869219333174e307c5e88b59182e2e3c5f190bb094e1e74204889d1c023a8482b8337068616bc5ba916f16754cce9219231102244ec60c8c210f3a4cca972cba7183e2d6460b8b8f0f3a3e5c7048c5ea55720bc9554989974630845fe8bb916aa262459b52ab82ae2a7c19786ff0e26085c35786d509324ce49728fd326da4aac616536da486467e4088c0318322f945e98c210c72467a82bcc1f182e2f8c5e884a71b9a27f44848cb309a2175c0dd9056a6731b5435787130dfe126499c9230a6b720042375339a4ca380492192ab227620445df8c1917ca2f4c6108b3d1fe21e746615315a67241fc2dd8bc2a277175c8b74cdb80ea2bec198432fa01a085c0ab8a9f262a125c197923119b6126435785a726b535fe32685c52595336e8e486d511da4d6c382924324624be46bf8cdb22762e9c60f8bd1185630945c78c010ab21d2475f513ba3d64654665884099b74be466d4d7fa27603046bf535b90561cb2798c7490fb91176189845d0629336e5158a231d12331c9978ec311024aa4909432f892e472436a935b065d169e8cc8cda865f125c24c85a70d5e1b541978c2b10322dd49a192d2865f4724921923110223cc45f28bd30c5e16dc1978cc9237d3cc664c92ca865f3cc41978ba28b4f125c8e486d50b4e4d6e382924321764cde408923f984e30645f28bd3266a4b0a2d3d23f23922e9c60f8b59185630b46128bbd171e1e346ef8f870b4d48fe8e4923f10222ea46138bbf17ca2d6c5e98c210f1a377c1ab85b710a935fe89d864d0b8a35fc34b5315953e1abc80693370bfa49fc98a5337a6de20b43964a1d921228727e6cfcd17554aae5d392ab24c14c9e4088c18a5570fe45de52a987fe2e528f9d221185946fe408884116b60d145c850bb974e4cdc9304dcba6b221fa197cde51749085e10b900d004e372c9a29361065d372e3d890bb240d0d968f9873c84ef372c6ef8ba925562e7210bca9f0d5e085c95482770e0a126480687bf06ca1b349a291bf24614b9e0b58066a37f4b9c8704365a28e48c213bc15725522a7c3578499004e0d949938277237d4d563268830a64f4d840044ae3817e46a21b2c365106109de13b8ae2a55320b49544fc79f8e2eea954d36f042e2a7c357872d20ba48c270dc0911c3640ac8e2505d86be0c3a10bca9f042e12641f6d19924610f9e32685c507d9085e0ab8217075a472454f86af0daa49541f3905d0e061c14954882b0d9a49d439e825f052e019c061831306664c9c5d38b59184a2ef45c782e3200d4c9e4208a23198e20446018bbf264e30ba954c6cd0e7a0a5c03380c3062646a41c6505d842e055c1f3925510620d9482e80bb0b0e47662d185f4a0bb41742fe51bf80f6481a1f6c5f9255216b21b2c08126aa19842fc4217905a055c10b882f0e760ad679385f4842f4db40ab8a9f0d5e4dbc396935b07da4c3c9b891bf06ca002410b82b505de037c8ec5371a61e194c9aa85f8a6df125c54f530f8c9e17d28dfcae304ee0a5c8df4ae38e7a2b8c98787cca6db20b41f38a9f0d5e125c396935ba68629520abc15710da22342fa503fa07e389298ec0490712094a87fcbdd1bda2cd2147c7e1051e1f6a0abd0ff26b6055a136c009025e09b40334cc3894e330a0abca9f092e1abc2fe927f0b0e055c41288270e5a3c2e2f38da92461101e0ad8f0a82af2a7c24b8715009617f493f85870d5e17d432f86630bce4adc414888d1126029c405840702b6055c92792309e8b129c5158a65990636c2203cf4505da4c720abc15b02ae0c541c38110880b0e5c1cc83f3080a101c1338a65155a316a9b5cb9917022ebc1f99124a6d32dfc6988b88a6cf22d457550f782ca43da8dfc07b04f93dc67b88b0083af46fc0eb529fa53e2d4254fd2530c2e40349298617153e4cfe43685f50d0e44e69a1906c953f494c30b8a9f22721c94439849319d64aee94d934aa27344e492986170f7e17d441588250cd544e692986170bea2a7c89c933f0e4944e692986170bea18bc54f882510e617f443683ad023a227441691d326ca) (ReplayFast.packedGroup 6 0x4e3c90c81c3271a055c6cc80c50daa17d431785fd201a4e4c9cb822d0e4221cc673904d073e1fb43ff8211001614ac32e91d325362b4458a8c1f177a305c930840108060ffc8b58904842308441685397a726055c2fe813103ee4e34395939710e54e669c68d9924ae21cc0ab8d9903ee4e342fe813127321c929cdd2f910fd4c7e3dd88d5263d4e6692b939787a6124c033539597160ffc5dc538f9b3217d4446886d246148660ab90c39b32385486141f782ae36649c6938f0e121c2c24d85fd1c2a01940fb90c3272621cc1cf9218a7274e3492953919192494a9c7d38d02ae366406285fd026e04e441290fb271e1c3c9949391243e495a770cde50f1a3b829c8c2150c9e002c9488275049a1b34168538f8bfa04c4397849300ce09bc1d183d324ad4a46948821f00154e360ab8d990bfa1264098806724624e2e1e98872a71309bc0e8538798362d745ea8be717262f042228b3ea70b30544508c1aa54b12fc6a28e9a848b091416850e19b32495a86ccc270f1a30ba7a0cf4117193d1e5db83ff17113ba60d28b349db7366491843ab84f60eaa6ccc157018a366429185811ff23b4e7438edb03e53666870884921c2207c2c380bb270e055c8709385131e031486c9329103a208477490e102ae263c9c2938722de03142c390d9265218bc40e915d1b32030c7a3849b00ca403433580830a923b4a943cb87176a0ffc9434ed38e3e210c42592a51da60bea6ccc8231042366286cc0bb01864e1486c5387a1c2207c87085d520da02ec06180c52276055c9c2898f21b2126c994900d065e1474317864f104643b44c7915d001609d41d183c50312238c6cc50d989263a1c03390d921d94e163578499109642aa9c1c3c5249d4de65da874f177143860ab90e10afe4de44c79252a6f31abc24c81f2a1c303140ab898f0b0e494c05d80c309323a1c03383a304de43829bbcbdd16962ebc5ef8b0f17014a46948800aa6eb1eb47a15363a2ba01f492ac73b26c21f320abd2550c2e4b540ab5323a6564a1a92ac157103e055c99192549e4b020c7925323a62e148c90952cda5f64dd413b93231e5a1e7422d5255a6ee055c96680c526f2495c24d80630a461ca41bc92551e5e15fc42785dd26c609342378f471da217da9c0c81717f149562919255062215fc7975379a59a495c0ab93790b024dfe9b68ff8a6fb30646078c2716b62efc5c8937b8f2638729b6c84b26da0a84188537989d23cba84ed09d185d44e62ea9138a6ef055c2ea906d0c1a4d0a95eccc1257a22849365375948a3a84703915f102e2e1c2049286a59b055c966861723ea4dce4278f2ea5ab210c4364f6b9756306c6148b5d17823dac5c952cd82ae1c5c38087110d5e4b3496a85810c1a4db441188211b6d4dc65d48c19184e2d6c5bb8b91266a080c3c98c5f066e344a91fc81916e62dbc5a08b2316be080c3c983430812344c62f4db791724b8491f917f103236dc5b285b116d54dbe40c8ba8931322e44c4922ca6db212c1894db7a2fe20645b28b7316de36dc5b55121979e2f845b98b390b72448299fcb411c262d7a99cc5b11cd94cce2dc9122a6271024049c34301254b569098156a59715cc04085412595484e80693129e7b4d840138e409313427497c8277148a291c52589811c0e3a24485936b25aa457c90989891e6a31e479e509d9756306c6148b5d178242745c953138bfa49fc4248586a59b20740ab52c386ea495a583cb0716c14a5e603921590362dba8dfc817180d415e40b8b9e9e8b2ea440c8b60953f20645b743ed88d211b41c081be8443485494b415782ae185c110438b90522e3a110c1570a462a7c35782210dfe1c0c2c0860d07163d141f68bd1184a30042ac8c2d174e483c3008bbd07f220ac2aacc0124ea2f8c2aa8d969e8b0e2c54f822102ae160429186af1e8a4b4c9184f458c1a1c0c37f86011056483c921881117ca309c6018bd3177e4c9431c8555217d0fb696992d087172094110c15704420e2c3068fd2871708840ab8523153e1abc36a838b0e261c542c08ff90c1a0fb45d38c17185a2d6491892d3177a0fe465e8315052e20bc5c782031d4e260c64186c50f121cf46e18c1e997b30045e88c2d24ea2f8c8f98d2d195e34c21f6c60d1ff248c4921881125a62ea460c8b5b18062f4c5df9325062a16f41ab82971082288c6638ddf195a1e2439e8c20871708840ab8523153e1abc1c58ba71856305c6168c250f26125c39685810c1a30049188c4d14aa2ef476183131b520ed452583331676242c4aa438b8442055c2918a9f0d5e125c39685810c1a4b3491892431022295460c8c27177e300c5e99325172216f41a08a4e85071e4c6ef422182ae148c54f86af018a08842c08ff90716483c97e87151e8a0fb4141438b818a055c54f8221092e209c93a8ff90b02148c30086af08fe0e2c5d38bd11856305c5f184a7197a1c545ac8829171e29945de8f45050646649504a659d4e29944c14ea784063a9a65ecc1717a2129c6008c2b0daa1cb4612855909a235ec4f492a10cfa31345de81a51b522cea1c5ca9f0442125c41392750daa32f438a8e6485070bdc46a846d08d20a9c9698829050606bc1c54f4591aa41dc44d8541256d0a0e3dd87ad0f72002c1414e65902220a460c8be516b62e445e98f45237d32f60ab8a9f0442125c41385810a46))))) (q (q (q (ReplayFast.packedGroup 6 0x4c6e23e873b0a8e4952481d2432462089497c91c9071e3b6c36a85e90d7207ac98d862f273629145218a471c0e34245018e89278a305c5ac8c251856307c77490490e923b8439c87db04d214b4284847912054f161128edb0d7207ac39681ed23921b548278ff90b1640e40608c3f275d4f0e7fc858aa7833fe42fa53bf982e2f446128c2b183e0efc7568be30c9a300297dcc211c62309a889c58b2226160a62ecc5d00f94a0e1e38ee527113bae34c84ed0d2d089697d8eeb27761c5476d93bf25063e8409b8195032619841d5822524620e949e086b8a5074efc97d8eeb0e2a3b6c91886b903ca089494181950326198472e93c1860e0cc4418519d86e646729dfd2fb1dd64eec9df8b031f4300247d053bfa5f62c0c941ceeb2776480a869c00b001a00248dd85b713b53bae3d890d28c274a0c775460f8c1e184a9ddc7af0e754bee921931b0c5e1c4c76d86d5277648c49df8c1717a2307c5f1879d1aa6320c523887f111222747e98e0107e218343278653078a31842c181390d124bec7d053bf8c5e4c9c922c81124894ef63068582a7774c6c31787130e2a3b6c36a864d1fa648c48f28ccb2776305c5ac8c1f120a080c95553bba3ca18bc9d78a23198e21fc9dd879d264d4eee4088c20a75f21044088b5b06b62cf2991c5830b1603042f3531b9db648c42fa8ff9262f07b435c52f5a13e3fe2172c91f12ea0b92966c2a11ff14ade30685f4a53b2d3c5fe8f9717093cd61d283a9058e09fa77fc89f25c53ba660b8dcd183d3b6e062881f1db536660068b03826e17fa233d323182109de42488431dfd07de79a8fcc818b3b6c40e80c482af079c18940c59db63ba40fb8b031042183413b86170c321b5406281570022122c2ff813b010249549d740c583ee148c58186171ff21604062846696073b6c0fb860d04ee185c7fc87170922055c6cc8435263509de76d8ee903ee148c3888821262e004438f860d0c2e3fe42c08619018a1b542ff827708ce04ec040807f256e1f3c97a925d10464b32233ced324ad09de76d87110e3a3ba42ff81f70a46208438f804b262e183430b8ff90b0218642bd8601018a1b5439d874126c210d43c487af0fe20a5c14a800d1606060c23381132272495c4118317066609dc94e8817243a4e1a13bd13918062f94617863904ed4ee65df8c19184235545c853b78e9e2ed29dac039006a16b276dc1f70c2e494c0fb861709223b6a774d2ad10423ba29d9cc1b16ba308c5e08b93175631046428ea6a76348dc61353aba512309a774d2ad103a3ba29d4cbdb274f206c5b34d839aa6129c6c14ee983ee185c956881f1dd1119e236885108cd3ba69d381f71ff24ea424593ab1dd21b54793873b275f48b49d6c81722d6301a9d4c1f70be603149d453ab83ee17cc06284911ff24ea684f8156a74f18340fb4ee983ee4ab438886171ff216049b6925684ef09dc5228a491302381c730936b274a3ba49c0d38118054e965cb8b4917962dfc7538bac9dd316c46a986771dd22eda958c8a725614e8e45f8bbaa603044c1c652d58b7a2f4a956d2ad03ee124497b52ad83ee17cc29180c5215a055a0fbd2ad25aa07dc2fa52138bba45ba34ac5d50d2907de0fb9213255948061ba830e9e0f15243e542458c9e194c00641f7a55a207412281f7201a3c1c10892ad2402020c410866aa40317f4098900d001a1974248848b091a019c40f93010e523a1c90053a1902e2f22175c3c506ea4e72122c1f7201a193c0068211018a4ab440e85fd02623c1c248848b091a019c9d0870d05d61f141228e8724ad4e8640f8728a73b0e8c15e8468a5f70bc42364f07a55a212479792ad1e0e235c4365139a5f630bc60288bd17813c1e0fb85fd0262123403392ad201a20747838711018a208433592571d0e210c1d18293220d3c1e95688e310da4ab47839138a71f205c5da4f0783ee194c327800d255a17f409880c50e223c1c246806704d64e3c0de913b24ad4e3e8b483a29e0f17f409886530c9e3c1c006517990fe1e743ff4f0791c61c1c38f80130baa1234411869d00ce089c40087ef1e0d1a568bc8694a55b07dc008939d271e17f480692aca6334c645cf51c3912e30b461288af1779225e44b91c2a73f4e7c6168bbd116230029cfd39f115622a45d9539f980a230c5e0515790e612348ab539d83ee12342fe8131271e455c439539991061ffc6f28f40a72f2e3c1ff8bbca7272ed46b48b86848b09ac12282a6a71f07dc2489252a20f15042a4880a8fff2ee46b48b8a842340340139361001907de2fa81f7103a055c108889d10da403470a8d99018a441c3ff82511172193c0058275074645a424c92568fff07dc6cc8211113a21b43ff538d91462ff47878dc317f508462fa81f725aa084290cc81b182145ae5ed8bc9182249646e88bf8a18737446a9421183ee20740ab81f722d608442fe8d9921860e7c92b862f0daa1abc38081d103f2486440c926ea4332de45b7890516e145ae0ab8d99018a21cc2fe813121860e8c137925721c3126403347ff8e22495a108c2110ffd430e70a9106842308440ab47ff90e607dc40e87fe9adf35bc4d947ff818a055c76a87ff1c2a43b23ffc7ff03ee1c0479e47ff90e607dc38890e08fdb4724328920e83ef055c0fb915d218508462fe839f0e8107de0fb889d10da4e4a0fbd39903ee) (q (ReplayFast.packedGroup 6 0x41d630888dd20e94f76012929a860b185c2c5887301560c129e1c8dd10e942ee2c585db20154116012925298cf377c1718c67148d3c5e03291a49e1b077c7114eb58176162a6c2cd8503da31d48024d8585421d946c24cc383b232a678689749617176c80742d98c3614a2012c02505b245cc2b9409f873a2c2c0bb809f19012a0e5d28c5f171925361a38b22804b0b640128ce90b9b187485345ad940e291a2b9c617277d14ee3b7861119510b6616c9242865f19342e685ac85b345cc19782d90a7648c41af93368a770cbc2b98cc3174e30ac4a68c2523922d6440c8b751506292c485853b06660d745de83b51d6914ee6618c2b0ae620645ba82d922e614ec7504a83865e0b64661894d239230ac2b98ba710322dd44178c17184a1e4c8b988811bbe21fc1f88bbd0c5e47cc1ae853b26361ae454181ed03ca0cc43078f17141d0b661978cc3182e25346128c2b0ae6472460f874905b21c6c5e892d103d60d7c52a830f075a41144fb8a3710c618049a15045877e3b7e4178be285b325346618c251856307c3a48c17065e1e4c58a8a85239245cc36a872d16b220645ba904f27b6300459d882f17c647cc82a8a4d1dbe241466a8a4505b207f46b185310b360334519432f998625346128573239245cc36a90450e3648c40f5832f1f721ae4288901e865f2f445d38c170f262e3c62f8a471d1230ac60f90bb1d5a3004306832ea08b330c5c78c17129a30943c986d50ae62e9c8e48c5f148a381c7098b58998715cc4a691c90daa48c4822881127861c6c0f58a5517a6030459e8cc31bde0d645df92650c2a4d0a661c82f19854f0e4088c19129a309c3c99045246247248b986d50e5a413c60193db27aa288c66393c310fd4f6e2ed8c50a7ab2cf42e093aea78720bc917533783d6406c35c40df81be00d282ac5af18a22ada822d231129a47242b991730daa204460c8ba9184e2e443c98c5f148a381c68486c504062d6c38d933717a6479459e83471bdd14ee356876720bd086e10d853b142e381c6e64a8395061d02661cc1917a6309c5f28793198540064889000a06b420c7fc90449dff2d9419d8b7e929b25343ae857322e648c4750c6b903da36160f28e228a23030c9e1417d9a92271c288417582fa05d2541c1cf150532ce1009034929b15cc9188ea11fa638044a6924282eb05d407d451189ae1364288855e929b2274389871522e61b546598c1918562ea46108bd30f3a25341ae882f17ca16dc6a989f713fa253c49693410c1a18bc43d85f90b16047493f8397031a060c82a494d96b6306477f8b91266a27fc1a28203129932ce33787130e2a1f4436a85e9113e2f446c2882f27aa4f6c9728cb2a7b72f449ea8c17183e1e745f18d5313fa24b425153d5a0fe4f169728b3a99672f4460b8c1f0f3a2f8c6a989fd1212129c5ac8b3b196600f426c85110abe270c1f4910aa77f4d0c2c54d85974e2d6460f8c17171e3e5c101840913fe261c190832906660d0c0638b3b03763612750cea1248549162db80d1235946c60cf89709d4348c42b987130e2a1b548d88c19185630845e98ea10f3a20bc5f28d530b6e320c9228a2b245e4ebc972c60d227546c62b987130e2a1b548d88811182e307c5e8879d105e2f8c6a98c83148e21fc31792b7244146c640892e4a2e71aac0624573804a1ab42b9901f246204c496f85fca0cb156483245e1910621fc7a087931e8d15ce9e280250d5a1aac3a286d5246215cc41791730e3646c403185270a424efc60f8b590bc20d746a545e1985a30948e48bbd05c63b8431785e124414efe8e4904f0b1603042fa8ab7275e18bc5118cc72736490a2f0c5e10bed46c63c18e8721560a6419583a2a2e720bc8e4872d2486465c2939173277e17d28b9c5f50c5e4e6c5228e0713db204474d4573a4624f1401286ad0d561b542b9871b27aa46c41e2829927a645cc1f8841b083208a49c489ed18ba00329ead1b1079a451a2b9d231278a009435686ab0daa1cb42b991b18f06149c2c191d9106115ce76588ed239201948d283cd053207cc199837707460ea41f88137087a020c418857327b246c49ea8c01182e30946168c2b183e2f446568e451d594f662f993d78b46160a9eac8ed239246c466588411446331c92192f911014f4e1e387a2a77f18bc8e48c25185a307c6f28a45148e381c74493bea6a329147038e9b10323a722f0c8ed0d2617849a853c5804a1ab43b8877f24624e5e06181f2a51b3fe42fe5207a72e30b2841cff90bf1089e9e28025044e10b42178e152519089e76d86b9246207940f693c50e2600949e982271d0d20063fe8528844f00942fe8139026e0e7c63188290e2a089c90387bb05a2200484153d39e6a0e8c09c827f18c601ec23e882709854f463dd82f105a14f3e4c09130a79b2f4c2538be4a797130c23e53c59db61ae491881ed1ff1114e229886c92070f4c63a468b8852109c0054025804a3b6c35c93c5120607a463a886d243e21cc1ea80670bea1a2c8414903804a3b6c35c93c50e5a240c0f18c75209e487a9e4c3d507a64f1a62bcc5710fd37261018dc91f2d4f1676d80250d724f140f18c7510da21cc3fe83d5278f14a403353c58e2a009476d89038d72240c0f782a126c7185c4394903931e07b463a42259d0e0e92012c903044a3b6c9b1802524a94d8e98d8d4326c5) (ReplayFast.packedGroup 6 0x2e3c393882717c6129c5328bbd28663e8404b87e50fde50b455554338f76108c44d5431894e2992a17c8270049420e2298c2b004a36e48b987130102209c4bc860d0c321dfc555c6b927a24a82393c02508a6305c6dc8ba70e262f4438a8b5911aa2ef44138be3094e20a45328b8e88a736e43939083044f0094328865f08a61c4c38a91731556089c3b9877f1ff22b1c2c580bf0bcd114e3b78452a10736e44838726a0ef350c03c4907804a399448384539192114a483c0251cca241c1134e658ee61dfc0989082920f1eb43ae873d04e64f02393c0250e4e2256464908a8e4f00944838db90e261c5436a8e6486cb1eb43ae88950e4e1cf49a2836520ee4c7c13e4e658ca2197c61e8e649557194432f87ad0eba1cf455193231555241e6dc9173004a241c3b78dd51bae31d4a14c2a10d71241e6dc871322e6009448388272852226ca12c7e50fde1ae4a12942d8c1a33642c586992857060c93f54299b7245cc01287f30d72234c4138713284b48c49e8c1ed1ff24c8a483c025104e0fc46dc87130e2a204460c8b5b17a62f9425388291722080c1a289071b614e462fc858b031a49fa086c107021a11ba8c1ce990f765002631d3752306318a8cdc3cd233514463af85108acb3e843958565004a1ee474c854aa6eb3c0c9dd53499d4e2e3a97acb0927fa2bd294ac651256d4116005800d137d3ba62f992f49a9b2efc6018b9117ca353459e4e798c2217d26dccdb92116494a6dcd391004935360d28a789987009441390f70b16161c27485e70e5606d41be846e92f317e493f858a8e4f1c9c3318570912b018c9ba47278f5a225444d45118a2231d46ea451180c21eb473c82971bad0836030851081c3108c9e84097884a199444d403581c200d2012c025012e474a0eacc831d121e5c36282ab0fb9025e0ea8025012e083460588a71819083604b889d208a07544098c25115e22b45de8c010c2233ec9a440c580e6277a04bd045004a0754393822d0e4a1b5430b8cc31816301c606879325365034a0e8b33012e2b2c94a88f3181211041ed88730e8a03145228a43148e381c6848a031d1231bc42087390fba0d1c15481c7050e07644bc820c818b36e46044097998600940ea8725208a185c606929b281a2ccca0e8c071816174c83693bd284a238479780bb018a149424585fd176a43ec3c0809706b209bc5ed91630b760fc45274cc3a08a00940ea8727045a1c9436a85e91026206c60b8c2516ea1e4c6a68c01252a307c3a3941d11e61104a148a451486291c7038a031d123ba464787530fba1f6c296847905520a1c6615429983e36e630b8db91dad507630b887110da0f446758525277d4a5630b8e0511e60f6c4398c650eda4a526a6c813004a075439290450c2e206c5ba940d1676305c39385d320da4ef406180c50a4a50746758781183e17f47978ddb03ce353404b8bbd232e32b45f18b8f284f29144c08a92a84b507403092949347268c656461d98ca18746398870a847403c2c3542196d61704591541f85420a741294ddb91c2376aa0ec61118ca3b6c43986111c0a33ac4338a8e9c1f15d4277432f9c1e381204bd2e5277a137c197882f012d506e0f38066a8332a5c9e0540ba81a03049ed940b1ff1505e4bd8ff8a82b3fe42c15413a3ca50348f8924e8507309c5df82831751504640b8be483ab00940ea91d2a81f353c436540d8bb645baa05ce7b018950263b0915ca80f21c43f98872a33709bc0f0919aa80b0b1c1d253d7930e0c9a92cc26b074507560ea889d208a422e30b8da110da38e468f4801801a422a0eac6d503aa1c84822880124b2305c5e88c1f0f3a185ca02862f1dae29147038d5317c64f5c2d19320a7af185c84487f31db64f5a92cc025100241140ea87210daa50143178813180e2f246048ed7148a381c68492590c9a185c6738bf9176a16f4420929b06b24fc68f58b329003411401293f1181a185c9a4875f1db64f9c4008e04a7e341143af8edb004a185c43687fd0a524fc2a02cde12089500e047808b0cf9500639d87631e063fe485353ff96c240ac5b153fd811e022457c84a709b14fee8b493e0a67b0ddc59d4d4d80ca0f340f385a720ba481a4bdc3cd26a50c166a6806683ab009499e8c0d03aa1fcc82287770eea31d440d8b7505b333ac43841d5a67a2d6460b80250e563b6c82282d9183e1e740ea8ba7060a21fc525890b0c2e339c4398583177a4ef41d685db18022cec1aa8954860b185c9de903923e5075699e8c1705b2307c3ce90451db62d640128c0d0e56185c673898f277a40e45ba922103aa414c43f897b06094fb64e293ec85b3411476d933d004a303439582d90c2e4f9c9a453f99f424fde09b909f21054fd63d284ab0d854fce21484271f414fb662c855d033a19e299ec025267a4fb43af9252a7db0094395933d27da411430b93f1a7ce4a6a953c271254d4a567fc851101864a529f7ce8727c14fb63b0856b0926185429453eb811602342274e77801239da16cc75f0ad60b629f4c56b0a5148269f08f0124114f9e6758872a7c30e941d1813127c14f9678093dca7c708043d386c4a7c309cc03353df806200bc36353dd98ea17d29dec5d327793fae14a8feaa67b4f74012872b2416204c6ca90750c2e464c9248b51176a2fe43f983571db621cc4c793db075a2e7c599933d1bbd))) (q (q (ReplayFast.packedGroup 6 0x20742334e0f807201f470744678306024c39485d927461b549eb877d1db608349c893db0b0622e430a8ff908ce0dd48cc8843061e0a6c2348471030e06fa9aed35d1821119e92e8467102e4df2a12d2f90f16308a9ebc0930e52060c9eb8edb09261e1c151884b20bd4f5e04981830e5217642c185890c2a3fe405d884b27ae0c3c82f8f90a7af0a8c0f0931b21d94e8e4118182a7231834959c5d50b054a1600592b2950730745ab8b8d250a2a0a857d0af0d854dfe70b86c8a6b703a4054531385360a7418a510980ca15e2822c0092089024e0c18711012636127efc9ff06861a5606991088127060c388881d24ba060c38f87110e3a4c4c5e986951042300c5f284a724ae2d6c4118fdf17224cd40498b3ca1df03041bd85dd21dd4c4e0c1871d10421a5438f8711102e2f245cf8b5117f22f6c253925710463f7c5c3931316654c2e7058326a493206c5b04fdf818217749bf916e9e1b3af4069834327ae274a785c8e30e3a1c7c02583810376178c08c869b014606449ad4d67894e359a73cc6391ea1363e25385b119a93616603881718311a563068cd90baa1a54a1585868b0b349c5bc44df979a1e745ea44c1a492304213ecba917a62d6c5df94311721060e012827d09be060c73c85110982309460088c51b1e2ef2260c51112f2363c30d418389be09f444e8585241e13040c187248b0b137c13e80250f5a318c95b8097913a226c97e9433012e16140058009001a288445a8fa089bf378426f49799182230c5ff461ba7462eca2b2c7790c3621b226fc4df12f21594389920a8acb009413e89790aca2274413872b22e636149189323041a3fe43bf93169b0b1f943f7942c8fcb3c2c44d456589be25e438a920a89bf009436a8c1712f2209c5f18d8516b23f7c3958c0d10522e3c101881b16ea137c3c487e51c263b6c4ff93db130e3c3226fc02504fa2274395818325fa50cc04b856509be138c98585889fbf2d64012827d113a209c5f18c1722e61c4c5e884a7284a20a444d8b8f07e24e441018db11ff227fc3b989870d720c840f68d93866e2dd26c2c71524a525e613e920f04fa227401281830e4a45cc78589791fbe226a13ec6d5044e09f4a1d8d85184a307c6c9943f0e362f44a178c2b182e1e2c5f18d531c0e285c75692b7180150fe13e8b59044e1cb46c28d93287645cc01286d5104e307c60b8c2517c620a45c78203188227fc4c392d127b63c3659d80d306860c926c9c27d004a089c6c28e7918023094a1d8f0d0e362f442ac822d1b262ef460b8c1f0f162e9c58a8a850daa50fca178be324ea354c25389f713fa381c4a789091cc2285c26c87db202e0a3c89387450cfa18042fc8873023a0eb49634f0d84fa2d64113943b004a364c5de8d85174e307c61286d51052305c5c78aab190a31026c2d43b22e6510c3b286b91b0a408c3b286b908a63c32a21c5f504fa50ec8b98c2b1ff23ee4950c1ed254151064c5839ca87f2ef4a1ec3f3071528065008a12a877378492954398ef6078c35c543798ea219498b5435974a2d146f38b94a68b162c1068ce9266333cc43952ff982a4bc65dd8b8d1d4e2d5a875cbfd034a2cda52ac1eb14a904ee0408011027617fa13ecde104f942ee85d85829b1f23346c74c3d83ce417213ec22724a609f461e904f0e59420e2a3847d00f93f7e040807f0f9130f6929871b187a09f41138025102230645e98829104e2e4474d8be513fa129c49692311d7a4b9459e49798c1a25e2785c60d272130f613e9253044e1302493c0e50e8115e630785f4898345cc82784c084fb09f411385791e161f2403f8c3d0e5a1e24929892700493c2e1138c3d0e5a15e413e878924a600940408927904e45cc36a89790bfe180430c811d24fe04ec2c480990b5e176c9d78a2b145a34246418e611022309c5448b191832300c5ad8c2117ca2cf471891f7209228cc31d8fdf01a2066c4934c3d84fa089c2bc8f0b0f920b0c166807f24a61c6c8b986d512f23fe40f4942f187a20446138c1918062f4c5f28e9b0ab2129c4fe8c83121228ac26c8841007643aa785c025104e0204929871b22e625e42ff8ff924fe07a478585888af3494c2bc871b04fa00943c486d5104e20445f28c1918062d6c2d9882917220d144208a2b1f83320c7094eeb852a1d022bcd25322e6089c260c72d2782114e0f48fb884fb494c8b98227004a1b5441488111722309c60c8c0304fa3084229871b16b63104641923114564f6c9ea4453844e20446018bd30b7a1cb413e8c19004a20a45c8925322e61b54a178be51d36129c4fe8c83246224b451593231d7a210430a8b3d068203046268bbe84fb494c8b9822704fa1cb46dc8eeb12f109f6012822724a645cc38d827d0aee50bc2618db90bf2114c4bc426da68a09b403d427d81062a5c3a1873b04fa1d9c009857909824bc2775cdb91fc617e427684e308a536e630c8ff9203e3ee414a873c88a704ac80f8cff0a523f020c1c60d19b24cc4775818308a5241e0c3819102311c9e1b892fe8b0b108c2128aea88a7183466c85d324fe1612113cdb908a6089c6dc890708a736e4389845317a2305c01287270cbe2f8c253865124ea18bc38a8b5910522e3c8418db0a6931b1c841c9fd125a34c2555d349182d1c9e012889508a6305c0128db922e62e9c3898bd10e2a2d6461590831052) (ReplayFast.packedGroup 6 0x538627a84f30a3a15d297fd2ff17494d665da8b871d4e2d42954cb95168a2e7c70e8b7a9bef0c8c7bd92a8910f4d646fb9347110d4afe03a82fca483516c60a8b530df62f2a763c3ff1a252bce97c9241148a291c7038e8915e62edc7638c1296271d144338b129b9b4afc6e64ec7982a2d4c3a38ec6a9bf0cd419e8b40a9bb206c5af54db93023ada9e4d3c910e5502619a8322a48350247a394091dae4e52481cbb7168e49045dc43ef854a0fba30ec61d1205536643385289a27344c4404f219e423faaa6bcc11274629324fac9f5183553565fc8bff17fa31d45a754d3980e302c6088b510dc64a1aa04d2f9110d47f613d94d323fa1ebc00581370752502474354d38f6209e48fe54d186f21c8c17e54cf908e0c3aa66c7711d91532603194c8a997309c5e98e43184153260308782a98f390c5d654c580c207b464954c39d0e019c0988f34a983129c6d8523b85c63b824facbc1185e30a46118b9316ba48ec6ce86e3188227d46f354bf86f652f2a28c71928a152f674390ab062207b405e80669adb1ae476d86b480bf1b8402f46718c02112c22783ad0ce235b443950019af6400449154bb90462d7a1fdc3fb05b6113aa5cc819184d52de2ac94b69c5318e471454b78b9e1f82a5ac823172552ce25486c2a96307e4a57c07f05f93ca62538f28a36b46d407d4fd58fba35ac22845659faa15948ac54ad81aa23faa55c1a10ced390e3c58559077e1b8472154a985b61f7283bc031005a00bc85a490390da240c4374d9995d60eae2178137075601fc3328d9920ed529e3e182790e85529643f878919215046a088bdaa9474d3c5c854a18bc6028aa4fc33d1a05527682b8ba89f1f23647c7549b8e324262a4cc7191e95525e38d8f4aa92b07ac840949384ba096415f822a92fb069419f8db312fa29e2a48cb33170e523e6f68dfd1b65523613e8be49f9f1b5c76389f51c250d963e188d505e21d747e78364a9170dfc3918856a913177c38b9480a90f30443b28c22a8971c7ca25438590ae208c1c250a38bbe428aa42cbe711422f82a41c04722d952060738856a8ff37f450d4ea981ca1cf2406c80d1d52201aa3ec3810bca4472a3dc009001a002c4ed4daf8dae1e2c3a38daea8bb51745f3546b8e32215aa12c5210ae94d167aa867aa24f2314893527d8e0249f2633c78d18cd0bfe43b82fea25b003c896445f91b2117a8d2d1a526894c8630b9320a35b170c8d64d3d8dfa34f26f5c7131bd547a636d8d5298831b8c620516786ee47a26cec7d128490f3e1e791669aaf23746ab8eb12309294e4708a531b3a334a902c32301b2035c90251278032449a93ec71724f90d96a35836498cf22ec633539990ee4e62538c33514e1359e2d88d669c1f00cc707512da25a050222fc5d508bd3f762558fdca177185c85d41d58dae0752785cf0b1ef90b9604682e49b930d246e452458dfa49129cec419273946b637e91ac9a7b170c69e51e38dee478a7d1c8ad1f453fb60328fec98c7198c63142eb88320baa9f1c6dd27c53b4e0328ed2a89316049a144838dda120a678c8a319e12b7e1c78adea84b1af4a1243a1874217d27fbc5b11fed07de1c781f6a8671104a24531591aa50ca4bcc6170b05186e4bc861a986f0c0461b4d8786ba361a8e3c8332629442e285910a913322648e34059854a0162a39c91512263164a3988f6a8f3022c0468450a8ef1d9435a54758c76067433b54738f2e081e10386c4a8e31e7ca37c20b0d8951b631c8ed6a8d71d749dd54698eca519ea2286b4a8cb0fe46ef8fad07394ece60d93b30dc62d72a31c867092a33aa87fd0ff171151860f686b4950730a460a92f91505517e4078f130ae151765d788b117b1516ea2d86e90dc22d5aa2dcbcf0dc62d22a2ccb911d4e2d6aa2bcb851d4e2d3aa2ac1eb20b942060f29080a8a7178ca25545183d60de4840544f8bc60dec42b544d90322c8aa25c38310ad5126a15833f1645511e649877f0536203a893ce9105c2449aa22d361124d510e1b18f4aa87f34346d94f7d91ce178c7be4db3867e36caa1bc251213950be407880d0ec61f3aa16c203216950ae19a8339165150561508066961f2fe46028b4f17662ff45878b84a6e7149c28f880e9e3b0f6478e41838dd22d42049c183012628fc30b9372a65b206c5da51a5a86e3e3e7ea856519d53dfe7c384ae9c6f206c5b54db786ea463a63ac7471c6d119e1018e3e8277235c6ab8c752309024e0c1881d0276306454f8db7030604ec8b9939117f63e3c7bf809318324e1460d8ba1182a1b542338c1325f21d247798ebf17ba2e248a783630c2a46947fc44679b6e45cc1068466a5974b2c9964db79b0a04ee0c1881d027529c653891308277060c4108183282a1c5c8b9813b01264e444118db6813f0fcc04f54158276495a9ebcc270f2630ba9d1cc0b0f2630424c4c5270f0d04ee0c1881d030604ec8b99391041a1c6438b93a301261b54410846727ae0ccc1ba837b13114f5e09d91730306212478b94149d4307b473d86b888cf45cc0abd01f1d4104ee0c1881d0306119c39180930daa04ec3be8edb272220848b58817245904ee0c183790e46024c09d93291db617d424687870b0239ea09dc1830e4620841bc820d0276055c87681dd1092160c30a8ff920be4c120abceb50176055c7fc413b88fa04ec26144678306)) (q (ReplayFast.packedGroup 6 0x226c3dc857127a6203a215c3ef0c2a3fe430c881d08de15ec2c087bb1d0e3b4caa481f3062210bc21580a703ce070402593008f770fbc395c81d2abd11be40e83ef0c2e0384412846f044e1cac9298e6527a21aea395c81d246111be40e83ef1ff2185c30a882511ea11bc21592311d0e494c61d927529ea1b544208a2b190627b2237c0e1104a207444d8d4324623a1c1d1826b04de420c3e443ef81c217d2176c1e30d690436674806710e60a8435a40e1904a207433186650ca20fbc44a810d0c323fe430a857105da227497e878505ee28e4211931f00b21dfc14c84690e56092c07042ed8ca2198c08686150ae23fe430c860107de225440e88250cbe19941138a211f422f445f18c2b182e1eec51c82ed08de129c5de880d10122e9c1da88910e8a1dfc14c8863181a0b4451d86db1ce928861f78825103a089c3288663021a18542b88ff90c32225451087bb05da2024740c77f24a528863328663240511be32886630f7610b4a92410d87de225432886650cc62074510878507de2254328881d14424bf444e810d0cc6197c41287bb14720bc4211952d08de556c3bf90f70b1511be3958cc31e5e179c1be846f08d2041c152836f0b15288608683ef112a194433286630cbe209440e822714423e849268e81289217f424c857122e61dfc358815b062a48c286aca39240528861f78825103a089c08688950cbe194493a86650cc618bc51093bf289217f424c8571246220449a08c1917a62bac49686e522e628b43bf86b11082056c86a51738f7622344024a21aaae0fba086c3ef112a19443328663103a28840868785a51e3a62086c3ef112a194440e8a2125fa107444e86630cbe209451c810d1db64f4c29291730f094a3e9b38800821b107440e82f10b16160c08685e694430fbc44a881d24a620741f78825044e2882740c58b0b06179c05f94e694731eec46a82f110192886449888d07de19443318f9b29f620124efc00b04ea4a3c1d143ef903a197c3289275104a18bc1f786010c2e1fb4ab289db902230645f28bd3094e3a021f7c9df103a197c328882507de55a43f6956d08fe51248b985870bce559493a923113a2490440892a493a30ddc7a543ef93be194433286630cbe209440e95690fda55b48b98491093217f470a813100ce27440f1800b04ea4a3c94186b507461e8c1f749d193c200545108a3913b6274451487491c85559660f8c2518561d24ab2556d903a55a432f8651264648c2ab4c9df111a47d24efc81d25ee55a440e925313be2234ab5c86d10e25074685cd0b20dd277e46689deaad3207497b881d104a197c328888d2ad24c8c929930d80e6186c94d956a8c37186c986556b983e309460687472ac955a69299567a09a21c2ab2cbd117c6307c6008c251c86305a913c811244d144628892ea8f7b1ef454b8ff8aac71bdc5e455618dda3032aafc617246155766138b5b1bce2efaaadc6ab1db5556644a9252aaaf22549754d6b9ad6433a740cc2718062f947408bd2aaab02ecaa45553a08a55464098fa0aa235444006554f983e30343a78c2aaa4b3fe430a85f304d60bb42b89525074d55361bc9256aa97068c226554983e60f3414a83a8aa8f3fe49df5539984e54e45dd5545aa7e028aaa1c47b29c155061a48b20a833198c332800c8f83198c3e09418aa7f07040af81630b0d54f65b2881b179128065008738aa7702d42c44439894e10e29c7d38f177d54e659c8b8d17fe2f845d2943fa87e2212a9bc81916c554d602c82a31aa154ce7ef8b26aa630de44bd54c79776531c5dc552f9fbe39daa96c80d1db64efaa46d48d183154ae8338978a25f185ca0e887120ce44bc2c554c7976e2ecca638baeaa5302ac07c4f298b6a1b8c7944fdf894e36c41018fdeaa4f147c2ba552580b22022a91c981281154865df83ff1721547e5b6951d97b62e1c50d8b32aa372f9c5bc8b9314362cfaa8cc10f008d09ce13987630e79545e7e28c10aa2b2ecc5c2913116d554365da950d17f1544e13783a8aa2312e423e550f91b601caa86cbdb18222e1c714c6391aca38a2a85c765204651da26fc4df17955426471871f28a5520e47385df29163df4a415507a9ee2cf2538ca71102e534a7e0c3d110e127d612889f48f473a1c3d187829aeb1b8c6f34a7184a230646178c27177e2d6c5c88c211aea382462043bd983630a45e08b9316f22d741de82e3040629c228ccc19185e309c5c8851916b64f5c4c186e31f8154165be88af1719540e2b48188aa03080c3c98d129b13183c2fe41839b12060c5e454c197b62f246038b8729822d420c1c183180d4ede5da88a5250d4e567a6939507fe4edaa7fca911cee02440068095228237244f054fd81ce2de2a7dd0a70efd17ee09885faa9f3205c5d454a1870206eca5054f7902e2ccaa7ac6b705461aca6bad2f91ae911165f28c1917a62cf45ad8445172153ce0f68314a9e32dbc40c8c1888cf30646178b5b17224f5c99a8466a4df30645ad8b91040649ba53fca7f15922c344b854ef94ee2b04582897099b7149c3c1443b8876336aa76c203168d515e5ce9457176551665d49459177d5016a0283a88a3330645bb8bbf16b614645c854eb901e201416182faa53b2fec5a786e9253907d60fa9492a2f345e47a38882a9d307e468954e78efe1acaa72c81916bd538e33d87d9089d) (ReplayFast.packedGroup 6 0x556c35c44b59eae2ed2215d4dd170d0eae4388d0b10d90cbe5d3842b1779089e0229110837f176c84240e18e12089a02ec05d01c2125c19740e1837e0834070805d065e1dfc73e432f903a556407041bf89a2038694a881d00ba06fc24b943b075601740df849701c22074929888d065d10b69ac8c06863b0c745b643ab903a01740df8497257506fe070881d085a12d47fc86170f7a06fc6a183aa897f01647de41bf897e038421684b50f7a185c7fc881d037e0eae04994f524a506fe070881d294e1f041d581bf2aa51cae40a8fa0897f1cac25ac5f5085b038421684b5097e4bac7fc86191b72407c7dc87c3124d199661b8c3916e9198e38d918c8cbf4d7c65c8b22897f4efc25ac42d0cca198c070881d294e26e2216c0e10c2e43e49a1888d0c39038602e881d01c2227404b87ed097d025e8fa809681c34a5440e805d01c2125c25a40e1885a038432f8825012653d49e045f98e0653d2217c2d3054d10b6070842f0cbe350c41285f5037f017424b8ff90c2a07b41e681bf085a17e40f989df001a15f470747858c2e33a44c7465f903a12d625a9252885b10b492c44b581c23782217c0e100ba207425a84972abe10ba2fcc08300ba125c62e94f503c609bc38d9268896b207495d442f8bf231f40989112837f10bc09b909e81c3017440e865f01c2125c3c28c1f184a06fc3dd93db167612d47fc8be3105253d45c7871b0e06034c5ac8c171882080c1a18d228f7720743c281bf01c212d430b92d0896b017424b93be837f207432f878517c6300474c805d01c2125c332862f085a12d482a93db041a1f9459d81bf0b1602ac4148b8f112222545de83c50f760e8a44ac1a5067e29e2448c90d127512d640e87851d3210b477484b48f0b017407084970cbe18bc40e87851ff2185c448905527b620a4a7a86d50e364ebc5118d610f451f962f986151ff20174aa49555079a50142be87e491231cac3c247e58cca198ca0c800b1c1d1f262718cfe8f0b017407084970b161e149a147a390222f9459e8f1f17211e1607084b50f0a199402e8fe30bb6125c10681bf0cc61e8c20e83c50746480c3ddc2bd111a11b23d1c0e1096a209432f8c3f0f0a01747f185db092e162c0558829102246545f28c19167a2efc6a68c4b1a323fc23c2c05d092e469225ac0e100ba125c2c58b0b1fc50e860cd8f5481c312d41d0881d181a038492544b5903a0e849a5446f803e325488540978c2e50744368871012e0a943c043a1a5d6038494d431d970e4c64a8e426d896a11f2070c88d2839025e24990bb0bf9017640e809704da2094070809300ba0c742fa86191ff2185c80f8c2b25421ad218ec81d25ee03842fa426d812e017440e94a70f820eac7d0409781c20174412881d063a22746f087850f5a226c631846f012e024c88487e50742183466c932924e609b23c2c0e1063a378440e84bfa56e483a18ec0e1256e0c72136c75d04da12fa328cbd31a6a2f92288cb97173e47a45cc431d80ba0c74288875d2605169e14987408a230c74288805c897f3aa435a446f84e64f0218ec82706390d960f68fb8863b0d9441280e110221944049881d24ea37849058829172211bc5e98c271806156460c8be5094e169c25f8e59136635ec64e8a2b0d8e0c744204365903a0d94918465181c201749e094a70f8209f46cc446f88fe4f4435b442397b247a45fc436581c2378213ec6170eda4e2a070c05d103a198c332865104fa0fbc070878500ba038440e827d07de1fb43d6889d0ca219943318825294e108c1b28a3905e22a8ca968cc31e05038613e86510cc6209440e80e11d3211bc6128227147111be40e80e117a2209460b865f17c6129c02e8e990f861944600827d07de49d431786e10ab248c469889cf15461e8a070c05d04fa0fbc40e8651104a199433180e1044e43521f7c8cd1edd09f6328805d103a09f444e92fd0c2e37ec30d427d903a197c32892750c5e017441283ef112a089c13e8bd12306305c5f18bbd174e48c49298d310eba42644e9882916b2261c555427d80ba0fbc412881d044e225432f846f0f76482c408875d213230645f2882904f91eee33286630f75134640e889524610fbe40e865f0ca249d4412862f00ba03845e88e991802305c5f18c25294e1f0c25386e10ab214f4268847f0ae648c4551932281c3207432f865124ea18bc41280e107de18044ed43ef904a207432f865124ea0384237932707de1b94317932308fe20449a0902f097d1eeea5392028f4735ec77a932288df2074070923087df20445e940e180ba185c446886d10e238e4632405d81c24adc40e882501c2017444e8de1241e4bf43d1846f07dd1e8e070805d113a378440e92fd241e20943d183ef81260fbc30c8ff90c2a0bdc740945e8f4722746f0881d25fa483c98a841d11361ee49fb928e80bb038495b805c8b4f1b7c3728bce80bb209c02e446f903a235498a841d11361ee49fc442b971e2aac6d9933d16b1017602e881d104a10acab2822718560fbc7fc9231102e5314606442b81c2378202ec827103a20941f78ff90c2e10ac07080930f760174a62920a80bb49d44088c19184e300c5f294cb0dbe482c3a292a503da0172215c81d07de185c30a8ff901c22094215841d078e11bc3dd87a31da60e8c2c082950b4e1cb435d925288df107411388d505ee)))) (q (q (q (ReplayFast.packedGroup 6 0x18740b6413b81da185c8148c11103604ec5bc431797262eac5bc858f075e0fcc305889d147d04ee5c98bc1167e0cfc0d280d30cde163c58e8ad9151a04ec6148a570f0a1f9c5d58db312fa523c4bf8985130202ac31b863b1a42250c4968e61133a03ec2ce83fb231211344918c5916ba0eb40a8891106f21f0402183170a36133c26581d303d61aa460847e7827630a459f81a507a2185ca0e88730fce225c1bc885316ba40cc8c480ab133a24fc07b4897862242ac06182a300cd1f9e1e8861710e604ec2c785250ed617d42c1862f0bb2207c4e6478582760fc47e6916319ea0f4409881390c2e1e1489788730bea319414c8f250f023c84292830f10a6160a3a5c66f0b1e2fdc7af86051cad19366d087e710e5182e5bc951b167e26044ce8f1a8b2b20645b4433b8c8618cc5cc85c5173907668bd8d41034f0594674416da4a6378404bc05d012e47240b68c2d184a22b44578c01018a2ef20b6c05d012e472444b80c5029f4ac49574097812e076419d8b8f00ba30b4612862f183e37945228d631856294c60084410c2e19342d7860b0e961b542d7805d185a30943178c1f1bca29247308a471d1229144c08c010f1a2c5454285e917a21b842ac8c170ce619ec0a785950fbe20ac7928be30bce3c1c076816d1232069c16a89530a1a24520b6c16d0822036433583290a8a07e4369491995a201742f380ed0f3214ac806866a8c1716bc02e8c2d1bca29247308a471d1229146b1878d162a2a142f4860b0ab22f443a5c5c70bb6310c5f1464d8c2e017481993210bfa487c0ac8ce88c171d2c339433b8676025c0ec8c270c16483219dc0970c5e0cec326805d018a30bc6108de5148a358c65c489586e23d2a329c17302e20c8a19dc1d90c5e017419d8c2f18422e446018de5148a291c5248d091d12398491886530dbe1be437b8c1916b62f4c24b8e728ca70174617878d15122c642f4889517a6125c9ed8b3d0b82325219dc1d9012e18bc32988150c162dc45af833b1bca1bdc41d8c45148a2d946b191df0b8e176c5b38ded16450cee3058b5f0c5e17a419d92f9273629145238a491a123a247308ab316ca24642d785db129a2102559d06316e2296c44a8b6a867718bc02e85e90c162dc452d8ae516be2dac7eb8de5148a291c5248d091d12398444a833b16ca21042d791de912b16f42ac8e2f0e971f6c33d814f0b290cee19d83471dfe2c8c2ed91de8ca7076404b805d102a2de4305c61707b6469443985fd19d21ac418a8131268516563a5874d0c15076604b85951856031460f805d185a18bc5c784410bd230043298c250f1a30346f28a431406323c5238e89148a381c3a38c35182e3b843a987db03aa2904620828703b2154423c8ca88ca7303460f805d185a30943178de50c2e29146b18b8f1566194c44a4c439bda2cea559cc010f1a37945238e89148a358c3a38b8f0fb615645e8865390362dd4a068b3b10562f8c5598dec8b2b494c63186531886185c61a862f00ba16544098c09170e37945228d631a12317494d91eb15962ccc64ac347108131766038b8718ba45aa631c0970c22238467d929a818b238430880c48ca7310c30b862f00ba194c44a86eb182230245c38de5148a358c4158c5d98622f6c94d8ded154750345994653a6ca18bc04b85951546185c32983472536204c9f846539546185c02e929b102647aca8b8acb0ca52a8e5518813170d2a8e30b805d15460d1c409929b2a2e2fe459983db270650344398b9f17921d148624ab38b5e2adc8b78ab29547017440995171862194e42a91608b2b01748e940978ca6025c2ca8c2b184a305c55186e118ba2f42551c05d240e2a8c326904f24c1165604b8c95012e0174329802518c630bc6108b91177e30649dc83ff06821b7c5228dcd149e26042d78f050b2a2f943268c031bd24b5262ed04f1547017447991f4812f194c929805d26aa0174479861718ba507404b88712ace45644bc90f91c664c342e5900a8ca7194c5518c9598c6309a551c62f00ba32546178c2b17222efc9cc8a451ac63424551864d197348c497287a295470d0402e8c2f07fe30843c68d1303f220ac6018341185e3c945f292e91e0e38a45518840992b318c3294c7d86ee525a631c05d23ea185c47986870d024c8424c85fd2ab604c408646538ca6494c62ec05d2642317434388f298bb185cab54653a4363174929860d0ca65074ab3897921f2175c80746538ca6193c326860d0c5e017434086870bfa41b470a91d326ca318c44a9399148a2604684921718fa30345da8bc9068216dc4204c7d9026206c5de8b7515264f12631c48b092645643e3887305320a8c1d1929126213176929805d11e6507495d4c4b97522e9445d8b949887204c6054c3f801a4a1261dc705213102be0b78145015d2c5e0f48c9293c30034004800b13c12c2e01b89f09547127436a86d294f33e848dc880094730694169844e9443515c5fd49ed984e1b7c36249df839608aa4edd0e7162d26e61dc844a92730b843a687dc924f1d3416f87dc921b4c645c348f595ae41cc5ac48d5912a309460586f1179d225644a956117a12256375956291232fec36f8bfe911b18ec88147ed8682310a3f2d017296d1f0e1a088411456288c6418c69296637723e0d3eb0b9e24541d8844a8f7b0ec448a47bb805a24e2268c76528ee) (ReplayFast.packedGroup 6 0x244585cb0b25dd387e006800b001219a430e89bf103e02543e884411c5639dc411881d1c3e4502715c00d001600240198723257d387e9bd91c495b726044ce844e957f1c7485241b7817e06dc0894683a2f618841528d408cff15a456d46699f42002c004800d0cd2005450785af0cfe4ed4415882f0c5e02544139141238a1e4c4088813102a45845149045152229140f78e0728f6384c2e189a522ce275233fcfa10016002400691bb21a62afc2dd89d511f2387ca0646699f4216bc334882b249919a633f8fa10b5e0034005800905de1a0c55f93b5104e19a2341c00b001a002434189d50b8638aca3d46839c3e1a0a715c7131d3d387e31092028d0716bc70f467f9f4216bc005800d001200cc57d926128f6434c2de85c3276a20ac40089d50cae20bc33f86831c3f45bc47c46838d06387a33fc5830b121a043418e490cfe0464a1782f505ee38aa930c5af001600340048039006613cc24b9552941f16bc005800d001200e401986d5141e02549308fa10db21b949345261941e025436a85af0016003400480390066498400a86d70dc249a2930c82124e651ec2d7800b001a002401c80330daa49845078095137e1b744d2882314ba13d42b788012376200c2da89d4a4c349cca3d85af0016003400480390daa00cc9305273941e0254006800b00121ba44d28821237616c42dc88012a122752507c00b001a0024939881f141d49ce004800b001a00e42d786d5105600cc869924d09e600543758497208949a6822947b24c3125c279524d8016003400480390066434c55f856f0e1213d2925cf7d11ce402c1ba8856a41b01e403e807b115622dc8e28a291c1f1dbc6ea41ef999a330c03e807900f6125c92591bb002a20049268e0f00c601943bc89191d061ae436a871b0e2e02541778e7703de3e8457f8037131e22fc55f86310122265c1ab920d108229145118e1b18d23a9c92cc8291461383e926807d00f201ec24b924b23760054400803912e600cc00b85751c1e13c42d785d90bb61b54381871b1f42275404a82ef1cee22fc1ad8aff108228ac5118c831ac247bc52f8ca7095203340688a2718de27843b286b927925112926c07d00f201ec24b8eb329ea1dec38b86b91f4207b447c524ba072171c3148e0e999b174c666521ba09e2632906cd091ac601e403e807b0b663fdc420881128f61b7c5148cc3187d482e0068009001628c443f8789105a02543c98c3f0eba1cea694c7691a5147c68468996a3730024005800d07fe28c4411872aa36320447d051a59a5a465641791ba95cf3e84048834100ba47141ff8801116247d430b88f30ede21cc1d6844d034a27548f588f89007177402282e907065514040807f22da200c57389df93be09727decbe522723ef28c6cb7711662dca8c1cd1f018603ca8b9c999198e220c8e942b78e9a0ada8b5d1f10b11444e40b8bf49e17030c8a142779042208c7be81bb1e1652840408276837b45b40408f5b0d261a6c0b181bca21b239c2ef948aa21701640b486b90a463e467c88066a2132bf402e8b1ca20723840398eb103ce352a87ec6390c622e4c02e8b829f1b3e345244db5915a1e4c6da4f299a323ca287bc7930dc24182873c58310da21c42928cd29cdb190c73650d5aab64e42862c193023142ee3889050a0c341846a950858a4618b2836c5d520d9420e78d805d1e2541ce13283948f7b0ecc3de504b985e18cc5fa4fbd9f7a2cf2817c8170b362ccc0698b86a03b2ecc5c28b311b662e727decbbf1f7a2e427a4cf49185d405e5ec8be50c0a2f5a7decc2f245e3ef27f9cb991f9b509c6f14fbda84e35a27d4d02f09ad3e1e1d483a3031a44327abc3f1074607de7e681f7268d3d365ca88a517513cce7a68b909e373ccc6174f1397d62fd43a78bee9e132e0c1ff8bb09e0f2cb45ec8e19175d3bfe0fb83209deb020c17d4ec9876a218a05bc129016d3b0e61793d710fd2bbe84f8aef07493aa632785630d253a6631095669d0328ec4ec8b6306323cb443f86050be204744088817177a2ed47d48e81075a3a1c43184990e8a1aca740c3191e5a220c1f883a49ceb35a41ff9523148939965d28b9f14822e82257c4af1709392e7619347110112be5af8b2516fa12bc5bd4e2996d62ecc5c283ff281136e69a980669b333e1c80e4d4d81a616d452f4d438bba54ea69acd6321f934664d98d611fed342e0f6806699b3523c5c94cc38ede39f21dcc3b90e460d2c22882e118521764a4088d72141129625084a518b532e630394aa995349d48f58d36992b2ffc5fd8e4b18093226437886d07a63ac2631d0b722de317602c9190988742e4060886919d62ace249858c939b379c7228ec292fb545c9ae495397562e645bd8b9d16c23c24593494d8896113416b91b09233019c6748ec88cd7030408b46678cce017433547e7984a305c6378c1e8e4f176c0608589281a148c39342ef80ba009210cc21905de096a3e0c2cd04551e1616b83f52095150e2a185490d3518ee24b8ac68c6f0834061806320ce33ac42983108b3b514430e859d0c4b0dd47a9461d8e2e182e2ec8de88b3b208c267804b0a37030c1bd85dd1fe6046a267c81f10424e1a161c4e50d66020c16184cf100913963598f13101e133e2728f9a89970cf41018c891c250fee46c886f10da1894675413b8cde04ec479856510b2)) (q (ReplayFast.packedGroup 6 0x26fe00b8fa1240600dc33480171f4202444558105001a002c004803300ea1c845228a4b1a12242c4db834107fe210440988150daa411454881eb1b76095c51c89d4936f005c7d0803710ee003400580091462269421d8813208a205454883d128a9269600b8fa106be23e2390c0171f420244455887e8cd3005c7d08091115621dc006800b001218bc31c863323762634417882b228210f404a84f5145219a46ef8d55132e4f944f04669802e3e843378a4b1216204c573904489eb005c8d8444398ca21ca1b4c8bf1a8d00de00b8fa1001a002c0048811102a28a401b8a90818b0be43908ecc802f0414006800b0012110c00a88212376005c40f8095103a471445688af11421e4c400809114520da4886947b0dc2354c4fe892d1aba03144c64369801600340048e770cd2002c004800d0886005440f80950dc6005c40e91c5114228a44568801115e02441ee89e1006e2a4441091bb00660c647cb8203066e52844ff869513a9005e40f800d0016002471589bf002e200466b8a2911b227ec5488823228220748e283690122110c00a803300ea025427a87931c3a26941bc94d1257e51ec63189b69c57005c400800b001a002466b8a29103a47141b4809115f627ec548882322820ffc41091bb00663e3c57f8a63148a260454989d50bc619ae1bd866a99af20748e283690122208c8a083ff001600240068443002a21647158e77067a335a715c9fb15220da4221800d001600240198379257e1c6487649fb802e20044fd88d925b127ee0058009001a19a41b4809113f639dc1a4881d238a0da404883ff1cee002c004800d0886005466bc81f2a02025264dc2031a2527ee40e91c5002e200441091bb001600240068443002a04144119141103e025427a879313f62754174945328f61c6473692ef2a5626324fdc81d238a0da404883ff104246eca6d8a1a93e327ec3644369903a13d400b880111ce20848dd800b001200342218015020a47144f88f7d10ae2754199837f06d239dc8a080d3103e02547ef820328f60c944c18985190624b46998a7524364112585ca750c863e224f8c821002e2004473800b001200340198823103e52844db947b0e2e2c2c4df49b7812a471400b8801104246ec0058009001a110c00a81051cda263489790d521d913d600b85d51001005e40e800b001200342218015238a207c04a8793104219bc8e280090016003422184f528f6207c04a91bb0c72041401c8033002e21fc36a8a4529c2358c2f2882313aa37b48a04017904246ec8e2863910fe29147038821237652cc31c800b001200340828973002e21fc7ee8a451ac6166c3628c870cd3208c51844f5904246ec0058009001a110c00a881f012a1b8440e91c50f26430a221c8210016003400480390066110ca3d845f10021c743348091104645048dd86670bb2207427991c509ea2634a9f85f5001a002c004803315f616048888fcd13a913d6006800b0012110ca3d871d006600e42ec84f3092e26fc22f88010cd2024440e91c5237613d441191411c4e29146b18d4d136e275227ac00b001a002401c8033088651ec22f88010e3a19a40488823228204142ec881d104213d48e291bb0a9a0ffc45886391006326c4ea48038e3a207c40144438cd2208c006800b001200cc410844313aa17744f889a52a1238aa4f8c44313aa1774004800b001a20848dd89f1208a207c04a84a7104645043348091103a47141ff820314ca36c44cb89ff130e44c45488c51093252fa221c81f012a20848dd88232282110ca9749f1904246ec411914113e227542218e771fbe207c04a4443903a4714334809110464504082800d0016002406984431452235c8458aff0c8629d4a478d63132e29148468e271001110e38f881d238a19a4048882322823f3440088e30baa215c1bc844293e31a7c3348823001a002c00480330bba20844f888d711c62bac66b8e2b8706551266bc009001600344108823006643bc22149f18012002c00685dd10421a7c4118033289626de87789f08cd32074006800b001219a4548803715d626dc38891fe936f335c4db947a9c3f199c2fa4cd78cd22a441ba88e5157f176442b49b780ea003400580090066283c3348a91104246ec1ba88e510ae207c04a91c51cee208c8a081050dd2129c4db89fd125a17742ea89d51cf22002507c71f19ad19a667392d888bf177c55f41058cd2208c334810508be20748e241059c3e27540828c3f0012002c0068669104246ec019947d294251ec2d8880088bf0024005800d0b5e19a441091bb1c3e27540828c3f007200cc22f837b1522283c40085b128f61c74279849723b9283e334845f1c3e27541bd8a9107060024005800d020a30fc50788e3103e53fc40c8a290c4237ea22fce1f13aa041461f8669141e16bc006800b001200cc57d881f0232045c060845f02be28a40e088dd0c4254246fd94fe9c3f041461f8009001600342d78669104246ec01c80330b7216d4a3d8abf1001117e2d7800d001600240198afb022e03042214105820a51ec334800d001600240198823103e20744109141012a47148dd84a70b6216e440089d52942024445783ff1d7504163e88e1f0cd216bc005800d001200e4019861d10962074410884729c24bbca95862120b6117c33681050d2d387e334800d0016002430e89bf1c3e) (ReplayFast.packedGroup 6 0x33a43bc80c3112e29bc42986b10b1901d603a8039131e02540728033131e235c0f78781058b14942c141ef98ca04f60618586820b030c63240e58066235c46d808500520f44429884f0bb20c3c44b8049039a3fac3b5827f058a096a04ac0330072263c1e89163075206344238311112e44cc292884512f102462c185870a4a1f1a03ac039131e00cc1e88065108e225a01cc03307a2185c7fe8eb3052a533a019c3d110e200e430b803280730f4443788710a4e003400780371f6a019c84d80a51fd900de030816720b100ce1e8886f10e23ff414c8eb280530f4485c401780fa01ec03c8016804b0f44014401587a242e446d8015004a2ec2014c13d22c500561e888db11b2235c44e8617131e1d1400a83791042225c3b58525103e160c2ec94c6802b236c46c8bb3118e2f0446b8617131e1d1444e84b510422ebc31c80150c6e1764632881f298d005630b898f11b6231c5e0889d07a240cc4bc80c30a4a207c632889712060052012c8db11b22ecc4638bc1165218cc014802510422eba014c8db118e2f0446b889d10fe207c7e34025948a358c6a6882316f900561b18b7c801b0f444378871196233a43bd815d25be079479a400b834a16fc33e4009802a025400488252389002600b8fa1001222ac1b54009802e3e84901836b10ee005404a80251cee005c7d0800b001a00242208357006e288c6638029007215e4822876500661e24416882b0e7a10f48dd8a63131a1344390920901c900ce00a8095002e3e840128e7706ae00dc5118cc7001a002c00480328073002403a800b001a005404a80171f42009473b8357006e288c663803913c200cc3c4878d0da630fc37f90fa806f009473b80171f420414006800b0012204c735904503de51ea019c88100530ffc4168a30802b009473b80171f420414006800b001225cc01486e70066471401b809106ae22ac4208a2b1d12320c4d28a31136e100c200882f237621f44ea86690c9220046a489c709ea28a421d8015099235d428a8d530ab5275643e80171f42009473b803701220d5c3738105006647144558e03108121f60068009001626944db8037012200cc8e280171f42009473b83570dce041445588411446331c3ce887d13c2482c74f49b78066471400b8fa1004a39dc01b809106ae1b9c08288ab1082288c663800d0016002444189a5146246944db91bb14c6263440089bf8c5e4ada4dbc00d0012002c4d2882f1461269600b8fa1004a39dc01b809106ae1b9c0828033238a22ac4208a2318d2080c6814997868a3e0a019c0171f420034005800900663a7a47cc78b1ae91cae3b290248067005c7d08033240518461018a2b19061b9c36240338066009473b80171f421b9c082800d0016002401b809106ae21045158a23190631a43088ea7132e1cac7c989e11882452c61f472b801a00240058033004a39dc00b8fa10dce041401b809106ae21045118d6103de51ec02e8aff119620047fb882723751846006800b00124962019c03306d700dc0484033802e3e84006800b0012110445b88c114f228a461f86212419009601986110af2411401291c5002e3e840828a9103d61cac8a0836b104a209c6dd80952376275406987cb22a651ea3e5c6e51b4e368a1b5c03706d51cae01288292389184601291c5006e024400b8fa1001a002c004834124b115e600b955086d7024400b8fa1001a002c00488b714f223045148d57187d00ce00b872a804b005c7d09203006e024457d800d001601d40048579146200941f8833106be46e45484025801600240068025002a15e451880331446331c00b8fa1006e0244455882d1a2e0252012c0331446331c1b58801002e3e8401b809111560034005800908763884012443b87f247c2012c36b10020034004800b0af228c40198a2f1216288c66380171f4200dc04888ab10ee10ec04a8cad13c21d7c6ab8a91069a009457f8a63232915e61b58801002e3e8401b8579012a1f2c61f8d5711f1009646e8611004a21d440383ad14f91f2e04883ff002e3e841a08105149d15e601b8877063210f404883ff0066288c663836b100210ec2bc8705002e554a390c76b0e7515e600b8fa1012222ac43b800b001a002401c80750da61e243e5882b1bbe1c848dd89970c5e190c7808579131910ee0198a23198e005c7d08037012222ac005800d001200e403a870b1c421b4a019c0171f4200dc04888ab10ee0414006800b001220445148033068221044db8813102a1b548228a9103d651dc3e790210f9500ce005800d0012005c7d08037012222ac082881114520dac4008877006628c44d2843b105a20bc04a908d2376204c00a92bf208a0bbc38d8aff1cda51ea4dbc00b001a002400b8fa1020a2044514803900ea27ea1b5c0171f4200dc04888ab020a002c0068009007201d44df878906d6204451489b7068227ee42088130daa411436981ef012a1b94a3d436b9446331c00b8fa110ee00dc04888ab1472386c4df89fb145a39846b0866f020a0034005800912e600a457d80751ad2220c51883f108061004198882f105a0dac8dd8667012a2754a368a870f2606944f0891f0a2619ec78089c30aba4f747fb8afe947300dc4df89fb1446331c3c480171f420244455863910fa46ec8d2882b228202546aa879313c2431c61f42938526095a4fdc4f515d5))) (q (q (ReplayFast.packedGroup 6 0x36a272bc6311cad3c763c58ee7904a305a76ed1d917c50e8633b83a10ce53b3e3c48ecd8e76307a2d6c5ad0e7135961ed88e110e925263c48a96928f20b460b490191b23b0a130c8db07b63da46b28fb4824f0e5c1ca8fe1024e251c4a488ff04c22402761ce0501ca01641fd4eb59f1a40aa6fec0d3068637b46fe8f7a9aab2364a294cf799ee3552497c92f0be1395e4628e569d6322bc6ef4ea791b20fec70d83e319d13a7e4108be09cf320746144e7781a6366c6a64e4785860a6c17d4e2d87e63a9c532897f130626044a78c831f160e54a38863504ce1292715c6010be138863a682630e71387670e83e107c633a46a04e1d9196386a658c0bd196135067588d4099630d8418841579aa221ca006c6331bc9000e00687651c0a32c4001816902ad386e43788710ef63ac2652c77b28c1196632c8ca49c1329447228fa29c07002c0d285eb0cf5376e7228de49b73509c4404da58eba3e126b2c3751e3935563b28cb110da05a403382a12215345e7228dde99ef1dac43685230e55335e820800a994b196c0044c859aa6382488c4c558d3e1cc4a338819290e30ba3a5c8bd0b6a1d2a04dc0fb01fa026c00d4aff8f5e1ec400440958102025255fc5230b112a3605f81690b0d1bbe17186ef047519ae8ac88d70c5242221dcc5dd0cd50c5e3e8866f1782295c6d2413b8e462afc5bc8c551042208c2ec948111ae236c546881f02760114aa2808115fe550c2c1413b8bb21c8c55f8b792902236c5e088d7185222744118b9310422f9c62a8c05167e16d41dc813b062d2a3655f94fc877330140d28be701a616d419a8ad9151a2fdc7af8d4d1cae274c6b18607130e242c4f3908707fa0ee49a24abf8e460de455f882111b2235c40f88230bb2187460d801710d2343c6754c5591b2177ca404a5998162f246038b3318122e1c25383bf01a6296261fd3a117a506361d483a3031a10f257fd52722d92bee3c9911895e729147134aeb943219ca005c8c50ab2002a573c3a527a605740334ac38baa29e42c38cd1017302e403c4a919d863062543c27b07512a0e5c28f2b17390a4e24b866283b7076c14993568937126c62a807894fb471c5f18b3b0b722f4251cca39167616bc8ef8bd1105641fa53cce49235d28e62d791df1056471a518c6b50d6607b487047818186188c2c345219d621a4c702886d0a421e02514c2a303e127ee6088bf90c662faa386c41b074512e6031806107b202f48358786849b01fc7904219985a2f8c5858bf280f70dc403e85250a42149c7398eb513f61dd474a876b07b60c3c85b81dd00f209b423e8583009212e48ea882d00f60864004824d103e4c8a126c8e103663294235407b8b5e12741b883db061e42dc386824d0bce440c6ed88e108d20fc48e9921700f628a45f988a717e128a632185991ac62914444951710263dd4427c78d184901ee4ef884f10262faa03cc07900f527ee40f807d0a4a39cc92949e19382141203ec3711ea646646dc407b80fa01ec00449df985a2cec5f98b8f174e2f8c3218edd1e552756061858a8f6f1c7c2ee88230092277c12d47b58f6e1ed400449b78c862fd24d2cba1176e2e246d98b34932f1bbc5ad498d8186019a4b9c5d31fc5195e46986571135240e6648e6a910f1dbc6ac487d8182214e2eb905a90a3298c6578a74909f190c6b28a6290033fe4a0647219f2e32144cb4669838e323a324cbc100ba2ec231bc02d005e0c9455246278c4221c215cc87f0572220a1bec37d19ed15e62d986768aeb1c6c69d4515991233a431383d510e11346321922a896b0dd447388568963513c89d80c126da392221dc87711a25202219c86d0d660dae2918d7686c710cc00440e590e2189c7da403990362faa019c0bf20dd00a65ed8bb529222e7a00bc81d0d7a00540148033010249fc00b40338d7a00a4061803900ca42e42ba8033061e4d4c151804710de210c8b640338d7a00a4061803900ca15d4858884b22d9005e35e8029018600e405d90b9002a00cc00b9187008e0784187837514ae0d8c30b85811ebe0394423886e81cb1af43a2876d29a604fc5798ecf01c90d8e52b86bd10e221cc2fe88510e8a1db47af94d3027e2bcc77380e4827f4ecc61440e58d7a221c97c8a45148e4aa44c08e8925e21b5c3ed40399d66019c162887280671af401480c32172122c25885831d6600cc18793530546011c437884309e500ce24586bd002a0dd41bc90b114ae13cc56186d510a215344378fb50e8a2a0c6ce93b31c8e392a014d0b9002a0c4418a90330b0e16248588eb30c56122c7f681e110a2005caa18081027e4d6a00ac3d10066236446d88c711ae00e40078011002a1af401480e501762084188905906c642c4428885300ca1624aaa849b0266550c04ac083087900564108015103e2f7200ac015005300e401983d1017638b418881ed10a63acc2c340158066236446381ef1ebe00e446b88db00520f4400a80e507e202546028b3f0b6a227405d831106c6214c5c985870c02395a0f7c0390c2e3852072c039001e0f4467a80a51da6416204acf5f001e227405d8e2d062241641bc836310a6019415182952a92161c7c3811d0c021cfca6a809501ca2ce403a8b8c81cb29445218a4b12ae242c07285f11699039663a91891665025659b8b8b00eb16d472b40398072263c01983d100ea) (ReplayFast.packedGroup 6 0x3048644ef38146017461794512471385635e805d0982028c70a92989d573aac5fd4e4381261c7c2ea88e310ae0e0c1bc8e429d573f446024e43a12241b2406c71f06fe297447282f90bb21edc041880c9c2b017440f80a304a935f61bc85dd018245bc95c92cd0625095696088170981024e40f80a300ba4a2c3be8d7d04aa1b543918edb27224e049d8925706f2497497c8c3f1b8e284c6638e151d565044317914f282e024a676d28b03de4be461f90611de6305212ac0a32a9a028c12a925683df308c0f78c2884ab028c40f8e4304aa461c6768857104617742ec8f6499db095402e80a31c8633b44784f6580921df4a4981e71ff23d9410680670a523ce42fa4f658afe0c42676d187108a0c4403e80bb0c2a33b403c4e4384aa41b49c8860d289217f40528c5326a6461ca61848d00f135f602e889d117209442ea939106fe3b6c42b425581461df412a93911db641b430694490bfa04dc0528c5325ca0de41868e870bea124c246864f009201e46be800884ab028c92b82550146017445c881f27020eb494583791042504440b8c0b1822301ca6b90f714862f2451b85d90e46218c42b860111e20f147974e158c724e6a12ac0a300ba22e440f928b185e30846078c2718321b5c70a81d324ae0de4410922d245e1c8c48282551dc13856051881f00ba17a4410846f984e303c60c86d7184230bc9c0928b245a50442638a51148a27cc70386a927ea11ba629c0a324ad1c1e3838b2516be0d2c5be47ff96c60ffc5bc4573970a43f45c0418788e211a40c390da85cf0de462941ef97aa390c60d410182ca0a8418683e48147028c51f81012892211481941018ae6028e30b81ef014625e487c80ff8bba403a051c6172a1e028c0f78b630bfa04c47b2932c8147185c0f780a316e203fc2ee8583206602fc7b2881b181103fe70a88d901462ff402e8c23113a185ca8781ef007203fc87585af0b9217645ef8f950c7219ec4f18cc710461ffa051c039014607bc5b9926d0c2e04042ee8583206602fc7b2410183de385442280ff8c2e508a051ce15108a3e3470a88d9113a185ca8781ef007201742c190330bfa04c409c8137201607047b2881f1f06028c41180ff10420b9c2fa862f27362914703881b247903fe40d94d2814740cc0f786170bfa402c07f81011c2a236409b950f02620704411882101453e0e01c8b6d1f0a2d044108f8324ed3e360f7861700ba2de47c685830bfa04c47b292189f1b211470a4f8385ce208c0754f65893233a48ad4e158c2e54ac2ee8e15225d3b1e33d8e4f1bd937ee8aa8eb30ef64522165c8d90a2908a616582289b331e4c7634d4f8d7a2d8c5a08b791fb22fbe1ff8c9a97734e1460c4283850630621a7c34f16525504591434f97720d3c1a58b4697732d8c1aa8b4091af473c34b4707a86650ac5b1466b8c663b5a18ec4ff229900e6411803883eb129c9a4403999ce07d438f8f8d0e3a012c383882121de0c747c788d70cd62074912864300712c1e5a6864316b91c1e38388d723251c1e5dc81f50e0e48545dc94dd03ea2ee438f8f8303ea1c745dc8b0710422fbc5918cd99fbe2d9a5f7c81b177307d438e87070e3e3e345a88bc9180e2e1c59988211fbe2f6a335cbdb1036464c5b3431d904207d438e8f8d2a7a19ac0fa87070e3e3e3418e8b51173e2f6c5c38bb52862301a18ed3a703ea1c1c7c6929729ba235c7c681f50e3e1c1c38e804b1f1e0c742ee866b1772129c6d88f82807300e45b44bb99906291c4ff898713fa24b42538e250b4228840638621036e37ec68f8dd503ee489440d8d2711112c1e40d8b64863b07d438f87070e3a3e3446b8b07103a133c33581f719b22fbc18e8bb9148a260480e85b127492ee646b8da111122ee43c4912b1bf50c76812831c99b33684310940f20b52c1e2d78f8d0baa19ac01494dd00522c1c40d8f648cd7235c3358da097df07dc5cc8bd9165a51745b38baf170236646b4442b97562cfc66c8bc0863b2d045b38b5f16c237f4591429d881231e2040c08100fe1f3a0fac1f5053a347c46b8bef10e2353c1ef918521121d7c7c6881d103e208c41081f72116161c2ec85d50bba133c88f8bb9148a260418e842a83eb0a7446b8bef10e2353c8c287771f1a208c40f85870bb2162c42685dd0092446c00981f4815302a403c5025903600a27b2cb6716d63d945b1948f16450c7618e881b16ce2d8c6d98b2297df0a743bb8eb2977320744108f5f1046207c4448bb90f3a2edc8168bfb1c4e2fb25dccb8b17722ff47138bee895f102496d429d91ae21b431488d710da21bc0b4806719d6334c8ac829d0c4212ba7fecbdd0c862fb27ead07b17d512be46b88070f12208c40e81f71042207c7c6945f1f1e3d7c2ec8857066653f44448a45149626044858fd510060c74257881b16462d8c5498b669fab4a5c2158c771682206c5a84fa190362e1a7c7c8d721153e363b7871111ae10ca1b5c36b10d93e2616682bf100d391e2728e470d6931d64578c74804b0f4453783a9014a05640124f859026206c5ba8c7507fe52ea7c1c81b16813dd638994cc96ab2d543a78b5095cf149c02c8ae6943f18849e148f987ea0fdc1d891b687230b8c0d2878b11f23f5450a8a1f1406242c39c83912311055e3b2815720053da63c68ebe99af069419f8cd69e43398400540b38166)) (q (ReplayFast.packedGroup 6 0x182c38c881d1f7a23c442b94fd1f8f45fc7e385e1148a358c54f944d0b7239a2807cc27185e30645fa8bd3167a2f947e8c5b91cd9182e38c860a9f8f190c2ca44eb90fe13ac96b486b904621aa7e1cc1917ea4f5c5e98c8517c93e360198b389f071d9440e809525c121ae30e875d0ece407c1de8b7d103a025428d87650e8a21aa5bec8e70c4617540dc906890d7490445c8b7d184e30bc60c8bf527ae2f4c4358c0296fb22e492091fb10322dcc5b48fd916ca2dac435c63310d50ef63b2881d0eba02541de8e9f10323a621dec2510a320ef47c18fc7176e2d8c5a38b7d066e326a7c1d4e529be20646a78b6e9d3f54846174e998ffe2d7a746cc03177e069459e4445888a2efa72bc5b51cad39a640c8b6499532d6c569cbe5167a3f7c5e94a9fa1fe4da42cd8d3101a62caa510c62315850bfe5698b29168e0d0c5be4095903a025213dc1e503a10256411809482cf190c5c083ff175d02de3718e90812b1d9c0b38e87203e02541d2815d1e1502560b382ff0ece3a1c13d8821203e02545108279087a064405b8079272e1ac4356847d0c16130a510c2ff0ece059c7438f870e8509ee13d81e51daa4a4c0c642ff8c4a407a0b3d01f05fe01640b392df06221ac44268ac685ff407c3b382ff20be1ac44ea460f985e2ea45c88be516b637f459e42ffa8a2208c410901f06660dec1ba884d10961e0417f428398325164705828285ff1d943ae8251213a07dc7de953905fe29144c091251442269487b860b2749146e80f8a9f0a36186410680c30d6243942c3451b8a3620b43078a9f0a3620bc3b2805d203e1d746548c27185e306474f8d429953183c54f851b105e1d7480f88111d31146e54f805d0eca1d7430788b90a36407c3a28ca91d1a20447344e9f892e0832734c05d182e30946168ba718022e3c3c98c5f148e3a2410684971cd22f4274cc05d182e30946168c0117c6083424b90f717a13a36654805d153e1d943ae860f1172146c2f4901f02861d9c4158e8d102230945688c2d150a2c545d38c01171e48845f184091e5629145218a491ac6253c730820d0186125c3588bd125a6156481e8553177a19ec1da819d024d3a3693a849720a932a63b28b910eca146c5d48c2b0c1e300c02e8c2f0eba309c54f88b90ed2407c3a28ff9041a030c35884970b0e2f4c6548c990dee15645df8ebf06824f5c4208c191446331c6bc8e3990562f9254fc7652462207c3b292270eca1d749d587650c1e1da480f8a9f00ba3fe405f82e71f8617742e58bd1185630b460b8c0121ee2f8a6e8c5af1e5d350e3c98d4318052a7e3b48ff900ba1d943ae860f246240a44108a9f185e300c60c93d71a872f945e98dd11d192a7e54f87690a363fe4814805d0eca1d7430788b90e8a36246a191fa9b132eac5cb8b9d21ee2e626a1c7932052350c5238e8910324d347348b649a8721fc62f862f204e208c2b9460f983a1d9491887690c1e407c10680c30d6238e418a412f825e01e262ac079025e17f260ecc1d0ed21d9c3e3906c983b1da46c448c798aa2de228dd01f02621da4946443b8da620c21dcc58129e63fe20c2c5db1bd1039e1ed807b10dd02ce0608e9506e6464473d8eb2806702cc5b994b90bba00cc5f882e700ba207c051861718ca3cf2019c0b316e6208c5c6818517760cd4073881f0bba0ee428d8bff087630a44108be10c8600cc7c68b571aaa52e2019c5dd113a09443108e990b0e189c019886c8a370ee40598b7310462e340c28bbb0bba3e0c5e7881f182a146c7fb8e9e8a37358c5228e2718523f44a4043b99cf206145dd80e701662dcc4118b8d0bba3e0c40f88770772227452b82510c423a6428d871920b602fc4368c650755146e36a8c1516ae1ca46e48f9318390ee65dd8b8d10ee2dcc19a882117c2190c7c68b570e3249b20c2c0b316e60614a5c42e7817e18642c3427790420e0413b4185903a30a41c080e701662dcc2ee8f83179e207c60a88db10423dbc833885717c230745f886d5094e13442d8881b17fe294c60540e78bba3e0c5e7881f182a0614a2d83b9184e25e45f880e7103a236c4108f6f18522f8460e8583094e134431085b117fd039e2ee83b9184e25e45f880b316e6208c5c6818516ae0cdc7c1804b1a86207c07382e7017e146c42b872919d237ec35c810110dd146e44e88d9118e2ffc61486331f19039e0c28b5701662dcc4118b8d1f062f3c40f8c1501ce260c6418db124523a7a073cbbb171a2d5c19b8c150406340c073449b875a110a1dcc0b3251109de0dd94a1218a09da173d129220106160598b730bba160c563926d0e3253d48d986b28167177406085891f06208c07580b301820dec2ee8dbb216e0b9c0f38079091a2a3403340b38bba003c0088d43016645bc0f58523093503ae060837b0096146c075882121de126485b9415062503ae1dc837b0bba38f40c28d4323ca03aa7e8c8c729713ed6060930695772aec88d873a9f2b09848c74f838c3a48dc7c14f8f9486220a7c6cc29182a2e347a085e11f0b382c63b4f83984e310c7c18b7298871794621837b0bca318a7c1c61d24d931ce7b283d318e63acc4364f6590e218ac7da49ab817e16324acc5dd0146185c81980bf088509a64d389ab12b2247c02b82690c6a4052779cff90b06161c2fe84930f8d133e02e8ef30096133c28d85dd25ca) (ReplayFast.packedGroup 6 0x1e4c2888b9d14c22e546fc8aa9104620845bd8b9924d62c2a554cba110460ba49544a61973e0f742a892488eab236431085d521cd154646c8db68a232eac5d0905717522e943c98b9f0dae18cc456887f148a291c7038e890a22236c7b78ba30e8e371c5cb85d91046522c8af4511975618cc5d08ba50f2622b443f8a4513022e542888b2710422e64549882316f514465cf8ba51742415c5d48bab0c661e4c456887f148a381c5238e89149239842a88607172a1b5c3a98d6314c22bb45548511168a4aa4a1a82e327c6412441787550fc22e647aa891714be52cca564551972a2e845d587930dae22b43a98a6115da2aa433b8673034a068c0ce8551164e173c28887dd168a1d549f18f549ccb39943888e6d8bba4142732cba51742207430e88211aa93626a228d6c9aab2eac4568b970cde2e646c485b1175239b405d8b9a989700e4a7c48f191e2207428848f191e220745d548f185d20e0c43b85dd11e114465ca8bab1bf20ba45ce8f4517362e8401c84eb148a358c288882117323fdc30e8b968a232e845ca8bab1bf23d145cd82e9173a00e42758a451c0e2e943c98b9f1cca34cc24e81f910420ba41c18ba10a2201142f2872309e6550c04182fc85d32e547a28b9b174254245d2881d175637e43c98c4b1752208c46c8d551c9620841748719148a381c2884c4b90b254246258ba9174a20745d590570f2618744108b9717321b846424f459afa3d14820c5dd2053185c79748f1975223c4a35905697df0d245f744eb8c6613aa255c4ab19a9409e310886c9f8f05946324f95902220545d4887d16c13d363ee87df0dee156a760c4031d813cf63cd8401110137e62208f4d1bf222bc01c8ba49ceb2dd45c78e7517793c7e80f8a309dff171c6f44ec780f6426247dc8ff11f6248c8fc90729d6b416c31080bf19a233a453c82ed01693a069c192309bb71d243c686331bb6371a25dc4bb19fd38f66018559184d38b63748e2c929b4f7ca3948c586aa25323f2c8c50fc914f62d8853c9beb2314a5b4671918a19c26dec6391d01276e46289da939b22bc4e64d9980723e526a1c8770bc12a7e2c78a9e9a7b16d47634ce1915e3662458c8b11d69335e4628cd6900754244014ca780ba4c6a476c05d1e791d2e7e6874a91af0c6477f47218dce1c821b4c8b119c107662de8368829f18840ec41419066053a05dcdf5014501e605d8078825b04b403c4129825201e2099c13300f102d605a8078827304e403c40a5814a01e204cc09900f100460088140801f003c0a044b996b634f45e9436786aa434210bcb3d16b646b45e941158eca0d9c5df875d006630ac10b8115184e306436f851b097216bc2e585c5167a300c1ac88411446331c3b3c827044112e608a83670066146c80f87670eca1d743a28ac7092e209c5e98c2b042e309c60c86df27ae23b425c8c0304421f2e7228dc68973188c85e815f11ad0d9e08a87650066407c1b385c50f0248c21b3c1150eba1d940198227184e306480f87670e8a12e46018c2b0dbe1f2c563847f092e2f4c2ac8dc70b7a285c7338d0909b621041b3803b24620ccc0da8e3c8f97300c61586df0b5e172c2e3836717a6419451544b98eba1d9441393d6844f209c8e441158eca00cc61584b9022a1d743b28217203e1d9c3118815231a4664785411589721d945f280331856045459e85bb1832407c1138b91068e034c3e58ca717a5089e3b2875d184e306428d8bf500662f943b3901f022a089c5118cc715f620a46174ca78c4625ca113cbe518562cf42dd86df1fe24ebc1138bbe89731d945f280331856045459e851b0eba309c60c86df241e300c4638ca7177e12e47f84ca78eca146c4638c030eba00cc9078be51856045459e85bb184e306480f876706ce12e65118cc71ac2088478f84a990522e421b3cc2b0dbe4ebc113d2310186313208ac7650eba309c0198c2b18321b7c28d8bf5203e36f49078c03118e4ba41b38d43036a04544209231068a12e208acbe518322c645448a231ac2001c6538a5f268212a40638c87145a3984515896b0dbe02fc2ed8497044e444408a858d16b600ec19986010c2209043ea86729a870d9c3b28033185636f4974851b118e1d749078c2718321b7c80f8bbf068221045118d612682176c31d43678eca2e446de80330eba1d941b38745203e146c9078c031052309c6158c190dbe4f5c1108a4724623a2405f8a552ab90d9e3b28033185636f4974875d241e2f9428d8bf51832309c80f81b506ce02fc4148c2f27ae2c2c6a180c70bb604526dec76915c6407a5bec829239112e625c8b5a9523358475e4a8797e22fd44508bf6918f2fd4601863117c908868258a9080672084435860b0e3202543b4901f0eca1d7411080330bba02fc1c1881d2352215c4788dbd103230bc6a18c18844321ac3058719012a146c3b4901f0ece1d943ae822116fa188c2ea8a210b0e0244411881d02ca2a1c128900f1f8e231a110c823044139a67348bd2a04b20645fa4221844216bc435860b0a361d943ae881d117240945ff8be917f62f1c5ec8e6d180940963ae87650a3621ac305881d1172403c11085af012a40945ebcbf117ee2fb45e290f717ad409640c8b7316f22dbc5b28e6d16cd0886435860b012a146c3b2875d044236f440e88b91032403a110c75d0eca146c04a822110d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x309c3c58c209bcf4f5c60c4b89971a2e2c7188b8898ff04dc63f46458c8a4c226dcc5b91ab9362e6c58cec9aab0c4c0f68cef0621353e4088813102a2efc5da8cb516c5192631886390c91191642c881d04a119063208645124527e64fc8afa89d7125c38b85d909d533de8b78cd9905e30e265dc4a70b723d423b0c4a7175908469f791fd0ec218542fe8211027132d665a8bdf9d660f845ef4cb59896317667480c307c6450a625cc4b17de4cc2625c58b17df12649f34bdf9d6607b418a8eb303da18ac67485810d7122464158890974733a443a4b998df23fec3b78b72972f20945bc4b95903e2d045af8b6f0406011c5918b6329be2e5c5b686dd172a20744108b791d322d9c0698fcd064e2dac4c18c830d8e1b1424e845f1fb12e565af8b4116de2e545914b9796de2c8c30e8b9596ca3f7c4108b6696ab2d8c43b8b73115e2d525bdcc0f1142302a5aacb6316de2d7ca6f8d4e966f09442f08a4513020c9419183ff29da3d1a45ec819117928f60338e490d2614742c14a3b902e48d245dc3b5147628f44c0890b25fe22ec22582e3168631e459048bd96be2d945918cd91681203e60483bf1815000e0018cf68ea3379c32dce452231130660384c1179230445bd8bf884ab238c2ea8856849f2164408954f117a2164408954f10422164408954f0ea2207412788e3172e09549bc8f1b101e2e52127c8591022553c3a8865b1732207478d80ed04aa4de45d187451042093c5ca8b97101f208c7e68f32849f1c742b785df101e215c12781bc8cb7216432d9252937f0d8485b465b8cb62fba42dc0630ada148c0c448039db64e4232dc25526f2196c42c84a710463ccc42d8f1300ba3c6c9ca89bf148a381c6d88b551c862e5c7e68e15166e47a440149bf84aa4de442c805d1e3622946f18883137e2e5a42dc85910463ccc32d885b16aa3f7c45ecb37102e200a42dc85b172e21644118f330cb6129c3a89509166e3af46b18a4517be09549bc9395114a298a42dc85910463ccc32d84a704aa4de42d888bd10b6001c6b18a451ad22f7e40e8f1a90b718e4318908284ab432c42c88112a9e1d441ba8255173220162ec911c84ab1d4442c88112a9e20845ca84c718262cdc2dc88591022553c402885b17462f7c6b18a45103a3c6c12a887e9827208c736871f01d52f7e42c88112a9e20845ca88051a62196a402c8591022553c5ef8805172d2f7e42c88112a9e2f7c78d863917df20845ca4bdf90b2204440e954e900b205c402474f91d20be42b78cb48cb72e8c3a744258cb610925d2cd091cd52e8e42c8811103e553a5d0ce4310191986330865d00111d3e603874f18252e7601c9256968b32bc5264a678f122c2a402c81f10b2200c3a885d514ba011c5aa88231e662cdc60388e50e8a20845ca8fdf17321c742b7845f2906151c402480390662164aa7880306f6432a401c8592a9e1d4442c85dd103e208c40e8f1b1006238ca84851110ae1b549db480390422e543a8881f103a130442c8f1b1046301c2ee8b971146293452289811c0e299c52e8803272a359c5cc4a6790b23ccc6038751168a2d54a608203223a340c5da42f191d21ed453382f0884b10948de42f18f6a13d41788806972f2e5c5fc4b45968a494a5cbc74f17f92e565ef874f17b52d165cb8b95168a4a2ca3e882301d52e5e8658b9697332f343a78bc8972f495c5ad8b95168a4a2c9648f33068a553ca3e80ea972b2e5c5ad8b95177d2e5e5aa8817176a2e561ab833d2a9e208c7994b7ba0c22f6a5a2cb451e662e5459b8b7b16a92e565a28f3316b62cf45bdc35b1046553a5a2cb4516b60d0c59e4b4596aa0d0c59bcb370e9e2cca32cc65911352c9e0f0831491e31c1417747a58f4a32ea468c6470806220a1bec1bb11d20df2467c6b5146207b40f28a2085d3207c41182e889ef1c5c69d44eb89ee13cc29f836fa84a34ea174c2e9168a2dec2758ba111a20dba275cba105d22d145bd88f1174a2d8440e8bab12a62e542758b2706de18745cb8fdf119d13ae174836f0bba399430e84eb1739254e3c988af17dd23c65d18b6106de2e841748b4516f62346410861d17322e5c075953285d30ba4467c82117310ba641182e906f22d841c18b2706fe2e545d08b7b17462e9440e8bab03ee22bc3c98db885d3208c1b78ba10c3a2e5c4a9889d10422e6417488cf11ca238c5d581f71ace2e72174c36f10422e644a9889d0c3a2e5c5d0882316f62e944788b9d11a2239c1748bab164e1e4c7258d35148923c61b7861d10462dec40e858f174a2e845d58d55172a23c47e68b2692a70dbc30e8b9710462dec38c8ba110ae208440e94510b5e17542ee8b9917562e745938049094e3f344a98b9503f235545078ba4974700e49b74b9b8c0a2aa63188e551fed0dbe40e836e94c33d9462e8e048a23175452e947d09d7012c13b436f973e312c5d58ba520ae2ea41b78b9b17421e4c4118a3f11b22e7405d8b9517422dec9548f4510423fcc593436f9742415c5d48bab174a1e4c5cf86d70a2216bc1b78b9d0c6613ac456887f11b6208c7b78a45148e2e8c7038e890e8e457c6e3948b172d13ae5d59057175214442d7836f173a2e546fc8ba109d629146b18ba50f26208c4108b7b25522e644788d4d164d0dbe31088d920b6160c438886d02ca0a941b7451197562e8482b8ba9174a) (q (ReplayFast.packedGroup 6 0x1bf402a805305ca316448f8d4900e205f4207824112ba270c4d88963038a1b04297801d041e120414e848488171bf44208a2b12d600f420683f908163ffc172895d081e09040e28813003905460a6815101f91fae88c8c5f16ce20bc5af47cf816a16223e2c05d1b12028c93d4747a47e4dc2386c2a102ca019a349c7b11e85059e43f8167110110069f187a708023ae232dd4111faa190c88945a78bbe12d228fce17188113ce59c8bbb171a36cc5f0416782ce3c2218bc6e3148a291c7038e8923ee249c4b840378e2e23646c88036837b0c5c30e8c112446207c41081bd24b913be06090b70b12124c743426186f620040608d5f216d06f618b85d91046098460d81bd0072005452b8017075a3daa215cb3f17ce2e4c5e08c051ebe1d2c2158015185d0db628f84ee84c30dd418b85d9223a04fc130925c862f0c5c59f8bd510422d7440f8c1b0dd2208c1b643bd8f561cfa19bd15d01690c5e18b882301d6117a18bc1bd10462e4c0758b7916ba0cdc4108c0517aa2f9c2d88c29027e1bec2ac84f3103e306c10184a7103630441de83170d7235b423f8f5f207d0c5e5ae8bc105c61bec0e98a8b04761cf44b48789142e0c5a2b1c5870b0602fc2a3cc6522ad13ce09f882301d6462c970447b88f644e2262c0c11aa911ee01c8a56850730146148a571a8d06f65ae81bd17aa207c60d86e90506208c0758b3f10420db222fc03925c10a0e5bc8003185200e48504003904606f45ea82831822207c60d88210fa204fc0018c2f16ba1bec1b68b3f01d647ea214c5d51a52288453c436d97ce16e45f38b9301a6129ca16400391b2000a141c7d1027e205c61788d91d86488a0dec283037a236492e41bd850606f438e813f06da2de4761925c85d7177c79182eb078a3fac16783a90e1a44cc004860d1d510db61419218837b177c01b84b5037a2de2141c5df0e2e0a0ca44906f006d0a0e40f88e3027e3e0c27b41bd8602206461788d920d1043e180881926e100de01b90270bbe208c40f8037021e158c2b4885700fe20740de861d272241b4306848b05064df423d878106120c2c03c806728924e241148ee48507208c09f943729fa3a1c63f8613001106f62ef8823103e00dc08785630ad2215c03f881d037a04fca1b94fd1d0e0db20dec07f103a09442ef88211046207c42b8333037a3e347a08b8d16ae30545f88be101a6298c101930a837b01fc01b81bd103a01fc1288823103e043c2a6828317622d345f68f0905c61b8c747428380fe20741288821103e043c2a68283177e2d6c60c8be505c61b8c072428380fe177c4108823103e215c199881916aa0dec141436d8c263902141c07f103a1874a0894a329ee190c0698b36837b1e2439d905481cb196c3f0403780fe00dc2ef944f0c3a495c1d580e5151a319201bc10f0ad215342ef8857066601fc40e8037103e0e14411882105b2187405bc7450efa1e1ca088299054a02dc7c38a96816f541ca51825105d250dc141829d271e260c40b8e892762301c05b8b50812b0e8c2148427001100de02c8047021e158c2b485df10ae0ccc03f881f070a208c410809509e6131401b94f510d6386c66d4037802601643008745103a00dc03382991eae1884128877d28222a5c7c382e9286e0a0c9c788bb1d91025640f8059103a06f43e2809501ca54d44c441bd8b3a18743be8a971311043e2ef885700fe207408786930d36546440f8821037a513c31088230a8e1462087c5df10ae117c02390b1021e1a741b6881f0c4201fc40e85df0a32215c2a3d4fd08f720645aa445f8bbe3d6c2ef881f104245b2084c0650a4e53aa03fc7470bbe1c7447188570ade01fc2c48109215101fe471871d1042207c3a385df10ae15bc40e847b08be0424087906d23521a6c2a3808300fe19b22a3d1c10a8650bc3e787eb0b4d11ee23d80830a8e47023a3c56f11c61c742ef8047103e20840de41ef90ee0c645b18b6f16ce2da474c8b41114a3e14531413f827e497409f8c1103de488a1d5c62111b21d549599567075507be0f7859d8c422364959862707f613ae2928cea827f07bc2758ea7104607bc2ea84eb11b22de4a4087190596207c3aa813e89d730bc8fd859d03de175440f882328a229e44fa83d703da48020f7c4eb117230bc60281ef0c3a48e20f7cc23103e30a43a481ef1be113ae6028c291cca028c40f8c1b09d61d1c5ae813b10422f545f38f5f0dc2363a3a3cc1b014630146148e650dc620845f38f5f0e8e363c5ea4747984639943a388db070218746cc92248e8f30a45e08a570e8e187460847478e8e3f3ca5a44eb903e306c2758df190422f9a275ce651852028c59f8df1008e2d745fb8c050b1e3ca43188bd50bb213ac5bc801520f6208c1ed861d002d41ee6028823085537c609d882117aa2f9c7af8df089d713ac90c507381a2033462d506f896a2de2834d489244910ae59f85b50855419e40c8be4a0cb1514369505987e6335a03ac63100e9415e063811d01513dfe7bf83689d833b0465785309ccb399482ac81f25f12ffe7c68bf117fe2f845b98b8d28fe3532822c5dd2a7e02d40894ff39d66016414f81869ccb207473249a1a3a226827a2cc0718121e2c6054e659852207c7324f3381a63c6e2dc88509e272d6c73cc81716a1395697c8e55103a39966ce8c1a9cab4be473c4df99832) (ReplayFast.packedGroup 6 0x5060a0881f162a2094416882b163a2ba457c8c1b068a11748f68b0088bb022c04785b30c7219ec4f38d0908ba10aa0a0cb3f1622013c036805100d60134034854714fe1be4415814115f12fde45988c1117e2fdc58c41419d061d14588808d104a47b458e8b01028218e47704c1b913a227c6f58b18817b02f4572881f0f292fde5788a5316012e8e027805100d201ac036804d17751ed64528b36817b02f459f4425915e2cda05ec42b084a02f444e8c0515e20f6c4098b0501862f7c5d140bd8f6a10945fb804f00da0144035804d00d202f44eb4919875a0f6ca3c8af08f6b0ccc1ab830f07b62bc205ec0ab0112022c22e8a2b145a35ec4a180fd15ba02f467486b90d6a11fc36a870320f911764208e6b0df22bd46618b10884b2fdc60d8add06b610944088b1921e60c5457883ad07c20f8ca3c899d1a12204c4208e6b160a1b5448c8af4884b3014578842521e62c62212cc0515e22274027806d00a201ac0268069113e22cc45a8b1d16222c0421287b525a6117477b86ff13ad306e5fb8c1b15e20d5c602881116320c541d69479133a342440988411cd62c1436a8af528c605d2602c8b7180a2c6260dc37306252fde419804f00da0144035804d00d22fdc3808af510222c644eb8a390e0602f465289188e03170c3804c05918623045808d5716212fde2d7881116320c541f0881319de2c12559d1990c3e2aca561c5bd0b8216cc57a8ac315b92f9e23f907c97ab034c07d45478a8e2c6440f8bc190222c5213cc3a304f23b549f08139026e544400485250f7d2eee40b94ee9757206458c4b939632226640c8ae48a8f226458285470eca2e4ca348bdf131d2e4e11685471132542c5824b3f903e2c52561d41315f12a465808a8d8b6228fe4108af89443206c57249f5904a2c724ebc81329dd25ee2dd87008a8f013c028806900d601b4026854712e353bc44cc81f1087204c58a470181822b722a3c6d50e021bfc3818b1515ea20b44158ae915f20d142db8b11162a0234044808f0a8e28ac744896b1af63f2c26d81d308fe209480186b9239234fa3cac81516291a7e40a8ae48a8f39ac44e88b31f262c62215c81116310fee06f80a8859b0dc46a541bd8a36102c69d413f8ba6344209dc13b037a10ac09f82cd0a8e210c1fd860b8d661ad424c81df03d228840334547827617540de89f510ae1c641fdcc11244610ac09d813f059a0fec92e442b827617540de88e30e3e27d442b42cd82760b3434f842b16f2497446c8621212d10ae40d82cd98220b3409f881f00650b360de8719027627d412a428383be07a4561413b903e10ac09f8c29059a30140de8c1b10422f9c09d8c110e3200cca4d860b0d6a1acc5bc8bd503be07a423f84910932520437080671d0a227405c8d7b0b0e27a44b88eb3184504ee4108c1b085604fc61482cd037a08b436b92990276462c5ea828313ae25e42fa85fd1e5e3c9c0988c910a8e04e2141cbe7094e30a460285590b622f0456c8b1d17ee3d7c1418ff719aa06740d289cf0f2e1e54800442b837a0b3401c8c2f085647ec267c383018242dc8b78d7d08bf16245469084885722640de82cd14ba2f0401c8c2f180a2cfc22f83791042208c2158be71726133ca1f8ef312f62eaa44cc899147e22645488039037a0b3461783830b0e1624291862d151a20641888b78952300e46178a3f018247ea51fc039185e47ec215c1bd059a297441088230855226616689d71e5e275c1668587037a00e4617881916f2030ca988211278222647a145c998e628fa166c81f0bb2177402481bd0b920dfc54882f9141e203416687b69523172409f918b037a0dfc5488b7929324972548cc5b0b9317742e48b7910462a42141cc0517ee3d7c7fb8e4f050517262e48039027e211453045c9980a177459f8bc1034a11ec60d85d917aa36342d78c2f17362fdc4eb85c910462e4c69a89e70bea18bc14145c9985e06f438f85c9288648e22e4c1bd0bb217741bc8c050b5e36345ea847b167e2f040d28c1b17362fdc4eb85c91726133ca1f8bab0bea08447928d049523306c59f8b930b5e30142e485d91b1a2f5454889e317762f040d28819185e00e4141862f1bc23d7a62dc13f23164282611cc0517ee3d248744bbb903230bc01c918b027d2a462538a9095c71dfc3b98ae2962f1ba458b47b98eba35b227ac7450d69008698a87b9004206cc27a4b5d95a22a1462d43398672398a59cc8a1166f207458e4b17894e1e748574a5780ba2ae24ebc05d12e2275a4fac1bd06f253f24ebcc110c2e4a624b8c05d12e227d44eb8617185d27d602e82ef13ea06f24ebca5700ba275c58b813f1ff2146c0f48d6c962f01746e749d780ba21644eb4a5790b20174921805d14ae06f24b8c81f0c2e25c252bcff90c322c5a4fac71905dd275e0de9242931316042bd8d5492e3017492149638dfe0bba462c13718f522ee65c80cd129920061368ca682db21641ed9263088605b21b6c5c723ca40e42c48ac7008e01e403384b306d914be01a80a88903403470f440d8d6653d43c1440b8e060bba15dcbdf230105f60618ce882eb125c5ef81518b16030c6748cf310e90156517890b1a120b6c4eb83f50f22099415d40538dfa2104517890b1446331c515896b007a250c0a8890900aa014c2058881110605d446282af144631a4515896b007a))) (q (q (ReplayFast.packedGroup 6 0x32245738870847308e434f4591917e22d44548b1116322c743b78cb689ab022c047867d0cea22a43189108847308e401b8ae110263ed40f58b0486a718c431c9108847300dc570806d00d601a4028804d009e20bc11c89d7069b0d7ca4b423995ba20b457a823902ae00dc570808900da01ac034805101160134027878f0dca4bd44dd894501fa204c0558a55160908e611c8add0b76135211cc03715c220bc57c85b3017a2c020abc15716020d4c578834115d208e42d984d4847308e4588835315e20d345728333006e2b844098b050e2a3d2a11cc35315e20d0457484d50b220d4c578834d15ca0d0457481571602230c199803715c2022c04786390cf627a411c86f70dd62bd4a4b8b048b230d4c578834115d220a458e435390220d4c58c42399d1208e21a9c333102a2b941ed830f006e2b84036806b00d20144026804f03d6275a11cc23920c50d462e08b0c82af00dc570815715ba0d4c1ac8ae515e22044409807d0c3e2c6458287791ac9055e0ab869e84731e4c4168b0882af00dc57080bd818236ec0f391a8806f00dc58a823906a20d141ab835b15ca2ba45788add0b222be405e85af0b6e16cc4bd8af516022acc4df40bd8b222be401b8b1504720d5c57881570116023c2ef8b01115218e433d89e91d1202f4421c81116221e566738b188bbf00dc58a823906b62b741a88ae5102221f458c45c187ba10aa05ec15700d201ac027806d009a014405e878f006e2c54373808d011e1e4c3f04591806e2c5411c8345105e2ba211cc037162a164411c842a8b23055c034806b009e01b40268051017a1e3c01b8b150dce02340448b11114e1e4c8318a17142625a47038d09198e0904420820315d24584361859109ab20bc57c423984722b9426a8d571601135611c8ae502ae01a4035804f00da013402880bd0f1e00dc58a86e7115213544b58a2b1026210458285af0b7a2f7c7f244d582ae00dc58a88a904722b94034806b009e01b40268051017a1e3c373808d011209047e5820303a62ba42648af109aa24641e8899915da331c1fc881306d232b45828afd0f722c3226ac06900d6013c036804d00a202f43c7808d011200dc58a86e70482080c5748fcb03a6055c454808b061e0c541b080ab15ba170468d884089930f6c9314157806e2c5434f8b1d02ae2c4426491e11631132601b8bc082af00dc58a842b006e2c54027805100d201ac036804d163a13240ab8e1d13ad132601b869f1629055e58e8037162a2c040ab8af10d3e233401b8b15117e01a4035804f00da013402880bd0f1e1b9c046808f1d2a0f6c561860110de500c3a28a6a82af00dc58a8b01117e01a4035804f00da013402880bd0f1e1b9c046808906ae08e457284c90482055c4b844c9806e2c541ab806900d6013c036804d00a202f43c786e7011e25ac4b4899f142e24644098e91160a1d145ef887282af2b9401b8b1506ae2c0445f885900d201ac027806d009a014405e878f0dce0234044808f04823f2c0fe81d309aa00744af8a0b02ae24644cf8e890fc2333c7484157960213545828037162a0d5c45f806900d6013c036804d00a202f43c786e7011e055c1878a7f06c21e2c56e84c90b8208c226ac037108508e63ca803784722c6401b8b010eaa08e458c80371602236405e85d52a562bf4034806b009e01b402680510f1e00e4588881d163a1e4c371808d011e2bc421280e5147d00de11c8b1900722c4401b84d5221100de01b8af5151a00dc57a806900d6013c036804d00a202f43c78239163200e458886e310422be468c92f4806f2cdc01b8b0104722c6401c8b1109ab22b4034806b009e01b40268051017a1e3c11c8b1900722c443c986e320c6285c7038e130a8d00de11c8b19045a00dc2ef8a3f103a2c7411c8b1911b202f4a958afd00d201ac027806d009a01443c794ef00722c443c986e3011a023c07288af15e20f742a88a20847308e440b861d160908e64108af904722c4459c806900d6013c036804d00a202f43c786e301162bd426a8b01113243dc5cd910889ab01a4035804f00da0134028878f094e0234044808f103a2c743c9906301ca285c57e8e67272211fc26a497184062ba244cca9115e908f63c980e48473226411c8af1045a208c574897115ea012c11e85af1522208413b8af90b722b7211ec06900d6013c036804d00a202f43c7823915e2208c574897115ea080c5d1806900d6013c036804d00a202f43c786e9011a0224047881d10422c7457c93fd162e26ec586896d1b4a074c11e49718116023c38e85a728fa208440e8b0115ba2be458e8639114634f211cc239067a151a11cc7b504724fac4118ae907fe2cda11cc7b500d201ac027806d009a014405e878f011a02244ce899912d2331c4b886dd160a207458e89f51046074c5748203047127d6034806b009e01b40268051017a1e3c6d28a7f104636b4574497192d201a4035804f00da013402880bd0f1e023404482410406151e4118ae88283233446f8b1d16221e348668e4520c502f6027805100d201ac036804d12e22cfc05e8bf71622145c4fa8bf71622227445588a9113e2bc45808b190c421dbc8e540bd93ea050457a86fd017a074c027806d00a201ac02680690a8e29fc22e8b110f1a418c50b89691f960d144168ae888bb204440a851716322b943b78bdf27cd) (ReplayFast.packedGroup 6 0x7e411c8ae902ae02340458273163a08ac1f8844f133a26048988d5915c909ce20e835115e200dc570871504e64264572422b91a63e2432c87b306fa08aa20ec0c5006e2b8438a88e905f234e4215876f19a6287a1a8c89d018a00dc5708715004208e457888ab116e2c7458c876f1f12350441282ed045509ce01081f904722ba413983ff279e2672062cb0106a20314578841d163a204440a8b1915ca1dbc5ef8dd4883b00840fc823915d2055c1398e5f1339031606288df08550316062842a8837171c31d437d83961ad2062c03715c21c543b7913f1b3e00dc57082f9018a517a1a8c03715c21c5444e88c3115222d45788b1d1632164417c876f26e6334c6eb42798c3e41e2139c23915d2055c046808b07fe113a118c5d71d6905065ef858b093233ac18a40c5806e2b8440a881315ca2c1438d8c488043008457680c5028209cc57a8231163a09e45788811102a204c58c8ae5160a23340ba427984722ba41f98a2109a908c60108aed018a05041398af5047220cc43b8231106109ce034806b009e01b402680510f1e08e4574803715c209cc57c8827163a10241be8b11102a2b9440888131632221c582427380d201ac027806d009a01443c786e504722ba4419803715c20224047858f094e20542db883109b22b9443b89b3221235847fb8ebd160202f456e414182822bc4602869e8283210c034806b009e01b4026805117ee275a062c825163a0314453845d162103164158af900422bb40628af50b6e0504511893b0b8105064128b1d04722ba44158af90b6e1bac5228d7916021024045808d02ae26742278af1110600dc5708089011e31a47bd829d0b2e2b7433a8a2b1af6136436a86f1160a22545298b92818b08e4574802115da209458e840910562be40ab80c515e24fac26a899d133226046638f7b0b2640aa062c02115da288401b8ae104722ba44128b1d081220ac57c86eb148a317c6bc87891602031458890cd06a1008601b8ae100420fc40a0827915e2106420d841d00122c7444f827315ea1454588837d161220ac38784b715f21b4c37587891d6d1456010814107e209e457888110f2909ce1f8827915e2107458e889f0832106c0048239106609cc57c88310dd6285c5228a6315fa14545888d9508551456046808f0dee1f8c86687450f7e2c32139c89f02ae0224036806b00d20144026808f009e20ac3c786e506fa21045888a2b144628b46bd8cc71cc21364656849d161a2bfc13985150caa159c2a54515913e2c047b8881119c618bc4578b1884f3055c28a93eb09aa267413c8af48a2b230c45b88c113e913560ab93eb133a1bac57c82318b8e282a0a0c5af02822c042de8a0b15e905062d7803715c2282c28a8af4804308c444c8021144205021bec08d011e1b7c3c98e8e804305041be889d00422c4445988c1163201cc5784021913e2c744138af9113a19f44f38021163242348448b010c021352010c89f163a00dc57088b7116a2bc458080c50e9e224c57380208cfb2274419803715c224fc48c881315ba2c1463e8deb24610df60a0803715c219f457c8813160a171c1be48afa7ba2bf233ec23902ae20cc046808b0b1e1bac418899d13ce21dc227910915e219f44b84899846205040ab808d011620944158b1d15f2117458888a714421bac4ce8a45089e298c8668af115fa2c349fd88af26c21cec3df80090f12231464583cb16311bae49f8d090b83246433a8adc88bb204c22e8b048283055c57a85c1160216f40a08af111864fac4ce82799a12210440986e50dee2c14584845d162105062e08b0115ea16f44088b1902ae0f2c1d28073113a237c4668b11163a1bac37b8b09028221045868a2304f2331c6718afc8dd7055c046808f0dca210451587931d1501ce1e5807315ce21ba2e0caf50b821bac44c88b71182274244cc15727d62674684881110822c6437b899e8b8300dc57085158b861452118c23915d220cc118889907fe2bc451f8af50b7a170c5808add0b823a0251fc231144316bc505c03715c201b4035806900a20134027837d13ad226601b8ae1163a209c57c85b30b762c0428acadd017a1a7a1bec71b1bd108c611c8ae9046224ec4a18d6106fa2b7444c8b1d2212209c57c8d4d10262c0458288111632232c28a489984722ba4036806b00d20144026804f07fe2bc444c89d6913f22a444f88a713eb2c044e8cb19133f42345884899806e2264570423184722ba401b8ae104620df456e891915f2209c58e881307fe2c1457888999d961a7a1beca2d00da01ac0348051009a013c33a837d113119d6036806b00d20144026804f0cea275a44cca2d006e2b844098b050cea2fdc5888d590d3d19d60ab803715c2210440a86d513a22b92118c06d00d601a4028804d009e242444c8b1d104e209457c878f12322b74118867492e32c043188f708ceb00dc5708813160a19d40f5869e84631d140ab808d011e25c44098b0512f62c4436f82310fc525ee3b7842a92e301b4035806900a20134027837d93ae00dc5708bf716221dbc58c88b5116e2c041be8af0923308e457481570112022c5ea48af8ed610aa44cce610116023c44c8b01115219eca01862f0c6618042fa8afc913308e457483ff0dd72bc433ec5c1085519d601b8ae10d6a1ae436a871b17cd177e2eb91a9017e29e22e0c8e10796)) (q (ReplayFast.packedGroup 6 0x494a07ac06901e9055e001882d158901ae034806b15a1054646680e6811700b4018859f14be18e452b8ad880d3000c40f8ac4800701a40458003156a00ac0188ad1102220544098ad515422b045ef817523d62ac454c86e50b864f7c4fe890909ae11fc0a8408b80d22b440be808b11c2023a045cabd011606f45608157154201a45688003156a171c7f18bdf011d022e11c821100d22b4455885bd1ee6022c4d9423980d22b440be8acd11be023a115c371198a1c540f583d9192508460be8157154201a456886d50dbe1b9437386d9159a2ac454e8ac103d60dc466291990ee212520bec157154201a4568817d15aa204c56082110daa1b7c37286e7159a2ac454e876f03d63f9a108caad00d22b441088aa5068200bc01680311a461b1a108c003105e2ad20dec06910262b420bec0690111055e03480f5902a2b42045cc9d27bd01a600188211569000e0348ad9103a2b4404780030db22b043728ab10dbe2b340348ad9119237aa036cfe703d23aca034c00300d22ae4017802d0062190c2d089cf19063454564806d15a21b7c37286d9159a2ac4560875d1cf901b60188069157200b432185a1139e320c0368acd00722b5440b8069157200b401886430b42273c641806d159a00e456a802f1a2a2b2400186bd158200cc40c84f715422ac4a4d86e91539000e0348ab9005e00b4018800315a2022c85985a08117190c40e813a800741dc2db8ab100d616bc0018de880d301a4568808b157a16cc83b806915a2022c55e85b300ba2b64018802d0c72167c4098ac1005e273c6418d1515921b940de8ab0811f204456a408b80d22b440458ad5011e03d455885b720ed03d60348ad1209e01aa047c6df0db22b3429d8ac0811701a4044c81115a101a602e8ad900061af4017802b006201a42ea93910c1a11fc0448acd0f26022c54c808f0d9227f448480c515aa205c5608fe3156216e426b40c58baa2364a95408f8dae1b845608fe31561022e001802f2276208c7be8aa1154a2ab419a8ce08113183401c8ad5011244ec40c8aa08113208c5528255066641b4055858f005e00ac0168a9901124ccc558408991c6183483685d50ade428c754815f29060622034c05d15b2000c0178031157a18e403489cf13a6358c6418987148a3454564806d159a00e456a808911462a6469685b507e2022c4118aa48117017456c802f005a00c47778ca11542084417440898bba208c55290511bc62ab2036c02f00621b2a034c05d15b22af431c802d00621682001c06915a2000c560806d159a00e440b8ad480db00c401786d500062b0436389fd125a01b4550806915a200b40448abd103a2b6440b8ad51202028c0454089806200bc36a80030d8e27f4496890900da2a840348ad10d7a00b404490770b4216d43188a9915720deca05408d915a21fa001c06915a21b5401780310e221c5c5668003157a35bc044400380d22b443888acd0e321b54017802d0062207400187930d9227f449690d501172ae432185a081132ac42d88f7280db206c560406980d2205455040698daa00bc0168031216a01a4035c813158101a62dd8a990b6e2ac42d7849718a1014609780a8809f237c7b7404d936e2f9201bc6310b6a3bba00cc0210032410c0214021809e0134028806900d601b411e8b1902fa2bf401b802115ea413c5dd402182fa2bf40108b15018a00dc9c8847f20da02ac046822b15f201a4035804f00da0134028878f0112022c04784a70b72134c4dd894501ea034c2a3403780422c54062817d047a2c64884808d04562be40ab806900d6013c036804d00a21e3c01b8ae116020d4c2da8f7113c6331c52687890f262c44406827315e105f6046822b15f2055c0108b150116023c0be8b0106a634f42a3417d80422c5440e8b1d047200dc570817d162209541bc833682fb00840be8b148473008458a803715c21b5438f837c811b2b740108b15166e0d440108b150bba00dc570823d083a023458888e3099e0cda046c23d163201a4035804f00da013402880c50f1e008458a88170472023220ec35100422c542ee803715c20e0c42b944b0daa0df60468b1086a3008458a803715c22bf46be833795ca2eac11ec021162a08f457e80a30c2e17241a88add12b2177482088672066158c19b435184562be40108b15047a2bf405185c911b22c0405d8af1221209ce7e68546847b008458a8039162205f6034806b009e01b40268051018a1e3c0be8b1d011a1b5c11cc6e1160a187457a408d84562be40ab806900d6013c036804d00a203143c7808d011e08f2115c02110422c520abc021162a055c58c803916221094578817d163a22b43aa8b0082fb008440e8b1482af008458a81571602228c59b415780422c5401b8ae10f6a2bc459c8b110e3e0dfc12a40c5967e0086027805100d201ac036804d13ae00dc570817d0aea00dc5708af5102a2b940f580c5162201a4035804f00da013402882390f1e1b7c0be8bf70042055c84c86b9049611fc115892920f908e60be803715c230ec34f417d82fa1a7a115c03715c207ac380831282fb00dc570822b15e20dc40f58811062605f458c422b818a2c445fb802103f208e45748157011a022c1158aed07e62b6c752422b84561de4215422b806e2b840f581f3018633a421540c592f610741a88af1018a00dc57087150042) (ReplayFast.packedGroup 6 0x207409d82e90812208c410881f01064bcc140840703a23ef438381f91032161468940ff836209f47fc858b01fe160a13ecff904fa17f44108ff90122212442690810592162c05284811e7e17d2164c4990d62417a13ecd6d03ca08e4aad85fd092204bc51842399ba61aca108c1b11042146c1088ff9004e1202108c1b10a363bac6b641b19042207c108823904fa06c43d784c305921d8c24084350e824c14a22829724ae0c542c0847d00f10b2611c827d03622bfc15acff9201906c613e82391042500454b8ff9090217d439d95470362107a13ec211056a09f49c042b590420844a08427d842205f440e813b1042207c31c827d1832303c5e992c118424f342d886db1b06241418f8dcc84fb207409d8639103e08e4108817d104609f40c1823d22f229146b182b51afa495a15ac2f90b620ad416442f9975a3f3459542cb9c0e358c65d91e916650b2659a86db16650ad631c8fcd1ea21d845db427d903a207c41093ac847b1c7c52e8ba106fe0be473687b70092360211cc211103a208440f9411270208e40498d8b245908e6108881f103a4e044109411027630fc2d8817d047a08e42ee950701a609cca4e84091b7e129c6c242739042207c40e82731c6617d447684811e4e15142928c910b1611f40524273903a208440f82b5155d08f640e813b0c72207c0be88230c02185411e8d7905d217848bb93fa847b29145248d631cc2384460a8cbb1f1908e61088821103e20742c182b51575084640f80390146185c2e4884511da17f43b6809082fb208c0be8b91042208e405186170b9221147974239903a04ec411817d172200e45c682392a0a22b45c283dd14a62e1c2a894dc8473208c4108b81103a04ec5c18643042240b40be8b9100722e343c9881f1b9629147038239170a236411e8b7f094e1b848f48b891f262e1a11ec61d10462e1ca6e882302fa2e4411c859d170908e6411817d172200e44108b81103a04ec5c18643103e08446e58a451ac640b43378ff716fe08e47d08b5f104605f45c88039205a208400bc0170bb20f846758eb31a1d005e2ec80168473208c5c18821170205f45c88039103a04ec321881f0422372c5228d63205a3fdc30e8b7e8423208c0be8b91103a04ec01c8b8d04222274a8288ad0796189c5c24211904605f45c8801516be00e45c68821170240b440e813b10362e1c30e82cb16fe2e142b9933883df09f4033417d904605f49a741bd901a29741bf82f90f6217643db41b18026446a0bec82302fa2e3440f81bd171600cc9dd881f104606f45c5803302fa2e3430e8b7f0e2206c45c28821170240b440e813b1f3608440f794510326518406186190c4a53ac4228586842316c45c1873b1aba1e245a241ef904653920dec82303622e144108b810c3a2dfc816881d02761e7483086e916865144a7241b1904606c4a7240819046207c0408afe8363208c0be8b8d0baa1e049a781938e22063e3bf8a3082fb21644118821170240b440e813b1142528c30e8b7f21ee2e142ea881916be51443c080eb14f22c940f68fd117061834836939121aa35b466884b5054a0a640bac079289204a640e8823031a4a4c1d14119aa1251f403f41098dd2354a07ac8e30e220e140408821103a04242a1866d01e9042634681630212511c03340f591c61c441c2808110ae00e42a1869b00121fa416486b5103a04ec73480ed066620843c48e4905423d5c07a8b5b172230649e68ea281eb0ccc40c81ef154d02062f1804b11c6208401c881d0f1202040d8812901ea0ccc42581190d361fa45ce90231b49046641885e3009609dc0d8813b0c5e06540c9818f02262bbc0fb82e9111229144c08e0726d64e9408c886b28cd046694b91e926b103d60d888e30bc6046407a8856825306c447185e306f6513c08c80f58fde064c34d408f8b5e45bc55b408b84062d6a044ce49131a3942035ce49217901a661a8c25182e2d646168b8f0f26080c2048e3e805b0f149ce402b80560f5c927402b8bb603048ce84930b11000e0348ad10006023a006c0b9025205aa001c02b155a000c562806b005a0224741800d159a237c28b86ff19a6517c43a82f71d6500360168abd00d22b440018ac500d602247418ab10b7a00ac55688bf0dee20547b98aa113660f6c5ef8cc7200a4d8c65b8ac91572003456c4089805a2af4035802b155a000c56287450ede1d945668ac90112233456c878d02ea477c07a85af011632bc528417580d22b4445f8ab10b7a1bdc6e38a1d1ee5055e37b8dc681eb2ad40018ac50e063bfa044c06b00562ab4018c77919a600be3bd8eb310e100b6035802b14a62ab2015c06915a2023c0348ad102ae2a941a08637006201a45688157154a0d040018ac5005e00ac016898312d6204c5608089159a408466181d315621bf468e4089806201a45688157154a0d04017802b0df237ca018c08915aa2a740188a9900d22b440ab8aa50682000c562802f005600b440a8813064a2a845608985147207ac4a180f901560502018c06915a2023c0ba8ad900ba2ae407a8aa100d22b440ab8aa5068200bc016803110fa459c55e8ab51b3647ba0bac0f5154203040ab8aa500d22b44017802d07fe192c4c28981125a29140ba8abd1c4e2ae40448ad522ce40cc55a85af01150226034808882eb01a407a8aa101820ddc2eb887d1aaa)))) (q (q (q (ReplayFast.packedGroup 6 0x29405d913904a241b49c885d51c8651242fe807f026e060c2fa862f0c9e002492b92e510b61f1c1358e871eae13944448a451c0e497c97144e5a5822294962402180422d7226ac0211175014e0108f668007000c0108052862f000c010831689a7000c0108640899f000c010907284d3000c0108268896f000c01088fa863b0084001831c894b000c0108992892b00843de4481800623e21d0c0030741049e0018021024d11c60018021094911be00180211c5902be0018021015d075e01081d688cf000c4ed445d800600843e1445b800600843f2443f8042449a215c0212409109601087ba883f000c0108df4883b00844a64415804223f2202c0030042173a1f0c02100063772172c00305c9027e010809e8783000c01093ec86fb0084001841486a700842024351800600846364337800600843d042c380420f02160c00300421a9a14ec0210006425213ec021146509ce00180211ffd098601080031eed093e0018798848b000c7aa423d8042000c7c54239800623fa114c00311ed0846001802118b107be00180211245078e0108003123d06c600180211a9101c6001802100e1062e010891a80af008402b41758042245a09ac021122904ae010891282330084513410f800600844de40dd8042321a062c021190102ee049889d0176160c2c385fd018a3b6c42b83750702402a062c0bb0b06161ca2485fd014a028c04882a324b502ee410881f0bba024c05180a50baa176440e88b9047a060c2d7817d027617d431793ad014f30645f28bd325822cf40698d82814b028c049889d103a208c30e80a5117211ec3888e6d014e213405d858b0bfa126476880c50efe324c033829b28bd03160ad81310256101c23882c1087d02ee05380a30126207405288b90e2215fc35994f50ee21f1c2fe40a78146024c40e80a511721c4423d8e6d113a161c42b85fd06ea402a052c0a30126207483685d521aa17f492580dd02b21dfc1284093903e207441180930c1a41b49c885d5014e17f4a2481370176024415282a305320e8c06290d519a2492c052818b03a103169c880c50276390c1149389027217d424582450c5e060c20c926f102e4a1a05dc81f0126183405385fd0baa41b4062881d0276208c401924b01ba390c05d807f030617d4943862f102e49ba06ec15919a229e417680a48177029c40f8093018a20744118e4314e1029e04980c5014e037492b85d527221e041bc80bb0a4a506c82f40dd814e024c040881f0c1a17549c880c501ba1e0497288ed016f20744108823103e149403382a505460c3c199884706ea02dc2a6818881bb029c04980c524ad02ee40f860d010223b2053c0930102207c306930f0baa4e4483680c5103a04ec411861d183a435424c860b1ada233c0258a8b0e1a1cf43e6861305d24dc440c874704ee2d52040c5d50102542438f825506f2424a040c5d5014e0b9c08c80811e85029e30685d521261e048068aff1e85024e0be8821103a04ec053861d0176037413085d90126043c0949381271e04d4a0841298c2e4f9c082c1052065037605385d9021e024c0948617206603749a141359f9a541a094c117014d03762e681ee8177029c06e80bb022f187492b40dd814e1764087807d01b9043e30a8d0e81bb207409d80bb103e2084053861d0bb20dd488e9411270218e413095070126208c08782e901ba119c6078997184d03760be881d027603745228981053a0d0c73c410f8bb20dd488e80bb0c3a0f147918273059e3fac7fc858107520a8c0f088010271037640e813b0c72208c40f8dcb149a3c8c3c48feb0e85024e05385d9012604d406e80a7103e04d413088210c3a043c12785d91de6028c0be881d0276208c0948601022e0de4a989353075a218c51a8cc722f2392c70a845a822f0bfc08b8a451302205ca088bb512422cca08bd17908b6487408b8b0f1bc64dda094c5d91de601942c185870bfa122ca2480a51d0e09bc0f08128826b029c30e8c52822f2ecc3248bae821f029c04980a31042176430e881d104603fe607923304c23ef406ec3752239024e0518821103e029c30e85e9103a04ec41194112702024c31c939b148a381c06e8c0f08de1a8c97140dd8146029c30e938124ae207409d881f1042028c30e94110c724e6c5228d6310460984a8385b5205d029e410881f103a06c410880a301fe029c3b982a505320a8c91680dd061e0c54425837529ea12440ba40dd9042207440f9278814f03fc10880a30362208440e8d6d03da029c93e86b2814f08e407f81b11ada07a402582a103c60a5414d81ed00ca08440518821103e207409d88232ab612442bd8581014e0ea4054810f28be211c06e8f3b0bfd0376410882301ba39b4aa2410f821e49da053c2391042207c2c0857b03621244aad80ff1ada07a402581e3053607b403282110146207441180a7026a04e413e90450702045a13ec7c528be23947de8819172908e607f81b11ada078c14d81ed03d20844051881f103a04ec41182392ab617f424880a50272161c17488450bba13943a340ff8422028c0d8881f103a04ec4118ff904fa03fc6b682392ab617f424c849100ce1f1c09781310256161c0ef82e9108a21342ee87470586391c21f840681ff06c4108827d10423fe405180ff0bfa126424886b10122019c422884d0bba04bc098848102fa) (ReplayFast.packedGroup 6 0x188443688711f8e0eaa049c5d50126416c46c86211c36069c43640938c3a0134040881d02762084411881f04a2024c38c94510c1600cc732935102cd024e026881d04a205f409d8821103e024c5ee8be1175e2d2c3c983ff067a326a049c81f009a207409d8823014a02dc04940a38c3a207c920881d010205f409d8821014603fc05d40b7809a2074128861d0baa05f409d88230f0203ac6aa8a7905fe019478b81ed09220b24855830f00f207dc14b827b0e8207e47328d12814b187440f9241009a207412880810baa05f409d8821108e212c0528781289e3c7c0518e6505d602dc07fc203035d029640f881d0276208c049cb5510321462026c08102fa207409d88211046207c3aa804d06ea0dfc1c080930c3a02945dc8c1905d648fc3c48e5505d2324421440a5903e208440e813b01021874051924102fa2b4c05280ff0f262f847c68fdf179d03fe40f8821103a04ec040861d014605f41019241201e02dc0d7917e81472d2c07f8b4d16a62d5c5908fd11691024e02687552585013640e80810eaa239c2ea813b1042207c42b86d50146399402694110cb606ec5dc82e701fe522c61f91510126541a0ddc81f1042207409d80810eaa013432d80a31cca175447388570daa05f4411939b148a381c0dd910d24de39e470991be8377013405187550baa239c42b86d5103a020440f88210276196c9cd8a451c0e497c7e1404d814639942ea88e710ae1b5440e80810eaa05f409d88211046207c30e8719009609dc02680a505d606ec5a48b5716962d347e88b2085d72f2c5ee8bed166a034c2dc8b0a8377207c410881d02fa02043aa85d511ce215c36a861d0e32208c09d80a3009609dc02680a5040602ec0dd81af29921aac53c8f1722fd029609d8a8717720bac07f404d809a4a8a051c5d511ce215c36a8755010205f440e813b1042208c40f80a3045a02945438bb904060b9c30e804b04ee0bac5f2804d1bce2f4c9e68b3d0b7227c2175c2030276521445086431f1a2f3c91485b91e1a21e44f842e7845a1b543aa881d0276207c3948b7b103a1d54040881f104204ec32d817d1772080c17382eb102e379a175d33b0d890b9e0be8755103a08b4473813b08120ba41758a3a814b028c11685d511ce215c3aa808102fa2074410881f05ce1ca409f83c7155e080c09d865b0daa1e2405243c7903e1d546c242e7814608b440e808111ce17540be813b1042208c40f861d0066012c13b81bb17962f745f68ffd166a034c2dc8a751bfa2c2c6b182e90f122914a5284288377187442b86d5010205f440e813b1042080c05d81af17c22f0c5968793068600f4362817d103a04ec4ff8c8312da261c523823f0482038c44081d305a60ba41f886b908d212648b441af8c86443c5e28bf1165e3af43c9937e81771874116817d103a04ec4108823103e02dc3c98be11f1a2f3c890922901a60d0c01e85b91ae6355449d9528816f080c052ce3b10fd028e3aa85d5010205f440e813b1042208c40f80a316ae2d6c5a580ff169a2d4c583881715f62d44522861d1ac6012c5a48cbb04ee2c82051c5d511ce215c36a881d01021d5409d8821103e522c38c80a31f86196c8df881d02761754473875510ae1c6405287932761029640e813b0baa239ca45875510ae1c6461f882128221b5462b40a3903a04ec40f8c3f104250440408a871772190c9d888a10f26454459e8093817a495a040c81d0276024c44e80a30b9202942ea808104a202dc07f948b06fe02ec42b40ff96ae22845ad40bb8126227440f80a30b922074052808104a2183498785d527224354401884b157614943c387cd1e5e0a949ce40b781460294040881f045a02dc05d90d50e5102ee05180a50102024c44e881f0b922074116860d04a202ec2ea84b5212502de049889d014a183405180810b922074128813b12e602dc2d392bc816f207440f8093113a029430680a301021724128822d017625cc09f85d52722200c3c38061016e495a05dc5d527223df40dd90d50e52139c34e40a58126227440f80a30b92207409d88b908f606f405380a50bba0e04736947d05ce012c9ba8f030d263b6c0048583035e241c7f78ff8814f2d6c4518b4e814b024c44e80a30b92207445c847b027602944518b31014e2f1c30e85d9223a2fe41ba8e36814f05f44108bd9103e3f7c5fd40a5903a024c44e8821103e028c2e4817d18322f949178b3d040602945e986e91976273c6418650814b024c44e88210146172440e88b9104618742ec80fe8147024c410881f02fa207409d88230146029430688b908f602ec52e83c717ca300c9178b5b07da2cf42da80a70c3a03fa053cc1917a61ba405343ed94ba208c736947d0e2203ac91a43c78146024c40e881f1042029430688b908f602ec52e817d0276208c4518bd9169e3c3c27289ff130e0f1c43d8327166239b4a3e86d50e2213046098e36864f034c1a18326878f13946418a47103e02943068093103a04ec4518bfd1d562fec05188b91ff211ec17b86150c3222740be8889095e0fc417490ad026e0f1c1f644e58126207409d88a3103e029430680a3117211ec05d8a5d169e2fec411938d253a1b745e3861d17f102ee0518093103a029430688b91ff211ec17b8615113a212442685dd0bb2517c02c8186814b028c049889d1042207c40e813b1046)) (q (ReplayFast.packedGroup 6 0x207c5fd8015103a04ec4108823084651440538f0f1fb500ce5e3803917f500b640e8081104201347af817d0276207c0168bfb178e00cc43f8a451ac600e665d8c13166100ce4728375103a0204410804d1ebe05f409d8823103e1e2475580331ac629145418883078a0fc4167846b02be3d0a019cbc717f632ec59881bd01d500b6016881f002a306440b8c070c4a064a016c81d010220840268f5f02fa04ec016887f148a358c7128d4d18262caa016c81d103e1e2401684df0c4a3d0a016c8e506ea20740be813b1ace0fc420482e918c200b46a583c5080e0e8c0e682951e8609fa00bc81d01020054410804d1ebe05f409d881f16ee2dac5b792710c0a005c0198b651c4a359c4e58d630812255c52282e90cd6293487a8b710f120f247a140338fa2131ca3e8b2301a635342da8d63161621447ee89e70f4e10440d88cf1138e2c6a00bc04d103a00545bb881f16de2dac09d8cc116e643dc30e8b64802b208c01c8073103a2084040804d1ebe04ec40f847b1a8629144c08033002a01fc0228017203a2f62022c9a517b9005e5228d63008a00e44c0801505d2208c410807f09e6292c4858a471d12381c40e804d08f602047af817d0276005c3c9809f0dc2371c05d8d530e8a2cb4439833f075a255207fc30d0612097205dca491cc229143008bdf0596002c596409f85f22f0a03fc5dd06f6484c85c886918c5005e01c804d1042208c30e8016808b02040be8821103e2ebc5d88bb71fee35345d68c43165100ce411803900e620744108081009a3d7c09d881f08f6350c5228d6302fa027c01983ff1e8e1ffc5d98e25008900ce039809f104600e440e8821010201347af813b103e11ec6a18a45130205f45ff803314e62fec5b58bb31c52545440d83fd01ae08241058bf904fa187475d8bc6806701cc04f8823007220744108081009a3d7c09d881f08f6350c5228d6300662ec45db8b631fee011640d80fe8067208c4108081009a00e45ff8073013e20747af813b103e11ec6a18a4b121629247308a471d1229144c0817d152600cc53d8bed16de2cd440d83fd066a177460380bb0c3a2f2c2d890df1ca63e7430084050b0e19c422580bf09363992019c81d027605f4039809f104600e44108081009a3d7c40f847b1a8629144c08a9317fe358c7128033035e176403f8b5516d22c8c5b68383008a1c8c4fc94b12a8901fe2ec8823104202040268bff02fa207409d881f103626d403f951f03f20e0c0228723295e55120d7cbc910364b72019c82310420204026803917fe207409d8f5f00e6207c23d8d43148a358c04f8e2502fa2604525890b0c3a2f1496e8a69136a0ff419a820b017600cc21581e309f204ac20289b8806702045e2881d103e14ac27f8bcd0066495204fc823007220744108081009a3d7c09d881f08f6350c5238e891486253c5228e07130205f45368bd917ba4ea45d78be116ce1e4c30e83ff136a254c5e18b4b0dc23aec38c87a51b8e128404f874505d21acc35a849903d245640d3ceb310e503fe5da861d175903d67128b6481770eecaa5407380e6236c01c881d104202040268f5f02fa04ec411881f231602dc7328889148a260470380f501762ffa07ac8db016e462c01c8db6817739949d480bb103649dc5b785d929161b5c99f40bb980e547c604880f0bba0e046208bc910ae1c8c5a8407391b605f440e813b07e2102403982e8816f02dc3148eb319a61dec43740b7a3b621b2052c28b05c9024e114812a80ff301c5da8b5112a62db2026c0811046207c2ea804d11c601fc30e8711012602dc052950915c6177c35986b505da124414d80b5100e03d42c340a5816e0294049804d00fe1c4412a83330c3a238c01c85d5010205f440e813b1042208c40f8049070a182c019877f0c46161c141816502be1a743fb85670ff618bc33682571cba07e40fb8321259e261440c892d017502de052807f0c3a013401c85d502fa2084411851114ba02dc65440bb96ce2da45918db916c902de2ea804d14ba208c28880a5012601fc30e882111790296049804d0072207ca78409380fe01342ea8781032501fe02688e3007202040be881d02762084411881f012612c405d80a518322f745f68b3501a602dc03f8bb71e8e2f2c4528f1a816f207c0268093017602945a9817d11c612c459a834310422f74069808117da175440e813b096a02dc38e82cf179602ac2dc803d20e229d2052c04d012602ec01c85d5014a12d438e8c3f009a024c05d80a501fe175425a86d511c612c401c8821034e504205bc5d50f0201344718081103a20848cc83d704f228f405b81b308c6441c33641a782fa541c253820301a616e485a40ff809a024c05d80391e2502ee38f837904a9029602688e3012612c401c808102fa207409d882100fe02945a38b4b169a2d6c5a48b2107fe229479940a5809a01fc4718093096205f441080a517b62ccc7ef8bc8814b207c026807f1046238c04984b10072208440b844481272e74026c093014a495c026881d014a094440f813b1046208404080930cb61784522898102fa4e3ca0880ff242602ea0b3c1e1271103fe026881d014a094440f813b1046208404080930cb617845228981271e50440be80bb0c3e175441180bd06f603ac2778c9681772a4ca8340b79c920b1403340a58126175482d88d90b3a) (ReplayFast.packedGroup 6 0x3c549218097110629144c0881116762f8c5ac8327171d06be95686d1271202420c9c1cb03c2073403383a30a4a0b7420c8edb20ca00220c6c1dd059905f6019805d106101de0af80bb01c217f409c803300ba04c40be827507463e1c03b4167966616ec5ed4077810604dc03b805d10624a4c0f080670926149425e816682fb04dc02e8009087a06342a485451dca09bc03385251062059e76d86d2822f01749c180c125ca26fc18a8f25039a0632019c66102be03842fe813904ea0e8c32e81370066494a070cff90c2a17cc1e681168177057c09b817d0326193c32e85490a82038405d8ff90c2a17cc08bd5492a2601e205dc08302be01742fe858b264602ec0608195035e0bbc38486d10efa045c0b387c6835f13c402381dd061e4174124843a832b07940ca40e180ba064c3278fd30a82197409b815f02fa0f3474383c51ff238cc29488ef0b164c8c05d839f061a0744070877d032b102c35b40e18a82152404180e11e2a13c412391c0832704dc004819327b2168ca028583079a3fe20c9c1370012057c02e8f250c1a162c03c8275032609ec9294193843a087c418417d80ba15142d58009097a4ef4792415f80ba04dc0c9862f24a612441068f3f0012065470081b31e4a06bc8278c2d183e2ef45e8847d02fa057c26180670d6639cc28b874516b2309437d923a836716ac23e41af826e124479f81af0012065402e8f25209e06cc41693ca83671244106805d106239cc1c68f1700ce145c4088096835f4b948f28666832b0f1402e8419280a3ba41d1813104d60af4033848d27b2160c79286870d1211b20c9c5f51ff2494c0bec49129ea33fc0afc6cf05dd05364278c1e826f04dc0a6909f056905360ca8b0282771e5ca5441178bea403429480090ac23ce2053c56507a2029a083d15909321aca075cba70aca0c0407580a7a2b2219c24c80a712c61aca075c61710b2028c8028ce90ede025c2fd40bb827217f2053c05d2462028c30b8565243e0f548ac83d314f2126434385d72069028e9b19230813f30045f191f30c6201745f9408187320e6c0a6826080e7405418e404d97c62a1459d8ab7099e086201bcf6116b2364c5c74033801201dc163827a802f2cec4158be301a6286c4c2892d1a9a29d460091ed14f9005600a8073103e30640268c03006e207409d80172272208c74f8d6717a600cc08b4073809a01cc019934c80e7005c03980332a6d01ce01b881d002a05f409d881f1bc629146b1803300e620645b78ff7022e2d92039c03301021652019c0730bba00540268081006501ce411804d103a005c41080151f7a00dc040817d013e01cc9a6874b2a6d027e411804d103a005c41080151f7a00dc89c817d0276207c5948b3516620ffc6b382f90c3a53da039c301006e013440e8015002e44e4040817d0276034c039809f01461d2c2da8a5f1ac629146de40a381a62ecc5e383ff1e35027e01b881d02fa013400b813b0c3a205c03fcbb51f9a2fe2039cbe90e962ec201bc04d103a005400b9139010220847af817d02762f6480b8baf1ad229247308037165a3c1c2df8bc30c3a504201bc821002a2f94040804d10322d9c0768fe9006742e4060845f2425005e00a8821002e2f9401980ed07023fa4039917e8067005c0198821165a00545f2881d027601345ec88a30102405c40f8bdd1ebe2f84a08802d0c3a2f0a019c821002e00cc5b380150c4a064ca084033802e208400a9066805b1e4c6958fa6802f20740408015104201340be881f002e00b40198c19180601fc2ee8b3d013e4f340248ca9006e07e450788b9201d01fe0268015006600b400b8301103a0204410817d103e01fc08b8bd2813f0054180811680ff300c60c84c71fee206c6b18c0f148a027c654837f14ba01fc110409f98060e0403f90bb044101fe44e88b90e22215a019c819002d00b600b8081002a409200bc015103a2084040804d1ebe05f409d881f002e2fd45b48375005a18940c98beb100a2fb45f48bc5182616c425386db165e3d4483089cf0f12320c4068db1169900b600a808117ea207c0268be9103a20845eb88170c3a2faa00bc015009a05f440e813b103e005c01680331bce027c7d58d4d1f1a01fc3c985dd1669027e0268015103a22e404088211ebe04ec411881f1396358c4ab8a451b9632541e291708067013400a881d005a22e41ba808110423d7c0be813b103e21fc5228d63006630646018e251a9a2f4c59e85e500e500ce40e8081002a04ec026802d117220847af887f148a358c0be80330b5e01fc6a685b9270218745e3407f809a005440e88b906ea207c03994f7166a51440514073a2de4e0c0608abf192d00ce40e8081002a04ec026802d117220847af887f148a358c01990b9018217748b592128073015c4f0403382fa20744108081009a3d7c6f68823103e53dc30e8a9e805b0dd440288e506ea20740408015104201347af813b1046207c0168033114630645e98e25139e358c6418a45007247a44448c0f07e24cd438883c5074a215c167846b020e3b4201cc81d104202040268f5f103e005409d8033114630645e98e25139e320c0be92c10072029c37482030ca100e640f804d037900ce00a881d104202040268f5f02fa04ec40f8bfb178e129c01989cf190600e475581bd17f6129c6d880a6808b08e40f74039809a))) (q (q (ReplayFast.packedGroup 6 0x49da004c6170bfa04742fa862f201a0174409929b14ee3044a0e8867012a1ddc3ba8d951a3e23743af864d0ff202443e38bb502622fe460485af173e4cac8158a45148626046b18d09129e0e6c12f873704ca099c0948b87086e0d046818f0503f20b44330800917b65434295888d01ae11e402241298b5e0c44199835f108220b43794095a5365074409805d1822185c2fa862f102220cc605809500ca1dac29280971812545caa386811bca23cc521841714062c4a04ac81318164a6ca0e805d182229dc30b85fd023a17d43178815102220cc04a8bf911e6110409482a300ce02443e38143026216bc6c38b9f170e10247958a431492253c730839b072e0a241e189910316155c28686728253185c419816d018643ca04ad41d10ce185c80685fd0bea2044419864f0d0e00247978091025209ac04a8096807f227401f91f5283a4a6a01fc813113a20545b48beb17be1de416c4027902620444199231181e2fd402e803f029a009c8e48e010efe08343c086b11931009e4088833246205349728b3d1026303c013803f026e25cc5e985c30092146c610874500ba490c0c18881148a290c5238a4b1ac634245018e8912161ce40c68c270dee4ebc6f787dd03d623c41998ef0831b097c408883324624b9459e8813181e04dc4b98bd30b8619bc28d8c2100ba490c3e8877f0ee61dc4061820d0f020c14358817d17520c4c251853104ca098c18a92d30666078c1d68bbf1cd625d40d5844a8307146c610805d03050536013803f026e20444098c0f0a363084419805d248648c4928814d0307436439b877f0ee2030c10686b103e60c545d483ad02b60e542fb894f0c5e3e3a0a6c83300ba490c9288811180604dc4098c0f0a3630843a29231110229145218a471496358c6848a031d12242c39c825f029a1dfc3b98771018608341828587092e1ac45d485af17a60c4c18a92d306660eb45df8e6b12aa2d6c6d48b3c829b20cc02e924324a220446018813181e48c4613815717a63f8c24b9039081616bc2c58be5245e16640ca840d093a122403c41379022204c607851b18421d14419805d248618342938619180649443bf8c2721b243345238e8902ae2f4c24b840b081900fe01f85f5004e20444098c0f106648c4317803f029a35b40f58b5b030606340618136831b20cc02e92431022204c60792310b0e162c2d7849709322f4c0338f531c022efc44183571205060e0f2830b060e161c2c5849709321244033812f00a205ac2d281030d12179a0a6c03f106620444098c0f2462018409b403f906620444098c0f029a48c2013c83300ba490c4088813181e48c41f8803f0306009c992933506ba3d4c09b86151ff207b493241379ada28c40f6955b12c6102c03385830a521a1479c4027806604dc7749361004e00220c1c5f5029b3fe40f68d6c807f00fc02e88111026303c28d8c21106648c4921814d0efe4364613874507e245845218a030e72097c0c183a3006601642fa41839066017492188111026303c28d9231029a1dfc9929335030606340329546831b1e0c1519264830714943589264829b018c061820d0d6207cc0a6403f9066017492188111026303c918862f007e018c30c80c3041a17ec358814da5a64c9201fc62f07e220cc02e92431022204c60792310efe17d42ff860d00b20ee47fc88eb245e479414f82991da20e8c23693248057205440988111bca14dc86683f102fe21dc01582b3036208444e085030bd2008c0be8183031a1de46748143032604d2015c745102620446f285370f1a21dc3e887391406285401582ad1e7a1f743ef8d4f0dee156c4e183e90a0617a4011817d0306294c4488f5e80571e343a2873914062854502893f102a204c4088de50a6e16bc866817f10ee078c0d88211029a243c4988951134e270c4d889c102be140c2f480230bde05f40c1818d090a33a40a18135007e1bdc37c883d0ab6010c3ef84051a9e06a404d8a5316d62cc40158bc6807f01c44ca81e31386243c39c8a03142a28244a58a051a12399c42087dd0fb6249c49c828d0ab60e6426b8413068e00fa0a6c5af102a204c86683f11bca05fc3a288110dbe05343c98877036208444e085030bd2008c2f7817d03061de46748143031a04d40c98739140a28245018e071a12252c50a8dc310821f7449c831b051a0e64252419384be098c19d915922c60e9c5b38b6b02b203ca0c6ca730b8a29b20c1c9fb0b8a2f6a0becbe50b8a300a0afc50b090d05363c9821b10fe291470385350d8504e63c98139148e433415682b314023cc209cc7931d12320c3ee82ab1b85045e30692ca81c339940a6408781860502041c71b00da016a03bc7710d7500ce05d80331d0e1264929403382be03842fe813900660c3c0e58182806701740af80bb01c217f409c8033022e021c03b80831c0204c409b835f031a0e8c416826f04ea0bbc03382fb0012126424985250a3a193c2a4817c831b0cac03b418380ba057c05d80e10bfa04e40198117010e01dc0418e0106220c3c198882d0afe07940f081dd05ba109c34582ef05f60244779864f0a8205f64048183270248b467694108107105c1ae8ee5066101de0af80bb01c217f409c8033022e0174098862f026e01dc0be818d03264a4418a830f0106193c2a485450afe3f4c0d786d303f2088c1f8845708b2) (ReplayFast.packedGroup 6 0x2c2c49693a3145a301c058c84100ff01ec47a403b87a20f3c6c391cd082e498c6329133049a458a014c01925360f44438889d10262f6c0078745001220cc5da8029181600ec8e9917b17f230c4058807f1666010c4148b86808706941a080d31a9a34f44e9892d0ab225144c38a2d01f60a741928ff1121e08dc021407f87a2063201dc02910262ed494d83d110e222740c6881317b620cc59981671bfe2e1c01d887f148a342409b8ff0807721dc9d1882d180d00a694d83d110e2204c5ed87751a3e23246ab8897018630440f98029166601fc5c3835f1fd60cac8b14029831a4a6a00cd29b102620cc01d91d31d2a2ed400c889d1182464c6054019a53620cc01d91d31d2a003c00c82d90a4a4604409883323a6059c4148028832727644ce81a5202a113422883f708090066409929b106600ec8e98e95176a2e7c5ed800f0e8a29dc0048867119623245fc8c31181602c40de899d13b2279c5028a17032640540db80ab0182030c2848559166631941ac81a5037630244e9892d128a28b407e81b31fe2388437c8018837b204c5da8bdb2536358c68481bd281a2ccc014835902d906f64198bc911aa34c44208c07068220b45c3419390262f6c60580b1176a2e7c53b929b001220cc4ce89d913ce285c80a81b70a1215645e481bd0326288c6b08aa3037700141ac81a5080a06ea0dec8130ab22f245da8a7725361f54a068b3306b206940ddc44f090211420dbcc0b14ee19cc33d8603032e06940ce8b33080a1f8c46a8f1111e906ce2ac87d317923fc4551419390262e7c00489d9202a285c4f3898b17b6302c0588bb514ee4a6c41981930a1206bc3ee8c3511ea20b495c8028835f1f64202884107ee048c2248396832719cc33d87df0c0605360ce84048163204c5da929b0a7214d42968599139e358c74489e702ae1f7c33d8bc9253e065c0d28f11166500ee4098b9f17b6003c3a28a772536064c0588c091c0a1d7c632889d10ce302c0ca8a45148e25a46b18e89035e00ec0a685390a6a14b42cc883b0fb500ee4098bdb253611e42cc85a1062a0c442d7883f107630c40b380c703a60ddc0db83dd16a24a7c01d8242835f204c94d800f173e064c0588c091c0a22740ca8a491cc2290c4ab886718ca2f6c004850d202604740b581970af22fe43488780832b2e7c4418f2b2656361c5c3414d8286002428289c107d225bc02b89c304e6298c5218a471492253c7448e61029a0e6c1448396829b047409185ed02d606c40cb879b05aa15e47a640b190ee204c5cf8bdb001e29dc94d8009102a20cc28084ff09f602c46518d1f19ce355c0a1939f176a4cac0c58bf918620da41d8802710a22914521812b166626044a78cb101aa2e1c09183510682235c10281e28163002427d84ff0a021cc443b8813173e2f6c007874514ee4a6c40a8c0b2a2e229c6f28a451486253c4ab8a031c421ce4087826504ce17b40ca80ed029a04ac0ba80d5045224d40588924829b181c0a98bf9029a06a64708cfa832b2f6c53b8b3302ce133c585419390ee204c5ed874514ee4a6c00480c101862ccc0b38c651a3e302460595170a0213fc4538de51616290c501873904ca099c267418d818250342c583152572446c151801303e1035609582610736099413381e301aa08a20c5c813173e2ed4455902b1486255c4a7932b14ee00240a68183872a17b408740279152002427d84ff10262e7c53b8bb526560d640d28369148a290c5248a4b1a12253c730890b108219dc33d844d089e17b41d884950fb20e6c4bb89c504ca06ac37e855c801f4a6c4c780090bd2204c419886d10e64f9c44e83ad07b62ed400785eb0bde060c8f5801116662f242e18359004e2fe44fd8dd518162354692800a804f204c5cf929b106645f46ab8c1111aa4cac01341839faa3db48be91d2801f204c94d887307b6263c419800f121a4cac41491d282db20cc6848841026f20b461a4011892640e2007c00910264a6c43983db176a0eb4436889d131e2e7c53b800f182240ac0a68a430bda253c4ab839504be043c3a08c08801f00242f4800f10264a6c43983db176a0eb4436889d27ce263c5cf88cb1baa2fe44098c0b253620cc008848d09262f2446a85bd007e2ccc060813710820ccc1ab834106262d445c381dd07f504de0048a25145a253c73083970bda38ba01fc1a506b2341c6f74011a536204c2c1858b0a5216bc060854d166606941ac89a10899003e409929b10e60f6c5da83e3075a21b444e93e7131e2e7c419811d001e004403c85870b1616bc249814d23a6375446a8829170e24341a08027872e3f244204009902a204c0138009007e017430b93630bea21b42fe83ad0c5e227408e8137253630444c783db029b2e7c5da932b072e3eb481541378c2e17f408e85f50c5e40344368c4b026e126429490f912f21a042a0900b0b96199a09bc05d16f2185c436889d26c60eb4933915916c64ffc5b0813187f23eca01fc009004e20544098b6917d600fc094cbdf0b06162c0618a310d7207b40f2830d00ce01e443a852919fe1ff4270868f0a7e15da01fc027102a2da4004881317d62f7c5f74009804e2054409803f00122da45f5809597be3172043c6b10b15002640a88111066017430b85f50bfa0024674877b0a361dbc8fa81590122025c2c58687092e1ac44168087105e)) (q (ReplayFast.packedGroup 6 0x230c33b8197004e296c339854d034651d45228039050a1dec09a821105722de46eb8b73217e2d9424b8e830bb650e45b78c450f2e1f3c66a803b893a33fa01cceb3007233a403384990a5100e605f816a804f2f7c15d80c10932050467581ed25cd003e00485e9102620cc94d8a77001e18043148eb30c4233ac1428bf902ce2f6c7b68c31030e2ed4461803b0182009c605803913b2279c2f890bf0af251d4339811d1792065c0d182451e2226fc5a888f50fda55245c381ff1082243463540399026009c605803b001e18845fc8187176a230c0b38c31001217a47b68bdb253618a467586011066342401c895713ca42fc2bc8bc9032e3c444df88f50fda210201cc0391026059c5ed800f0c4230c400485e91eda358c2cd859908f214d44c0929b007603040768bf9030e2ed475982850c5233ac31586010be204747f09549173e405405884fb1812319474992b9137e10b2058c17714ee0d44a77812b126e036c1a082051d4900e6409816717b600242f4800f0c423db46188d630b3211e44c08027181600ec5fc8187176a230c7598285253618a4675860114ee20cc60888f3036629845218a491812255c73084fb0be242fc2bc8fe11792065c0d18f11025626fc5a88229228a2e1a013d29b00760304409800f0c422fe40c38bb51186059c61880090bd23db45ed8eb3050a18a4675860114ee1f448f08c11004e30240588b9f032a22c45228a430a1214b46b189570b32405423c80388077204c007862117f2061c5da88c302ce30c400485e91eda2f6c94d862919d61804599803b06b201d44f389e513c62e1c4ab8cc702da478460890f506d22e7a0c3c00f0c42204c0b38c31001217a47b68bdb17f23acc142929b0c5233ac3008a771066339c60588bf03162ccc0c381f11821061e5998bf9117e20cc4668c9f053e0a8c0c384c906660dc45c388f51b4e35320c5c00f253618a4675924e82cf204c007862117f23acc14286290c024a6c00485e91066059c605818b037a072c60881f70182504c8b38d87179223545a88b87068a06da0fbc81317f2302c45f8a77253620cc5998acb03e3078403e8b5111ea37020f0ca23145a331c73082b919720e820e5c8130bd24a6c0de862117f2302c45f862919d63acc3008a77106623341f78029193e02cc6048745053e0a641518acb030e00941998b9f1082288c4158f45058106f631081bc8317204c0b3800f0c423acc94d862919d6180400485e9031606f641389fa8317204c5da8c0b1066062c0d9882723a506de45f8e2f0b7a34920d9c81317f2302c45f929b106621dc6f288f314c230220c5c81317f222fc94d8a431492255c73085f11c5e00ec08e8bc9018244a4245831503c214ba0b3c813001e18845fc929b0c5233ac7598601001217a43e891e1182227ec4548ce7176a009c60480b1173e40ac5228a491302398401d80c1173e20bc95c831526b20a546468c06807700ec5fc40b190262fe445480b122ee3c02013c813176a2fe445482852536002427f84fb004e02c49c982b921ea23444df895729de2ccc56589e5197102c64098bf92536290c52489571cc217c408e9549018200ee5998acb1c31009e00484fb10262ed453b8811173e062c81583b3148604ac02b8957140628342f8810f0eb6006609183370e71003e00485e9001e00640138ce710264a6c74a83db23d602c401d90dd159502c686e89fa80774a6c1ed90dd10264a6c74a8c111816229c1ed874517f200ec5c38d8724c6030c1518c6500ce3024a8b80111bca2f24048ca471d12055a01dc81325363a546088c0b114e47ac5998833068e00ec4418a4f148a301c68480b08077204c94d91eb16660d1c5fc8e951822302c453874510660fc42048b9f19ea4f4c04885c7179223544208a2b1d12055c9d1882b180d009e00c8827004d00a64158c34804f204c5da80271816230401d8b8700524a6c00c91eb16660d64007874514ee002460883ff1ad238345228a431492292c4c08d09140639844858323222e032c0b385c50f02319460495170a0213fc39c82b1038e01120b3c8c116660d645fc8acb034a538c4204027902600ec5c38029253600648f58b33176a0d640078a770012205440888331a3e1d7c8c191e1028630245fc8acb273e304427d81a5004e0ffc1c79173089a113c09bc28d058500ee41780188053006441780090bde204c5da8019001e00a494d80090bd2204c438803b1192355c4fd403b90e222744098b87001217bc2f58537253600648f58b3306b2003c53b85e9181600ec09b90390b8e20ac2458587180e30cc03c80ab018644b4632806718123d14a89850102ce2104565917b182225f43238ce1148a0314065892482cf288c663882726b904de4098c0b253647ac599835910662f2446a8def144628b46638e6100162fe485e917b0186304463283ff1f8a220201dc81318164a6c8f58b3306b220cc29280110b062f2446a85c51bde2fe47908a2c8053204c94d91eb16662ed41ac881510660eb465183d119d6302c5cf890d002223041cb8bc911aa475c4c54019a53600242f4881310662f6c00c862f1faa3db48e986831aae232c2908a610b5e175c2e98829104a296200cc81317b6003c94d80090bd220cc00c83d110e2227401488e119ce3a549278bf91862302c6088b3300762e1c1a380d31a9a) (ReplayFast.packedGroup 6 0x1bdc5238a491d1239843ed828f1c5e3e743ac860700ae2832040c8150012003c0138cb516ca036c021889d16ce296c33788330e6213fc27d810116f2050446f8b73012237943a68735148629244a78e611c5e076430085ed243e02045b04141902a2de45b2889d19b205044158b6e82831b9442a8ed682032054004800f004e32d45b280db008622745b3815711922d8c5b98cd90dee13ec27f8841036e3424303816681b7010c44e8815004e00240078cb516ce296c419874519d21d943b7814316e22dcc27f84fb0dee040404888cd16c6050468480db1081040652d88330c6618d45bc88cd16c610148f180db905e1992021c815004e00240078cb516ce3e4c5b884ff09f6010c3a28ce90ede18ac81d8b6501b603d631980dd904e2de206dc81516e61bdc45f862b02862d9c52d887102ca0f7c2c38b630b9605045918d091ce102465b988bf16e22de47eb80911bc9010e021886e81ab2de47eb86ff1a4d010e40a8027001e32d45b380430932334c5b188c310da20548268b61001e126466983ad1f262dc43008d770daa20bc40a8b6314b600245af8c3907e621045128d09129e08f4029c5ef072d010e43694291d65009e0078cb5001e002431880271ac6166423c85350b363424703881514b6010c0b68b791152036c5b980d50882040406e8e8301ea2d9428686070dee210402987890e763f5a029c5590dee22a443f8a4714923a24730828f03b205c4078805281bb205452d80c716de31147ec88410d8a0ccc0fc80dd16be0cc44398455016d040640a80db16e6003c0048631004e358c684804302da2de44548a5b0b32127467f84790a6a166c70386011d660a1407a8b6f188a389457d8b651486292424b89571cc250e42f886770ce602640bb81450a12107207ac6311d062d9487489e3198e379443f8b710f121cea06dcce7102a003c0048631004e358c684804302da2de445480db10e63acc07a8b6f1c4a2d94389806d16822e6492340f5902a3ec408081e91ff62d0206dc81516f222a40048631001e06bc05884990a52145c2b580f516dd02c61d6881516c62de452d800922b22d8406d83f91486253c4ab8397072a17b412f810f016106be1d68b6316f2296c300862910d245647c98b6101b62dc41fc8a43032b253c4ab8193821e0e520b6c81502ae03545b98dd71baa3acc1508fb116de38945b287131fcd055e4668cb710de05363148cd281ab22fc40a80d51d06040437b8b6481ab20545b188bf0fa2166424e8b6f188a38949238ff1029a2d92021c00f001218c40138d630b32166c23c85351302205467487790eca1dbc0a18b73117e055c1d68cd307aa2d8c5b080d5104a010a06ac81516c22d8c5b98b7114b600245bc8fd701b60fe4521894f12ae280c06a839482af2054007876f16e622fc3b28b7119d218ac0a1877b0ef21d1452d80090c62009c6b18599093a11e429a859b1a12381c337883302da2de47eb80231486291c4a7895714063a2439c815704be2d9424b80d516c245541d188f30752105c3e38b5f0b1a034c2ed8b2281ab13ec710810f0bda03520b6c8150c56163c43888cd16c620946228e9d248e3fc40a6c4970e3606fc59141019066210441686648087296c5b783e110522d7a013c0090c62003c40a8a45004e353c021810119d21d943b7862b07be2dc45b988bf1bca33e45bc4101801e00243188a45004e353c02189e71316205408083ad0796334c5b084990c5214a465b854d16f222a46cb887f0bda1e241cc825f0e6e1cfc5b84101801e002452280271a9e010c4f3881519ce2dcc08088bf16ca3a0c5b78afb21c62de2080c631102a2dcc45f90e90c0232dc8028b791fae21fa021cbdf07b631744394027801e010c0138ceb09321de409440278086002401386070a1a18044618441148a18c40078815029a04046ea80db16f2456443f85170f121cec2c24101804e180428680090c0e010c0a68631001e20545b9816d16ca3a0c622818b15ee20547418b6f092e0eb430088c30882279c66a849d0326016c38d8fe7037e040459193c9034a3bf20c9c8c30882285c4ce8b411ec645d20c5c4970aea1caa0c3c539095505b652280090c6220540b385390c7a13fc4f58b7916e23a4c5b7416793ce07640ce86f714b6285c0a0841f0f121ccc39d8b70829b205452d80090c62003c3a28ce90eca1dbc0b28b7116e613fc02d814116c9010e00480270c0e143430088c313ce18c40078815200a21cc3a28ce90ede317452d8b7116e613fc0a08b6500b602fc59181a5008619ea0a0ca1713ce1bdc0ec814d1b89036e9ff8b78808740144618a45133a262c318881519d21dbc62e8a5b16e22dcc2ac802316ca2de402d8159017e2c8c1ac804316be34bc5b0819303761204496844f145a06ba013c8c313ce27640048631001e20542f886770ce604740cb81a50a9a1424296802716462f7c01c8ceb10e633a4061816a807312643bc8528804f230c4f386310ce6153433b81a3032e27642f8811d28ea11045228a05102a009c52d803901b605043a28ce90eca1dbc1ea8b7116c24ffc0878b790e72209457b41419d66110452289e702822de49ff915909324f220a0ceb3088237545b990bf16ca125c2ed93c90b1a05941f240db875a296c14282a507a60a5c09a8b6104220fd411e80b18e822dc201cc81513ce))))) (q (q (q (ReplayFast.packedGroup 6 0x2f948f28b3c808b20440078b5b068a002427f850100862f4c4098c0f151220cc9188e6b144a28ac5018e8919061ce43ee892718820aa460c8c51167a03545f28589015612ec10b8079019e032c0e1804481ab2d6c5e98b3d007a0d147358a2d1286288c6b08a89000a034c18e8217029603ea04ec81116b62f4c4098c0f106648c47da8b3d0b860d6c7358a2b1d125574932806514f1010e4088813001e303c41992310012125c021874501aa02742e98de90daa1ab438987030e3631446138c19022a37e45ad8b3d008e308427f84fb01ea16ec9d78a2b0c223a246418b912aba38c4932849d0cfd03d64088813181e20cc91885d31bd21c6c5ad86ad092e314459e835b0e261c0c08a94c9184237e460c8c270daa19bc3a284c717ca162453c809100ca0a6403c905f04f607e44f689f713fe381c5018987142e1ce4aae87dd0fb60aa41ae855b1722270c63b832502f6078a04ec0d500862044409800f181e125c4199231001217a4601809d1bd21b5435687130e061c6c08a8c2101ea4f54060831500b2163207acb5b1832309c5158a231906331c62084a9044102760078811180603540218813181e125c4199231001217a42d785c70bb62f94463809d01ea0d345ad81291d1a050437c8c270b16030c3bf4141808e1d1424b93af1456288c5168e891ac239848f7867b093a153427887130e06557408a8df8825320445ad88332462204c607835d1ea6407c3bf8c21184e1be49d78a23198e2944080c829248503d64088b3d17ca204c607883324622e443d1834701a6274c4968945130e28b419288410daa162c05580f90d6e08dc06ec1eb16b5027600485e9001e20442e388c717ca176c2d78c0301aa010c4098c0f106648c430085270afa0164316814302ba037483591651e9e027206ec8111806204c607883324623a342bc89e71ac60c548f78a5f03ca02c204ec811001e2cf45f28813181e20cc9188009102a41ac5ad916517221e8c06989cb13a6358c4968957128a261c4f38a2d0be20c8c84383250ce621040bc82370a5a03e4108809d208d035602188111026003c6078497106648c400485e9106a20e406a858b0b12180429380590b8e174c2ed920f1fa64bf4463862d0eba41ac0ae8c2116b6339428084ff175245944088b3d17ca2a245c887a301a6272c4e9894f12ae261c2f88323064a048c092839303f612da06ad23101861dfc8e49309241e174c061877f203e030459e91ed1bd225cc60c8df90d5a1c6c30f926516b62e441018e13104e27fc34a8be480872044409800f181e125c41992310086035406d80c3262e019a06dc4970b12174c73e920e81ab019424b8e7d241e174c7248582808720440078813181e3a0c60c88332462010c5ad86e7092e002406a806300ca036c0f2836d17ca03740608079167a34ec67f85bb093a138c9d78a791446300c6b091ee81bb2044419923100ca204c6078043092e17a406d81e506da2f947418c1916b61b9c2c585890c02187c2d785db1806231c9d78a251446255c6b085f123de297c08e80b081b72044409885f181d03564088813001e303c24b80090d7220444098c0f1d063064419923100862d6c373849703da0794033836d01862b1c5f2858b0b5e174c2ed815d18064ebc5118d6123de297c058c49d018e020667f80a8808707ac38d8fe6804f0fdc09190091f31003e40a800f004e010c24b8081199a2daa040c0950251010e0078cb5004e20545b58621010221cc40a800f004e2dac3108081200a2dc48bd8b7901622c8c5b28a5b008633a43b7814316e63f5c37b80d514a6353a06ac8a700120d644208a2b14463a2466389391e7a234418e4081902a02c4591802716d62d94021800f0012020467487650ede0f7c0b28b7116e62d8c07986f711820d645b388411456288c6418cc71d3a008c5cb4081902a009c5b5917d16f22c8c310800f001220cc5298d5b10da2d8c5b991c306b21bdc4208a251446253c66380d522b22d8404093fe81ab1264294868f00ca018c53c40818bde0202058c815004e2dac2eb8621001e08c42c186ab10e620540138b6b0c42003c2eb858304621aac24c8853029e2de406d80bf00ce010c0048cd322b20a5c05885ef0e82035206dc89d115621d46698d4e81ab3e5440a823110a6053c06a8b790c42175c2c184990d561b543f58a451486381c684894f1082020443a88e1248e33dc3828a1f1d3902061d68cd3163e0e5a021c027001e20542d78837107e010c5b28b6b0b6e170c3108b67164633442c18587046202d424c80bf029e1aac357806716f221cc417882b1ab6294c14b8b5f1d323f64a7481d0808716bc5ef85830b0e12640618ceb19d221ca013c00f102a20cc33780270b6616f402192751a6e2d945ef91ea808716bc40a84971fc616247598bdf287250845b380910169009e0078009102a009c65a8b670086020424b85c72076477c2c48eb316de50e404880db16e61c4c6f440db902a02d45918eb3050a180444e8a5b0fa21b7c06d8d4f119a2de431981e1108220bc32f40db8cde20cc220882711e502462598cfe810320540138009001e32d45b380f5102a00240078027196a2d9406d8043113a2d9c0408b710e761e240488b731192237c66c87ab16f22dbc43f86e510a9024640a8b65113a296c4098811012221fc06e40918ab2) (q (ReplayFast.packedGroup 6 0x204441992311026303c2c593171c9100763b8861f0039009e061877f0d7207b47248067003b15b42944003800220440078b5b00862f4c4098c0f106648c423f84990922007400180ab01821604061857f00f22cf49d7877f00ce28c40f2803d06b628ac5118a2d1f6235ec663894318323edc80880fd279a15340cb8827105e1a749218ee323364cba001c001003a20cc00792311022204c607849908fe1f44021804b16b619bc5e98a89001220540138b3d275e00f41ad8a2b144628b4517896b1af635844858fb720221424296855f138627144e3893300aa07cc9698ba9177e015c1428773026a3ec40018c192486209c9e64057951201ac0338be50286001402b81e307ea0a4202ac8111026303c248849916b62f4c4199231102a074c0f681e50972103c035806701320aac5f28143003649140f140279022204c60788332462175c01381ed2351009e4088b5b106648c47da81f3062a4b4c5c890c117520eb45df8e6b07e6288c5178c69121636ac882844c803b20cc00792311022204c607849916b619bc0218bd30b5e20fc2e18b3d22de13140608ae306c20dcc7248b91177e07b47d881f3062a30645d483ad28b229941f98a8112fe260429a82d7129e26741cb80af08990006408800f16b6010c5e98813181e20cc9188c2700021e2402a801d0932009c2d785c3167a45bc26280c11f6a0dcc72481f3062a2e445df82a517520eb414b82e30e7e401c39b8c20804f20cc00792311022204c607801d0922126423f804317a62d6c613800100aa14e45448009004e02ac06080c300f2085c59e93af038600f41ad8a2b013a25ac6bd8a31055e404439684791056133c5f24027902220cc918831303e64b4c18a833317522efc1d68e6b004e0b8c5158a2f12d635ec48590cf1f322e441fa8fb503de2cf44b0803d2022083c3608df2803b003c408804317a62d6c613800100aa20cc91880d5003a39ac9d78333189d007641988111026003c607804317a62d6c613800100aa1ae491880d5001228ac5118a2d12d635ec6348d6112860274189801d02bf175c2c4401d801e19bc0a08333102220cc918804317a6035429c8c2716b6204c0048815167a00f41578129081e09040e280050422257400e8285029739242c54141902205f42c44129801e20440218bd3007a0ccc29c88332462204c3ea82e309b613646a7847502be0d744d38b9103c63fd488a409d945a250c5158d7b12d614e46138b5b17a6303c54480ab0182030c10b8b3d203e00f41ad8c21055e03f427d90d90f1605c4413821103de2f944d4896101a63bec3ea820e80ab20444098c0f106648c40e981ed03ca392489d8b3d0b8600f41ad8def145625ac6bd840f0faa0272000c00f1022309c5ad804317a6204c60788332462000402a81d303da0794724913b167a170c01e835b1bde28ac4b58d7b081e1f5c04ec4db09b211fc24e858b012733fc03c40558e8a2044409800f181e1ae424c8833001e48c44088813181e010c3a2805523324994969924f172202ac0618b3d042e28c40698e390e5901560078811184e2d6c5df82e306ae204c607883300861d1435c849117a648c435a872d00aa39ac51c80c11f6a07cc18a8b9117520eb48038a9b0e6a26646108cc71d26392c92140558e8a003c00488111066288c663805518423a4c92191191c7101565168943145625ac1ab850f001e20440218bd31026303c5448833246220543a6873500aa02ac0608079167a28e40e1803d084203f400e819f12be05d202aca25129e0d5c408800f151220cc918800903e60c545d483ad004e01541cc802b82420c72000c811001e010c4098c0f106648c40158c210002024c35c8fb9203e39244ea40939022204c6078bd3106648c424c80930ed2518421a872d17523a4c921809d24ca2e440948cc918bd02765df8d172ab9024e41992311022204c607849916b6019c061831300d64b4c1998be52aba16dc5d28a168003003c408802b1842309c5ad804317a6204c6078a89106648c40e981ed03ca392489d8b3d0b8612e49d78a2b1d1235ecaae87dd0fb60b7c2a685090a5a024c23f8499092240448cc806700f2026423c814322ca00040fd8b908127162c061901f278d00ae0078811184e2d6c337804317a6204c6078a89106648c4004850109fe13ec01581d303da0794724913b167a170c25c93af144a28ac5018e890e721f7449382a9038e01142c1858b02fa02ac2678216808b126424880670132050c049402b801e20444098c0f106648c401580450b5e175c9d78a2b1d12557464c86b8808b00ac007881100862f4c04e8ac7008902764088813181e20cc9188499013a04a45c88fb5167a170c9d7409d9456027474480672aba030c969412990222d6c1a288332462204c6078499184e37bc59e80c1062a4b4c0f983ad177e55746b58ba8813b309c5128a2b14063a2439c955d0fba097c8cc842e80570024280873100862044409800f181e2a244199231102a532401584990922019c14282a505320c5405580c10afe01e410b8b3d013a070c13d8b9103f2032c25c822912b60072015c731001e532400484fb0a022044613866f00862f4c419923101aa01142e285d7275e28ac5118c83198e3a6c01580f5904a490a022c811001e20cc918804317a60354613809d008a2e4206ac5b70b86) (ReplayFast.packedGroup 6 0x38aa04dc00f1022010c5e98001180616f404588411446358466380090bd2044c0498b911066389c921809b104a4d02089c833246203044088813181e44a42e591eb093212446aa862d06ee4b7c0b1804b03ca00d4089409b902217a441388c68127022c007881100862f4c0008c030b7a204c6078833246200242f48093177e026c61381670182050452a88c716b60d5c4208a231ac220b49a04167977e300c2de8b3d1d1a0d644208a2d1cc2002c2f581d8813720a404d414181820d842e58d548137003c408804317a6000460185bd011600240498bbf106648c44098c0f02122d6c1ab8841145a39844a18a231ac2331c2f488152486412c46882b906d221fc5d4853903c624c404d8361105e52f428b93408137300c59e8e8d007a32e404d41098e2a03b61af8f4a812720cc918881117a6300c2de8813181e17a4220835d1ea602bc24c809322ca0f145d48d550b16180408485171052490c82580ed022b20bc2f340ed97a6306429980ed23ca2f949a08c851552359c4e587a702e6255c80a824e821320cc91888111026303c1ae8f53015e024c24c858b0c0245941e28ba914aa2d6c18c8bd3180616f42f48c271c7a20a4921904b036e38bc1ad89e713ca27a44f18b3d1ac6255c7448cc723ca17c47bc863d0c7e2f94092842514bd02be6859264812720446018bd30bd2024c4148811106648c406085e9105a20bc8074093902220cc91880c11026303c1ae8f530efe145c6ac8c1927aa288c414882f1ac2412c7128be48117000400788331fa620a40008833001e20440218bd3180616f44098c0f001217a40498b9125fa3f4c9078bd32462209c5f288c7015e02742c5862d0a2e3064115808b03e902be5f28b9125fa3f4c5e9923100c601846268b5b233a2cf44128fdf1831028603080630b1246742f3409d89324664a798066812720440078b91000220cc7e9920f00862f4c4098c0f246203040618b3d0efe35644128b5b18323f7c00ec82717c90006007881100862f4c4098c0f106648c40048001106e20e404e8b5b003a2e440498499092202bc05580c1018601e459e8067038600f40508be5104e38048cc8108814320440078b3d1722034c05080f8821320cc91888111026303c0f2924323920bdc3bf92a7054e3ec4610826f18321c845d440af815e48c4248849917222d6c5e990bd17ca0424969919903da07949278067167a06e40b58fdf025a306441292430c86183a084c0af217a48c4700913b104a1112057d2310932160472484bf03da07cc9698e0126123ec4413948c8127027441c88370cde2044409800f181e20cc9188093015e2f940a08027044d02be0078811106648c45c88b5b00862f4c08480ab018202bc59e40a1927a028449d4109906648c44088813181e39240f6861f0b123a842eb80d5a5a60e32049c811001e02745ad8839106e003c337809310222e440218bd3106648c489d858b167a02ac057c03d01a603e4891893d127607ec050cc691ac2028200ec001001e20cc5be8833001e48c44088001013a2d6c41b80431026303c05780d506ba3d4c033849900390356419800f000220a470040bd804e162a057d231113a2f4c032806103da1dcc7da92651f622cf47008c19007a1ae423f80af017a202c98985810afe062205ecbd30a9a159c26d89b31ac202f432b889b0c5e4d0205ec43106c502be59e8789104e2f4c5f293cd02123514808409d9022204c0078c0f106648c404e835f1e961c545be409d9066003c91888111026303c0f588370cde010c5e980091722015c72480bd167a02bc02a849900ce01f40618bbf062a42f40f983ad17ca2ea404e948f07e625fc2f78608815f20444098c0f106648c4613930900fa0dc424c93371ce6024c6108c1901a60efc70b8da280af0184032923103d6227403e80bd2612012438a877f05ea3ec417682570f82201a000c66f001e20440218bd31026303c4199231001200040f580570932124403e8bbf017a2cf402485c306b221045128a2b1446253c6418cc718d2358406a817d17ca1e0453c80af14aa0c540f9931317220eb45d4913507e607e41cb82570bde209c38287151b96490a057c285001e2044419923100fa2efc4098c0f03d62a240048079038602bc5c8811502ce09ec9c4825f04e22ea461083f30a0213ec1a8839a82cf07e410a824b1832531478f8df90d8904568559353226a07e4a0f40d5801e2044419923100fa2efc59e8359008601244098c0f03d6027405580c300f2019c0e180a1015f41741af8213283d02862c7800f1022010c5e98b3d0b862a240048b910f46034c2f79087093e028411c84d2813b07ac52a81f3172236cc5d440579066003c91888111026303c00081eb0d72003c40888332462204c607800100aa309c7398c1900862f4c06a81eb0cde00242f48115184213fc02b8093077e27f4641892d145621041998c4f10222f4c60c84a70b1e2cf48078ebd0951024e408817d0b05015e41992311022204c60780551ce604546fc8c21184e306406a81eb0cde149c7248059232e0a645c8805701822cf41a38def1456320c63792fb03f2127413d809280af20444098c0f106648c47398c1903d62a24835814103e62efc22e8ba880ab07ac38a86b6800701642c54001801e20444098c0f106648c40008003004e01543b9814a80ab))) (q (q (ReplayFast.packedGroup 6 0x53148d4800f233a014441288ee80a353aca2f8ef50ae1003e00d86d5000200545e88b590df6309400492110dd2305ca6280c100a246a428b806700962e3c358875d001e08348f28c1f0b5e2fcc5f1809f0a0213fc0358ba7270652f441292ed0666490c90390d700a501ae90891e5013e2f8c060858b02c608347ae8bf318022f445c7806b07e602845de406ba4220304542806b130a26044968e61047a166442e84cc80d7014c19982350222031c194405386420c8c0fd81ff01ae0364010405197a22d643748c170df6309428b86d524225314033814301822e3c54286b71f6207cc18984910e8a2e9c1998373177a451c96f83f3076a056c8d48c0125da45bc2d785cb02062f8c04f80a900a20c840fc82331afe09ea028c3b507e625fc4c28a37129e24b47308ec9111a40f42a98605024d006e0008015171e002490888190daa2cec0298b5900362f4437d86e9184a305c28b94c500ce030c00680d5062500369088517298a019c0618a390002079403b84910d62026c2c3806b0b8a20949218051201a06b400683d91d0e44dc4ef4051971e2cec5f180d305e203a4903913700a221445f9409b83ca01dc2488517298a019c0618a390c463fe40ae80a9104a3f4c41580e913be064411240778a2e531403380c3001e162c311806b9056179a00dc34300022a1436a84971bd2171c2e985af17c6300404f80d31bda274c4a2898718f20c94843820303f608dc60b8ff501f603e42fc86b704da068405581e50b1602647fc801b17e624c40f184fd0451014e004801524221b540f58cbf0012005490881eb00022cec5c786d5009201ac7398a391d8e12642488bbd10562f8c03b808b298a324c0f983151cfe056c5d383ad07e6523c6d9862f12fe17dc4a7805317e501de00a80090daa00fe322800117c62e3c59d8bbd067e484451c88252486481c7e68dff007e300431792b713bd01ae000801517a2002490881eb171e1b5460b94950dc20ccc1b88c25177a01dc04581f3174e0fcc21c8be301264bb402b806a812700045c78bd1182e4844a4a833306e22ef40f58c2500ee022c0f98ba707e610e45f180711802024c30090bc81270004908949506e22ef40f58c2500ee022c0f98ba7171e0fcc199809b1eb20b4c12b81f90642024c4bf409b974e48441b88bbd133628dc76487451ab101c60008bbd184a01dc908808b03e62e9c5c7866f034a01c4442899b012728dc27a8ec88117030c6494077893201da038cbbd1eba218402e87b92486481c4d18c1e8087069479b86770a1214b42df8135078100fe0f980c300f23c7c03380e129d24e2200ece271c16340a007cac7031d00260008015185500064198811102600240079231181e010c5e980010daa20d441e883b0dfa1bdc3728b5b184e30640f581090a2e3ec43b9875d1ce62e443bf807b184212440618bbf0a0213fc27d8da903e60c5459e804917520eb41f9801d089611341698e8d04ae01ac0fc821517ca44d404c948f12fe17bc4a78352803b2e445df8ba907e62a244ce899b1302253c89a8395072e098c0e383508003003c408804317a6204c607883324620024000808b013600fc061801d16b601c461d877f00f6059c61340719022003c00e8b5b007e02ac00480011806026c59e80931722010c5e985bd01160d1c4208a231ac235345f28a2d1286331c4098c0f106648c42f48c1901ee033c03840f7967a300c07b8e8d04561d9a038c811001e024c5c8809b167a0d1c0218bd30002300c2de808b108228ac6418a2318d2037401f8813181e2a244199231019601c405285390d85037677c946e80e3204400780931722026c59e80cb007e010c5e98001180616f404583471082288c6638a2b190635ec4098c0f151220cc918800900e2284405286c70d860c7c0628ce30a0211dc44587a8814b1274052401d807e02ac007881100862f4c0008c030b7a022c0498b9101362cf41a38841145a250c5118c691456320c6bd896b1026303c54488332462002401e91ad025203f406780cb034a007460c8db118ee127465980a599fe11c40e18078803b033c4088c0317a616f41a38841144635846a68cc710661af4052801d063e338c92140a590222f4c01e822d0b7a0d1c4208a2318d228ac6bd896b09720904776828b03620b944d885591f4900fe004800f10220004601809b167a024c5c8804317a616f404583471082288c6b08d4d01ba044c01f8b5b014a38e460c41298a6a14b426c403f9022204c6078833246207ac1b88bbf0ba218042c5849903e62ea418a83f3075a00fa052c00f1022010c5e98001180616f404580931722026c59e8347108228b44a18a2318d228ac6418d7b12d620cc116803d040631dc709838d0a9e12e4192824102f632cc09484410149044e007881100120004601809b167a024c5c8804317a616f404583471082288c6b08d4d17ca17a4413904a81bb003c40880090002300c04d8b3d01262e440218bd30b7a022c1a38841144635846a68be51026303c41992310626074c0f584b916b6080c4158c188137204400780931722204c60788332462030404d8333068a0374189409b800200242f4800f1022010c08988c717ca20cc91880c101162f4c60185bd1026303c4208a251446255c6b08a5f23de026c063849d1a9e33fc1b98f53234e0274054858b023a) (ReplayFast.packedGroup 6 0x19ca058cc1f0c5611cc2808c5517e501160078009004633a40a18001002a2a140ba8765183e099c132838f0c561dec02282392a8e162c5f980ab017e0c741a8892501922cea021c00f00460024674862b000200543b78c250eca307c3bd87790e8a006454291f522aa2fcc5d3850109f6010c24b8bd10dc2305c0588045104a30b40708739140e291c7588bbd01db334c43840b1a2aa2e9c8fa8bf316ea070c4388cd3104a01d65de8c25183e2a1461691c301c2377ca328a4306a2280c7104043801e00240118ce90c56010c0b288708087003c011800919d218ac2c5402380121b5400784330002005403a8ba70012008c3108c010c2e2fcc4348eb300322dd400786d51a761ad45e8944503d2307c5ac86fb184a339c6eb8bbd185a0ebc02140758daa003c00480231d660bb400080150c2e2fcc43486210c5600645ba8d3b0d6a1acc5e881e9052a12442bd858116b2012c1d483a30dd21bec09983f1111e305c6128c2d105a339c5c783870382046c00b4023801e002436a8023020e21ca011c00f0daa519c0048001002a307c43983ad174e227400c8b75150a003c36a8d3b0d6a1acc5e88499021a334c38682a10286056c5de85fd17e601d4600917d01e623746168be3184a03841fc86430046519452185ed032901d627d84ff0a02000400a8bbd001e2e9c44e801916ea2a140048043185a232461286e10df6305c5ac81df105a2e3c61b83f3008a0e544a7899b08963efc202404584c6099c0224043800200545d38a8507f20da43198a43129e255c0c192c68033003c65a8008801f000400780152695003e0048001002a30340078be3003230b402e91e117e6309446a8c3515ae23d43768151008620b45c7940d009e45ec2e988cb19d60f8ca81404f80022f8c59d80d3177a0cfc600809f0c362adc0d28d4d1a7a274c2968945130e0a748da4043977a1804314862119d6300430d882d00fe2e3c03a8b3a8033002400a8001001e2f8c6068a8510ee013c5de80b116b223d436e86f5184a305c5e880e901da180430b8eb30c422fcc1428c01273e027c00c80f7174e40ac5218a491496255c730890b202a010c9ed8b3a80871e1402140f780022fcc67580f7023a17c44ab8a431bc6467a07bd5132a9209b403c4019801e0004004801501da188404f804f10ee4e7c6008eb3050a02c447a8c250c56347c30b8bf30c0230345ac86f517a203a467586dd182e2ef45f186a1150a16046a88feb077a307c27d8019174e458caa483f1023a24bc6964019a056290c4ab8a03202a17c40878019025503b60048001002a02c447a8c25181a2d6437a8bd101d233ac36e8c170daa03b443987771a3e030c18a8cfd0c9a1b4c26e858681db005447a8c2510e6275468f40e98c521dd424993e8816300040048015009e003c05883ad07a233ac1f18ba70a0e18a406c80e901da235424985d30ad253640c440ed9aae0022074c00116762ef41fc887717c62a14600939f013e2adc0d28d2d1d8229145218a491ac6253c7308599072e19dc23c85ed0292049a06cc0c1177a0fe4314887717c621f4047858b18024e7c04f848d1a5a29145218dbb1ac6253c0ee859b20ae0e5a058c001001200540278bbd001e2f8c60680b100fe00045f180091676035c5e88a7d0db6305c4168b8f1f9a37fc600864320ea2fca06bc00101ae174c6008fcd171e0d7c9a983111d66030c2bf8d1f27d2019a06bc0d5143e30047e68b8f06be4d4c0d340d58eee347c759813c816300545de8877184a235461a91c3105a2e3c903807f16763f345498c01130218842e98a4510e643345318c1f020a2fca03fc0c12571013e00480150002003c5f183db016201fc5f980d5009e3d941ee8c25186a227447a882d0e4e01ec5c78b3b156e1cec0698a6680ff0f6c00a93631b2a309403f8c3481ab00542f480d511ea339c61240d5802a02c443b8be30e4e2cec06a889d11be238461a80e1156e20b410c80d3171d035600a80e719ce30d2058cce711a9003e0008009002a30340078c2523c2474c0588bd10dea1b6c5ac8c17232600248b3800116762f448f08a850602216444e88dd11be30040508ccb177a06944168b8f240e0cfc6b48a451492292c4c08e611216445c19086771c9a144c227844d0556054c1088495026d02c600480150002003c61291e123a630340588b590dba20ac60b40b18b8e00240008c2523c208b48b38b3b1056305c6ab8c01014220bc8c98ce7171e481c44e8029177a0cfc6b480c3034a29145258d1f1302242c88b8321089e113435f820b051a0eb40d5887312ea18040f1852d23450286600862f0c6637845f9406b8086051c22640298b0e3acc43481e70629003e00a87d100510026004801524a5002600486d5002a484400780ed002a003c0008b5900d62f44374894680d7000400a8b59001e002490886d500d6030c69d877f184a1b8c4a3406b8002005400492110daa37a42ed8b3b0ba6171c04f8be30b5e125c007858b00d607b40f28ff900ee1aca04dc9e713ca358c4ab859b20ae17c203bc6010002300490880590a4e45943168bbd25da05740d2867713ce358c2cc80b10b3501ae24b858b1fce006e02c8314801f002400a92110daa006c0288185001d0146060837703d60c4a007c001002a2f4400492110036030436a8b590df61ba46128c170a2e)) (q (ReplayFast.packedGroup 6 0x2f8c4128c2d177a006459d8fcd01fa32ac6004019800200545de8017001e004c65a8b75105a2e3c4158be3104a30b40c2823124ea3004050939f1bc639d452280c71302358c4da859903f2127467f86d3016a02a43c4858b023a1264a32810d025a2e9a00bc001002a003c0098cb516ea20b45c7882b17c6209461686010c52185c3158eb30c422fcc67494f51802028474186b51aee12442bd858117a249d40f4889d013638440258c2519ce481c1c390c9002d004e0008015105a2e3c4158be3104a30b4542934b0026180431486171d6618846758bf3050a30040508019177a3f347138b3b148a290c06090b71302255c95c8095062a0ccc68185f116b23fac78281ff023a05dc3a09549183e01cc5d3401998022fcc5c78be3185a339c9278c2516762adc45680d313be214410c83f11e020382009c001002a4d2c4168b8f10562f8c4128c2d0026006459d802301fa309403d81a914523004050808f21e637b40618d6318ca291402240fd80022e3c6168bbd240e2a4c4c08a45238603ae6b48a630c5e00fe2fa8bf2803303040c684eb0b15004e000934b171e2f8c616919127ce21cc4c7889d00ca0eb41ed8ba71c462ef49038c1f00262d6406c8b3b004636cc61289811e31004e000934b10e60f6c9038bbd27ce30345f18c2d18ea30946ab80e9014203aa007c001002a20b45c7882b17c62094616800f16b2006401f934b0026464444e80fd1676034c0118343184a021431088e110e6263c5de83ad174e37dc68690ce81fb46440008be3185a030443e80a101925034075c08f01622f42064ceb310d22c9a058d191113a2e3c6168873131e0f6c7968bbd240e291419e89811ac6014e2518043a07a014a009c001002a4d2c009804301820254a0691aa812b12fc7594043800200549a58013171e2f8c6168b3b01a6008c1a18c25010a18840d48bbd00862a4c5e88a7d2236261401e858b128654a2042c00116762f8c60080a1156e22b46f68dfd1ac62e9c52294a5008b294460f403f8032000400a800f16b220b45c7882b17c62094616803f0e8a33a43b2876f0c56307c61280e1008a2cec0698085092e37a4666858b0b5e30040ac88ad0bfa0862042c00117c62e3c59d80d3184a32d45ba8c2d00122f4453e8e091802294c5de91c3139a03ac10c4045802a06141188bd11c12300201fc019196a003c00a800110562f8c4128c2d105a3a0c35982ed009612641b58eb300ce2274439915919a605940ad816119de481c1c385fd0b5e2fcc4ef85a910a100660078015000220ac5f18825185a20b4615923124a6079484086b70d6a125c24c874517a200640608373062a07cc5de9137054a39fc1f5815b174e46a42fe8c011eba2b7c6b88ec880330ccc0f2801516b220b45c7882b17c62cec51c838d01a600f496980ab0186448c03381f9053209ea007c013105a20ac00a8001042a003c615923124a639cc61d889503ca014413d849709320a64024803f04ae022c3ae82bd03e60a02007c215002600544168b8f10562f8c4128c2d001e4d2c0ee8dbb167600640248cdd008700546168b8f2696008c6128bbd240e470c5498fcd130230045228621027e43349f380890eda307a011cd5719ce30047e68bbc803307746dd8b3b03a2096412b81db06e23acc5de8085230a3f3446e8c00801f085400a882b17c62094616882d03be51dc81086b70d6a074460f8c2501c2125c3a2809504be1ce45038a4714a230045298231010a4c72004c0010012003c00a80230e8a1d943b78c1f184a010c44e80450162305c00c84970d622f4437d8b59042a03245d38825105a07446168b8f04be03842d68fae8193000400a800f0012008c3b78c2519d218ac02280b1182e006424b8bd10df62d6410a86b103a2097c021889d0eca307c3a288251056429c6168be317e603842d691188033003c004802319d218ac022804310ce1b5435b81cd00320ea40ac858a80330004007800900461d943b7801519d218ac36a86b7019230b40708c25008a077c5ac86fb17a240ec5f181c30086227460f877b0e8a00645ba8ba72a8e2fcc28084ff09f6446403a8a4311c2280c39c8265009a176c56740c980020054022800f0012008c3b78c251dce02c637086e317a20a4c5ac40458012008c0218867001e33a43158001002a1d943bd8045174e03dc79a40458002005400480c90046003c3b78c250eca307c78e8001002a010c00480c9119a2ef4a1e8001002a00645ba8043001203244668bbd075e003c0118765183e1d140228739227a0e52022c001002a003c00480230eca307c064805d17e613ec02188cd177a33a4058801916ea2a141318267008a0d44a2040c98002002400a800f004633a43b280b1008622743b78c25183e18ac00c8b75150a30b407080c9177a03f45d383af07f25194758811d148617f44a78a0317e60e5471084fb04ce0d4207ec001002a003c00480230ede309402188f3199a2f443708c1700322dd436a8231185a33a431590a7105a2fcc5c79207002d0326000800f0012008c3b2876f01c2010c433889d002a309460f8ce90c561d144708c01014237945228a431492280c730873904be03245d383a901ef056471a812c8193000400a800f0012008c3b28c1f0e8a1ce467480b1008622743b78c250c560e3c71080450a1a13ec2848bf31ba2) (ReplayFast.packedGroup 6 0x17c47bc8053828a0c7201fc82511e5008e918862118024d2c3158ce91d661804612804b17a237ec007886f174e2ef41d682a10d7215ec2c0882d171e0e1c1f990c919ae2cea00cc001002a0034001934b24621d94366873a8027334c8ac8bbd174e0fe41798f80801f21bc0a6886c800700544158073003215f40018cb500022f8c0078b3b104a20b40098c2d171e008c61280fd07b606a4439808500f62d6200cc82d000600045f1800f167601cc006803f0e1e1c2c2f38621035200642c580fd19d614948be403f800632d40078073001a00fc02985e71aae1cba029c00117c6003c59d8b8f01a6000c03985af001a1c2427485d3184a162c87c8c010c023acc05b886917e6395c769831108b22ef201fc003196a01cc006919323221cbc27480950b15000e0008be3001e2cec039800d24a61c0c3828bd116b220b45c780030686034c01e85af00120004055857d01f2448c4a0893b03f635ec6b081291bda127c317809d007d000e929800f00e6003438185e700022f8c00680b1105a1bfc382800f00e620940298c990d72000c18a40b183da1abc0a5405380022cec1c680fd062607b4724400f80e617742e585d70bb602c4000800d24a61c145ac86ff184a483c4168b8f0b5e30ac0298bbd017603042c5955b1eba003a05dc5af0c02003e00780f480a700046008bd10ab2027c5f18a85018200249c18373174e0c4c0f686ad0d5e51149919547183e18045f987491c22014c4f389e513d21e446b189571d12223480a82b7063902c603985d7000217742e5809f0bb616bc0068cb5017602c406483db00f621ca064c00d000201cc2d785dd0b96176c2eb809f196a02ec058870b104a30b447982d910e20eb41e880d9174d02c65e88be316b21cbc8f091930fe620b405840bb996a030400086010c523acc67580b516b21cbc8f08ce7185a4e7c5de800f137e2e3a007c3ff001d02d61bb91e680e701cc05a916f1d6632d40608fed0192004a05ac015000202d44158be2816b000400a8b3b00e600342c780b5156e29f43108d5703521c3c6128bbd16b20d54171882d171e02ec5d383f31b6626044ce80e7075a33ac1f1844b0ad222740c440e7802a006403940bb87a2006205ac82d00e602ec1e8858f0002005459d8cb5171e02d430086171d6618845f98c01013e35344e589570be20474a898012816b000400a8b8f00e602ec1e880b50b1e2cec65a8c0d001a263ca038745184a039c74a81a900f630b4600809f16b237b41a189d31ac6261c5228c7914a20fc460f916318c24f4c3b58feb0f8e4b4a073c871113a00045c78b3b01fa000459d8bbd067e30942c7800900ba45ec5f98c01013e35340d289cb13a634f46908945130e14b42ac80fb053a0c94027822f134e007c35440bb816a163c0008015167601cc65a8ba720522fcc4168b8f016e02ec5de948f0c5e027c3218d57185a1a0c4658520817733ec74a80ba816f00045c78bf3174e163c59d8621013e523c5de80b716b2039c0a880bb913a277a05bc6010b1e0004310809f180235344e589570be2048c80a89d3130e523c5de8eb3050a2a141a18dfd210e30b418e83ef183d02d600080151676034c8cf409d80020d0c06980f9224624ec0ff8d611bda00142f7891d004101ce0008015001a494c3818bd10e0a2d640398b3b007a28e437f8009105a20ac5c78be30686034c04e80ab018603e48918941127607e40ff81fb1af631a46b0812918f237b424f8ebd02fe18bc04f849d004229e467f8099123a01940f693890bde045c5f9409d9aaa161c2c4838d0a461abc96940738002005400692530dfe30943828b591856002406084c506e62ef48b785890d9a209429186af0d5630b40f9873b174e319c60f40538ab22bac6e34045915a3afa021c00116762e3c5f183f31b6625fc4c2894f125a0e5c1d68019013e2adc6f64019800218846ab913b22f606a407e8b3a802f0d441cb400d80020054412882b105a30b45f18b8f002e30ac9189253001a006444a8b590086027c022924f06e601644c486b2808b2cec51c83431bfa37b45d389d3130e31e41f88c6115ce057451840439c92188ca7a8581013900660008015105a2e3c4158be3104a30b45de9137240e006459d8a3901a63f344288c010c1a2fca00cc601002a0004028818516b2006493a800e803303048d48623097e28c2007c33d00022f445f18c01013e15546f1852d148a26046b18042801b005400b925324620004615882d171e20ac5f18825185a00345de9137240e03ac52289811ac62a4c59d8051030a44ec5ac8bd124ea027c19e8052801b005400b925324620004615800f105a20ac41280191472011403980b5092e124403c8587062a02742f3800d037247240b580f7025e277a05ac6b329ea3c2c0334073802a00044158be3105a2e3c59d80d3002e48c49298a39104a30b403184990a2e3c7c2c591c901c208649a180bb0be901168cc84990d6e0c342c540198182493c2c584992331005e0078001002a20b45c78825185a20ac0098cb516ea005c00c8ce7016e294c612889d18020284022818517a2156403983e70d6501ce44e800900021d14674876510ce02fc0da8c1f02d63da407b8ba6808b30046128be3185a2cec55b80d31bda0ce46b18ba7148a487c52890188033005c0078013000200544168b8f1056)))) (q (q (q (ReplayFast.packedGroup 6 0xc60b8a85001216242d785db030e2cec023807701b6001c0fe82010036297c4e58d63146e279c65c86730cee14240d2819b177a078c8b289c302560eb42ae875710c5006e0008003182e00240c3800d17e62a1406880cd099e09f42808ecf19a9001e00085890bb62cec2d781d3001a2fcc0018c170012006c0638051000e127467f809b015219dc08e80f101de17c411f896d13b9014600489cb139e255c64185f10d8e047424e8080803700040068bf30006305c0048a5f216a273c6b1849d1906279c36286730f12153427887130e761f9a005c019000200345f98003182e2e3c0058bd1006a2d64101801b03da0794724836d18022f8c02285890bb62cec1a18e76808b00045f18009018201e459d8ab719fe034c24e90b48037000460b803516b2080c5f98009003603040618b3b0d720d0c3a2901f0efe307c3f38c250a0213fc3c589f713fe280c4c38739064a31dc15980cf01a6032c0108be30386024403c401b80361ae201ac71b188d002e0008b8f003232d40068bf30006305c263800b0b1e129c01a8b5900a207ac59d8ebd139e320c02a85e7158e011202ac00100aa3924612845300770efc60f4035894e3f7c6d88b3b13fa03044968ff702be3002005c4c700022e3c00c8003182e2a140048be323ca2cec005803516b20d0c101803d007601740e98d1d047e033c0658965193a31a46d88e1301ba1e24238874304be24aa02ec6b91f761ada01dc0030032131c01d800123ca2cec5ac8cb5001a305c5428c1f007e074c029d2df008b18b429386b8807f00f410183430012347411f80cf0196259c4b28c9d18d236c470980dd0e6e0724238403583d60dc435c852720bd002e000801917c6479459d84c7171e180465a8c2b0006305c5de833f006a018c30f8527180200fc60f804503d61aec38a8c251d5a2864005404580022e3c59d8bbd067e32d40068bf30006305c5ac8203003a3a5c921403f800200345f98003182e3c7c39d86b903d62d6439682030f5a0074616403580022ef400c91e516762e3c3008cb5185600d460f83651c92019c60080c3007e07ac35b81f30e2a2e9c61283b520b100fe00c8001006a307c1b2806702d2030c8f28037871a0c4201ac001177a00648f28b3b098e2e3c001803516b20e3401b803b8b8a39242c480270e5a53d201bc03d0002000c60b82030e620cfc3008cb5185600345f98a85001230043168061018605740b48313234e3cd40e98ba71a3a0ed4065846e806b32d400681eb006a4b7c316403583d600045c7801923ca2cec5de833f0092180465a8c2b00aa17147248057184a16243a494f50d72016414c829f006a225c1298ba703f20fcc7649031064100d60008003182e0024125882726ae30b490380790076373200cc001092e12642c0898917a20ccc00c92df03e64b4c18a8067174e0eb402c8297050a00ce65a8001001a2fcc0018c1700121d0460f850109f6005c5c78829105e30b47008be30f3a321200bcbbd150a0fcc0118e97185a3804656879d1486344c4a78209002d008e25383f30872299459d805116b100664c483330922000424b8bd10b0212640068bf30006305c00481d303da07ac0f28e4900ce2d64600815d0152031c1968b8f04060c9468e8985007a24b459d8ff7006a2f8a006c00305de00349189253003218647fc861503da008c518877f00b20ee420640238a3635b200cc00d24a648c4000805d185a000c1778c17001217d431780191e5e4d0c2d7858b092e2f440118c1f0f3a337c76e40238a36362200cc5f5214e3c7c019400d80020174616800310b2185c2fa862f001a4d2ca0e889d0032263c8538c651a3e307c97c80972736290c5018b13082e4fcc32788f280330004006934b283a227430b85f50c5e17f408e805d185a2e9c00c8873075a0f6c5de81312055006630b93430b1611fc000800d269650742fa90290d0e30045d3889d181a206c31785fd023a01746168003182e2a14004874510ce00643af8443184a23cc0a187931b0e21fc5c78069148a290c5238409008a08b44f98e07129e3a241cb85090d523b643ee828d03ad0066000800d2696507443387450c2e4d0c2c5847f0bea2274606862f00ba30b40018c170012307c76b8a4513e61aa40e98314801b185c2fa862f0bfa000402e8c2d00060bbc0048cb523ea227400685870b161a1c24b849918022f4400c87450eca1dbc9cd80e10f96309200cc6170146056c086400d8c2e17f49a18159014e33a49b14003800200340018015246248449a587050dfe00645f986172ab617d4395882d012d006641280230032000400a800d00064d2c37f8c250e0a2d645ba9231001230b4070803714a600fc5de82e310562f8c07287510a9a1d1401c801310e500de000800d000600549a586ff003230b40708023183e13ec27f8c250e0a2d643818bd124622a140048c01014215644568de51486291c4a78e891f460a3c3a2803710e6487c30385ed075a2e9c13092c6807f294c44e91c310da053c355858a806f00046008c1f184a2a1400480e10142468c43f8a43148e255c74485f11ef205bc02940238002000c00a800d26961c0c38286ff004622746128bd12462188460085591d660a143008019183e2d645428009105a2e3c01b803f119a30b407080a1234621fc5228a43148e26044ab8e890ca6) (ReplayFast.packedGroup 6 0x305c0048e13099627fc70386a5130e285c6ba8aab113a3f045d340178002000c60b8203000e30343c98d3313fe320c4c38a47002e527c5de4017800e494c00081a919f602846ec400b80022e3c5ac8007181a494c0068bf30006305c0058c01002e008c5de8ce7184a00646418a47004e36d461640279d2a02540ab40238002000c60b800724a630345c7800b1802080c0068bf3067a007461691e1184a00644ff896d130e1bbc55581d314de2e9a00cc0010006305c1018009004d005e0008003182e001c9298c0d16b22e3c0058c0100ca080c00480c116760d0c00b8c2d23c2309400c8bbd071a008c4ff80279c2625243f34023982e2e3c101896d130e0d9c55581d321562e9a00cc00724a6478400080c1167630040068bf3000600241f787e713fa209c4968d4d17c5005e0008003182e080c0068bf3001218cc013801d19062ef45238ce7184a1e4c046400b8c42355c0d48683184a2ef49bd8c2c800f00040018c170012001c0058b8f003225cc5e8913b1676005c5ac82031fbe0d0c5f190bd0b8a030c6688a7900f207b44138c2d0046009c4ff898718ee038c1f89283174d009e7098f970f122a5c60f40238032001c0008003182e002c5c7913b167625cc5e8801716b23f7c5f190bd0186171453c81ed050a160c24c8343071a451c82f90ab075a0a5c0198ba6802f0004001800700162e3c00c897317a2305c0f580170b160c4c85e849906660dc45f181f3177a008c5d3401783d6000c003800100162e3c00c89732276012459d8bd1196a30ac0068bf3182e030c0138be30b8a33442c18a7900f2126402b882700fa30b45de833f002e07e46708c250e2a024a00bc001177a0a14615938904f62e9c13883b5183e140427d8016804f030c0f5800122762cec5c7897317a2305c00484a701a616e475e90b5139e274c0fc8c83130e009c24c8067092201e403e827b04de0a5c197830e804f030c00080bd0d72407c01d8c24803300040058b8f000e000c60b801903d607945ac8203004e2f4424b9039008a162a013c00100162e3c00c81eb16b2000c60b80070406006c59d834303a62a14004803f007a307c68e823f019e032c4b28c9d18d236c470980dd0f120294043873a80370024000940d22de2f442d785cb17c6027c0fa40198002002c5c780070006305c00c849709322f4400d80c106264b4c0f98333177a2e9c011903717c5006e00c8001092e2f4424c847f1802002c5c78cb50006305c0048b3b1996006c5f180d3094e3f7c72c8b590ab2309438a802680370064000849717a212640068cb518563d74600800b171e2fcc0018c170012006c0138c251cde00d40618f1f104e307c6ed8c2c806b0c5496981f3075a2ef482c8ba6804f00046008c2b0fa2022c18992d306664bf4038401b80321244000849717a212640068cb518563d74600800b171e2fcc0018c1700121aac4138c2d1fa618cc0168c250e2a2d641018343120a007460f8bbd0e764b4c8cc87f1018601e49538066803300340008cb5185630040058b8f000e2fcc0018c170012162c06080c316761ae435b877f203e30947378c1f00322f449918ddb104e490a00cd0390e362f8c5ac851f1a99002e0008003001a32d400380190016006c7da8b3b18562fcc60b8a850012162c2c180c30b5e20bc35c882917c64c8c04f87450efe407c6168fd3069a309460f92f91616134409c8b59120a034406681fd04f9006e7da8b3b18563d746008bf3182e125c24c8bd1199649945de92fd034a2aa476f400b803200040068bf30006305c00481ed03d60794013849709321244005801b0096019c06f8361137e05840884027804e07940f68019000e162c2c1801b00f21f24359402783ca006400380010006305c00486ad0d62162c2c1882f1052030c03c85af17c6027c6168f1f0efe33fc97c8c708033001c000800d17e6000c60b8009003207ac4b9913b0016160c01a85c5004e2f8a005c1eb16b22cec5e8803d001500d64b980bd0e5a1aca013c001000e006489d8b3b12e62f4465a800d17e6000c60b86b1017a20a46128c2d23923f4200cc00712e63ed465a8001003229541af905d018620bc0138c1f266e406c24c8f90804f00045e8800d17e6000c60b800917c629f425384d1020100660008bd1000e000c60b800916b2006402e86b90d6e307c39680270efe1fd43f9858d062a42f40b08699105216bc5f1862f256a30b200cc00117a23ed459d803d001a2fcc0018c170012002e23f8bd1105220bc6168be314fa35742538fa8800f32d400680030032002c00392df00a6187c01a86b90d6e1dfc8cb872c806b0004005800725be000c0068cb50032014c30f80af177a39247dc8bf3182e002401a85d316b237a438986b9105230949848745105e30b46ce875117c5001e0058019196a00040068bf30006305c00481ed03ca3924600800717a2006c2c485af022a172c4df8be3013e01647fb8cdf1ac61e2452288290e7630b47e98ed7183d006e000800d17e6000c60b80090182030c03c8ccb00ce20a467f882f185a12742618be309a2123c60f400783ca07b472481eb001600640008003182e00241b68be3013e001c06080c300f22adc03388291eea33fc6168c25093a4682003c1ed1c9200040f581e500320db404f8be3098e30045ac800b0c0232d4615800d17e6)) (q (ReplayFast.packedGroup 6 0x468c5228a43148e381c4ab8e890d8a17c402f816f028a0aac127401d800200645e88c2d000e2dd49a59231001a2fcc0018c17001221cc802874519d21dbc60f92f9184a140427d8c8517c6006c6008a5301e6171405f900b19a22b1c02480b90d56070c03a8ba7105e0ea413a8389039e0bf200dc7cb0cd500661168001185a001c9a59231001a2fcc0018c17150a002466680a1001621cc80288710e8a33a43b78c1f25f24e6c4798143184a13ec4828ee1148611041558a03082a0a1c39c400b8e3618ac00540118e3640ec20d800b99d201b2003c001001a2fcc0018c17150a001c929800b002230948f08d572326339c6168c01113a2ef4319801901d233ac03f8b3b01ae06945f185c7105e00a406a8b8f240e030c4398e27067e019c3008a4314960074142802312ae242c105806b0be10066000800d17e6001c9298011184a47846168d57180218cc6738bbd23262274005801b075a0f444348867174e00641fc902b22ce290c5248b3b1996253c73081a51a020e5a00dc00b00fe0024000800d17e6001c9298011184a47846168d57180218cc8c9889d0006305c5e8853319ce2ef40058b3b1996007c5c7801b15e5007e1af8c3d06223acc0618d1f10e5006e703898100022ef40d28c2d0c662a140048b8f240e389c19f80dd1492292c88b8e61121608442898cb9089a113c14681348023002c0039253000200345f9801f0036300401b919102ae2ef401e8b3b002218047598869187a2e3c72b8e96802300040039253003e00dc0ab801b007a1f44006887327ce263c1d6803517a2004441489c8806b000400f800d17e6006c6008003182e00d40039253006e055c5de803d167616fc01d403d800e494c01b91910002006c6008035001630340018c170012459c5f1809f007a50345e892750ab2129c66f8daf1d9d00f60608eb310d202d201bc01b003e002c0039253007a0dc474a88cd006d00f63a280010036300401a800b000e3034929800d17e6000c60b8009177a00f4060837722ce39ec5f1809f1d6650345e892750ab2129c7fb89cf1ac614f474489e709b2120c6e2843f0cf500f60008bbd007a131c00d801f001600345f9882700021f44116804f071500f60008b3b0036300400f8035001a2fcc0018c1717a2332c01dc02513ce358c019cff71d2d00962ac8e028037007c0039253000245ec8be801b19d600cc5de401f806a1f44005800724a600040068bf30006305c0048c2d0f26007c310801b177a00942638c850e4a2f8c07985c522ce160c3c08b3b009200ec4398309061a03fc12c82bf21e100ee2928ceb00ce079c61e829f171e095c19f81f919c10096000800724a6007c00d8bbd0c4219bc0018c17185a1e4c01a800b181a00345f98a8500122f442e9940d167600f43a2803f19d6160c245803b17c603cc0448079050a079c61e876d0532070c5c79207183e00944408dcd0a0213fc27d8ba7148612b41a8894f135e1254762403b8f26190c88c8a45148e2924703803b148100fe31085d3058900f631093e709262a3a01dc4790a6a3a243c987dd03aa1f6c17085090ab6270c4e289ad03c604d4256811f0332100c0688180803f00040018c17185a1e4c01a87d1001608b40038c0d24a60c040068bf3150a0024600863310fe29145218a4713e6381c4ab8a031d1234cc52087530a6a00ec5de88f314c2464460f87451dc2323c49c8dc703aa097c0e38269003e1aa40e981d7004a40545d3403b8016001c92983db00fe001c92983db0002000c60b8c2d181a1e4c01a800d17e63004319887f148a381c52084790a6a34cc5238e891486280c0058009007621cc3a28dc703aa2f4403e876b0022307c334804c807718a403e40358fa2001c9298001006a30b48e188ad0036300201ac00724a622748c8800b000200d45de8371003633ec01bc0b31fe500d60039253113a1f448c884410c36188416c80338a4a0004003925322f60f445d38621105221f42c185af0b8a000459d8b8f000e494c0068bf317c6010c2f7948e804f1e4c3a8401b8c4206a200bc2030039002e0008b59000e494c0068bf3001620a4616882f17c6190c00b86010c5218846758c01137e2cec55b801b177a4e7c0d28677004727944f18957198e43d48158ba6803720bc00392530c4218a467589bf156e00044148c2d001a2fcc5f186430006305c0048ce71b0e4a04612858100f21e4c638847c802f0004616800d17e62f8c3218007181a494c0018c17150a002400b8ce707b606a467d924f184a023c44e8b3b0f26061c10c8cd513f2034406684790231005e0008be3185a001c929800d17e6000c60b8009177a005c61291c30f2632143a88bd10e8a46449f3813f11e5005e0008bbd185a00345f98be30c86001c60692530006305c0048d572326023c9cf81870802005c0fe801910ce1d7c0c68c1f0a021e740264019800e494c6ab8001185a000c60b93e7131e03a45d383f91979005e000800d17e6190c00392530006305c00481f5120a2f4460f80e90ebe4f9a005c00116b2001c929800d17e6000c60b8b8f0406002c7598017184a47846ab8ce7185a300400d8bbd05fe007200bc00724a6002c75980010006305c5ac8b8f0406005c6168e95177a00643c4878b183e298439d88cb10ce319400d80c3006d00661718001171e001c60692530006) (ReplayFast.packedGroup 6 0xefc5e888291fc62e3c2ed8203009d0086003923100024d2c6fd886510d2000c60b800f119230940048027183e1e2c4138be3077e2f4424b800b0d722d645458e13211e2e3a00cc00f0002001c5ba9231001a2fcc5d38021119623345de80230c02006200ec025183d00660008019003a17c2011c001001e001c9188021119230944668bbd11962e9c5ba934b001a2fcc0018c170046009c60f80190be2027c014903b17a1009e0008007269648c43b280268053000401540238002001c5ba8ba7001e48c401088cd177a0ebc4648c2511963004009934b001a2fcc0018c17150a0024303802310e640143a28ce9183e1e2c718849d19fe00a40008bbd2696002424b805b017202fc3318b3b069e0e445ac4023800200345f9800f000e48c44658c010c0e14344648c25119a2e9c0098b752696000c60b8a850012219c0138c1f0a021e2c7188023093a0f9467f8285054204ac0168bd1092e3f9ca1c871b01322d648248228805b00040038003182e003c91888c9184a219c0138c1f00570efc74b4027801e0004003934b2462000c60b8009004b062c39d8bd10f12354c72d402382ca00045de800909fe1e2c718802300b62f42011c16500c2181c2868a85094e2f8c67785af0b962cec012834b13d227bc744890b1f7e107a010c001174e004c007800716ea4d2c918800d17e6000c60b8a8500123e4c60f801f177a0ebc00c8021004617c4300886d0e8a33a43b7814302ca30943c580271802016c014cbd11b8e28544a7801104ce0e62013c0011f26307c85e8be300b60efc5e84023800e48c4000934b001e007c0108eaf1f26307c0018c170c5e008c310868322fa053c033876f217a05846128be30d2e0efc2e98bd08047000400e800e804300bc437401f8062055a00cc9dd12960004a1e839c8027003c000800716ea4d2c918800d17e6000c60b8a85113a37ec7c98ba7183e140427f801310de055c43683ad177a18047598285003227dc00d801f0be227744a58399072e099c13283f7088e008418e80ad02a9007e00780072462004c8be8001003b30040068f9f17e5006e27d85010012048c1a88121063a1e7c1034019800e48c444e80012696004c4368eb3050a18040078157177a21bc1d6917d180200345f98f93183e37ec5d38a85129e005e00b839507320fdc1fa802a802f255c7cf810e80270004003934b246222747c98c1f1bf62e9c0068bf30006305c542874519d21dbc0a1862b184a21c43c583ad02ca0f7c5de861b217a2f8c02d8bd1077e27dc501801104ce1ce2008c78b09f614044a78a031c421ce41a88265072e0fdc18e400f8002001c9a59231002222740078ce90ef21dbc31580ed2385003e44e886d001e18849cf4011800230b40038b75269648c40068bf30006305c004801116b200645e8801b004632145f18017003a320c523887f014218846ad85c5184a160c24c8012803b00045ac8003182e002470992aa802f00040018c1700322f446168009001a2fcc003801116b2006c0118c8517c62dd4918886f10e618043108c01003e339c5de9053002e4aaa00dc001000e2dd49a59231001a2fcc0018c1700121d143b2876f183e309497c801b190a30045f18a53177a37249554019800200445ac8c2d000e4d2c918800d17e6000c60b8a850012125c3958c1f0a0213fc27d879d00320074439903b0e8a33a43b78be3028630943218afb004e0c5c4828bbd00de07f4529804d0bb626aa00ec79d09f613fc2808001150a00243008eb30c420a14a1c8c010c6619ac4828a45148607f470389570d8617c424e8cff01320464114811f025500660008007269648c466180010006001c918934b16ea30b460b8011092e1cac60f879d16b230940098629007215842b4836f09da3f8a008c001185a001c5ba934b246200345f98003182e2a1400480190052008c00e84970e36004400580830316160c66680a11fce2f8c60f85af0bb6300443f870d0a0213fc27d8219167629145238a49007203a40688e071d1239842a68c25051e1352014ca850e8a33a43b2876f02860f541ef8c1f25f230945d38bbd09fe13eca328123080a17bc770401d80022f4400c8c2d000e2dd49a59231001a2fcc0018c17150a00240118c8517c600745298d5b01e617145de8c2502ca29e414283d3174e0fe47589465024604940908ebb148a291c29a84791c0e3a2420e850f0a121f6a00ec0010006305c003934b185a008c00c83ad246200345f98a85180218cc43f8a43129e255c00e86010c5221a466991591f262ef45d38c1f07f2064a00ec0010006305c003934b185a008c004800d17e63004319887f148a381c3628a471d122f4400c822d24622a14436801d0e2a3094479801f0ab2017c220850d0c0e0a3c1558414803b00240008003182e00345f9863310fe291470386c503f2001c9a59231003a2ef4669846108ca126412d85830b16042c02440238f121e74766401d800200345f9863317a2001c5ba934b2462000c60b8009190a21fc5f18a491cc2007401184990072160c2a685af0b9619ec0d28b3a804745640338ba702ca3dfc67785cb167500760328061021900660008007269648c40068bf30006305c00c8bd1003a18043158eb30c4233a40f4886f003e1c54649401f801200046168c010c6614cc61288f30f261564016844110fe))) (q (q (ReplayFast.packedGroup 4 0x2a142f88017174e4f242a687e10cf20b6c0d1819d0639005e0918121003a08f2005c0191c0e285c4ff890b12da27f449689f712ae004c0078001000e2dd49a59231001a2fcc0018c17150a0024300862b1d66188467482851802055c5de801b183e005c612878b004a2f440058b5920a60b8c3f08023004201bc31a846702f217c2012c0010065008e3108c0103460eec02f845117a20d240058b5880431e2c27d84ff00022ef43108c011d660a14542800902ea116c202831d12222f440058b5920a60804120823b00820c0c54a4017800200345f9801b183e001c918800f269618ac6748157177a18846008eb3050a180400c89f7129e2a144648da11bf60eb400b8ba6803b0fd418e401b8002001c918800f269618ac6748157177a18846008601003227f4730800d17e63e4c0c588c917a2309486f8e5a8033003c0008007269648c40068bf30006305c542800900422e9c00c80230c563acc674828500360072011c00100422e9c0068bf30032049409185ed0bde004c0078877000e2dd49a592310006305c5428009004e307c28084ff0036098c1db8e0f184a1f9c3c5874d1c4203141608a091426252c49c87dd072a0aac1be4021801e0004003934b246200345f98003182e00246fd88cb119a23246128027183e1f9c010882717c6) (ReplayFast.packedGroup 3 0x26466801e800b0004003923100164d2c81d8be30006305c0078e0f184a1e2c0068bf309f613fc00c8e07142e27f44968013150a002400b874519d21f740a1840500b63f8c05f85af000a2cea00bc001000e002c9a5903b17c6125c00c89ff130e003c5ba800d17e6005c2f6860700360ff41c5401b8016001c9188873075a00040018c172696003c7078c250f16004c00480191c0e285c49c800d17e613ec27f89f7129e2a1418e840502761f8439a854d07324f245d340178016001c9188873075a00040018c172696003c7078c250f16004c00480191c0e285c49c866f2076027c24b89fd1cc227dc4ab800d17e6)) (q (ReplayFast.packedGroup 2 0x644fe892d000a307c3b2818b22fa2f446008ff71cb50016000800724624d2c0078009177a002c7078c25003227dc501800d17e6000c60b8a850f160014600917b119645f41d68dfb0e8a33a45d387390286099c00840058002000c60b800724624d2c007801900122ef40068bf313fa24b4002802517a1) (ReplayFast.packedGroup 0 0x150006000460b800d17e6001c918934b001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1529854 : (runProg 6 (evenMask 217) (s1529854,get4 s1529854 0) p1529854).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h37 h58 h106 h123
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u101 := (R u37 Z1852 37)
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1529854 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2904,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z905,Z3801,Z905,Z905⟩,⟨Z1543,Z4144,Z1543,Z1543⟩,Z2329⟩,⟨⟨(R u71 Z312 71),(R (R Z3233 u59 59) u61 61),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1054 u69 69),Z3930,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1696,Z2464⟩,⟨⟨Z556,Z3327,Z556,Z556⟩,⟨Z1269,Z3999,Z1269,Z1269⟩,(R u37 Z1869 37),Z2675⟩,⟨⟨Z709,Z3575,Z709,Z709⟩,⟨Z1420,Z4067,Z1420,Z1420⟩,(R u106 Z2161 106),Z2802⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u123 (R u121 Z3028 121) 123),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z939,Z3854,Z939,Z939⟩,⟨Z1567,Z4160,Z1567,Z1567⟩,(R u106 Z2367 106)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3266,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u70 Z1100 70),Z3947,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1749,(R u58 Z2552 58)⟩,⟨⟨Z590,Z3384,Z590,Z590⟩,⟨(R (R Z1344 u25 25) u59 59),Z4015,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u70 Z1947 70),Z2692⟩,⟨⟨Z752,Z3618,Z752,Z752⟩,⟨Z1468,Z4084,Z1468,Z1468⟩,(R (R Z2196 u41 41) u59 59),Z2820⟩⟩,⟨⟨⟨Z163,(R Z3077 u59 59),Z163,Z163⟩,⟨Z976,Z3881,Z976,Z976⟩,Z1587,Z2393⟩,⟨⟨(R u106 Z463 106),Z3282,(R u106 Z463 106),(R u106 Z463 106)⟩,⟨(R u71 Z1144 71),Z3965,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1796,Z2613⟩,⟨⟨(R Z631 u69 69),Z3436,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1382,Z4032,Z1382,Z1382⟩,(R u71 Z1993 71),(R (R (R Z2751 u101 101) u113 113) u125 125)⟩,⟨⟨Z789,Z3670,Z789,Z789⟩,⟨Z1506,Z4101,Z1506,Z1506⟩,Z2242,Z2846⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u58 Z3177 58),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1009,Z3911,Z1009,Z1009⟩,Z1626,Z2421⟩,⟨⟨Z504,Z3306,Z504,Z504⟩,⟨Z1178,Z3981,Z1178,Z1178⟩,Z1831,Z2653⟩,⟨⟨(R u70 Z673 70),Z3501,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1404,Z4049,Z1404,Z1404⟩,Z2038,Z2782⟩,⟨⟨Z876,Z3756,Z876,Z876⟩,⟨Z1525,Z4128,Z1525,Z1525⟩,Z2267,Z2884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2908,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z913,Z3809,Z913,Z913⟩,⟨Z1547,Z4148,Z1547,Z1547⟩,Z2343⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3237 u59 59) u61 61),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1065 6),Z3935,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1720,Z2468⟩,⟨⟨Z567,Z3337,Z567,Z567⟩,⟨Z1307,Z4003,Z1307,Z1307⟩,(R u37 (R u6 Z1909 6) 37),Z2679⟩,⟨⟨(R u71 Z721 71),Z3591,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1424,Z4071,Z1424,Z1424⟩,(R (R u106 (R Z2167 u105 105) 106) u122 122),Z2806⟩⟩,⟨⟨⟨Z88,(R u123 (R u121 Z3038 121) 123),Z88,Z88⟩,⟨Z949,Z3861,Z949,Z949⟩,⟨Z1572,Z4164,Z1572,Z1572⟩,(R u106 Z2372 106)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3270,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1113 7),Z3951,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1760,(R Z2564 u49 49)⟩,⟨⟨Z607,Z3390,Z607,Z607⟩,⟨(R (R Z1348 u25 25) u59 59),Z4019,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R Z1952 u101 101),Z2696⟩,⟨⟨Z761,Z3633,Z761,Z761⟩,⟨(R (R Z1479 u89 89) u125 125),Z4088,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R u123 Z2206 123),Z2830⟩⟩,⟨⟨⟨Z189,(R u123 Z3086 123),Z189,Z189⟩,⟨Z985,Z3885,Z985,Z985⟩,Z1598,Z2399⟩,⟨⟨Z475,Z3292,Z475,Z475⟩,⟨(R u71 Z1152 71),Z3969,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1800,(R Z2619 u59 59)⟩,⟨⟨(R u6 Z642 6),Z3446,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1386,Z4036,Z1386,Z1386⟩,(R u71 Z2004 71),Z2755⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3716,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1510,Z4106,Z1510,Z1510⟩,(R u106 Z2252 106),Z2855⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3200,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1025 u5 5),Z3915,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1635,Z2432⟩,⟨⟨Z525,Z3310,Z525,Z525⟩,⟨Z1187,Z3985,Z1187,Z1187⟩,Z1839,Z2657⟩,⟨⟨(R u70 Z679 70),Z3510,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1408,Z4054,Z1408,Z1408⟩,Z2048,Z2786⟩,⟨⟨Z884,Z3761,Z884,Z884⟩,⟨Z1530,Z4132,Z1530,Z1530⟩,Z2276,Z2888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u58 (R u57 Z2947 57) 58),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z925,Z3824,Z925,Z925⟩,⟨Z1553,Z4152,Z1553,Z1553⟩,Z2358⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3247,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1074 6),Z3939,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u106 Z1727 106),Z2480⟩,⟨⟨Z574,Z3353,Z574,Z574⟩,⟨(R (R Z1318 u89 89) u122 122),Z4007,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u6 Z1918 6),Z2684⟩,⟨⟨(R u71 Z729 71),Z3603,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1430,Z4075,Z1430,Z1430⟩,Z2175,Z2810⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u123 Z3050 123),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z957,Z3866,Z957,Z957⟩,Z1578,Z2383⟩,⟨⟨(R Z447 u42 42),Z3274,(R Z447 u42 42),(R Z447 u42 42)⟩,⟨(R u7 Z1122 7),Z3955,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1773,Z2586⟩,⟨⟨Z616,Z3412,Z616,Z616⟩,⟨(R Z1369 u89 89),Z4024,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u7 Z1967 7),Z2700⟩,⟨⟨Z772,Z3651,Z772,Z772⟩,⟨Z1483,Z4093,Z1483,Z1483⟩,Z2228,Z2836⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3096,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z995,Z3900,Z995,Z995⟩,Z1613,Z2411⟩,⟨⟨Z481,Z3296,Z481,Z481⟩,⟨Z1158,Z3973,Z1158,Z1158⟩,Z1820,(R u123 Z2629 123)⟩,⟨⟨(R u6 Z650 6),Z3469,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1390,Z4041,Z1390,Z1390⟩,Z2019,Z2764⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3722,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1514,Z4110,Z1514,Z1514⟩,Z2258,Z2859⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3207 u122 122) u125 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1037,Z3922,Z1037,Z1037⟩,Z1639,Z2450⟩,⟨⟨Z533,Z3314,Z533,Z533⟩,⟨Z1198,Z3989,Z1198,Z1198⟩,Z1848,Z2661⟩,⟨⟨(R u7 Z691 7),Z3525,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1412,Z4058,Z1412,Z1412⟩,Z2059,Z2791⟩,⟨⟨Z894,Z3776,Z894,Z894⟩,⟨Z1534,Z4136,Z1534,Z1534⟩,(R (R Z2299 u41 41) u61 61),Z2892⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u58 (R u57 Z2953 57) 58),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z931,Z3829,Z931,Z931⟩,⟨Z1562,Z4156,Z1562,Z1562⟩,(R u106 Z2362 106)⟩,⟨⟨Z368,Z3257,Z368,Z368⟩,⟨(R u70 Z1093 70),Z3943,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u106 Z1736 106),Z2485⟩,⟨⟨Z578,Z3376,Z578,Z578⟩,⟨Z1322,Z4011,Z1322,Z1322⟩,(R u6 Z1924 6),Z2688⟩,⟨⟨Z745,Z3614,Z745,Z745⟩,⟨(R (R Z1453 u25 25) u61 61),Z4080,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,(R (R Z2191 u41 41) u59 59),Z2814⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u58 Z3065 58),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z972,Z3875,Z972,Z972⟩,Z1583,Z2388⟩,⟨⟨(R u106 Z454 106),Z3278,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R u7 Z1130 7),Z3961,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1784,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z625,Z3427,Z625,Z625⟩,⟨Z1378,Z4028,Z1378,Z1378⟩,(R u37 (R u7 Z1974 7) 37),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z781,Z3658,Z781,Z781⟩,⟨Z1492,Z4097,Z1492,Z1492⟩,Z2232,Z2840⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3158,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1001,Z3906,Z1001,Z1001⟩,Z1620,Z2416⟩,⟨⟨Z493,Z3302,Z493,Z493⟩,⟨Z1170,Z3977,Z1170,Z1170⟩,Z1824,Z2649⟩,⟨⟨(R u70 Z664 70),Z3479,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1394,Z4045,Z1394,Z1394⟩,Z2028,Z2778⟩,⟨⟨Z870,Z3737,Z870,Z870⟩,⟨Z1519,Z4124,Z1519,Z1519⟩,(R u106 Z2263 106),Z2878⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3220,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1045,Z3926,Z1045,Z1045⟩,(R u37 (R u1 Z1653 1) 37),Z2459⟩,⟨⟨Z551,Z3318,Z551,Z551⟩,⟨Z1207,Z3995,Z1207,Z1207⟩,(R u37 Z1857 37),Z2665⟩,⟨⟨(R u7 Z700 7),Z3547,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1416,Z4062,Z1416,Z1416⟩,Z2063,Z2796⟩,⟨⟨Z898,Z3787,Z898,Z898⟩,⟨Z1538,Z4140,Z1538,Z1538⟩,(R (R Z2325 u105 105) u125 125),Z2900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z2905,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z907,Z3803,Z907,Z907⟩,⟨Z1544,Z4145,Z1544,Z1544⟩,Z2331⟩,⟨⟨(R u71 Z313 71),(R (R Z3234 u59 59) u61 61),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1056 u69 69),Z3932,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1705,Z2465⟩,⟨⟨Z563,Z3328,Z563,Z563⟩,⟨(R u58 Z1287 58),Z4000,(R u58 Z1287 58),(R u58 Z1287 58)⟩,(R u37 (R Z1874 u5 5) 37),Z2676⟩,⟨⟨(R u71 Z714 71),Z3577,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1421,Z4068,Z1421,Z1421⟩,(R (R u106 (R Z2164 u105 105) 106) u122 122),Z2803⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u123 (R u121 Z3029 121) 123),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z945,Z3858,Z945,Z945⟩,⟨Z1569,Z4161,Z1569,Z1569⟩,(R u106 Z2368 106)⟩,⟨⟨(R u65 Z396 65),Z3267,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1102 70),Z3948,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1751,(R u58 Z2556 58)⟩,⟨⟨Z596,Z3385,Z596,Z596⟩,⟨(R (R Z1345 u25 25) u59 59),Z4016,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u70 Z1949 70),Z2693⟩,⟨⟨Z755,Z3619,Z755,Z755⟩,⟨(R (R Z1476 u89 89) u125 125),Z4085,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R u123 Z2202 123),Z2821⟩⟩,⟨⟨⟨Z164,(R u123 Z3083 123),Z164,Z164⟩,⟨Z977,Z3882,Z977,Z977⟩,Z1593,Z2394⟩,⟨⟨(R u106 Z466 106),Z3283,(R u106 Z466 106),(R u106 Z466 106)⟩,⟨(R u71 Z1146 71),Z3966,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1797,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z633,Z3437,Z633,Z633⟩,⟨Z1383,Z4033,Z1383,Z1383⟩,(R u71 Z1994 71),(R (R (R Z2752 u101 101) u113 113) u125 125)⟩,⟨⟨Z792,Z3689,Z792,Z792⟩,⟨Z1507,Z4103,Z1507,Z1507⟩,Z2243,Z2847⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3182 u61 61),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1013,Z3912,Z1013,Z1013⟩,Z1627,Z2422⟩,⟨⟨Z510,Z3307,Z510,Z510⟩,⟨Z1181,Z3982,Z1181,Z1181⟩,Z1833,Z2654⟩,⟨⟨(R u70 Z674 70),Z3505,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1405,Z4050,Z1405,Z1405⟩,Z2042,Z2783⟩,⟨⟨Z878,Z3758,Z878,Z878⟩,⟨Z1526,Z4129,Z1526,Z1526⟩,Z2268,Z2885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2909,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z916,Z3813,Z916,Z916⟩,⟨Z1549,Z4149,Z1549,Z1549⟩,(R Z2354 u42 42)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u123 Z3242 123),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1069 6),Z3936,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u106 Z1721 106),Z2469⟩,⟨⟨Z568,Z3339,Z568,Z568⟩,⟨Z1309,Z4004,Z1309,Z1309⟩,(R u37 (R u6 Z1912 6) 37),Z2680⟩,⟨⟨(R u71 Z723 71),Z3593,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1425,Z4072,Z1425,Z1425⟩,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z2807⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u123 (R u121 Z3039 121) 123),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z950,Z3862,Z950,Z950⟩,⟨Z1573,Z4165,Z1573,Z1573⟩,(R u106 Z2374 106)⟩,⟨⟨Z421,Z3271,Z421,Z421⟩,⟨(R u7 Z1116 7),Z3952,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1763,Z2579⟩,⟨⟨Z610,Z3401,Z610,Z610⟩,⟨(R u123 Z1355 123),Z4020,(R u123 Z1355 123),(R u123 Z1355 123)⟩,Z1958,Z2697⟩,⟨⟨Z763,Z3641,Z763,Z763⟩,⟨(R (R Z1480 u89 89) u125 125),Z4089,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R u123 Z2213 123),Z2833⟩⟩,⟨⟨⟨Z190,(R u123 Z3087 123),Z190,Z190⟩,⟨Z986,Z3886,Z986,Z986⟩,Z1609,Z2401⟩,⟨⟨Z477,Z3293,Z477,Z477⟩,⟨(R u71 Z1153 71),Z3970,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1803,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u6 Z644 6),Z3458,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1387,Z4038,Z1387,Z1387⟩,(R Z2005 u101 101),Z2756⟩,⟨⟨(R u65 Z821 65),Z3718,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1511,Z4107,Z1511,Z1511⟩,(R u106 Z2253 106),Z2856⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3204,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1032,Z3916,Z1032,Z1032⟩,Z1636,Z2433⟩,⟨⟨Z526,Z3311,Z526,Z526⟩,⟨Z1190,Z3986,Z1190,Z1190⟩,Z1841,Z2658⟩,⟨⟨Z682,Z3512,Z682,Z682⟩,⟨Z1409,Z4055,Z1409,Z1409⟩,Z2049,Z2787⟩,⟨⟨Z886,Z3762,Z886,Z886⟩,⟨Z1531,Z4133,Z1531,Z1531⟩,(R u37 Z2278 37),Z2889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u58 (R u57 Z2948 57) 58),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z926,Z3826,Z926,Z926⟩,⟨Z1555,Z4153,Z1555,Z1555⟩,Z2359⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u123 Z3254 123),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1086 70),Z3940,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u106 Z1730 106),Z2482⟩,⟨⟨Z575,Z3372,Z575,Z575⟩,⟨(R (R Z1319 u89 89) u122 122),Z4008,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u6 Z1920 6),Z2685⟩,⟨⟨(R u71 Z730 71),Z3610,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1431,Z4076,Z1431,Z1431⟩,Z2177,Z2811⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3052,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z958,Z3868,Z958,Z958⟩,Z1579,Z2385⟩,⟨⟨Z450,Z3275,Z450,Z450⟩,⟨(R u7 Z1124 7),Z3956,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1774,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z618,Z3413,Z618,Z618⟩,⟨Z1375,Z4025,Z1375,Z1375⟩,(R u7 Z1968 7),(R u37 Z2703 37)⟩,⟨⟨Z775,Z3652,Z775,Z775⟩,⟨Z1484,Z4094,Z1484,Z1484⟩,Z2229,Z2837⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3097,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z998,Z3901,Z998,Z998⟩,Z1614,Z2412⟩,⟨⟨Z484,Z3298,Z484,Z484⟩,⟨Z1163,Z3974,Z1163,Z1163⟩,Z1821,(R Z2643 u113 113)⟩,⟨⟨(R u6 Z653 6),Z3470,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1391,Z4042,Z1391,Z1391⟩,Z2022,Z2765⟩,⟨⟨Z845,Z3724,Z845,Z845⟩,⟨Z1516,Z4111,Z1516,Z1516⟩,(R u106 Z2260 106),Z2865⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R Z3209 u122 122) u125 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1039,Z3923,Z1039,Z1039⟩,Z1640,Z2456⟩,⟨⟨Z535,Z3315,Z535,Z535⟩,⟨Z1200,Z3990,Z1200,Z1200⟩,Z1849,Z2662⟩,⟨⟨(R u7 Z694 7),Z3539,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1413,Z4059,Z1413,Z1413⟩,Z2060,Z2792⟩,⟨⟨Z895,Z3778,Z895,Z895⟩,⟨Z1535,Z4137,Z1535,Z1535⟩,Z2306,Z2896⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u58 (R u57 Z2955 57) 58),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z933,Z3830,Z933,Z933⟩,⟨Z1563,Z4157,Z1563,Z1563⟩,Z2363⟩,⟨⟨(R u1 Z370 1),(R Z3261 u125 125),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1095 70),Z3944,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1742,Z2486⟩,⟨⟨Z579,Z3378,Z579,Z579⟩,⟨Z1327,Z4012,Z1327,Z1327⟩,(R u6 Z1925 6),Z2689⟩,⟨⟨Z746,Z3615,Z746,Z746⟩,⟨(R (R Z1454 u25 25) u61 61),Z4081,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,(R (R Z2193 u41 41) u59 59),Z2815⟩⟩,⟨⟨⟨Z141,(R u58 Z3066 58),Z141,Z141⟩,⟨Z973,Z3876,Z973,Z973⟩,Z1584,Z2389⟩,⟨⟨(R u106 Z457 106),Z3279,(R u106 Z457 106),(R u106 Z457 106)⟩,⟨Z1132,Z3962,Z1132,Z1132⟩,Z1786,(R Z2593 u122 122)⟩,⟨⟨(R Z627 u69 69),Z3432,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1379,Z4029,Z1379,Z1379⟩,(R u7 Z1976 7),(R (R (R Z2747 u101 101) u113 113) u125 125)⟩,⟨⟨Z784,Z3660,Z784,Z784⟩,⟨Z1493,Z4098,Z1493,Z1493⟩,Z2233,Z2841⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u58 Z3169 58),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1002,Z3907,Z1002,Z1002⟩,Z1621,Z2418⟩,⟨⟨Z495,Z3303,Z495,Z495⟩,⟨Z1172,Z3978,Z1172,Z1172⟩,Z1825,Z2650⟩,⟨⟨(R u70 Z667 70),Z3488,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1395,Z4046,Z1395,Z1395⟩,Z2033,Z2779⟩,⟨⟨Z872,Z3739,Z872,Z872⟩,⟨Z1520,Z4125,Z1520,Z1520⟩,(R u106 Z2264 106),Z2880⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3221,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1048,Z3927,Z1048,Z1048⟩,(R u65 Z1670 65),Z2460⟩,⟨⟨Z552,Z3319,Z552,Z552⟩,⟨Z1210,Z3996,Z1210,Z1210⟩,(R u37 Z1860 37),Z2666⟩,⟨⟨(R u7 Z703 7),Z3563,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1417,Z4063,Z1417,Z1417⟩,(R u106 Z2154 106),Z2797⟩,⟨⟨Z900,Z3789,Z900,Z900⟩,⟨Z1539,Z4141,Z1539,Z1539⟩,(R (R Z2326 u101 101) u125 125),Z2901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z2906,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z909,Z3805,Z909,Z909⟩,⟨Z1545,Z4146,Z1545,Z1545⟩,Z2332⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3235 u61 61),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1057,Z3933,Z1057,Z1057⟩,(R Z1715 u42 42),Z2466⟩,⟨⟨Z565,Z3333,Z565,Z565⟩,⟨(R Z1290 u25 25),Z4001,(R Z1290 u25 25),(R Z1290 u25 25)⟩,(R u37 (R Z1875 u5 5) 37),Z2677⟩,⟨⟨(R u71 Z717 71),Z3578,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1422,Z4069,Z1422,Z1422⟩,(R u106 (R Z2165 u105 105) 106),Z2804⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u123 (R u121 Z3036 121) 123),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z947,Z3859,Z947,Z947⟩,⟨Z1570,Z4162,Z1570,Z1570⟩,Z2369⟩,⟨⟨(R u65 Z399 65),Z3268,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1103 70),Z3949,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1752,(R u58 Z2559 58)⟩,⟨⟨Z599,Z3386,Z599,Z599⟩,⟨(R (R Z1346 u25 25) u59 59),Z4017,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u70 Z1950 70),Z2694⟩,⟨⟨Z758,Z3620,Z758,Z758⟩,⟨(R (R Z1477 u89 89) u125 125),Z4086,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2203,Z2823⟩⟩,⟨⟨⟨Z187,(R u123 Z3084 123),Z187,Z187⟩,⟨Z981,Z3883,Z981,Z981⟩,Z1595,Z2395⟩,⟨⟨Z468,Z3284,Z468,Z468⟩,⟨(R u71 Z1148 71),Z3967,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1798,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u6 Z635 6),Z3439,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1384,Z4034,Z1384,Z1384⟩,(R u71 Z2002 71),Z2753⟩,⟨⟨(R u1 Z795 1),Z3690,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1508,Z4104,Z1508,Z1508⟩,(R u106 Z2250 106),Z2853⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3198,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1019,Z3913,Z1019,Z1019⟩,Z1628,Z2424⟩,⟨⟨Z521,Z3308,Z521,Z521⟩,⟨Z1184,Z3983,Z1184,Z1184⟩,Z1836,Z2655⟩,⟨⟨(R u70 Z676 70),Z3508,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1406,Z4051,Z1406,Z1406⟩,Z2043,Z2784⟩,⟨⟨Z880,Z3759,Z880,Z880⟩,⟨Z1528,Z4130,Z1528,Z1528⟩,Z2269,Z2886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2910,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z919,Z3817,Z919,Z919⟩,⟨Z1550,Z4150,Z1550,Z1550⟩,(R u106 Z2356 106)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u123 Z3243 123),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1071 6),Z3937,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u106 Z1724 106),Z2476⟩,⟨⟨Z569,Z3341,Z569,Z569⟩,⟨Z1312,Z4005,Z1312,Z1312⟩,(R u37 (R u6 Z1914 6) 37),Z2682⟩,⟨⟨(R u71 Z726 71),Z3596,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1426,Z4073,Z1426,Z1426⟩,(R (R u106 Z2169 106) u122 122),Z2808⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u123 (R u121 Z3040 121) 123),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z951,Z3863,Z951,Z951⟩,⟨Z1575,Z4166,Z1575,Z1575⟩,Z2379⟩,⟨⟨Z427,Z3272,Z427,Z427⟩,⟨(R u7 Z1118 7),Z3953,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1768,Z2580⟩,⟨⟨Z612,Z3403,Z612,Z612⟩,⟨(R u123 Z1358 123),Z4022,(R u123 Z1358 123),(R u123 Z1358 123)⟩,(R u37 (R u7 Z1962 7) 37),Z2698⟩,⟨⟨Z769,Z3642,Z769,Z769⟩,⟨Z1481,Z4090,Z1481,Z1481⟩,(R Z2218 u105 105),Z2834⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u123 Z3088 123),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z990,Z3896,Z990,Z990⟩,Z1610,Z2409⟩,⟨⟨Z478,Z3294,Z478,Z478⟩,⟨(R u71 Z1155 71),Z3971,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1805,(R u123 Z2625 123)⟩,⟨⟨(R u6 Z647 6),Z3463,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1388,Z4039,Z1388,Z1388⟩,Z2011,Z2757⟩,⟨⟨(R u65 Z824 65),Z3719,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1512,Z4108,Z1512,Z1512⟩,Z2254,Z2857⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3205 u122 122) u125 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1034,Z3919,Z1034,Z1034⟩,Z1637,Z2434⟩,⟨⟨Z527,Z3312,Z527,Z527⟩,⟨Z1193,Z3987,Z1193,Z1193⟩,Z1842,Z2659⟩,⟨⟨Z686,Z3515,Z686,Z686⟩,⟨Z1410,Z4056,Z1410,Z1410⟩,Z2051,Z2788⟩,⟨⟨Z889,Z3763,Z889,Z889⟩,⟨Z1532,Z4134,Z1532,Z1532⟩,(R u37 Z2285 37),Z2890⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u58 (R u57 Z2950 57) 58),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z928,Z3827,Z928,Z928⟩,⟨Z1559,Z4154,Z1559,Z1559⟩,(R u106 Z2360 106)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u123 Z3255 123),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1089 70),Z3941,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1731,Z2483⟩,⟨⟨Z576,Z3373,Z576,Z576⟩,⟨(R (R Z1320 u89 89) u122 122),Z4009,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u6 Z1921 6),Z2686⟩,⟨⟨(R u71 Z732 71),Z3611,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R (R Z1450 u25 25) u61 61),Z4077,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2179,Z2812⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u58 Z3063 58),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z960,Z3873,Z960,Z960⟩,Z1581,Z2386⟩,⟨⟨(R u106 Z451 106),Z3276,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u7 Z1127 7),Z3959,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1775,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z619,Z3415,Z619,Z619⟩,⟨Z1376,Z4026,Z1376,Z1376⟩,(R u37 (R u7 Z1971 7) 37),(R u37 Z2710 37)⟩,⟨⟨Z777,Z3654,Z777,Z777⟩,⟨Z1485,Z4095,Z1485,Z1485⟩,Z2230,Z2838⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3098,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z999,Z3902,Z999,Z999⟩,Z1617,Z2413⟩,⟨⟨Z487,Z3299,Z487,Z487⟩,⟨Z1167,Z3975,Z1167,Z1167⟩,Z1822,Z2647⟩,⟨⟨Z656,Z3472,Z656,Z656⟩,⟨Z1392,Z4043,Z1392,Z1392⟩,Z2023,Z2766⟩,⟨⟨Z860,Z3733,Z860,Z860⟩,⟨Z1517,Z4112,Z1517,Z1517⟩,(R u106 Z2261 106),Z2869⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3210 u122 122),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1041,Z3924,Z1041,Z1041⟩,(R u1 Z1644 1),Z2457⟩,⟨⟨Z549,Z3316,Z549,Z549⟩,⟨Z1202,Z3991,Z1202,Z1202⟩,Z1850,Z2663⟩,⟨⟨(R u7 Z695 7),Z3545,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1414,Z4060,Z1414,Z1414⟩,Z2061,Z2793⟩,⟨⟨Z896,Z3784,Z896,Z896⟩,⟨Z1536,Z4138,Z1536,Z1536⟩,(R (R (R Z2323 u101 101) u105 105) u125 125),Z2897⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u123 (R u121 Z3026 121) 123),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z935,Z3831,Z935,Z935⟩,⟨Z1564,Z4158,Z1564,Z1564⟩,Z2365⟩,⟨⟨(R u1 Z373 1),Z3264,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1097 70),Z3945,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1746,Z2487⟩,⟨⟨Z580,Z3380,Z580,Z580⟩,⟨Z1330,Z4013,Z1330,Z1330⟩,(R u70 Z1944 70),Z2690⟩,⟨⟨Z749,Z3616,Z749,Z749⟩,⟨Z1457,Z4082,Z1457,Z1457⟩,(R (R Z2194 u41 41) u59 59),Z2817⟩⟩,⟨⟨⟨Z161,(R u58 Z3067 58),Z161,Z161⟩,⟨Z974,Z3879,Z974,Z974⟩,Z1585,Z2390⟩,⟨⟨Z459,Z3280,Z459,Z459⟩,⟨(R u71 Z1139 71),Z3963,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1794,Z2594⟩,⟨⟨(R Z628 u69 69),Z3433,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1380,Z4030,Z1380,Z1380⟩,(R u7 Z1978 7),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z786,Z3661,Z786,Z786⟩,⟨Z1494,Z4099,Z1494,Z1494⟩,Z2240,Z2843⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u58 Z3171 58),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1003,Z3908,Z1003,Z1003⟩,Z1624,Z2419⟩,⟨⟨Z501,Z3304,Z501,Z501⟩,⟨Z1174,Z3979,Z1174,Z1174⟩,Z1827,Z2651⟩,⟨⟨(R u70 Z668 70),Z3489,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1402,Z4047,Z1402,Z1402⟩,Z2034,Z2780⟩,⟨⟨Z873,Z3741,Z873,Z873⟩,⟨Z1522,Z4126,Z1522,Z1522⟩,(R u106 Z2265 106),Z2881⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3231,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1051 u69 69),Z3928,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R (R Z1687 u101 101) u105 105) u113 113),Z2461⟩,⟨⟨Z553,Z3320,Z553,Z553⟩,⟨Z1213,Z3997,Z1213,Z1213⟩,(R u37 Z1863 37),Z2667⟩,⟨⟨(R u7 Z704 7),Z3572,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1418,Z4064,Z1418,Z1418⟩,(R u106 Z2156 106),Z2800⟩,⟨⟨Z902,Z3791,Z902,Z902⟩,⟨Z1540,Z4142,Z1540,Z1540⟩,(R (R (R Z2327 u101 101) u105 105) u125 125),Z2902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z2907,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z911,Z3806,Z911,Z911⟩,⟨Z1546,Z4147,Z1546,Z1546⟩,Z2333⟩,⟨⟨Z315,(R Z3236 u59 59),Z315,Z315⟩,⟨(R u6 Z1060 6),Z3934,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1718 u42 42),Z2467⟩,⟨⟨Z566,Z3335,Z566,Z566⟩,⟨Z1306,Z4002,Z1306,Z1306⟩,Z1905,Z2678⟩,⟨⟨(R u71 Z720 71),Z3579,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1423,Z4070,Z1423,Z1423⟩,(R (R u106 (R Z2166 u105 105) 106) u122 122),Z2805⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u123 (R u121 Z3037 121) 123),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z948,Z3860,Z948,Z948⟩,⟨Z1571,Z4163,Z1571,Z1571⟩,Z2371⟩,⟨⟨(R u65 Z405 65),Z3269,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1105,Z3950,Z1105,Z1105⟩,Z1754,(R u58 Z2561 58)⟩,⟨⟨(R Z602 u5 5),Z3388,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1347 u59 59),Z4018,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1951 70),Z2695⟩,⟨⟨Z760,Z3632,Z760,Z760⟩,⟨(R Z1478 u125 125),Z4087,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u123 Z2204 123),Z2824⟩⟩,⟨⟨⟨Z188,(R u123 Z3085 123),Z188,Z188⟩,⟨Z983,Z3884,Z983,Z983⟩,Z1597,Z2398⟩,⟨⟨Z474,Z3291,Z474,Z474⟩,⟨(R u71 Z1150 71),Z3968,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1799,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u6 Z641 6),Z3445,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1385,Z4035,Z1385,Z1385⟩,(R u71 Z2003 71),Z2754⟩,⟨⟨(R u1 Z804 1),Z3696,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1509,Z4105,Z1509,Z1509⟩,(R u106 Z2251 106),Z2854⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3199,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1022,Z3914,Z1022,Z1022⟩,Z1634,Z2430⟩,⟨⟨Z522,Z3309,Z522,Z522⟩,⟨Z1186,Z3984,Z1186,Z1186⟩,Z1837,Z2656⟩,⟨⟨(R u70 Z677 70),Z3509,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1407,Z4053,Z1407,Z1407⟩,Z2045,Z2785⟩,⟨⟨Z882,Z3760,Z882,Z882⟩,⟨Z1529,Z4131,Z1529,Z1529⟩,Z2274,Z2887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2911,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z924,Z3823,Z924,Z924⟩,⟨Z1552,Z4151,Z1552,Z1552⟩,Z2357⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u123 Z3244 123),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1073 6),Z3938,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1725,Z2478⟩,⟨⟨Z570,Z3351,Z570,Z570⟩,⟨(R (R Z1317 u89 89) u122 122),Z4006,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u37 (R u6 Z1915 6) 37),Z2683⟩,⟨⟨(R u71 Z727 71),Z3602,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1428,Z4074,Z1428,Z1428⟩,Z2170,Z2809⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u123 (R u121 Z3041 121) 123),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z954,Z3864,Z954,Z954⟩,⟨Z1576,Z4167,Z1576,Z1576⟩,Z2382⟩,⟨⟨(R Z446 u42 42),Z3273,(R Z446 u42 42),(R Z446 u42 42)⟩,⟨(R u7 Z1120 7),Z3954,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1772,Z2583⟩,⟨⟨Z613,Z3405,Z613,Z613⟩,⟨(R u123 Z1366 123),Z4023,(R u123 Z1366 123),(R u123 Z1366 123)⟩,(R u7 Z1965 7),Z2699⟩,⟨⟨Z771,Z3644,Z771,Z771⟩,⟨Z1482,Z4092,Z1482,Z1482⟩,Z2223,Z2835⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3095,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z994,Z3897,Z994,Z994⟩,Z1612,Z2410⟩,⟨⟨Z480,Z3295,Z480,Z480⟩,⟨(R u71 Z1156 71),Z3972,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1809,(R u123 Z2628 123)⟩,⟨⟨(R u6 Z648 6),Z3465,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1389,Z4040,Z1389,Z1389⟩,Z2016,Z2758⟩,⟨⟨(R u65 Z830 65),Z3721,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1513,Z4109,Z1513,Z1513⟩,Z2256,Z2858⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3206 u122 122) u125 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1035,Z3920,Z1035,Z1035⟩,Z1638,Z2435⟩,⟨⟨Z532,Z3313,Z532,Z532⟩,⟨Z1194,Z3988,Z1194,Z1194⟩,Z1847,Z2660⟩,⟨⟨(R u7 Z688 7),Z3517,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1411,Z4057,Z1411,Z1411⟩,Z2054,Z2790⟩,⟨⟨Z892,Z3764,Z892,Z892⟩,⟨Z1533,Z4135,Z1533,Z1533⟩,(R u37 Z2291 37),Z2891⟩⟩⟩,⟨⟨⟨⟨Z35,(R u58 (R u57 Z2951 57) 58),Z35,Z35⟩,⟨Z929,Z3828,Z929,Z929⟩,⟨Z1561,Z4155,Z1561,Z1561⟩,(R u106 Z2361 106)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u123 Z3256 123),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1091 70),Z3942,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u106 Z1733 106),Z2484⟩,⟨⟨Z577,Z3375,Z577,Z577⟩,⟨(R Z1321 u122 122),Z4010,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1923 6),Z2687⟩,⟨⟨Z739,Z3613,Z739,Z739⟩,⟨(R (R Z1451 u25 25) u61 61),Z4078,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2188,Z2813⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u58 Z3064 58),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z961,Z3874,Z961,Z961⟩,Z1582,Z2387⟩,⟨⟨Z453,Z3277,Z453,Z453⟩,⟨(R u7 Z1129 7),Z3960,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1778,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z622,Z3422,Z622,Z622⟩,⟨Z1377,Z4027,Z1377,Z1377⟩,(R u37 (R u7 Z1973 7) 37),(R u37 Z2716 37)⟩,⟨⟨Z778,Z3656,Z778,Z778⟩,⟨Z1486,Z4096,Z1486,Z1486⟩,Z2231,Z2839⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3104 u122 122),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1000,Z3904,Z1000,Z1000⟩,Z1618,Z2414⟩,⟨⟨Z490,Z3301,Z490,Z490⟩,⟨Z1168,Z3976,Z1168,Z1168⟩,Z1823,Z2648⟩,⟨⟨(R u70 Z661 70),Z3477,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1393,Z4044,Z1393,Z1393⟩,Z2025,Z2768⟩,⟨⟨Z866,Z3735,Z866,Z866⟩,⟨Z1518,Z4123,Z1518,Z1518⟩,(R u106 Z2262 106),Z2875⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3211,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1043,Z3925,Z1043,Z1043⟩,(R u37 (R u1 Z1647 1) 37),Z2458⟩,⟨⟨Z550,Z3317,Z550,Z550⟩,⟨Z1204,Z3992,Z1204,Z1204⟩,Z1851,Z2664⟩,⟨⟨(R u7 Z697 7),Z3546,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1415,Z4061,Z1415,Z1415⟩,Z2062,Z2794⟩,⟨⟨Z897,Z3786,Z897,Z897⟩,⟨Z1537,Z4139,Z1537,Z1537⟩,(R (R Z2324 u101 101) u105 105),Z2899⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u123 (R u121 Z3027 121) 123),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z937,Z3832,Z937,Z937⟩,⟨Z1565,Z4159,Z1565,Z1565⟩,(R u106 Z2366 106)⟩,⟨⟨(R u1 Z379 1),Z3265,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1099 70),Z3946,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1748,Z2541⟩,⟨⟨Z584,Z3382,Z584,Z584⟩,⟨Z1339,Z4014,Z1339,Z1339⟩,(R u70 Z1946 70),Z2691⟩,⟨⟨Z751,Z3617,Z751,Z751⟩,⟨Z1462,Z4083,Z1462,Z1462⟩,(R Z2195 u59 59),Z2819⟩⟩,⟨⟨⟨Z162,(R u58 Z3068 58),Z162,Z162⟩,⟨Z975,Z3880,Z975,Z975⟩,Z1586,Z2392⟩,⟨⟨(R u106 Z460 106),Z3281,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u71 Z1142 71),Z3964,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1795,Z2601⟩,⟨⟨(R Z630 u69 69),Z3434,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1381,Z4031,Z1381,Z1381⟩,(R u71 Z1991 71),(R (R Z2750 u101 101) u125 125)⟩,⟨⟨Z787,Z3663,Z787,Z787⟩,⟨Z1497,Z4100,Z1497,Z1497⟩,Z2241,Z2844⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u58 Z3175 58),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1004,Z3910,Z1004,Z1004⟩,Z1625,Z2420⟩,⟨⟨Z503,Z3305,Z503,Z503⟩,⟨Z1176,Z3980,Z1176,Z1176⟩,Z1828,Z2652⟩,⟨⟨(R u70 Z670 70),Z3491,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1403,Z4048,Z1403,Z1403⟩,Z2035,Z2781⟩,⟨⟨Z875,Z3749,Z875,Z875⟩,⟨Z1523,Z4127,Z1523,Z1523⟩,Z2266,Z2883⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z3232 u59 59) u61 61),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1053 u69 69),Z3929,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1693,Z2463⟩,⟨⟨Z555,Z3321,Z555,Z555⟩,⟨Z1214,Z3998,Z1214,Z1214⟩,(R u37 Z1866 37),Z2674⟩,⟨⟨(R u7 Z706 7),Z3574,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1419,Z4065,Z1419,Z1419⟩,(R u106 Z2158 106),Z2801⟩,⟨⟨Z903,Z3792,Z903,Z903⟩,⟨Z1541,Z4143,Z1541,Z1541⟩,(R (R (R Z2328 u101 101) u105 105) u125 125),Z2903⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1529854 ok1529854)
