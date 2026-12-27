import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s1217563 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 9445602264933327044768) (lf 129758144315562) (lf 119858981978166)) (node (lf 10805813403) (lf 6241787981) (lf 811091) (lf 10805813403)) (node (lf 1035923583082487970) (lf 122060220711062) (lf 3350935) (lf 1035923583082487970)) (node (lf 1387141674337337364) (lf 140202699612367) (lf 3514795) (lf 1387141674337337364))) (node (node (lf 1433759) (lf 598085) (lf 131957301805228) (lf 117660629778496)) (node (lf 12819112095) (lf 5302214727) (lf 17248886969) (lf 12819112095)) (node (lf 128654538801323) (lf 15101272217) (lf 3490073) (lf 128654538801323)) (node (lf 35737953558553) (lf 9445746397716005191888) (lf 3482023) (lf 35737953558553))) (node (node (lf 47830836387863) (lf 127008023060679) (lf 132507192058031) (lf 131955757547606)) (node (lf 123708011454621) (lf 62128917192781) (lf 115457138711704186634747998) (lf 123708011454621)) (node (lf 7449485359) (lf 6510321693) (lf 3424567) (lf 7449485359)) (node (lf 4362575901) (lf 1892455) (lf 3539325) (lf 4362575901))) (node (node (lf 84628054252200188107210772) (lf 8560262142083443769540) (lf 111225898279995991730552880) (lf 84628054252200188107210772)) (node (lf 11544076450) (lf 5839151123) (lf 8657838145) (lf 11544076450)) (node (lf 106114751783081) (lf 69825364451407) (lf 3342673) (lf 106114751783081)) (node (lf 140200686117039) (lf 7584161865) (lf 131951596797976) (lf 140200686117039)))) (node (node (node (lf 13020446866) (lf 5033746499) (lf 7584194667) (lf 131953610063926)) (node (lf 10805813397) (lf 7315628109) (lf 8523800679) (lf 10805813397)) (node (lf 97318121824421) (lf 5973401625) (lf 3547567) (lf 97318121824421)) (node (lf 93696104703966975552176150) (lf 8265145767599913156766) (lf 3457381) (lf 93696104703966975552176150))) (node (node (lf 10134659219) (lf 1630279) (lf 69826572574823) (lf 128655746220096)) (node (lf 14966579355) (lf 14027448523) (lf 1007723) (lf 14966579355)) (node (lf 7315267629) (lf 104576584825608357357961290) (lf 3211559) (lf 7315267629)) (node (lf 106115288719513) (lf 9445746396616225063072) (lf 3473779) (lf 106115288719513))) (node (node (lf 100615582834835) (lf 127008023109831) (lf 131407411994831) (lf 128657491050586)) (node (lf 1008911880453079196) (lf 123709085573321) (lf 141304358887615) (lf 1008911880453079196)) (node (lf 11879702699) (lf 123709890977949) (lf 3350935) (lf 11879702699)) (node (lf 12886450332) (lf 131407143297191) (lf 3441023) (lf 12886450332))) (node (node (lf 101715631349897) (lf 1663051) (lf 141303419347153) (lf 101715631349897)) (node (lf 56628003282983) (lf 1531272257321074708) (lf 141304358904001) (lf 56628003282983)) (node (lf 132503030833321) (lf 123710025195735) (lf 3473749) (lf 132503030833321)) (node (lf 864796144030826654) (lf 16175145191) (lf 105564391079976) (lf 864796144030826654)))) (node (node (node (lf 13423018121) (lf 13624729795) (lf 7584194605) (lf 1753174)) (node (lf 14832345237) (lf 15906480331) (lf 7986798647) (lf 14832345237)) (node (lf 6789194545579406164104) (lf 6510288921) (lf 3244301) (lf 6789194545579406164104)) (node (lf 104465954168982) (lf 1843297) (lf 3457383) (lf 104465954168982))) (node (node (lf 1677893651) (lf 56630687883331) (lf 69826438291535) (lf 123158724870216)) (node (lf 1318945) (lf 13893198023) (lf 8657936477) (lf 1318945)) (node (lf 15906218155) (lf 120960977551514) (lf 3375413) (lf 15906218155)) (node (lf 106115288604825) (lf 811043) (lf 3187075) (lf 106115288604825))) (node (node (lf 118209782161559) (lf 1646665) (lf 140203773452495) (lf 131956428636256)) (node (lf 11476983971) (lf 1080987069898670284) (lf 140754602934462) (lf 11476983971)) (node (lf 11745452199) (lf 1826911) (lf 3391811) (lf 11745452199)) (node (lf 69823350956079) (lf 1071984270166769830) (lf 92369177608216) (lf 69823350956079))) (node (node (lf 120407060603027) (lf 129207314784459) (lf 9445818463007429755056) (lf 120407060603027)) (node (lf 100617059377319) (lf 103367511432038939215151126) (lf 17248821441) (lf 100617059377319)) (node (lf 1080969475564880040) (lf 123710025162959) (lf 3408215) (lf 1080969475564880040)) (node (lf 96718788228421268288241712) (lf 128108608430249) (lf 123156577386536) (lf 96718788228421268288241712)))) (node (node (node (lf 1679517) (lf 4899512387) (lf 132507057873069) (lf 1917034)) (node (lf 4228112407) (lf 15906611405) (lf 2105529) (lf 4228112407)) (node (lf 8560118009301034123400) (lf 14564384969) (lf 3244303) (lf 8560118009301034123400)) (node (lf 4362543159) (lf 106390194929471084095537184) (lf 3375473) (lf 4362543159))) (node (node (lf 237589) (lf 118210990497987) (lf 132507192090831) (lf 139651399532616)) (node (lf 53330676293657) (lf 16040845519) (lf 1711434935858593852) (lf 53330676293657)) (node (lf 8707709976289488486564) (lf 6510321755) (lf 3506485) (lf 8707709976289488486564)) (node (lf 4362575917) (lf 1603340847951921188) (lf 3416479) (lf 4362575917))) (node (node (lf 819742003801809042) (lf 99135754527527676485861384) (lf 9372022478413690945710) (lf 139653412798566)) (node (lf 3020234789) (lf 680003) (lf 8658083937) (lf 3020234789)) (node (lf 16040583343) (lf 53332690001951) (lf 3457353) (lf 16040583343)) (node (lf 11732696719620923834398) (lf 7047274569) (lf 109961363914776) (lf 11732696719620923834398))) (node (node (lf 4093911069) (lf 981897982156300482) (lf 974899) (lf 4093911069)) (node (lf 127005338427555) (lf 122609976533143) (lf 3195139) (lf 127005338427555)) (node (lf 3422855189) (lf 140202833862815) (lf 3359067) (lf 3422855189)) (node (lf 7121298999747529801888) (lf 1925227) (lf 1490998) (lf 7121298999747529801888))))) (node (node (node (node (lf 1335443) (lf 9445602263833815416992) (lf 130857655943338) (lf 123157516910646)) (node (lf 10537361557) (lf 7315529805) (lf 811059) (lf 10537361557)) (node (lf 26940786663461) (lf 1777753) (lf 3449251) (lf 26940786663461)) (node (lf 1499191) (lf 140202699612319) (lf 3375461) (lf 1499191))) (node (node (lf 1695903) (lf 630853) (lf 1957999) (lf 119859653066816)) (node (lf 14966595743) (lf 6375989319) (lf 17248755897) (lf 14966595743)) (node (lf 128654538793122) (lf 14564270233) (lf 3522841) (lf 128654538793122)) (node (lf 4362543145) (lf 9445746397716005191840) (lf 3359091) (lf 4362543145))) (node (node (lf 47832447000599) (lf 118211393151171) (lf 140203907735759) (lf 139652339056726)) (node (lf 123708011454617) (lf 62128917192777) (lf 115457138711704186634747966) (lf 123708011454617)) (node (lf 4228243495) (lf 761933) (lf 3522871) (lf 4228243495)) (node (lf 499757) (lf 108203214782563847118798918) (lf 3359103) (lf 499757))) (node (node (lf 84628054252196339615170568) (lf 8560226109437932765320) (lf 141303419363561) (lf 84628054252196339615170568)) (node (lf 11544101029) (lf 5570600981) (lf 17249067249) (lf 11544101029)) (node (lf 132503030849705) (lf 69825364451359) (lf 3375445) (lf 132503030849705)) (node (lf 140200686117023) (lf 7584161833) (lf 139648178307096) (lf 140200686117023)))) (node (node (node (lf 40134926082057) (lf 97322144410151951708749891) (lf 893035) (lf 139650191573046)) (node (lf 12684894365) (lf 14027432139) (lf 8523800663) (lf 12684894365)) (node (lf 101716705222823) (lf 53332287348809) (lf 3383707) (lf 101716705222823)) (node (lf 93696104730989123407757334) (lf 9371954918371161129118) (lf 3359079) (lf 93696104730989123407757334))) (node (node (lf 10403094675) (lf 56629748359235) (lf 62129856897103) (lf 131954281152576)) (node (lf 12819095703) (lf 14027448519) (lf 1007707) (lf 12819095703)) (node (lf 4094009381) (lf 122060556427466) (lf 3227943) (lf 4094009381)) (node (lf 12953526455) (lf 843875) (lf 3506547) (lf 12953526455))) (node (node (lf 118207768879251) (lf 963883583378350274) (lf 131407411994799) (lf 131956025983066)) (node (lf 2617548835) (lf 132506252353737) (lf 141304358756543) (lf 2617548835)) (node (lf 11879702695) (lf 123160135155916) (lf 3440961) (lf 11879702695)) (node (lf 1564735) (lf 130857454854342) (lf 3473791) (lf 1564735))) (node (node (lf 7969822190145161576596) (lf 12175328519692063703115) (lf 9445818464107210014928) (lf 7969822190145161576596)) (node (lf 56628540153895) (lf 1531274456746983444) (lf 141304358772929) (lf 56628540153895)) (node (lf 132504104607917) (lf 123710025195727) (lf 3490133) (lf 132504104607917)) (node (lf 1144019320927797406) (lf 132506789404841) (lf 109962437656616) (lf 1144019320927797406)))) (node (node (node (lf 13423149193) (lf 111063963566275) (lf 893005) (lf 1785946)) (node (lf 14832607389) (lf 14832771277) (lf 7986667575) (lf 14832607389)) (node (lf 8560118009301034123428) (lf 5973286937) (lf 3326221) (lf 8560118009301034123428)) (node (lf 101167352037526) (lf 53332690051153) (lf 3359083) (lf 101167352037526))) (node (node (lf 172051) (lf 56630687948871) (lf 69826438291503) (lf 126457259802696)) (node (lf 53328528793625) (lf 16040714443) (lf 1711438235333132380) (lf 53328528793625)) (node (lf 11879686309) (lf 122060489179290) (lf 3391797) (lf 11879686309)) (node (lf 12953526441) (lf 7181492323) (lf 3219847) (lf 12953526441))) (node (node (lf 118208171532435) (lf 44535120453701) (lf 140203773452463) (lf 139653010145376)) (node (lf 93469629776035) (lf 1080987069898670280) (lf 140203706269886) (lf 93469629776035)) (node (lf 12819226795) (lf 53332690034775) (lf 3342663) (lf 12819226795)) (node (lf 69823350956063) (lf 130857387475110) (lf 100065759117336) (lf 69823350956063))) (node (node (lf 120407194820755) (lf 120410416439491) (lf 1007735) (lf 120407194820755)) (node (lf 127005338443943) (lf 103367511405016791359471638) (lf 141303419248833) (lf 127005338443943)) (node (lf 450611) (lf 140202833862871) (lf 3424599) (lf 450611)) (node (lf 96718788228421268288241696) (lf 16175145161) (lf 126455112319016) (lf 96718788228421268288241696)))) (node (node (node (lf 1679533) (lf 565315) (lf 131957302051020) (lf 1966192)) (node (lf 6375858207) (lf 8707854109071898132676) (lf 1908953) (lf 6375858207)) (node (lf 8560118009301034107016) (lf 14564384921) (lf 3260687) (lf 8560118009301034107016)) (node (lf 3825655849) (lf 106390194929471083827036192) (lf 3408241) (lf 3825655849))) (node (node (lf 10470203538) (lf 127007083520195) (lf 132507192090799) (lf 123159664394326)) (node (lf 10625612834976808796184) (lf 1712209) (lf 1711438234393477180) (lf 10625612834976808796184)) (node (lf 1433647) (lf 761947) (lf 3522869) (lf 1433647)) (node (lf 4362575901) (lf 1603338648525766692) (lf 3441021) (lf 4362575901))) (node (node (lf 963857191877664914) (lf 110514274869385) (lf 1974385) (lf 131957099724906)) (node (lf 335909) (lf 679955) (lf 8658083905) (lf 335909)) (node (lf 62126769446959) (lf 69825498701903) (lf 3162443) (lf 62126769446959)) (node (lf 106115691372719) (lf 7047274537) (lf 117657945423896) (lf 106115691372719))) (node (node (lf 6241394717) (lf 1053955576194228418) (lf 1007715) (lf 6241394717)) (node (lf 127005875298467) (lf 122060287959238) (lf 3219847) (lf 127005875298467)) (node (lf 1387141674337452068) (lf 122610245099727) (lf 3408225) (lf 1387141674337452068)) (node (lf 9445602264933595545776) (lf 109412288176133265261609034) (lf 105565330604086) (lf 9445602264933595545776))))) (node (node (node (node (lf 1597587) (lf 1597507) (lf 1941613) (lf 126456051843126)) (node (lf 12684861595) (lf 6241755205) (lf 679987) (lf 12684861595)) (node (lf 22542605918217) (lf 6510288983) (lf 3482023) (lf 22542605918217)) (node (lf 93696104730989123407855654) (lf 140202699579599) (lf 3391845) (lf 93696104730989123407855654))) (node (node (lf 1695919) (lf 13423386818) (lf 62129856929895) (lf 123158187999296)) (node (lf 10671579287) (lf 7449731143) (lf 140753059381432) (lf 10671579287)) (node (lf 3288703013) (lf 1008925627905540248) (lf 3178785) (lf 3288703013)) (node (lf 4362543129) (lf 9445746397716005126304) (lf 3391859) (lf 4362543129))) (node (node (lf 47832446984211) (lf 127007486173379) (lf 140203907735727) (lf 123159932829786)) (node (lf 864779649745649816) (lf 12396644407632502292552) (lf 115457138711704186634616894) (lf 864779649745649816)) (node (lf 7449468967) (lf 761885) (lf 3162431) (lf 7449468967)) (node (lf 499741) (lf 108203214782563847118798886) (lf 3383707) (lf 499741))) (node (node (lf 84628054252200188107210760) (lf 8560262142083443769480) (lf 132507192074449) (lf 84628054252200188107210760)) (node (lf 1368103) (lf 1531274456747098180) (lf 17249067233) (lf 1368103)) (node (lf 132504104607919) (lf 69825364418639) (lf 3391829) (lf 132504104607919)) (node (lf 140200551833775) (lf 7047028777) (lf 100066832859176) (lf 140200551833775)))) (node (node (node (lf 110512261243017) (lf 13356277955) (lf 925805) (lf 1572928)) (node (lf 14832378013) (lf 13758980293) (lf 8523800631) (lf 14832378013)) (node (lf 101716705222821) (lf 48934106505241) (lf 3178765) (lf 101716705222821)) (node (lf 105015642742935) (lf 9371954918370892693662) (lf 3408231) (lf 105015642742935))) (node (node (lf 10403111059) (lf 56630151028807) (lf 62129856897071) (lf 139650862661696)) (node (lf 14966579351) (lf 14966989007) (lf 8523833451) (lf 14966579351)) (node (lf 11879686315) (lf 999920078253801626) (lf 3457321) (lf 11879686315)) (node (lf 12416639145) (lf 876643) (lf 3252619) (lf 12416639145))) (node (node (lf 100615985504407) (lf 1035941177416278210) (lf 140203773485263) (lf 126458870415456)) (node (lf 11208532131) (lf 1008921229322191048) (lf 140754603065566) (lf 11208532131)) (node (lf 12819243183) (lf 123160135155868) (lf 3522881) (lf 12819243183)) (node (lf 35738356211743) (lf 130857454854310) (lf 3506559) (lf 35738356211743))) (node (node (lf 7969822190145161576584) (lf 120410416455883) (lf 9445818464107210014896) (lf 7969822190145161576584)) (node (lf 10847144907794660253730) (lf 1761367) (lf 17248952545) (lf 10847144907794660253730)) (node (lf 132504104607913) (lf 140202833862875) (lf 3539285) (lf 132504104607913)) (node (lf 1581121) (lf 15638257865) (lf 117659019165736) (lf 1581121)))) (node (node (node (lf 147339658756124) (lf 1613893) (lf 892973) (lf 1835104)) (node (lf 4228128799) (lf 15906513101) (lf 2105577) (lf 4228128799)) (node (lf 8560081976655523119240) (lf 15101272279) (lf 3162383) (lf 8560081976655523119240)) (node (lf 104465886920854) (lf 53332555735073) (lf 3457387) (lf 104465886920854))) (node (node (lf 1946361877) (lf 12027664488512367419458) (lf 132507192090855) (lf 128656283091016)) (node (lf 53330676293663) (lf 14966972615) (lf 1711438235333132348) (lf 53330676293663)) (node (lf 12684992677) (lf 1810525) (lf 3424565) (lf 12684992677)) (node (lf 12953526425) (lf 7047241765) (lf 3375485) (lf 12953526425))) (node (node (lf 118209782145171) (lf 99135754527527676485877828) (lf 8855513644349823500462) (lf 128658296356966)) (node (lf 1351717) (lf 712787) (lf 2105473) (lf 1351717)) (node (lf 12819226791) (lf 69825498701915) (lf 3408201) (lf 12819226791)) (node (lf 69823216672799) (lf 1908841) (lf 1245208) (lf 69823216672799))) (node (node (lf 86871888846994) (lf 129207314800843) (lf 974947) (lf 86871888846994)) (node (lf 127005875314855) (lf 103367511432038939215052822) (lf 3162371) (lf 127005875314855)) (node (lf 417827) (lf 123710025162911) (lf 3473751) (lf 417827)) (node (lf 106115691389089) (lf 16175145129) (lf 131952670539816) (lf 106115691389089)))) (node (node (node (lf 13691617436) (lf 5167980613) (lf 131957302050988) (lf 2080894)) (node (lf 10805829787) (lf 6376005711) (lf 1777849) (lf 10805829787)) (node (lf 129204361715875) (lf 15101272265) (lf 3326223) (lf 129204361715875)) (node (lf 3825655833) (lf 141302345474209) (lf 3441009) (lf 3825655833))) (node (node (lf 10470228117) (lf 118211393167559) (lf 140203907735783) (lf 126458199326806)) (node (lf 123705863954585) (lf 62128917192783) (lf 2089087) (lf 123705863954585)) (node (lf 3288719399) (lf 794717) (lf 3359031) (lf 3288719399)) (node (lf 532541) (lf 1603340847549022244) (lf 3473789) (lf 532541))) (node (node (lf 963870386419851410) (lf 114912455614601) (lf 111225898279995991999184976) (lf 139653681234026)) (node (lf 368677) (lf 6107619411) (lf 8657969249) (lf 368677)) (node (lf 62126769446953) (lf 69825498701855) (lf 3342667) (lf 62126769446953)) (node (lf 106115691372703) (lf 62129454243913) (lf 126454038577176) (lf 106115691372703))) (node (node (lf 4093878293) (lf 1053962173398212802) (lf 1007699) (lf 4093878293)) (node (lf 127005875364007) (lf 122060287959190) (lf 3227907) (lf 127005875364007)) (node (lf 1387141674337452052) (lf 140202699612375) (lf 3440993) (lf 1387141674337452052)) (node (lf 9445602264933595545760) (lf 130857723322570) (lf 109963377180726) (lf 9445602264933595545760))))) (node (node (node (node (lf 1597603) (lf 4765294659) (lf 7584194667) (lf 128655075131446)) (node (lf 14832345243) (lf 7315497029) (lf 13651140118577370775602) (lf 14832345243)) (node (lf 89464347826477860678582280) (lf 5973401673) (lf 3514795) (lf 89464347826477860678582280)) (node (lf 93696104730989123407855638) (lf 140202699579551) (lf 3424613) (lf 93696104730989123407855638))) (node (node (lf 13825851550) (lf 13691822274) (lf 69826572574827) (lf 126456722931776)) (node (lf 12819095707) (lf 7449862223) (lf 1040507) (lf 12819095707)) (node (lf 4094042157) (lf 1794139) (lf 3277089) (lf 4094042157)) (node (lf 3825541145) (lf 9445746397715736690848) (lf 3424627) (lf 3825541145))) (node (node (lf 47832447049751) (lf 127008023044291) (lf 140203773485287) (lf 126458467762266)) (node (lf 1008894837821505688) (lf 12396716465226540220488) (lf 141304358887647) (lf 1008894837821505688)) (node (lf 7449600047) (lf 123709890977997) (lf 3277119) (lf 7449600047)) (node (lf 12886450348) (lf 108203214755541699262988326) (lf 3408255) (lf 12886450348))) (node (node (lf 84628054252200188107194376) (lf 8560262142083443753096) (lf 141303419363505) (lf 84628054252200188107194376)) (node (lf 56627600613411) (lf 1531274456747098132) (lf 17249067201) (lf 56627600613411)) (node (lf 106114751766697) (lf 69825364418591) (lf 3424597) (lf 106114751766697)) (node (lf 140200551833759) (lf 62129453998121) (lf 1376296) (lf 140200551833759)))) (node (node (node (lf 11275534473) (lf 13624713411) (lf 7584194637) (lf 1638472)) (node (lf 12684861589) (lf 14832738507) (lf 7986798679) (lf 12684861589)) (node (lf 101716705222793) (lf 6510288969) (lf 3195149) (lf 101716705222793)) (node (lf 104465954168998) (lf 9371950412022486253726) (lf 3424615) (lf 104465954168998))) (node (node (lf 84672462880915) (lf 56630687899719) (lf 69826438324327) (lf 117661166649416)) (node (lf 14966841503) (lf 16040730831) (lf 8523833435) (lf 14966841503)) (node (lf 11611234469) (lf 122060556427418) (lf 3211569) (lf 11611234469)) (node (lf 12416639129) (lf 811075) (lf 3449251) (lf 12416639129))) (node (node (lf 118208171548823) (lf 1035945575865442498) (lf 140203773485231) (lf 128657893703776)) (node (lf 11476967587) (lf 1080978823360118984) (lf 140754603065534) (lf 11476967587)) (node (lf 16040468655) (lf 123160135041180) (lf 3547567) (lf 16040468655)) (node (lf 69823350956087) (lf 127558852591782) (lf 3539327) (lf 69823350956087))) (node (node (lf 7969822190145161560200) (lf 120410282221763) (lf 9445818464106941382832) (lf 7969822190145161560200)) (node (lf 127004935774371) (lf 103367511432038939215151174) (lf 17248952513) (lf 127004935774371)) (node (lf 1080969475564880044) (lf 123710025195679) (lf 3359063) (lf 1080969475564880044)) (node (lf 35738356162593) (lf 15638257833) (lf 119858042454056) (lf 35738356162593)))) (node (node (node (lf 1417373) (lf 4899512387) (lf 132507057873101) (lf 1884262)) (node (lf 6375612447) (lf 14832738501) (lf 2105561) (lf 6375612447)) (node (lf 8560118005452542083208) (lf 123709622509721) (lf 3211535) (lf 8560118005452542083208)) (node (lf 1515577) (lf 106390194929471084095537232) (lf 3285391) (lf 1515577))) (node (node (lf 204821) (lf 12027736546106405347394) (lf 140203907735787) (lf 131954818023496)) (node (lf 53330676293661) (lf 16040714439) (lf 1711438235333001276) (lf 53330676293661)) (node (lf 15906218149) (lf 6510321755) (lf 3473717) (lf 15906218149)) (node (lf 12416524441) (lf 1603340847951921220) (lf 3391869) (lf 12416524441))) (node (node (lf 118209782210711) (lf 99135754527523827993837576) (lf 9372026984762365821102) (lf 131956831289446)) (node (lf 303139) (lf 745555) (lf 8658083953) (lf 303139)) (node (lf 16040452263) (lf 69825498701911) (lf 3424585) (lf 16040452263)) (node (lf 11732417495893667069982) (lf 7584161895) (lf 105563317338136) (lf 11732417495893667069982))) (node (node (lf 1286173) (lf 129207314768067) (lf 974931) (lf 1286173)) (node (lf 100617059360931) (lf 122610110881991) (lf 3187075) (lf 100617059360931)) (node (lf 417811) (lf 140202833862863) (lf 3539287) (lf 417811)) (node (lf 141300197744825) (lf 15638012073) (lf 139649252048936) (lf 141300197744825)))) (node (node (node (lf 148439304618014) (lf 5167980613) (lf 130307833036972) (lf 109964048269376)) (node (lf 10805829783) (lf 7449747535) (lf 17248887001) (lf 10805829783)) (node (lf 95669055742114) (lf 123709622395033) (lf 3424537) (lf 95669055742114)) (node (lf 35737953558569) (lf 123709622460577) (lf 3457393) (lf 35737953558569))) (node (node (lf 1237015) (lf 127007486189767) (lf 132507192058063) (lf 128657222615126)) (node (lf 123708011454623) (lf 62127843418185) (lf 70927023726687) (lf 123708011454623)) (node (lf 4228259887) (lf 6510321693) (lf 3408183) (lf 4228259887)) (node (lf 4362575917) (lf 1603340847951675428) (lf 3506557) (lf 4362575917))) (node (node (lf 1253401) (lf 128107668906183) (lf 111225898279995991999184944) (lf 139654083887216)) (node (lf 11275640994) (lf 5839151171) (lf 8657969217) (lf 11275640994)) (node (lf 11215908654132681343016) (lf 69825364451415) (lf 3178833) (lf 11215908654132681343016)) (node (lf 140200686117047) (lf 57731273269289) (lf 128653061865496) (lf 140200686117047))) (node (node (lf 6241624093) (lf 5436448837) (lf 1007667) (lf 6241624093)) (node (lf 819750800968704162) (lf 118761685827734) (lf 3326211) (lf 819750800968704162)) (node (lf 1387139474911428628) (lf 122610245099679) (lf 3490145) (lf 1387139474911428628)) (node (lf 9445602264933595480224) (lf 130857723322538) (lf 117659958689846) (lf 9445602264933595480224))))))
set_option maxRecDepth 524288 in
private def p1217563 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1034205865a8b57129c30e45a980aa06422d3c4ab0c2504c61fe8131084116960d180db02f504c61fe81310805036606c86888b47135c360459787b61cfa2bcc3070e21152626f866e8293136437e412d829204b200ac549002900062a48000803f165c00f44fd8b5a13f22a2c5b10a89146e2d7851a8aa316e42d2420b8b72082a289c5c50a25153e2e285788a47153c29144878b56121a28dc5a7090d144e2d184868a2316a4243420b8aa2082a00fc51b003d0056289801489ff144400a400189fe000227ec4fd00011b061eb86c08d1f124434741d98852076238ac3e50e29151e1d585468de30f6437843dd87ba1cba0eac48d03a91d36249874c8dfb122c37e4755836e1d7238ec3d70ea914760db851c8d030f6c38e467b894e19ea097c4a90d01033e09780ce825b04b40b7476d85720ab4237476b88da0abc238476984a611722d0c27508920ff22cac5a10b291d9e006806e8a6b16bc29a4081810207f220bc4170832007228ac515003d1d961b984d0828b051c0a281848ec712041db439f873e11c23b0c0a30401107620e845c8ebf129c25a44f989f200023aec3f7064612923adc02b010600ea067c0cf01c11476006832300d910b62558339096510ae0c480d501ca044a0ecc42b085a007c28e81d88eb30fdc18c84a4885f10bc2604725813a0204063458b8e4a162a3abc45f083b12d42db859a8837106c00d841c8eab0eac244842907891d4e07a818e8e1b0f8c38647518ea2123424986428ea317fc245860a8e9f17e4249861086cf1964245863c868303ec0ca40798b7615f41a084b700f20e620eac1d506ce13123a6c043061a0bca3a5c3050e0d0a5614a82cc8e93138439546f187561bc22d2c5a5090d1d1e1c38385004d1c2e18782d70e151d161c380268e870784013473f81b61cfc38e474187560eb432a45158b62145239fc69902f5151e1e18547076d1c4e243871305dd1626172858907751cf6254840b09651bf625386fc8e77129c259473987ae0eda39bc40d04421cd625986c305c9159e2d785668b0f16bc2c3451f8b5e147a399c7330b951c9e0b9872b03321cd2360c4a7081a1b0439384b28aaf16bc2ab47358b7615040c345438a9e150a399c59107851536002802d0a991cc6002824700b20c02397c3ab081a1bd238bc5910ae90c2e18587168e5b108c1fe472b837a12da2cfc5a10b3d1a7e16182548ad715ac34f817c8b0314f42b145198a32007a2bfc5810afd1ca6254840909651c9e34685b48b8312dc06d85c10a7605ea392c5c50b311c8e36884c08e4316dc2bd4425884a0ecc1e1471f82e605ea38ec0db0d111c1625687048e37040c22f4719806e05fa38bc2c3072d15062d785408b1f16bc2c7471581b605ec34c868a8e2715c42dc85a48e23123c16a822f04420bbc28582e48e1f124c02182f08e1b057422f470b84420b92384c4dd09651c1e16a82e48e0b109c260470385aa0b9a1cdc0b307351c0607d83d28a9b09ec19945098a12153237fc42f07851bf61ab84c08a07140c2c345b3885e0f1225cc40b097113e62d984f88a1f143c00f46fb82e6061a296c0370a59143628680148df30b5437bc03705cd1bd611083b689ef1a941db44f589ee13d2379c22f05dd1bc611083b70ddf1624172455b88ea036c146869907710a3623c803701b6069c0bf420f8b62156a0e4c20f051a089a0e3c1c9002e071a376c0f5023103e622080f907991bae26684d103c61a1a369c2490da51ba63748631062a18ba374c319063a18ea373c297044d1b7e36f83e107c617aa372c44108dd1b8e1eb863c80cf069c00580668dc305cc2fc46df8c6e0f942fa46dd87b20f6c2f546db85660aa4237431f863e0e9a36cc23f07951b5e22880268dab11c40a7846a8ab316842ac46d3887e0f2a368c5c30b691b3e21b867c8d9b12340e784c48d271a4c17745738b5e15ca2b7c5c50add151e34685828a3b146c2cb8546853f08bc1e1429d853a0a7a280c01f0a0214722b2c5650b7215ea365c20d04991b26244843109811b1e25b86c58a0614d2361c5030acd1b0621483ab07851afe07a83cc8d7b0d5c24584c48d77114426646b984820f2a35bc155004d0a7e14f84c08a6716e429946b586d20bf22c2c5b90b0914862c08520854f131415384c2854b0bbc15284c08d6705b4100452d85aa0ba2282c5050a591ac621e84ce8b6f16e42db46af8a7a14c2356c35105f91aae1bf83008a77142429d46a9836605b408c46a7888a009a283c5070ad51a9617485898b1216842b446a382fe1a862b5869f8b0214e234ec5550d3716e42b246998cf214da2e1c5c50b851a5e1be83008d2b0ce425b452b8b5a14aa349c5730b5e1722348c241079d1a3e0b9819b01d605fc1e385310d1b17142c5468b84420eea344c3ab07711a1e15b867e8d0b114c15b80268d0703bc1f783ce8d030eb420583fa8b2716d42e285928cff0564013467d89c6133233dc1bd09b612d22c8c5a10b21199e33380008cf314142c446738086061a285c56f0a16158a28bc00101ba19ca287c51709f7005427d850e89eb13d40004677807219d60008673802a13d42d8850c8a7b171429e4671803e0b1428a85b10abd19be206866d837a12d2335c24105f519a613982128ccf007c27c85b30a2d199628b801e8a07140c2dd466380a20bfa330c00d022d) (ReplayFast.packedGroup 6 0x1e2e110833d01311e1e19e873a8e431c8439d4235850208d4132478587560f12357c1a50d5d047e182811e849b084412641c183821dd61a284b6843b0d0c10e82e48ce7077c2684575834200dc0de81730aea19ca3b8c03703010a962b785c3054919ce0e786728ed309dc19540b381660e623abc787058d02662068099076d1cd620487348deb0f8437a42078586088422e8207076d0bd619e830f04421bc41db847d013319e42de84b280bb124404c402980de01b4014805c85c3099411a826685bf05b423640e78d1a15bc3ab82ef05ea10c424082df05c2039a3abc68d0ade1e1237cc3090df11c760ac81eb0046115a37ac4070de91c6e2c38535027e0eea38bc3eb0a8b03cc1e641d78386075c2a2850c8e1f009c1c3856583c61342153c45303c2133a0a0c4c3054e173c0a0866485e30c1401c80b70aca1c0a0c2c1730332061205bc0b7067e0e6204cc19b013107fe2068688811302240ff42a386ae0e5a095c1bd0975025e111821b0255018617982a305e1010602082f1012e01820dcc03703711bce18e85808d930fd425246a5888e133a285c3e3043d06e61f282210d4a120a06ec1b901ba0602284c37f05f9095e1ed822f0442095a1b2c3650d91040608081570a11120e06d850b09061a2a05cc0b900c11abe19e8599090a1bda350c03f03960642287c1d30a1d19d616e835305e1199e19e8706823f122c08f403587de00d22e7c095012e13122e5c14d02dd118e269846309a10c5e02883170d69168e0ae81bd0ead13a627481df099d14ae184870e83e30b5c19d82e6824b06e40bd812503e114260a883fe839b14ac0764103837a073c0b981990b92173c29a85410a1205ec0c28103030f06f426d81f0808f124c0b98199039a011c0c3459d83761dc22ccc1bd006e0cf4188817d0a7214d428385bb05ce11f43a4456b806e0c242b586f88b170c4c3ba4067806e019a2c0c4ef07e61292285c0db07ca142a2bbc733096903fe07f83d28aeb1abc0be445f808e0bc20adc357073105160ad814508bd154e1b684d08a87073c0c2452f894e1caa28bc3af076213d2033c0db00ce05fa285c2210d1605fc24086a08a0b036c1f1815d02be152c0f84393892619ca174c30501721be42b2839881cf0f1c02080e6858b029c19942bf8446086c33a429d8a2616d20f7c30505aa1c3c28586f68317029c0f44107891e1bca032c48f05e61c5c1e3400b81d6010c247822f07be002c3a685750aee14142918543020e01940f7818a85030fcc1334231846208cc333425383121604174424f8596099211ac20d049d076616583a8813305cc1eb83ab0d02165c0758583037a1a3429e83c50312061404c81d8843f06f40d180db02bd081e2c2859a82bf161c29a83b9027f120c0bd413d876205d428d412b81ae145a093c1c3082a12d204dc3b102ea154203fc4d7094e10341d583d7091210a409e84c30982026c09f81270786151c2d1858d0b1e0a142c285b70b3a1a2425a845d00fe04ac286829d0a29049e26b84290912129c09e84c3027e13041eb83ab081a049c2ce859b0b0e16dc34483b7096612d4142807f0256094a093c4a709ae10a4244813d09820a8c09384c3027e026c1eb83ab081a117428a85010abe154c0af83b70cf216f4259828107260b120afc2a3040e09fc11a8357058904f621483d70756135c253840d0b92171c2e585870b1e16dc2cf8689076e1c7438d84b3096a117c0958285027a01fc27d852f0cf6057a093c42909120f5c1d584d7094e103409384c10b92172c2c3859f0ed20eda093c127085212241eb83ab09ae129c206859d0b3616642c385b70b861a241db84b3096a130c095821f00fe04fc129c4fb0f15049e214848907ae0eac26b84a7081a117422f82bf04a60edc2c186790b8616f426184b3096a04fc3c5807f024e13ea09fc42907ae135c2068143027e1c742c5845e8dd71bac17d478d814a01623c5c2a30136199210cc1870286062201ac0f5035a045a018c1bd034a14d42c3818102f600d4018848302ea0ee41dd8413082a086433a436186c21b223c4c4350799121e28384868d431a841744787802a15823c2c3c309020bba38dc71d081a1c6c3444783842a1d2a3bdc53502f91cce362817c845b10c411687330d911ab601f87728d270b541774527863219aa12bc00b04ad007e05d801f0a4d156607b818e85130a2427d40d9882a036229bc5bf0afe0e62290c31b0eb90b6e16d803305cd0a961b282a4872b0d9434986c884b30ec41d784f8823f0d5c3b940678a72148428385370ab219e401b8311001608843bd8067072a0962068c0d1023d14fe29f85c7030e131401f86ac8f030b54321477f8a26160c1dc477d8492009a3bdc22107ca0b94240868a8ef318a4213862a8eef06d40d585d28eeb0884175477385aa0bc23b8c03902f90efe06d83be85c705fc24082e307751a8e01b86a30ded1dbe16c82db09e91bde18886f68ebb014417e40e781d2039c333473f80a20642397c1ab0c4916ce07585b28e230c1418386308dfb14242e742a1856e092a11bc3ab075a185c223861880030a8411b80010aa51b3625786128d830ab415a826485830b0415e850e8cdf102c3034417882e0ff232dc4a90c31171625584a90c9116ce1d984890b6516e6205865c8b631d0420583b68b5f183436685f88b5b)) (q (ReplayFast.packedGroup 6 0x21c03a45fb8bf6195c32882f50c6d17ee20685fb0c9a189c319812b061e0b0c1f082210b76155c12a45fb881a0eac1eb85fb081a0bd430a45fb8c3e04ac2dd858f084a0f0c396863485b30b6406b86768be302ac0a980268bd302942f2c02d00e90a5e14b83330656021c149834e852f0aa414582d083930724199832b010e0a5c1a740b9806e069405c455b83ca11d2265c385089a133223ac44f099d0f760ac845486e70e1411e82fa855f13941b9876481ef03dc342847908ee11cc15784cb070a11d424883dd06e613342268443056e0acc2d682fb06060c6c18c855b0b5a0cf437885fd0bb2077c104861e8ab70c0c37486f1066a0cec195864487bb0e1426a84e509ce138c264849705f60ac411e85d10ab6189432886310cda140c1ee455b85ea156a2e8c40507fa16b22adc61f0bfa08243ae85d888eb0abc265838508ea11cc2ad84e509c6125c326865705f60c3411e86328ab7156c31382af09960e1407b847906e6133432682b704120bec18d85dc8ab70abc265838501ee11d423984e70dd60dcc26683190c9a110c319830d0cad132e07b855b0996189c2cec1e30e85132e07b82af0ab6072c23c847508e606f42ce84d509ca138c26584950932125c326865705fa08242068505061a02ac2ee85f30c661adc013800d029a04622cec0f7055e156c2638605033206f423c847708e60dcc326833d09c2082439585dd0b76159c29a871f02fa167406d80330be6025c0db875905ca0c3c3194373862a0dcc17e84cd05f6168e05586868ab7131c24885f88a17139426644c783ce079401342af81ee1a1430840f788ea11cc28580f702020abc1bb82b505720ab431d84cf067a13542718495092e1904371830d098d0abe28580f7020211d423984d109a6135427284e3092a125c21182b7055e1c2431d8641040e0cf437184c78c5e1e4c04c4101870a13442698497056e0bea07bc6170a16168c27284e709c6125424c8717098e134c26a85e5032202b401380f701e2040423c85fb0e7e17442f485d70c560f5c2ad45d188f21744239866d0b76161c3404101880a04042d645d18be208242e845fb8c4219042f681bd081a068c2cb45e5892211e423a84730bfe180c30485fb0e8a0cf41eb840d061a08243c7814b0bfa174c2dd8587043e07fc2f280d5001a046a38bc49108f211d4239818f0c0618242fd833d07ae103418682090f1e17f42e985bb0b0e087c0ff85e501aa1982263c5a3092e126424a84e309ce1394248847908ea11cc21184c70caa1bfc0c786030c12009c2fd83d7081a0c342cc814f041217f42f285d3001a046237fc157004d195632a82fd00ae013c30185fb0412174a32ac5ff0c7618840c8804d0412176a2d1c491099e13442d185ff0dfe055c3848027015a06440d681af0bda19542ed47098816103431f84370c811bfe2d184910bfe1344267818f032a06b40d780ad0bda176c1ed80270ab6113c22285ac8b4713443a284cf02ae111422784910b4616b4304818f035a06bc2fa85e10cab0f6c2ad45a388b61d94267849108e6113c0ab85ad0b461954301818f0a921cba32ac33d0e11168e2dd858708b616b424885a28bdf1a042f745a38bf21a040c781ad0bcd142e2398493091e195430285a3099e134c27384e30932189c32b818f0322152420680ad0b76009c078850b0be5168e249848f0c0a195423c85a309a21bfc32b8445004e0de4056864d032206bc0d585dd0412189a37fc479091e195424986050b4613442118473081a1bfc3268379004e055c0c781ad035617cc31383e30b311bfe206848f0926181423b847508e60c3419e830509ba18cc25985bb0b0e159c17382db0dee1d2c01c85dd012e0c8c0d783b907aa12922d1c4e509ce12643268627031e064410481570bba013401341d7837a075a02ec40d00b90bd61ec82f4861b13742d14067834e019a005c30d0015040e24681028b630fe42d841ff87ae07fa1a6c4890dfd0d2e1a580190699075e0e281d6840f0f841034505834614122d1c3e10f15120e1f2848280cf0f94033459989be168a005c19f00150a9624582a484af0c2412b4543891a150a104c1a50b31000610480008dff0ecc37f40d987b6036237ac3ad0de912be220871686c312bc1b0452f89b614ba0a8c44707a503460a880d0849b0ac41264735805a1e3232ac48f0d0a11dc2398783089a0adc15c82af08861954268865709aa139424a84970c9a0cf418287370e6a18cc3c9c21504c11e0e247868508ee11cc26784d309aa1394273849509c6125c15a82ad0c9a189c32b833d060a152439b85bb0c66159c3c182608d0b123c30b868505da1d3a342c1e703be079434287970f2a1e4a3cbc1e503ce1b5a3cac02708ea11cc3ca879907960ad411f84cd0cfa17ac36f84d509ca1e5c2fa479988ea11cc1ea83e9092a0fb42fa84cd0bd6137c1bb87978f1617c23cac1bd08f211d423980db03461c540bd85350b7615243ca83cb07d20fb431b4795856a08fc33e86368f2711d423985e901b6009c228879307960ad411f84cd0cfa1b7c30f84d509ca18ac3c586248f27114423b847507aa12541f684cd0c3e0ddc11083070c4a0cf42c446d98db2009a342c0f507de1afc34283ce8e3f066438f4791806e06740be478f89c204aa17ac3ab05e91d8e34d85850ec60b920c4c1730311) (q (ReplayFast.packedGroup 6 0x2140404089811e022231dc33d0c751b9e11384ba85a30dbc16843318c1a073c2fc411d823a0ffa054c32b066202a401546e38e7a186234fc1490c2109de00282770d3d0d261a4801c83d7008c0f546cb8e5218620fbc611008617520fac1f503ee0e9a226c44d004d1b2626d84d90c4907ae01281ea8d3f0ccc04380a700e91a560ac83fc8d230c0417d831b0e6919de30b84290c35195e2f4832c8c6f18dc32b84df0c59197e00585d48cb300940f44547845e151a282c0550011105e20b861a827306f428240df81be04e207fc3ef01fd1936187863a8c670e0419540838cba18e432f8653075a0c32015c02b010517ce1fb812c896b16b425a45dd88f212242f986330c9a019c2ee46058c0a182c24886588cd70bdc125465789ae18da321c15902a60ffa302c489091a18121e2c61d0c2e01fe03f861a8107020c03a43b387660f1231ac2d50c210d9e31a864309120d9a32ac6550cbe1364328465589ae137432946378cbe136c3154635891e0d9a20bc4df09ba1892175c2eb0926124431e42eb8bfe123c3024271803a09c420b42d98d160b6c17582d905c90c7e165831e8c4f111c269428984820a222ccc4090b31188619b86f68bf7079c013454b848e0022225c1dd03b61df2220c055060110fe2258449004d0fc621f8441004d0aae07e877d06010a261f883d083e711441554187867a07ba0a0c2d509161c4a094c0f5032501ee0de84db094e152c2dd85c9030e07cc33d872b0252050403d828885430f3415083ce823b047401345f588a6133a2f8c3270b4e1a5209ac13501c1169623c85a4832b133c37f81948bdf0e8c1d38293059d17ae19e873c84c70fb413182610646003a2f2c4d90f0d168e0c983cf0b460f322f0c2b3066618d434b43c781d60f7c1e345d1836613bc36442798562084413c45cd87de0f322e5c3f10d21171622984d28b1f0cec39d42a38886133203ec33d06ae15e418282d50912129c2e485c70b9a159c2b985b70afe1c1c38182ef0e7612dc151822300fa08cc20a8756846b11bc23682bb080a1c841cb410f846a043c00744bf85aa0c1c39b44b1859e0e8222ac07306820022215c4a70e7612343914425835602b4057819088031d8c2bd405389ae0262017c05300e600ba1e1c31505f50dce053802680970c64025434b86ee009a169c0af079a0f2c15a86b685a30dac01342ab88a6009a14ec27704950a06110830709160b541d5822f07b20a042b8858d020e12fc1e142818b0a1a6c1db84b105c909f61f982cb063a16041d081b50366003c132c28104ca0834373425d844208bc1ec854684b70a3c13d404b8cd6012a121c2d502fb0a74259412d8c36179c30b805d0bf1044606d85e681c702ac0f440c986661884195404b85f60bf406784950192072414b86770562093410882670222134c05586b7098e009c0a9814d02fa012c006800901a6038c00d8137025a09ea0bec2fb04220ac417e80cf09321254169800f0e6a000c089832f01c20a3c0b7c017069d044617d82fd019e03240e48495052e19dc126826704220ac424c84e709aa00fc17680f7099204440108057009e029422a800f065e09c419a834f002e05bc0be8227881a186a0bec17d0b7604ac306417d8dc2195430685410a6a06f40cc842b0e3d0446013844f04f6006414785e5065d033e26885a30999032632282fb045203dc26a84e7093204442dd817d0192174415b80ce82fb191426a81110b76163c17e82fb04520bb4158821104fa09e4148812d0846132422786cb004e015c027817c825b134c2f883fe8223096c206862b0c9612ac39540cf85fa16b41138027009e101401f8110819319dc3228499092a139c26a822901ee096c2dd85870aae163c064841b044e090c01382b706e6100c067812d04ba193432b863305370f84110830f0d3d0976340825d07b20f5c31b425d87560edc1e380e5022608842f542438b1e0bf417680ab00ae013c26984230d9605f629a85670c8a1b8432a817d0bae188c16b86f682fb06f40cc817d006e1752113c44f09a6054c20140c98192135427386770c8a096c2dd8495045203dc2fd823d04720b44113824304cd096e25984ab0256188a121c0f709aa139c32285fb05fa00fc2c3853502221d7400685a7096616d412186270c0a17cc0de80db0e3d090e1d585ee8223163c2b3864509ce135407b85e10c8e0eac1eb83c3084a108c26983fd0396131c2e286290e4e181a064c6770c8a0d2c17e849909ce135411480f70036090c155823904b6032401080ab009e05bc269842308aa169c20084b3019e03442dd81110ace163c32383ab0be9032600c84e7003619141a582fd09321354064825d05a6000c02a802701c2172c15d829b042a169c25985bb0b0e159c2f0864707561ce2323c64d0c4e1abc2ee45e18ca218ac35785e08b97191424c84e709aa03dc37184c90b961adc1fe85a7022212cc2dd85b50b0e1d042f7c6e10a260b5c2f786468dc7191424c84d501ee134c211844f029e055c2d38111096616ec2de858f0b3e1d042fa86570be60f8c22e45f587860f6c1eb85f48d97193432883ab07ae0f0a322c33d06761912169c02700120b4c02c425d809600ec037425b84b6097414d42d3898e1562155c2d30d960a6a121c3730556090c112829a8cef0bf4320c3330c6b0cac052802d0c43) (ReplayFast.packedGroup 6 0x14d435785d50a4206dc370811102f501de30a86c900ee187434e83ab04ba16ac37586110bce10c421982510b7616fc182835700fa0f6c11140158c2e0cd400a831b0c2a052630685d50b56036637580958d861aba00ac335002a185403bc6c90c221874306829f06ae1d5403b40158d920cd400a861d04ba184430a8323053101de17485d480cf015403b847906ce181429081ab094a024c18c816d0bba019c3294077866a015403b8197036606ac0da849d0c2e0e6c17d82290222179c2ea85f907560f6c1e3407783da1294049816d0c2e00561818335002a0c6418d825e802b0c0c0b7833508b6184430e86150222179c1ab85ab09b20a7c1d583db01b2025403e83230abe083c0a483650baa186421184330df209c434d80770af6005214cc5d506ae0ba2149c29f0c39024e1498093069d0a4e14c82928127024c046820285270a4c238425f8dba097a1cdc61505d71b8431a81110d461752033c6390bee019c2f14281890e0b9212fc3ab0bce183c08886150baa088403384850b11097630e86110c1e0ff430a405580aa185a075c48f0c21023e26b861c80ab03ac1fc8055011e17cc140408f80aa03ac2f9805505d60fe407583d50c361034308860f0442023c2a384230a1501561fc80eb038a0154287855309ca072c266825d07ee04e630d840d0bce183426f813884bb108c30d840d0c2208f63078239891e097202ac39b04be0c6402a805705f608f411c80cf004e002425081e50ab10e6e1cd822d093e13442ad84cb0bf5143e23283f707aa186c20686150dd2179c306821f0b761e3a232c4170c36103430a82f50c1d1136197832b049a1a42210c29908410fe60758256878f00dc347439b845a127c1ee42f389ba1852141c28b059d0a06116849f09a20f74266839b099619fa12bc07f0c39074627384d1099a07840f1844c838b139c33940eb8c2e03ac367861d03a207141f982e30c220a0430741c587e603ac0e882e30d9e16ac24483f507aa0eac0e286110bce18d4307860d022208bc18382210506068c0de8589072a1c6c1a181c0838b0eac1f982e309120fe41fa801307aa0c9c30885e70c6a183c1178307072a07142aa85710b1a095c17983c70baa00fc3bb80c3064201b20e8c1d1069b136430a41d187e6074414fc6110c1e185437483fc83a303ac36783f507e60f540e8822d0636183c374860d0222175438180310b7508b614f82fc83a303ac36785ab07ea0fcc1ea81ed0287179c30a86e90222183c04ac0d90756157c2448221061e050c0e8868b0b1208b42bd858d0b8e161c242839901d2131403c8067012a007a075c3f30c1e0f541a680eb0c32088420585b10cf216f42f2861481d703ac30e43fd86ae15e21a6c61701d60fcc1ea82e30c1e186430882210b62160c346822f069a18721d2c06501ca063a171c3150d6a0a7e17d824d0c8103ae1d284e3099a0b8c1fa83f307aa0ff43268423053e18ec075429f8c2e19343a0865b053e121430c860f0dd2102c37843a589c6133415182e309a216741fe8465088a108c27187410cb60fd41f983d5074a07a419a80a1074e0c0c19080eb0c2e0a7c24285e70c1e17e432f860c81d70bac211862f01d61c2411087630b190a7e17586350a22164414f860e87bb1334268850f07b90b6601c82d884870cf412145618e32175a2a6c2b304f509ce011865880eb008c002827300ea0cca109c2b70566084c00444eb89d61592287c2b70bc113ee016854d06660a3c19744bb8d96186a256c4d102b217ea098c2750261118e14c832a813b027401343a588ca11141d28439814207a2083c6170c22183c31a810685c70df417182a308c611141cd802687fb0a8c1fe442f83ca133a1fec4cd08c611142fd439b86fa02ac053839b06650ede37486e28737097c21c435b8546131a1a4c6e909750b8e1be84cc85b300cc04b42c787561a2404b83b684ab095430a422b82e612b41d580db033616cc2c685850a660b8c2a8420f895a10ba0e2c221075616142db868b0692049c0e280d70a1a13fc107876f04d615440bb84fd0456082a0a1c22107560d6c1ae830f0abe0cf417a8143082a16ec2c3856705b1050e25383ab024e07142868515086607442c685c70f0a050c26141d18442161434d82d8823b0ff4013843b0239070625385bb00f607440e04015802a13ec2b08665058e0e6a111c5870afe088a06cc0d9082a143a2afc4130692143e281878685070364281850e84470e641cb85cf0a2a157c163822305060eda287c415037e1d7a074c0e908661e120e2c1c50ee907060e0850e8693088c20983b684bf0c0412f82fc85470e041514347868e0d2221cc24d06010ff613a843907f90ece139802682df006c0b740eb8bda18f431f85ff01d60eca34ec61d0b561bac368869c8e5b1ba4381472986f60dfc01347278572115a391c33d0c9d1b26364865309c218b2390c4db0c191c5e18383090bb11c5620383ad084e081a05cc6290c9e02e42ef4713837a1c52388c2d5020d1c1e37484b28caf195c17e408f8c9a183c30a86170c36023c308464d8e221934317455389ca154a382c5ab096d1c0e30e852f0c191bae30a87490c191a7e34f8618818303042f4832e8dd30cf430a46778cee130234fc7050c351a7634f861484ab0d5c308408f858608bc333869d04a902160de860c8103)))) (q (q (ReplayFast.packedGroup 6 0x146c2e181750dc205dc26281af035a074c2ea85e704620c241ed80e680930c740ec403b80760fcc18e82cb0ba2003c170403b89e201dc06181b5064208d41fa8013005201bc0368049004e00ec0b281db011103360d980cd0ba108e627683f305961b52119c3ab0c2d053627781b302da1db41c680af0ec103ae237829508d902c630b800b01d602c40a682568163139c1c18381029a0d44308861b0c2a009c18281e1099e053c2278233036a080405886190c2a196c37484dd081214dc259423389ce0784267844f0baa186430a865b0dd2137420486f90d8612ca0f7c1e108e9053627781ef06ce0a8c0a641ef86a2184431a86150dd208cc30e85ab09b207bc2ea8235053d07be18286f703de158c2fc85c30ade06ac35e86a10ee508d60da83230b0108ce1c0814d8706009c0f0822c81d703ac0a6422d89c61114267414d829a002a115c323001a0fdc360838d015a028c28e4223834a174a0a6c351029a105c30886150c1a1ba418281d1037a186c11386e707ae16ec2c3856705b60b1a0a6c45b0c22185430686e909c2094430a84e106a20ba42ea81bd07020e0c2718027088a133c0a681e50dc217e40cc85790c1e0fcc3aa846d0bce10142cb403980720cfc173407d837a01f20f1c48f03c503a624480e8843f0c14333420f888e1394266836d06ee133c05786b707a6009c0a984030c860a4413c40e7891e039a104c4d90469081e246853e819b13cc06641f5892208aa041c5ab0105078e119839483a30cfc17841c1892615d2074c3db01d10476189811c83731224107416b860e1c420a4c37909d504e613b8768825b0b5c310404b83da012a087c2b50cd5033e25e85aa818b0af41cb40b586b202d41cc40ab8c4a18a430f809f880e081a034c4710ed60b32032c6ff0231015619081b70949005613984d280170054005805507860c5417e861704ae13940674055802a0194278800b00aa185c11382570c2213340348423047901de2788321036a1292034c4f1063a12942a984eb03c207d4164802680cb002c00a80550c2e089c12b86110c1a154c27284cd0846056411c860f063a019421c861704ae139425283a3032e0cd409686e1037a15ac0db85d480cb002c00a8055094a06b412b8553039604e2005c01509da002c032827d036606d417186110c6a179c2ea860f0e2e0472032c00b002a13b402a8065062a0bf417182cb00d20e9c1d0808d013e0312032c0150016015403b81ad035e184431a85e70baa0c2408e860f063a02ac0324077802a002c0cb80550c2e18d430685f9075601dc19081b700d21b842f387130c1d01de308861709da01542ea80770c1e0c741658065074e154c33e82a301421a9a03bc309044208bc3a685710d3614b2034c4ed05960c7c1d0806904c9019627682cb074e0e840468347018a008c010810f08e211bc20c8458801700542768055094a0c0c18e83150642004430b85d50c6a183c005860d019a04742f3400b89da129418e860f07b2088418a8611045e0eac19085d500220c0c00585f9015600dc29681a50b56187427b85670826105426d848f072a0702005c3d9045e0eac021874d001601942b885e701ca161403b8116823b069c0dc40cd82da046408d80cd026a03841018137073d02ae276835b0aa5012e0cc819d0bad0056055801505e6186a00ac0150096071427386e101ee133405582270c2a074411b865b07ba090c308407781aa1a2a025c61700ee0054055804b08c901de00a80f70c2a185c055841700aa047423f861b044e1ba430683d70f1e0bd410485bb0c1e175410f80770bcd04761d580ab067a1bac2dd85670b0e0474242861b0c220c140ff817905cd047619e86eb0b7618d428d40ab802a19f422284230d9e1d0432d84e30546134407b8027014e02ac0f181e706660cbc3708269066a0a3c2a682110d2e04741db860d09c206f425c864e823b16ec2de851b0b2a0b54097863e81230c342408736802b00541e2407786460034033c1c9052e099a00ac61500ee0054033833d044501de033845b06ce185c03b86148103146c03d4015802a185203ec1a5006e00b63bd807a802b185c2d5807d00ce005402a833d0dd616ec2c385670102129417e82fb065e0724195822d005a17a405282110562002400c827b023a1014234860d0d02099c35785e7001a1752040c33d0636052203ec61700ce116c1b380778d920cf41284067802a019c0cb81b3035606d430b861500ee01f417e8735065d01f61818319067a097a03bc33d05d5019e30a801500ee019c30b407780aa13bc2528319065e0cac226824d0602015c2f48019002e02040ed802704ea0acc154841f08d5019e1b38055002a0cbc27784a500ce1c9430e85ab09de116c26c861106ae01f4262820f0982072c30c8423040202040b58270802b0cd400a84ef00ee185c30a801509de0cd412e8497093208b417e8641051e0d3c048808d0c1a16ac37581bd0b76159c29a86af0baa14843b385f902221c7a12ec01509de135419a845b04a3184430e86350c1a0c141ab807d0b561bac26086bd0b7610cc0e985670ae604f416d823105dd019e1918292802b0cd4033801500ef11cc23c83670c0a1bac29085bb0ace191c244862d0ca608242f1401580ce116c00a861700aa129419a80770c2a088e0cb860d0b561bac0de85bb0ace) (q (ReplayFast.packedGroup 6 0xdb4272800b04f2007413b4071802a154c1b684e5001600740c5801506da1394266823700160a54211820f0c32186c204860d066609a40de8284804b05042ea401d88a6133200ac01509aa002c13c801d004e0e0c1398295082d007626a82a70bea114c20b82b70cf9005605a800b003a111c26684e70c4e0a540a880250316038c00a832f05fa01c424f83cc802b054405a800b003a189c22384cd09ce0a54012818b002a0fb41e6832f00e305bc07380d107fd00960df82750b42118c0984015816a002c00e8447099a189c09c8015049612541e54015801609e42738014803b002c05a801d00e2009421e8527084608b2038c01d001602d403884d1099a079c21e80fe80e3037c264807109c6007400580b503920a5c0dc8170838f1d6c03541b98046071c15184550371071e1f6823b04ce098a0b8c4e301be03fe2d686e10c2a196c30885f9046e054a06fc01d016a0092038c6e900e1009626981e70046002c07f829e803b002c0a880df09ce0074012802681bf002c0a880b50d76009a00ec24300160544264801d07da1b6200ec1510486139c0f484c909c6002c05a81c9045e01c419a832b003a08cc263407189c6193432d827e803b106c197832b004e00241368071003a05c40e380de82e3002c1f781e481bf05c406f427f8c6a186c39b860e8487002c0a880b50dae134a012c023004904ee09d861a845b185430c861b013e183a0dfc5fb0c4d011627f850d09fa06fc022821883cb134c0f382bd0c65078635d8292837f145427a804500c10316062861882ab03bc0254151801602d40a841538926090a0a8c02108a6171426681e503c21254163413b8c2a0a6c30740c58dea183a05bc35908bd02d61c08383004e0df414880b7059a02d205bc00b016e1a9422780fd092a0f3205ac291001602dc35284e7045a04ec1c1838106fa0d4430a861b0c1a1844374874f02a208a434985710ae61a6c2db857d018a02d20a8c61b0412089c1ea83ed0c1e0884200830a816f002c227838307020df40aa81530462054420183ed053902d630a861b0dd202dc10f80b5072e09fc16081bf08220d22148c291088a002c11682b787d20b4a0dfc33d016e02d428a81bf0a190a4630d800b056e0a441f185e6856f186c30c82b700150b3630a83050c210ade30a83ad080e0a4408883b90cf216f42f542b181e61732148c3ef056d084619982b1042206e2142c4a907f6164c25a427f850a09fc1cb402586fa0094124801508820a42164c07303710b1e269801504610af626982bd03ca03d401382b107a10af60f482b788a61512154c5b70cda1832117c22f004d0a8e320827b037200642f4429f89a6029c0dc8333053308441e540ff8042134c05381b90666001c10880fe802b114400a4295887a19f2095c173037a04aa149c5fb09a1048e0f285f481bf048c06f429181920ecc1198008811706f4045412b8e6604aa147c6e10b7609f629a827c84bf196c12f427d837a05ea13cc3810d7509de013827389ce0e0c2b2427184a201941994131889204c2135c24b0411099e07a81ad0b461d4a132c60d0bf207042ea425f8c1a186c2f385990c31097603282110411096e1f780f5035a17341e786870ea5021e30886350bf214ac2ea407586660cac0438074813f0eb404f41758a8205d207cc0f9004d094615a82b90795052e0a7814b0799093612483c282f3161c1de81790a3509161a3832a847b05cc24342398a960f0a067c7510cba0eb4067423385660ac4380423184121adc34383cc82b3056422b422f848a19a2089c1b301e605840894223879e0f2c0ab8456843b0fbc07983ce815718a41d680aa84130f3c37f83ca83eb092c341800880cb0acc15883ca80970f3415b83ce8077012c111400b80ca002c01d41db860e16220ecc4ed07ea0152005c3690015033627683f5019a01540084137826e03820b2c5310e3d050e27880c306420e8a0a0c1730f21022e0b981990281019601d806506fa002a032c03b03b2002c1a8837b06fe019418c83c509de08d41f9808b0ba2185c013861d02ca185437485e70bf217541ed81f50622186421d820880cb00ec005837f06f607640f683c500ca076c30b86dd0285076e1a6861c8287185c30e85ab0285019627781b30ba205b41fa831b01d60044032408b89de06ac0b5802702ca076c0454217833a1c620ecc00b06a2076436485ab042e171c2d7861c842f16dc39641d98076002c1bf837b02d6187430681d90c2905ae02881af02d61cfa105c5c703c716dc1db41d98baa025619e809483a71a441994095812a14ba0e7c6510c621bd432741b98666096c197417d835a1d62055c0ab0c5505d60cc86fa82d71adc0c9408b840207ec04580c682831ccc25b40f1890e1bda073c16f084102062538173039e066404040cf8b56194c3c0860b0b720cf40b9817c81630794116403b846600ea044c1b300ff0fdc252403b8c2e002c058836d06ce0dac1b783510c2218d430e80270112009c31a8611019e00ec307822f060e050437081ab03b606440c7803f01e20e941ef85e6807700ec03f40898c3a0c9c306813b019e136c044860f045e0c1c0b5814103c615c42b9817502ee1a6c2e4821d098a06e40e985010cca157427c826b042e082a044c07f063a183426d80cf027613b411c83f3080a129433d85bb0b6a) (ReplayFast.packedGroup 6 0x195413a8082800f002c1f78077036e0054277816d01260534195832f095e1b6c04e8027014e06c2001c00b07de00540018007036613bc0b684af002e006c044814d01260cbc19587250db60dcc100401b8ba203341924017801612bc098816d09de06cc2e883ef062a0c6436980930022009c07581e506fe0f24348832e800f000c0058017005e001c293828906fe0fc2003c00b002e04c400183ef000e058c016800700220084086800302c605a4090802f01a5001e008802f0016005c098800307de046408a801b000e055407c837f093a0a8c17e401b8016038409b801b00760c541b486b5003a08e201dc197002a0604370865b0d9218741db80690bf216dc2518206805f002c00b813100060fbc07780f30059008600580170262000c1f781630042045c077802d8016005402c86d30a96009c35581bf07961ca401f864106060c5421182690d920edc2dd85bd0a3e165409780b88043000c00a800b002e04c40c083ef0cb604242e6842308ce129418a86c90c3a0edc2da85c30bf21234261401780160fbc00a865b002e004401081ad01ea00d4376813902660382010c1810ea2187439086e10c1a00ec0168037004219bc0b8402d8bbe17642ed807b005a0eb4205822105aa05e2010c1c10c21005e12e872104ba000c00583ef002a196c00b831d09da0b2c25281310ea2008421183f102de0dbc2e383a10b6e0cd43814021879a042c2374017876e16ec2ea85670c1a1abc30a40038016005400180170262099200bc00300e600840058017062a0da435a801d849a13ea00bc5ad0016005430d861d03760edc2dd85bd0b0e167c0e7860f05860f8422e81fb012a1de2001c0210006002c1f7801503660074025805b010e005c08d81130022009c1bf8526802f06cc001800b07de04d40708017007a00bc11880c703f1012e0d983ef09e2022400881310096046a043c0730042002c1f7837b0492149c220809e803b058400e84f100e6008400583ef002a04c402c8086813f002c12480650d220cb419a82630975016602c80270efa094404f405986fe001200ec161036601cc010800b07de0054252813100b2021c00e8005004e1df404fc06503a500160028023059101660d983ef094a001400a8089062a0162039c021000a000c00583ef002a135432a86370366022409884a500220c54025811b00b30164128810f044501660b38347011200141f7814b065e0194039826a809704d40254021802a016400580ab0b9a03cc04f805b05a200841f783cb0c3a083411780ff0192095427880bf02960b14100414b82ce0912064c1b304a902ae00a800b00b2027c02d80210ea21b842d683ef0cb6108c055821d01e6052c11d80110c3a046408a81970366035431b816f0b92171c29a85b70cda1582055c00b07de03fc00a82d108ae008c064402180160fbc00a825b0d7e008c0108456813f001c1f7854b04da08741e780f5049d016e00a800b02621954043405980160fbc00a800902aa03bc34183cd08ae053c0ac802100b2195404f824100b60d04043409f802a195400583ef02aa03bc1e68457029e108c041801102320454133819703660354055861b013e1c8a02cc00b001203bc1f781f5062a172c35a801100b206b408c41f580160fbc0048155002a07d402d80890682099630e825584ca184207fc01504de03fa043c61d0ea20954043409f884e183c04f861484e709cc30342758c32185430d87150c1d09ce30486030e2a17f212ec0150c3903fe12e829901fd09b612383ca84bb0acc22b854d004209720c5c3e70442062a0a8c1a30a9206f40a885ba831710340c542038c8a080c39541f18ace07c208ec5d50c1e04742f342638c3616ec2c380c4815702ac14784ba849f093c22b80230e6104b6309812d0ba9093e3a387268497179c1f2860e804b00942fc42438c2e1bc4307408d86320fb41208527057206fa00cc5ef00320234258421b8ce605241a541e18d16183a043c0870d3d048e09181e102ff0ddc0bf40e38572038a0bfc379004d04e600382a081bb068c06d83db075616142998681077603740bf8287043611fc24284790271085e0de8770842705cc10b42098b1e080e36181f083fb091c17d8371037f0bfc0df82fa83f7178c21385de83d7094410440a18a960f2c1098222809707f405081fb02c204241e6804b08ad028605081eb046107f610181fd02121c741e6423381ea0fac3c4419b806e0c4c06d819b02e61c6434c8482845b06d418d84a4828f13040a384c4836306c435941ef89e212920f4c4dd081a10b200fc01f073107961fa86a883930c741f9824e837f0be4056820883770c6412083ed05f6094410480ad05fd0226278831d011106e600a86010c46192c324843709d1064e27381ef09961c3a0c5c73b0a060efa043c5c90ae6021a0c0c3310c3905de0a586e482e302142bb416f8662130a0afc19909be04aa0a8c0db07c610340af41418eba064c0c8837506e21ada09cc5330aa2026c0c0817709ea06ec286402d837a00b2098c3ef04cd03fe032827a81cf046408b816701c1038e1c480150719037e27081bd03da17c438180150c2503460d281bd067615aa038c54100f5007600a837b05ee088a00ac01506da002c00e829500e202d630d84df0c1901c600e801506da1394266800b04f212b4038401d802a))) (q (ReplayFast.packedGroup 6 0xeac03480f7005a0cec03585d500de139415787550c22179c00d805d02e6186c28d823507e600ec2dd872b0c1901be0168615000205cc28d85bb03d2037c30d82350c1901ae016806b0c220abc30a800102e603c2035c02d003608f437c40698016184c034806b05ae089c19d824280d701ac30740698c1e01a4035c30f060e1854157861080d3002c309833b005a138c307822105ae185c37882e5080a102c2b186190ade153c367843706a2133c194810704d21a543a340678c260b5c1d581b50c3a122436680690c1e0f6411080670c220c6c12b833b0ba2044434585890b060c3c289861500961b82034c23504ad019e1af833b0af101561fb84e5063a12943aa81ad00490146307802d0cda16ec2ab81bd07220fbc001861b05860f8420e8423079608a409d40038c1e16ec2a0800300a2184a001c3ef002a000c30e82330f1217e437080e50332150a028c5bb0ace0ce4385402d8b5600542d340278002009c2fc401b800217e400d801509ca184c2d3833b005a0144013c0b102fe134433e81e70886009a028c60d0c3602d40a884bf0bce183c0d6831d00fd00b627281ab0436077c2178157031d006e1768635000217e400d83350676184c0058131003a013430681ab09e2012408e831d00590126278800b0642050c01780c306d6004c03783a9050602a200ec5f90676184c0058131066a000427683e9001e06bc19084a4801f0fa4276800f023a072418e82cb009208fc1d081770146009a00dc61d05da18d400085f9003a175437c85670b7614bc004860d03561bcc00d811c803b16ac30e82ed0c6a00042fc81af0642007430680850e421cac2dd85870a6a013427681d9094a179c08883d507e6068c09f81e0809b16ac30d825702a2185c09885e6803b16ac30e84f1003a186c12b84d7097e185c017860e803b01dc1ea83e9046a076430b860f02220eac11081da801316ac30e861b044e135c25940018bf218543748009000217242e385670ae616dc06f860d003a184416686f9043e175411080550c1e187411a82270bc90076374861500a201c42ea812d006e002c2c581bb0c1d0026374861508ee002430880510c3a01c424485d50c2e0134098856d0bce14ec14640098916123c30e8617002a1a1409886130bce002430684e7038a133c21281f280031ba430a85f9003a00540288611059a000427381c503be133c21280e280031854309835305ae169c374860d09c21d2417481d1040616ec2da85bf0baa00cc2c385670ae604f42a7857f043e1c2c3498329072e085404b860f0452000415d81ff0c360fcc191826080a300542d3805103be131c30683850e9216ec2b385210259014608080510322127424c82fd070e0652028c0150c26014402b812d004e159c05885bb03d2186a00ec6e90c2a17e430e85ab09b201ac30880710baa0c4401b80950c1a06ac00e8191031e01cc309812d06aa082434d8567098a051c205840d082615ec2dd806700d2075a039c057001603f407d80270a0a0dec1d98074803b072c262835106aa184c005801d0896126c17d4071835e005c18d80510e7e002c17f875d056a02bc1c5406b8c3a13642d582d5060a0d5c35e81cb00d617540d78191007e047c2b885730d3616dc04d82db043e049c03c82be80d70d5c18280950df218342b181ab0ade1ab40c8406986ba02ca033c5f103721c1202ac1a9002a077c309873f0322184401f86748077060c30680650c3a005430984d50956138430a82af0c221d3c16e86e1010a03442ea80550bce00ec1d583ad0c2e083c30c406583da1c82022c493008900f60cc803c80b7069410b4059892602da027c1a1006e04aa026c33d0ded012e02881408057067c015403d80e2061200fc35709b2158c34d85670b860a942bd807903aa051c00f403b82e6036c2898164806b05cc06d877e80530c840da807701860fb41f782a70292004c10d8028805f0c8c016c3ed094900ae0de81730b81008e363817a804309f403d4017835e0c6c3ae8663004216a400b40218636198c124875d015e05aa00ec44b03ba0f3c0f5818d0555005e2a582f90681002619c8473037a1d2436285a4800f035401a40058272039a001c00b0006005c003842305620012003c00b07de000c00b800d002a0c8c30e8131000e196c01781d9003900161f7800d002a1b641e683cb01de08ec004800506de08aa00bc00b07de008415886bf00160fbc00180070046009c01580170cb60054369802c80570fbc0db832100aa0dac032827106561904015839d00d5008e00181b700160fbc00a802300760c840ec80bd06de088c10880a5038d00ee001803b000e196c00a802d8d92033c0c0861503c6171c35e86108043001c001800b002a196c211802103b20fc4016802f00770c6c0278508805f1b243a880cf041605ba016c1b7009a04a2010c00b0262001c001800b07de005400b83210c3a007600a86370b5a196c00e875102de0aa42e3401d86d207f435a824d0545001e001800b07de005403b8007063608b430e85d1026213542d6800d04e60074211802106a20bec17e809f048e0a8a010c6e90855007600583ef000e000c00681310636174400a826d079a089407780f300b20282006c08d0d71001e00583ef000601dc00a8007003a0034191822b00cd0076001800700160fbc03b8017802a) (q (ReplayFast.packedGroup 6 0x600385f90016000427281228003001c0004009800e002430e800b075a18641078000801311ec00385f90006186c00580090c2a04c42f3800f07da0c740a8860d035607ba007c00b000e17e409885e70006186c002860f09ae062a004c00707220002003c0070012003c00583ed0c1e0884001861b000a137426b86150c3a00541078613018a0b5c377400f8012001c00583ed0c1e000c30d830f060e185430882af011d0026003800b07da183c1f785e70006186c002800f00120c3c18386150c220abc0c5861c801f002c1f6860f04420f54001861b000a11f424080988013002c00383ed0c1e000c30d8005005a1cda003c0070baa0024308830903ee060c3a78635000a002c1e086e1006e067437c85630ada14f42b785230a76062410c806100c6010410980cb0a3204140e64009801606ec00780070baa000c30d80050c1e00dc2c585690ace19e42dd80c503260022007c003016a183400385d5000a089c027400782e6060c001861b000a002c1e0802d044e001c3068085016a06642a4815102be008c2dd85bd0b6e179c01982d901ae161c2b385350a82167c00786110c6a1d3c10f84bf02f2185430783b504b201540a2852901da0072007c60d0332000c05a802d02e6060c30d800b063606ec02880c50c2a083c30e8181040d001e0018227005a186c002800b00ee185426e80070376183c1878090800f00b4001861b0c2a137438385bf0afe16ec2b98567036a07b40b9805f000a002c3088635059a12fc0a9805900720b6c3078517005e149427380bb02b61872001c01100160fa400385d5001e00ec306802d000a06f40b9819900561cac04580230bce16ec16c81d90ace185410f8003001b0034308400f801617e400b804a800f0044306800700160fa4002801309da129400c85f90036009c0d686110c3a04440dd800f0a5d006600580110c1a00dc01683e9000a00ec0454011800e002c1f4800509de174425285e7022206d40d585d50bf2084c0cd85390c1e141c0dd86f90c21001e0028007063a0c8c18c86150baa184431a80130c1a13bc37b85630a7a006c0c38173033a0e4c1a883570396134430e40078606183c00383210636184431a861500be00b400583e9000a088410f85670b7600440f684ef003605cc249801f0502187411b86b105a60a52008c02d000a1baa003c005001617540088019062a184431a86f90ada14ec08e80cd0c1a021402d80070049006600885d50c1e0c0c0058615064a004c306801909b2187400a861305ae04740f280f30e8e0a5200cc0130c1a00642dd800b07d200dc2778615005a1c1c20280210ad219e42f58619086a0b7c2f381a709050086002858a803300dc00285670b15004e30a802d000a07b406c400f8b76183c1258030800b0cf430a802d066a002c00283e907de0fb430d85e70026006431a811d001e0c842788143018606d4014806d0752012405682ad071d0066005800507da0fa430d83ef0c2a0cd418a802109e20cec3098369049a0e8400c82cf0516195a010c5e7005a003e0a8860c800b185419a800b001e00143088315055e07f430e833b0c260da435a824d007e008430680350bf20604246819902ea01ea01ac00b0a0a015c07d80f904ce0f3436f8423087e097a010c369062a13c406083a2800b003c0108321006a183419d8613002a187424580650baa00dc008860f060e0b54176800b0bf21b840ce8043093a0474002822101ca094a01ac0210642175419d8613002a00f430e4021801e183c18382d505da00b4005833b068a0d0c30980150c3a122c01a860d0e42017402685f903021b8400e819900f6008407280cb0a6a15042b983cd0542011c2118205008a130c37e812480bb18342ea803d8382006a01ac07709e212940d9811c801f00b419a800b063a0cec1a283430c26005430e805d0c2218d4245803d0c1a01dc27880890baa12942f380370612003c00d8197044e044430d817307c600d410984d70aee0ebc1d885310386170c29e856f03aa011201ec00b063a0cec309805d0c2200b401e80658306006a02ec24106d20bea026c183062e012e00d8610807b0cec30980150c3a01940f6800b0bf20604370848d033200f4010807d01ca03542ea83cd0846130c08185e7036e198200ec61d0bf218340c0803c8017002c03380008017019c2fc804b00ba002c3098617003a013416b811d019a095a00ec01d0096002c02e86130baa0cec38185bb006e07c200ec0670bf2012c2ea805d0c3a185c18983110c1e1854026860d00ca0072026c1ab0de6095a00ec04b0baa00dc188861506121844189860f00ce17e4005805d0c3a1b3430b84890c260b5c306804d0bce04441ed80dd0b1a166c2e380e906c2007430d867708520574386836308c2103c338401d8c1a069400e82170d8a1c0a026c17d09da0132033c04b0baa002c02e861d0d9a185c244861305ae0eac0c1806700d20c4c30786e10a2614c410980250222022404240698016184c02e861d0d9a012c2ea81830c2e122416b83ab06761b8401b85130ac60b9a033c1830c2a0cdc30b848905ae0eac37080f08097002c02e861d0c260b5c30b80670096183430b848907560202025c069063617e40d785f900960002034c05d0c3a185c00580670c1a122430982d707561844040801a80bb002c30982d70c2e) (ReplayFast.packedGroup 1 0xb000e00041f6801b0019000601680010c3a183c00480030c36001411083e100a5)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1217563 : (runProg 5 (evenMask 217) (s1217563,get4 s1217563 0) p1217563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h29 h60 h93 h122 h123
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3911 u29 29) u93 93)
  have u66 := (R (R Z3912 u29 29) u93 93)
  have u3 := (R (R Z3951 u29 29) u93 93)
  have u67 := (R (R Z3952 u29 29) u93 93)
  have u8 := (R (R Z3987 u29 29) u93 93)
  have u72 := (R (R Z3988 u29 29) u93 93)
  have u124 := (R (R (R Z4087 u29 29) u60 60) u93 93)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u26 := (R (R (R Z4049 u29 29) u90 90) u93 93)
  have u42 := (R (R (R Z4079 u29 29) u93 93) u106 106)
  have u50 := (R (R (R Z4083 u29 29) u93 93) u114 114)
  have u62 := (R (R (R Z4088 u29 29) u93 93) u126 126)
  have good : Claims4 f s1217563 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1638,(R (R Z2751 u113 113) u125 125),Z4068⟩,⟨(R u70 Z661 70),(R u6 Z1920 6),(R u57 Z2926 57),(R u70 Z661 70)⟩,⟨(R Z947 u67 67),(R (R Z2222 u105 105) u123 123),Z3328,(R Z947 u67 67)⟩,⟨(R (R u26 Z1295 26) u58 58),Z2422,Z3763,(R (R u26 Z1295 26) u58 58)⟩⟩,⟨⟨(R u71 Z311 71),(R u50 (R u42 Z1707 42) 50),(R (R Z2805 u114 114) u126 126),Z4092⟩,⟨(R u71 Z720 71),(R u7 Z1971 7),(R u124 Z3096 124),(R u71 Z720 71)⟩,⟨(R (R Z1054 u69 69) u93 93),(R u124 Z2268 124),Z3437,(R (R Z1054 u69 69) u93 93)⟩,⟨Z1381,Z2482,Z3830,Z1381⟩⟩,⟨⟨Z481,Z1780,Z2839,Z4128⟩,⟨Z781,Z2025,Z3232,Z781⟩,⟨(R u7 Z1120 7),(R u62 Z2345 62),Z3575,(R u7 Z1120 7)⟩,⟨(R u62 Z1497 62),Z2594,Z3879,(R u62 Z1497 62)⟩⟩,⟨⟨Z550,Z1846,Z2884,Z550⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),(R u57 Z2080 57),(R u62 Z3280 62),(R (R (R Z896 u66 66) u90 90) u114 114)⟩,⟨Z1194,Z2396,Z3696,Z1194⟩,⟨Z1569,(R u50 Z2659 50),Z4028,Z1569⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u1 Z1653 1),(R u62 Z2755 62),Z4073⟩,⟨(R u70 Z670 70),(R u6 Z1925 6),(R u57 Z3010 57),(R u70 Z670 70)⟩,⟨Z978,(R u42 Z2227 42),Z3339,Z978⟩,⟨Z1346,Z2430,Z3780,Z1346⟩⟩,⟨⟨(R u65 Z396 65),Z1746,Z2811,Z4097⟩,⟨(R u71 Z727 71),(R u71 Z1988 71),(R u62 (R u57 Z3110 57) 62),(R u71 Z727 71)⟩,⟨(R u6 Z1073 6),Z2297,Z3500,(R u6 Z1073 6)⟩,⟨Z1407,Z2487,Z3839,Z1407⟩⟩,⟨⟨Z503,Z1789,Z2844,Z4135⟩,⟨(R Z789 u72 72),Z2042,Z3246,(R Z789 u72 72)⟩,⟨(R u71 Z1139 71),Z2359,Z3613,(R u71 Z1139 71)⟩,⟨(R (R (R Z1530 u90 90) u93 93) u126 126),Z2639,Z3883,(R (R (R Z1530 u90 90) u93 93) u126 126)⟩⟩,⟨⟨Z570,Z1852,Z2899,Z570⟩,⟨Z905,(R (R u42 Z2141 42) u58 58),Z3299,Z905⟩,⟨Z1202,Z2409,Z3712,Z1202⟩,⟨(R Z1581 u93 93),(R u124 Z2678 124),Z4035,(R Z1581 u93 93)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u65 Z1679 65),(R u62 Z2768 62),(R (R Z4080 u29 29) u93 93)⟩,⟨(R u70 Z677 70),(R u70 Z1941 70),(R u57 Z3014 57),(R u70 Z677 70)⟩,⟨Z998,(R u42 Z2236 42),Z3375,Z998⟩,⟨(R (R Z1371 u89 89) u123 123),Z2435,Z3789,(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨(R u26 Z424 26),Z1760,Z2823,Z4105⟩,⟨Z739,(R u71 Z1997 71),(R u62 Z3172 62),Z739⟩,⟨(R u70 Z1093 70),(R (R Z2327 u105 105) u125 125),Z3563,(R u70 Z1093 70)⟩,⟨Z1418,(R u57 (R u50 Z2497 50) 57),Z3866,Z1418⟩⟩,⟨⟨Z510,Z1799,Z2849,Z4143⟩,⟨(R u65 Z830 65),(R Z2061 u72 72),(R (R Z3260 u123 123) u125 125),(R u65 Z830 65)⟩,⟨(R u71 Z1148 71),Z2382,Z3623,(R u71 Z1148 71)⟩,⟨Z1543,(R Z2645 u123 123),Z4015,Z1543⟩⟩,⟨⟨Z613,Z1886,Z2911,Z613⟩,⟨Z929,Z2193,(R u124 Z3309 124),Z929⟩,⟨(R Z1214 u72 72),Z2413,Z3718,(R Z1214 u72 72)⟩,⟨Z1609,Z2683,Z4040,Z1609⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u50 Z1696 50),Z2783,(R (R Z4085 u29 29) u93 93)⟩,⟨(R u7 Z703 7),(R u70 Z1951 70),(R u124 (R u122 Z3091 122) 124),(R u7 Z703 7)⟩,⟨Z1002,(R u124 Z2257 124),Z3385,Z1002⟩,⟨(R u26 Z1376 26),Z2458,Z3826,(R u26 Z1376 26)⟩⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z1774,Z2835,Z4112⟩,⟨Z758,(R u71 Z2004 71),(R u62 (R Z3183 u58 58) 62),Z758⟩,⟨Z1105,(R u62 Z2332 62),Z3569,Z1105⟩,⟨(R u26 Z1492 26),(R (R u50 Z2563 50) u58 58),Z3875,(R u26 Z1492 26)⟩⟩,⟨⟨(R Z521 u67 67),Z1825,Z2858,Z4157⟩,⟨(R u50 Z858 50),(R u57 (R u42 Z2072 42) 57),(R u62 Z3267 62),(R u50 Z858 50)⟩,⟨(R u71 Z1156 71),Z2389,Z3656,(R u71 Z1156 71)⟩,⟨(R Z1558 u29 29),(R u50 Z2650 50),Z4020,(R Z1558 u29 29)⟩⟩,⟨⟨(R u6 Z647 6),(R Z1900 u69 69),(R u57 Z2922 57),(R u6 Z647 6)⟩,⟨Z937,Z2214,Z3319,Z937⟩,⟨(R u26 Z1277 26),Z2418,Z3733,(R u26 Z1277 26)⟩,⟨Z1634,Z2700,(R (R Z4063 u29 29) u93 93),Z1634⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1639,(R (R Z2752 u113 113) u125 125),Z4069⟩,⟨(R u70 Z664 70),(R u6 Z1921 6),(R u57 Z2927 57),(R u70 Z664 70)⟩,⟨Z952,Z2223,Z3333,Z952⟩,⟨Z1322,Z2424,Z3775,Z1322⟩⟩,⟨⟨(R u71 Z312 71),(R u50 (R u42 Z1710 42) 50),Z2806,Z4093⟩,⟨(R u71 Z721 71),(R u7 Z1976 7),(R u124 Z3097 124),(R u71 Z721 71)⟩,⟨(R (R Z1056 u69 69) u93 93),(R u124 Z2269 124),Z3439,(R (R Z1056 u69 69) u93 93)⟩,⟨(R u26 Z1386 26),Z2484,Z3833,(R u26 Z1386 26)⟩⟩,⟨⟨Z484,Z1783,Z2840,Z4131⟩,⟨Z784,Z2028,Z3233,Z784⟩,⟨(R u7 Z1127 7),(R u62 (R u42 Z2346 42) 62),Z3579,(R u7 Z1127 7)⟩,⟨(R u62 (R u26 Z1499 26) 62),Z2615,Z3880,(R u62 (R u26 Z1499 26) 62)⟩⟩,⟨⟨Z551,Z1848,Z2890,Z551⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),(R u42 Z2126 42),(R u124 Z3295 124),(R (R (R Z897 u66 66) u90 90) u114 114)⟩,⟨Z1196,Z2398,Z3707,Z1196⟩,⟨Z1570,(R u50 Z2660 50),Z4031,Z1570⟩⟩⟩,⟨⟨⟨Z161,Z1661,(R u62 (R u50 Z2758 50) 62),Z4076⟩,⟨(R u70 Z673 70),(R u70 Z1935 70),(R u57 Z3011 57),(R u70 Z673 70)⟩,⟨Z982,Z2228,Z3341,Z982⟩,⟨Z1347,Z2432,Z3784,Z1347⟩⟩,⟨⟨(R u65 Z399 65),Z1749,Z2812,Z4098⟩,⟨(R u71 Z729 71),(R u71 Z1991 71),(R u62 (R u57 Z3111 57) 62),(R u71 Z729 71)⟩,⟨(R u6 Z1074 6),(R (R Z2323 u105 105) u125 125),Z3501,(R u6 Z1074 6)⟩,⟨(R u124 Z1408 124),(R u57 (R u50 Z2490 50) 57),Z3840,(R u124 Z1408 124)⟩⟩,⟨⟨Z504,(R Z1794 u67 67),Z2845,Z4136⟩,⟨(R u1 Z795 1),Z2054,Z3247,(R u1 Z795 1)⟩,⟨(R u71 Z1142 71),(R (R Z2376 u106 106) u126 126),Z3616,(R u71 Z1142 71)⟩,⟨Z1534,(R (R Z2641 u113 113) u123 123),Z3884,Z1534⟩⟩,⟨⟨Z576,(R Z1876 u5 5),Z2906,Z576⟩,⟨Z907,(R (R u42 Z2143 42) u58 58),Z3300,Z907⟩,⟨Z1204,Z2410,Z3713,Z1204⟩,⟨(R Z1586 u93 93),Z2680,Z4036,(R Z1586 u93 93)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z1687 u105 105) u113 113),(R u62 (R u50 Z2770 50) 62),(R (R Z4081 u29 29) u93 93)⟩,⟨(R u70 Z679 70),(R u70 Z1946 70),(R u57 Z3015 57),(R u70 Z679 70)⟩,⟨Z999,(R u42 Z2238 42),Z3380,Z999⟩,⟨(R (R Z1372 u89 89) u123 123),Z2437,Z3801,(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z1763,Z2824,Z4107⟩,⟨Z746,(R u71 Z2000 71),(R u62 (R Z3179 u58 58) 62),Z746⟩,⟨(R u70 Z1095 70),(R (R Z2328 u105 105) u125 125),Z3564,(R u70 Z1095 70)⟩,⟨(R u124 Z1419 124),(R u57 Z2499 57),Z3868,(R u124 Z1419 124)⟩⟩,⟨⟨Z513,Z1800,Z2850,Z4146⟩,⟨(R (R Z840 u89 89) u113 113),(R Z2062 u72 72),(R (R Z3263 u123 123) u125 125),(R (R Z840 u89 89) u113 113)⟩,⟨(R u71 Z1150 71),Z2383,Z3651,(R u71 Z1150 71)⟩,⟨Z1544,(R (R Z2646 u113 113) u123 123),Z4017,Z1544⟩⟩,⟨⟨Z619,Z1889,(R u57 Z2919 57),Z619⟩,⟨Z931,Z2194,Z3310,Z931⟩,⟨(R u57 (R u26 Z1220 26) 57),Z2414,Z3719,(R u57 (R u26 Z1220 26) 57)⟩,⟨Z1610,(R u124 Z2690 124),Z4042,Z1610⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u50 (R u42 Z1701 42) 50),(R (R Z2800 u114 114) u126 126),(R (R Z4086 u29 29) u93 93)⟩,⟨(R u7 Z706 7),Z1952,(R u124 (R u122 Z3092 122) 124),(R u7 Z706 7)⟩,⟨Z1003,(R u124 Z2259 124),Z3386,Z1003⟩,⟨(R u26 Z1377 26),Z2460,Z3827,(R u26 Z1377 26)⟩⟩,⟨⟨(R (R (R Z472 u66 66) u90 90) u106 106),Z1775,Z2836,Z4124⟩,⟨(R Z760 u8 8),Z2011,(R u62 (R Z3184 u58 58) 62),(R Z760 u8 8)⟩,⟨Z1110,(R u62 (R u42 Z2335 42) 62),Z3570,Z1110⟩,⟨(R u26 Z1493 26),(R (R u50 Z2565 50) u58 58),Z3876,(R u26 Z1493 26)⟩⟩,⟨⟨(R Z522 u67 67),Z1829,Z2859,Z4158⟩,⟨(R u50 (R u26 Z860 26) 50),(R u57 (R u42 Z2074 42) 57),(R u62 Z3268 62),(R u50 (R u26 Z860 26) 50)⟩,⟨Z1172,Z2390,Z3661,Z1172⟩,⟨Z1565,(R u50 Z2651 50),Z4022,Z1565⟩⟩,⟨⟨(R u6 Z648 6),(R Z1901 u69 69),(R u57 Z2923 57),(R u6 Z648 6)⟩,⟨Z939,(R (R Z2217 u105 105) u123 123),Z3320,Z939⟩,⟨(R (R u26 Z1291 26) u58 58),Z2419,Z3759,(R (R u26 Z1291 26) u58 58)⟩,⟨Z1635,Z2721,Z4064,Z1635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1640,Z2753,Z4071⟩,⟨(R u70 Z667 70),(R u6 Z1923 6),(R u57 Z2928 57),(R u70 Z667 70)⟩,⟨Z954,(R u42 Z2224 42),Z3335,Z954⟩,⟨Z1344,Z2425,Z3776,Z1344⟩⟩,⟨⟨(R u71 Z313 71),(R (R (R Z1743 u66 66) u106 106) u114 114),Z2807,Z4094⟩,⟨(R u71 Z723 71),(R u7 Z1977 7),(R u124 (R Z3103 u123 123) 124),(R u71 Z723 71)⟩,⟨(R u6 Z1069 6),(R Z2271 u106 106),Z3469,(R u6 Z1069 6)⟩,⟨(R u26 Z1387 26),Z2485,Z3835,(R u26 Z1387 26)⟩⟩,⟨⟨Z490,Z1784,Z2841,Z4132⟩,⟨(R Z786 u72 72),(R Z2033 u8 8),Z3234,(R Z786 u72 72)⟩,⟨(R u7 Z1129 7),(R u62 (R u42 Z2348 42) 62),Z3606,(R u7 Z1129 7)⟩,⟨(R u62 (R u26 Z1500 26) 62),Z2616,Z3881,(R u62 (R u26 Z1500 26) 62)⟩⟩,⟨⟨Z552,Z1850,Z2891,Z552⟩,⟨Z898,(R (R u42 Z2138 42) u58 58),(R u124 Z3296 124),Z898⟩,⟨Z1198,Z2399,Z3708,Z1198⟩,⟨Z1578,(R u50 Z2663 50),Z4033,Z1578⟩⟩⟩,⟨⟨⟨Z187,(R u65 Z1670 65),(R u62 (R u50 Z2764 50) 62),(R (R Z4077 u29 29) u93 93)⟩,⟨(R u70 Z674 70),(R u70 Z1938 70),(R u57 Z3012 57),(R u70 Z674 70)⟩,⟨Z988,Z2232,Z3372,Z988⟩,⟨Z1365,Z2433,Z3786,Z1365⟩⟩,⟨⟨(R u65 Z405 65),Z1752,Z2813,Z4101⟩,⟨(R u71 Z730 71),(R u71 Z1993 71),(R u57 Z3116 57),(R u71 Z730 71)⟩,⟨(R u70 Z1086 70),(R Z2324 u105 105),Z3512,(R u70 Z1086 70)⟩,⟨(R u124 Z1410 124),(R u57 (R u50 Z2493 50) 57),Z3854,(R u124 Z1410 124)⟩⟩,⟨⟨Z506,(R Z1795 u67 67),Z2846,Z4141⟩,⟨(R u65 Z821 65),(R Z2059 u72 72),(R (R Z3258 u123 123) u125 125),(R u65 Z821 65)⟩,⟨(R u71 Z1144 71),(R (R Z2378 u106 106) u126 126),Z3619,(R u71 Z1144 71)⟩,⟨Z1540,(R (R Z2642 u113 113) u123 123),Z3885,Z1540⟩⟩,⟨⟨Z578,Z1880,Z2907,Z578⟩,⟨(R Z921 u3 3),Z2170,(R u124 Z3307 124),(R Z921 u3 3)⟩,⟨Z1207,Z2411,Z3715,Z1207⟩,⟨Z1587,(R u124 Z2681 124),Z4038,Z1587⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1693,(R u62 (R u50 Z2771 50) 62),(R (R Z4082 u29 29) u93 93)⟩,⟨(R u7 Z694 7),(R u70 Z1947 70),(R u124 (R u122 Z3089 122) 124),(R u7 Z694 7)⟩,⟨Z1000,(R u124 Z2255 124),Z3382,Z1000⟩,⟨(R (R Z1374 u89 89) u123 123),Z2450,Z3806,(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨(R u26 Z433 26),(R Z1768 u3 3),Z2833,Z4108⟩,⟨Z749,(R u71 Z2002 71),(R u62 (R Z3180 u58 58) 62),Z749⟩,⟨(R u70 Z1100 70),Z2329,Z3566,(R u70 Z1100 70)⟩,⟨(R u124 Z1420 124),(R u50 Z2545 50),Z3873,(R u124 Z1420 124)⟩⟩,⟨⟨Z516,Z1820,Z2855,Z4153⟩,⟨Z845,(R u57 (R u42 Z2067 42) 57),Z3264,Z845⟩,⟨(R u71 Z1153 71),Z2385,Z3653,(R u71 Z1153 71)⟩,⟨Z1553,Z2647,(R (R Z4018 u29 29) u93 93),Z1553⟩⟩,⟨⟨(R (R Z627 u69 69) u93 93),Z1892,(R u57 Z2920 57),(R (R Z627 u69 69) u93 93)⟩,⟨Z933,Z2195,Z3317,Z933⟩,⟨(R u57 (R u26 Z1225 26) 57),Z2415,Z3721,(R u57 (R u26 Z1225 26) 57)⟩,⟨Z1619,(R u124 Z2691 124),Z4044,Z1619⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u42 Z1704 42),(R (R Z2801 u114 114) u126 126),(R (R Z4089 u29 29) u93 93)⟩,⟨(R u71 Z714 71),(R u7 Z1967 7),(R u124 (R u122 Z3094 122) 124),(R u71 Z714 71)⟩,⟨Z1043,(R u124 Z2266 124),Z3390,Z1043⟩,⟨(R u26 Z1378 26),Z2477,Z3828,(R u26 Z1378 26)⟩⟩,⟨⟨(R (R (R Z473 u66 66) u90 90) u106 106),Z1777,Z2837,Z4126⟩,⟨Z772,Z2019,Z3211,Z772⟩,⟨(R u7 Z1116 7),(R u62 (R u42 Z2341 42) 62),Z3572,(R u7 Z1116 7)⟩,⟨(R u62 (R u26 Z1494 26) 62),(R (R u50 Z2566 50) u58 58),Z3877,(R u62 (R u26 Z1494 26) 62)⟩⟩,⟨⟨(R Z526 u67 67),Z1832,Z2880,Z4161⟩,⟨(R u50 (R u26 Z863 26) 50),(R u57 Z2076 57),(R u62 Z3278 62),(R u50 (R u26 Z863 26) 50)⟩,⟨Z1181,Z2392,Z3670,Z1181⟩,⟨Z1566,Z2653,Z4026,Z1566⟩⟩,⟨⟨(R u6 Z650 6),(R Z1904 u69 69),(R u57 Z2924 57),(R u6 Z650 6)⟩,⟨Z942,(R (R Z2219 u105 105) u123 123),Z3321,Z942⟩,⟨(R (R u26 Z1292 26) u58 58),Z2420,Z3760,(R (R u26 Z1292 26) u58 58)⟩,⟨Z1636,(R (R Z2747 u113 113) u125 125),Z4065,Z1636⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u1 Z1644 1),(R u50 Z2754 50),Z4072⟩,⟨(R u70 Z668 70),(R u6 Z1924 6),(R (R u57 Z2929 57) u58 58),(R u70 Z668 70)⟩,⟨Z976,(R u42 Z2225 42),Z3337,Z976⟩,⟨Z1345,Z2427,Z3778,Z1345⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R (R Z1744 u66 66) u106 106) u114 114),Z2808,Z4096⟩,⟨(R u71 Z726 71),(R u7 Z1978 7),(R u62 (R u57 Z3106 57) 62),(R u71 Z726 71)⟩,⟨(R u6 Z1071 6),Z2276,Z3472,(R u6 Z1071 6)⟩,⟨(R u26 Z1389 26),Z2486,Z3837,(R u26 Z1389 26)⟩⟩,⟨⟨Z493,Z1786,Z2843,Z4134⟩,⟨(R Z787 u72 72),(R Z2034 u8 8),Z3245,(R Z787 u72 72)⟩,⟨(R u7 Z1130 7),Z2357,Z3610,(R u7 Z1130 7)⟩,⟨(R (R (R Z1529 u90 90) u93 93) u126 126),Z2618,Z3882,(R (R (R Z1529 u90 90) u93 93) u126 126)⟩⟩,⟨⟨Z553,Z1851,Z2894,Z553⟩,⟨Z902,(R (R u42 Z2140 42) u58 58),(R u124 Z3297 124),Z902⟩,⟨Z1200,Z2401,Z3710,Z1200⟩,⟨Z1579,Z2666,(R (R Z4034 u29 29) u93 93),Z1579⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u65 Z1673 65),(R u50 Z2765 50),(R (R Z4078 u29 29) u93 93)⟩,⟨(R u70 Z676 70),(R u70 Z1940 70),(R u57 Z3013 57),(R u70 Z676 70)⟩,⟨Z994,(R u42 Z2234 42),Z3373,Z994⟩,⟨(R (R Z1370 u89 89) u123 123),Z2434,Z3787,(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1754,Z2817,Z4103⟩,⟨(R u71 Z732 71),(R u71 Z1994 71),(R u57 Z3117 57),(R u71 Z732 71)⟩,⟨(R u70 Z1089 70),(R (R Z2325 u105 105) u125 125),Z3546,(R u70 Z1089 70)⟩,⟨(R u124 Z1411 124),(R u57 (R u50 Z2496 50) 57),Z3861,(R u124 Z1411 124)⟩⟩,⟨⟨Z507,(R Z1798 u67 67),Z2847,Z4142⟩,⟨(R u65 Z824 65),(R Z2060 u72 72),(R (R Z3259 u123 123) u125 125),(R u65 Z824 65)⟩,⟨(R u71 Z1146 71),(R (R Z2381 u106 106) u126 126),Z3620,(R u71 Z1146 71)⟩,⟨Z1541,(R (R Z2644 u113 113) u123 123),Z3886,Z1541⟩⟩,⟨⟨Z579,Z1883,Z2910,Z579⟩,⟨Z928,Z2191,(R u124 Z3308 124),Z928⟩,⟨(R Z1213 u72 72),Z2412,Z3716,(R Z1213 u72 72)⟩,⟨Z1595,(R u124 Z2682 124),Z4039,Z1595⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u42 Z1695 42),Z2782,(R (R Z4084 u29 29) u93 93)⟩,⟨(R u7 Z695 7),(R u70 Z1949 70),(R u124 (R u122 Z3090 122) 124),(R u7 Z695 7)⟩,⟨Z1001,Z2256,Z3384,Z1001⟩,⟨Z1375,Z2456,Z3823,Z1375⟩⟩,⟨⟨(R u42 (R u26 Z437 26) 42),(R Z1769 u3 3),Z2834,Z4109⟩,⟨Z755,(R u71 Z2003 71),(R u62 (R Z3181 u58 58) 62),Z755⟩,⟨(R u70 Z1102 70),(R u42 Z2330 42),Z3568,(R u70 Z1102 70)⟩,⟨(R u124 Z1421 124),(R (R u50 Z2562 50) u58 58),Z3874,(R u124 Z1421 124)⟩⟩,⟨⟨Z519,Z1823,Z2856,Z4154⟩,⟨(R u50 (R u26 Z854 26) 50),(R u57 (R u42 Z2070 42) 57),(R u62 Z3266 62),(R u50 (R u26 Z854 26) 50)⟩,⟨(R u71 Z1155 71),Z2388,Z3654,(R u71 Z1155 71)⟩,⟨(R Z1555 u29 29),(R u50 Z2648 50),Z4019,(R Z1555 u29 29)⟩⟩,⟨⟨Z633,Z1895,(R u57 Z2921 57),Z633⟩,⟨Z935,Z2201,Z3318,Z935⟩,⟨(R u57 (R u26 Z1226 26) 57),Z2416,Z3724,(R u57 (R u26 Z1226 26) 57)⟩,⟨Z1620,(R u124 Z2693 124),Z4047,Z1620⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u50 Z1705 50),(R (R Z2804 u114 114) u126 126),Z4090⟩,⟨(R u71 Z717 71),(R u7 Z1968 7),(R u124 Z3095 124),(R u71 Z717 71)⟩,⟨(R (R Z1051 u69 69) u93 93),Z2267,Z3434,(R (R Z1051 u69 69) u93 93)⟩,⟨Z1380,Z2479,Z3829,Z1380⟩⟩,⟨⟨Z474,Z1778,Z2838,Z4127⟩,⟨Z775,Z2023,Z3219,Z775⟩,⟨(R u7 Z1118 7),(R u42 Z2342 42),Z3574,(R u7 Z1118 7)⟩,⟨(R u62 Z1496 62),(R (R u50 Z2567 50) u58 58),Z3878,(R u62 Z1496 62)⟩⟩,⟨⟨Z527,Z1833,Z2881,Z4164⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),(R u57 Z2078 57),(R u62 Z3279 62),(R (R (R Z895 u66 66) u90 90) u114 114)⟩,⟨(R Z1184 u8 8),Z2394,Z3689,(R Z1184 u8 8)⟩,⟨Z1567,Z2657,Z4027,Z1567⟩⟩,⟨⟨(R u6 Z653 6),(R u6 Z1918 6),(R u57 Z2925 57),(R u6 Z653 6)⟩,⟨(R Z945 u67 67),(R (R Z2220 u105 105) u123 123),Z3327,(R Z945 u67 67)⟩,⟨(R (R u26 Z1293 26) u58 58),Z2421,Z3762,(R (R u26 Z1293 26) u58 58)⟩,⟨Z1637,(R (R Z2748 u113 113) u125 125),Z4067,Z1637⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1217563 ok1217563)
