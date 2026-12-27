import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2368195 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3227941) (lf 286727) (lf 286727)) (node (lf 102815948431523) (lf 139653010145376) (lf 102815948431523) (lf 102815948431523)) (lf 1053962173398221003) (lf 61030076801099)) (node (node (lf 401425) (lf 3375473) (lf 401425) (lf 401425)) (lf 3959873587) (lf 14698586323) (lf 16040943823)) (node (node (lf 88520954929301) (lf 12214919222) (lf 88520954929301) (lf 88520954929301)) (lf 1126004373065261210) (lf 138003676373211) (lf 17114783959)) (node (node (lf 10805829789) (lf 109963242962996) (lf 10805829789) (lf 10805829789)) (lf 1153025970829459616) (lf 123710025195727) (lf 141304358756543))) (node (node (node (lf 172037) (lf 3424565) (lf 172037) (lf 172037)) (lf 7315234853) (lf 15906480325) (lf 1126030764565946538)) (node (node (lf 14161240211) (lf 3219847) (lf 14161240211) (lf 14161240211)) (lf 1098981675319459988) (lf 990909030104334484) (lf 132507192107217)) (node (node (lf 102814874558611) (lf 16643981319) (lf 102814874558611) (lf 102814874558611)) (lf 12685058221) (lf 68725718605909) (lf 8389615707)) (node (node (lf 6644129827) (lf 128655075131446) (lf 6644129827) (lf 6644129827)) (lf 14295802051) (lf 8265145767599913156766) (lf 141304358904033))) (node (node (node (lf 13490135177) (lf 3547567) (lf 13490135177) (lf 13490135177)) (lf 3288719399) (lf 14966972615) (lf 132507057873069)) (node (node (lf 117108525703317) (lf 1106053) (lf 117108525703317) (lf 117108525703317)) (lf 66524279136309) (lf 6510272597) (lf 811059)) (node (node (lf 6241361941) (lf 14227767313) (lf 6241361941) (lf 6241361941)) (lf 12819325111) (lf 121510733455517) (lf 16846250171)) (node (node (lf 1368103) (lf 117661166649416) (lf 1368103) (lf 1368103)) (lf 7896134315035445444742) (lf 141302345375905) (lf 3227907))) (node (node (node (lf 385055) (lf 3162463) (lf 385055) (lf 385055)) (lf 8781505959783715651750) (lf 123709085556937) (lf 62129856929871)) (node (node (lf 118207768879251) (lf 15033171973) (lf 118207768879251) (lf 118207768879251)) (lf 12416622745) (lf 8120967241) (lf 16980549813)) (node (node (lf 6375596059) (lf 17046683665) (lf 6375596059) (lf 6375596059)) (lf 12819341497) (lf 53332690034767) (lf 9445872513900345131196)) (node (node (lf 12416508041) (lf 119861129461846) (lf 12416508041) (lf 12416508041)) (lf 58829979639883) (lf 16577847495) (lf 3260687)))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 1204357) (lf 1204357)) (node (lf 129204361715875) (lf 139653681234026) (lf 129204361715875) (lf 129204361715875)) (lf 6241787981) (lf 109412288176133265261609002)) (node (node (lf 1450129) (lf 3482023) (lf 1450129) (lf 1450129)) (lf 1482805) (lf 14430134467) (lf 17114718415)) (node (node (lf 828750302635278484) (lf 14227767303) (lf 828750302635278484) (lf 828750302635278484)) (lf 1548349) (lf 9224371956933029675210) (lf 16577650871)) (node (node (lf 15100813471) (lf 123157382692916) (lf 15100813471) (lf 15100813471)) (lf 6644392003) (lf 140202833862871) (lf 140204310257855))) (node (node (node (lf 1220741) (lf 3424567) (lf 1220741) (lf 1220741)) (lf 11611234469) (lf 6376005711) (lf 1941613)) (node (node (lf 46731190509587) (lf 3441021) (lf 46731190509587) (lf 46731190509587)) (lf 93696104730989123407855638) (lf 1098999269653250196) (lf 141303419347153)) (node (node (lf 120407194820755) (lf 17046683655) (lf 120407194820755) (lf 120407194820755)) (lf 16980091037) (lf 68725987057749) (lf 8523833403)) (node (node (lf 11476983971) (lf 139650191573046) (lf 11476983971) (lf 11476983971)) (lf 7822338331541218279556) (lf 9371950412022486253726) (lf 17249050873))) (node (node (node (lf 9887797121271134814212) (lf 3342667) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7449468967) (lf 1712209) (lf 139104127639757)) (node (node (lf 7822122132367603810436) (lf 12080021509) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12416639157) (lf 6510272585) (lf 2056437)) (node (node (lf 12684861595) (lf 14630469649) (lf 12684861595) (lf 12684861595)) (lf 12819292335) (lf 139103322218709) (lf 68726792364093)) (node (node (lf 1368227) (lf 131954818023496) (lf 1368227) (lf 1368227)) (lf 99135754491495030974873608) (lf 9445746397716005126304) (lf 3547567))) (node (node (node (lf 1302673) (lf 3375457) (lf 1302673) (lf 1302673)) (lf 1369155862660481040) (lf 8265082710607389065360) (lf 69826438324303)) (node (node (lf 100615985488019) (lf 16107217008) (lf 100615985488019) (lf 100615985488019)) (lf 16711622809) (lf 1794139) (lf 2023543)) (node (node (lf 10805829783) (lf 109961363914776) (lf 10805829783) (lf 10805829783)) (lf 12819308705) (lf 69825498701903) (lf 9445872510601273245884)) (node (node (lf 828759099600830600) (lf 138552827412566) (lf 828759099600830600) (lf 828759099600830600)) (lf 113813212455107) (lf 15973531814) (lf 3227925)))) (node (node (node (node (lf 1335431) (lf 3244331) (lf 1335431) (lf 1335431)) (node (lf 1053937981860438178) (lf 138555109113976) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14027432139) (lf 109412288176132714901618730)) (node (node (lf 1812111379) (lf 3539315) (lf 1812111379) (lf 1812111379)) (lf 11363464596172608782356) (lf 1744981) (lf 62129856946281)) (node (node (lf 50031738724379) (lf 14630469639) (lf 50031738724379) (lf 50031738724379)) (lf 68723570860061) (lf 9224362949183415074970) (lf 1153058410315284664)) (node (node (lf 15100813465) (lf 138550545711156) (lf 15100813465) (lf 15100813465)) (lf 13624729795) (lf 122610245099727) (lf 9445881521099733975230))) (node (node (node (lf 188423) (lf 3359035) (lf 188423) (lf 188423)) (lf 12685025453) (lf 100949364644900102929465414) (lf 68726792478797)) (node (node (lf 46732801187861) (lf 3359103) (lf 46732801187861) (lf 46732801187861)) (lf 855785096552431766) (lf 103367511432038389123694614) (lf 1085498367919390896)) (node (node (lf 981871590655615122) (lf 12080021521) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638576148511) (lf 68725718556701) (lf 17114833147)) (node (node (lf 11611185315) (lf 119859250413626) (lf 11611185315) (lf 11611185315)) (lf 118210990497987) (lf 6510321697) (lf 17249018097))) (node (node (node (lf 1286277) (lf 3391829) (lf 1286277) (lf 1286277)) (lf 12819243183) (lf 62128917192781) (lf 16175177901)) (node (node (lf 1237015) (lf 12482723845) (lf 1237015) (lf 1237015)) (lf 12416639129) (lf 5839069209) (lf 2056403)) (node (node (lf 14832378013) (lf 15704342545) (lf 14832378013) (lf 14832378013)) (lf 17114325151) (lf 139103053717709) (lf 14020088513050138345532)) (node (node (lf 11745419427) (lf 117661971955796) (lf 11745419427) (lf 11745419427)) (lf 114362699792580) (lf 7181459491) (lf 3195149))) (node (node (node (lf 1433735) (lf 3342691) (lf 1433735) (lf 1433735)) (lf 16174686383) (lf 5839167571) (lf 132507192090831)) (node (node (lf 6715326495144419672198) (lf 17046683653) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 94905178124558541550665754) (lf 51133398212635) (lf 8523800663)) (node (node (lf 12819095707) (lf 123155503644696) (lf 12819095707) (lf 12819095707)) (lf 12685090993) (lf 52232909938719) (lf 14093884496544902529086)) (node (node (lf 101166882275464) (lf 131956025983066) (lf 101166882275464) (lf 101166882275464)) (lf 129206375243971) (lf 197920146923592) (lf 3162395)))) (node (node (node (node (lf 1597603) (lf 3211569) (lf 1597603) (lf 1597603)) (lf 3020251173) (lf 14027432133) (lf 138004616011947)) (node (node (lf 10134659219) (lf 3424633) (lf 10134659219) (lf 10134659219)) (lf 846777897163456660) (lf 12544200348022960848916) (lf 13577312605488510795824)) (node (node (lf 10404368998033204142098) (lf 15704342535) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12685107373) (lf 53332555817037) (lf 140754200461496)) (node (node (lf 2885984291) (lf 116560447045686) (lf 2885984291) (lf 2885984291)) (lf 46734412128323) (lf 140202699612319) (lf 141304359002361))) (node (node (node (lf 1237127) (lf 3522875) (lf 1237127) (lf 1237127)) (lf 15906349229) (lf 16040730831) (lf 13429734148749316948012)) (node (node (lf 99516339626131) (lf 3473791) (lf 99516339626131) (lf 99516339626131)) (lf 9076653869361651826838) (lf 1108007568553951382) (lf 1007735)) (node (node (lf 4093878299) (lf 12482723857) (lf 4093878299) (lf 4093878299)) (lf 69823216672815) (lf 139103322218715) (lf 17114816747)) (node (node (lf 12148121765) (lf 136351925076026) (lf 12148121765) (lf 12148121765)) (lf 14430052551) (lf 141302345490593) (lf 3162371))) (node (node (node (lf 1679533) (lf 3391835) (lf 1679533) (lf 1679533)) (lf 16040452267) (lf 123709085573325) (lf 16980484269)) (node (node (lf 47832446984211) (lf 14228168788) (lf 47832446984211) (lf 47832446984211)) (lf 136901614297241) (lf 6510256153) (lf 16712114389)) (node (node (lf 8117414157133615939732) (lf 16643981329) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 140200551866527) (lf 9298154428528259072156) (lf 141304224653533)) (node (node (lf 12416508069) (lf 131955623329876) (lf 12416508069) (lf 12416508069)) (lf 114362699792520) (lf 16376496292) (lf 3326221))) (node (node (node (lf 1695919) (lf 3457387) (lf 1695919) (lf 1695919)) (lf 1974449) (lf 6107619411) (lf 16175194287)) (node (node (lf 7896026205551422750854) (lf 10201653272) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 103916399583387) (lf 104576584825608357357961242) (lf 2040055)) (node (node (lf 14966841503) (lf 138548666662936) (lf 14966841503) (lf 14966841503)) (lf 17248526497) (lf 69825364418591) (lf 115457101795695841518534718)) (node (node (lf 58827831894059) (lf 128657893703776) (lf 58827831894059) (lf 58827831894059)) (lf 129207314800843) (lf 61030211084331) (lf 3277089))))) (node (node (node (node (node (lf 286739) (lf 3309861) (lf 286739) (lf 286739)) (node (lf 129204227498147) (lf 131957099724906) (lf 129204227498147) (lf 129204227498147)) (lf 1053962173398212802) (lf 61030076801067)) (node (node (lf 663569) (lf 3408241) (lf 663569) (lf 663569)) (lf 3691405347) (lf 14295916739) (lf 16040943791)) (node (node (lf 84122774184073) (lf 12482723847) (lf 84122774184073) (lf 84122774184073)) (lf 9224227824150619963546) (lf 121510733373595) (lf 17114783927)) (node (node (lf 123705863954589) (lf 116560312827956) (lf 123705863954589) (lf 123705863954589)) (lf 1153025970829394080) (lf 140202833862875) (lf 140204578824415))) (node (node (node (lf 303109) (lf 3522869) (lf 303109) (lf 303109)) (lf 7315365933) (lf 15906611405) (lf 1071986469458493610)) (node (node (lf 945840594210685075) (lf 3375485) (lf 945840594210685075) (lf 945840594210685075)) (lf 1499191) (lf 1098999269653364884) (lf 132507192107185)) (node (node (lf 120407060603027) (lf 16644104312) (lf 120407060603027) (lf 120407060603027)) (lf 12685058205) (lf 51133398294557) (lf 8389615675)) (node (node (lf 87650737709102135901454371) (lf 131953610063926) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 13758963909) (lf 9371954918371161194654) (lf 17249067249))) (node (node (node (lf 7379382255801213173892) (lf 3424579) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4228259887) (lf 16040714439) (lf 16980484331)) (node (node (lf 117110136316053) (lf 1089553) (lf 117110136316053) (lf 117110136316053)) (lf 66524279136281) (lf 5839167561) (lf 679987)) (node (node (lf 85837127663781805736280084) (lf 14228267092) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12819325103) (lf 139103053766861) (lf 16846119099)) (node (node (lf 1324083581831888902) (lf 119860189937736) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 1646665) (lf 1153045214564942032) (lf 3293443))) (node (node (node (lf 647199) (lf 3277151) (lf 647199) (lf 647199)) (lf 1450033) (lf 132505178579145) (lf 62129856929839)) (node (node (lf 100615985504407) (lf 15033475168) (lf 100615985504407) (lf 100615985504407)) (lf 16711622837) (lf 6510157849) (lf 2007253)) (node (node (lf 6375596055) (lf 17046839422) (lf 6375596055) (lf 6375596055)) (lf 12819341489) (lf 69825498701915) (lf 9445872513900345000124)) (node (node (lf 12416589989) (lf 123159664394326) (lf 12416589989) (lf 12416589989)) (lf 58829979607107) (lf 16040648871) (lf 3293455)))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 1335429) (lf 1335429)) (node (lf 129205167055019) (lf 136355548954736) (lf 129205167055019) (lf 129205167055019)) (lf 7315497029) (lf 109411845445267746617638954)) (node (node (lf 1712273) (lf 3359091) (lf 1712273) (lf 1712273)) (lf 33538930286613) (lf 14430134419) (lf 17114718383)) (node (node (lf 828750302635278472) (lf 14228185172) (lf 828750302635278472) (lf 828750302635278472)) (lf 33539064504349) (lf 8191345281055680184474) (lf 2039929)) (node (node (lf 10805813401) (lf 128654940913716) (lf 10805813401) (lf 10805813401)) (lf 97322144410151951708749891) (lf 123710025162911) (lf 140203773386943))) (node (node (node (lf 1351813) (lf 3211577) (lf 1351813) (lf 1351813)) (lf 12684992683) (lf 7449731147) (lf 68727060930667)) (node (node (lf 46732801122323) (lf 3473789) (lf 46732801122323) (lf 46732801122323)) (lf 93696104703966975552176150) (lf 1761367) (lf 141303419347121)) (node (node (lf 120409073901723) (lf 17046757502) (lf 120409073901723) (lf 120409073901723)) (lf 9298010295745849426076) (lf 68725987057741) (lf 8255266907)) (node (node (lf 93469629776035) (lf 109963645616186) (lf 93469629776035) (lf 93469629776035)) (lf 1630279) (lf 1843297) (lf 141304224686305))) (node (node (node (lf 1286289) (lf 3457357) (lf 1286289) (lf 1286289)) (lf 7449600047) (lf 62127843434569) (lf 139104127639725)) (node (node (lf 7822230218758660702340) (lf 12080685108) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12416639157) (lf 8120967255) (lf 2007251)) (node (node (lf 14832345243) (lf 14630920282) (lf 14832345243) (lf 14832345243)) (lf 12819292319) (lf 123709890928797) (lf 1711436586065690716)) (node (node (lf 12282355879) (lf 136352864600136) (lf 12282355879) (lf 12282355879)) (lf 114912455614661) (lf 1153045214564843680) (lf 3383707))) (node (node (node (lf 1433745) (lf 3408225) (lf 1433745) (lf 1433745)) (lf 11879702701) (lf 8855378520966094717072) (lf 69826438324271)) (node (node (lf 118208171532435) (lf 16643981317) (lf 118208171532435) (lf 118208171532435)) (lf 16711622809) (lf 52233044189267) (lf 8523817079)) (node (node (lf 12819112095) (lf 116558433779736) (lf 12819112095) (lf 12819112095)) (lf 17248542905) (lf 69825498701855) (lf 2089087)) (node (node (lf 101166882275492) (lf 139652339056726) (lf 101166882275492) (lf 101166882275492)) (lf 120410416455883) (lf 16510402726) (lf 3277077)))) (node (node (node (node (lf 1597575) (lf 3309867) (lf 1597575) (lf 1597575)) (node (lf 1053944579064422562) (lf 139654620758136) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13758980293) (lf 138004750246123)) (node (node (lf 5570207763) (lf 3252619) (lf 5570207763) (lf 5570207763)) (lf 11363446580124630417428) (lf 51132995624981) (lf 62129722695761)) (node (node (lf 50031738740763) (lf 14630838362) (lf 50031738740763) (lf 50031738740763)) (lf 68723570810925) (lf 9224371956382669815962) (lf 1153058410315284664)) (node (node (lf 8264866511433774596240) (lf 139650057355316) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 945866985711370435) (lf 140202699612375) (lf 9445881521099197104318))) (node (node (node (lf 319495) (lf 3391803) (lf 319495) (lf 319495)) (lf 15906250925) (lf 14027448523) (lf 68726792478765)) (node (node (lf 83418980732527781374738436) (lf 3383707) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1107989974287311014) (lf 122609976533143) (lf 9445818464107209818288)) (node (node (lf 981886983952629915) (lf 12080783412) (lf 981886983952629915) (lf 981886983952629915)) (lf 69823216705591) (lf 105180088500219139439820828) (lf 16980599019)) (node (node (lf 1351843) (lf 123157785346106) (lf 1351843) (lf 1351843)) (lf 13490512067) (lf 12986944728738600452128) (lf 17249018081))) (node (node (node (lf 1679493) (lf 3424597) (lf 1679493) (lf 1679493)) (lf 16040468655) (lf 62128917192777) (lf 139104396091597)) (node (node (lf 30238247673875) (lf 12483338298) (lf 30238247673875) (lf 30238247673875)) (lf 16711622839) (lf 8120885273) (lf 137455464251602)) (node (node (lf 12684861589) (lf 15704662122) (lf 12684861589) (lf 12684861589)) (lf 105015911309487) (lf 139103053717661) (lf 141304224768221)) (node (node (lf 12282290339) (lf 119860995244116) (lf 12282290339) (lf 12282290339)) (lf 936859236700815496) (lf 1594332548849745954) (lf 3244301))) (node (node (node (lf 1695879) (lf 3178857) (lf 1695879) (lf 1695879)) (lf 1450157) (lf 6107603027) (lf 132507192090799)) (node (node (lf 7895918115861830975622) (lf 17046741118) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 94905178124558541550600218) (lf 52232909905947) (lf 8523800631)) (node (node (lf 14966579355) (lf 128653061865496) (lf 14966579355) (lf 14966579355)) (lf 17248526521) (lf 69825364451407) (lf 14093884496544902398014)) (node (node (lf 101166882259080) (lf 136354072559706) (lf 101166882259080) (lf 101166882259080)) (lf 129207314784459) (lf 1925227) (lf 3244315)))) (node (node (node (node (lf 873787397950718084) (lf 3309873) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315234859) (lf 14832771277) (lf 130307900137643)) (node (node (lf 10403094675) (lf 3449251) (lf 10403094675) (lf 10403094675)) (lf 1098981675520925860) (lf 121510330785989) (lf 13577312605488242360368)) (node (node (lf 87421711769747) (lf 15704580202) (lf 87421711769747) (lf 87421711769747)) (lf 12685107357) (lf 68725987057755) (lf 2056315)) (node (node (lf 6644080675) (lf 117659958689846) (lf 6644080675) (lf 6644080675)) (lf 46734412161093) (lf 140202699579599) (lf 17249067261))) (node (node (node (lf 1368199) (lf 3277119) (lf 1368199) (lf 1368199)) (lf 8707709976289488486564) (lf 13893198023) (lf 13429788193594314162220)) (node (node (lf 117108525670547) (lf 3506559) (lf 117108525670547) (lf 117108525670547)) (lf 1107989974220062870) (lf 1108003719927611542) (lf 974947)) (node (node (lf 6241361947) (lf 12483436602) (lf 6241361947) (lf 6241361947)) (lf 69823216672799) (lf 123709890977949) (lf 17114816731)) (node (node (lf 1417381) (lf 138550948364346) (lf 1417381) (lf 1417381)) (lf 118211393151171) (lf 141302345474257) (lf 3187075))) (node (node (node (lf 918828892453732484) (lf 3440987) (lf 918828892453732484) (lf 918828892453732484)) (lf 12819226791) (lf 123709085573321) (lf 9298240007368015970476)) (node (node (lf 84023517438318590189256710) (lf 14362386518) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1515701) (lf 8120868937) (lf 16712114357)) (node (node (lf 1302559) (lf 16644186232) (lf 1302559) (lf 1302559)) (lf 140200551833775) (lf 9298167940976408625308) (lf 141304224522429)) (node (node (lf 11208532105) (lf 136353669906516) (lf 11208532105) (lf 11208532105)) (lf 114362699776136) (lf 15839297700) (lf 3162383))) (node (node (node (lf 927837191354318982) (lf 3342701) (lf 927837191354318982) (lf 927837191354318982)) (lf 3691421747) (lf 6107586627) (lf 140203907735759)) (node (node (lf 1253401) (lf 12080021511) (lf 1253401) (lf 1253401)) (lf 105015911211163) (lf 104576584825608357357895706) (lf 16712130775)) (node (node (lf 8191210140627843104918) (lf 139648178307096) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 17248428193) (lf 105784551419033653416149022) (lf 141304358985967)) (node (node (lf 58827831861283) (lf 131956428636256) (lf 58827831861283) (lf 58827831861283)) (lf 129207314768067) (lf 59930565173323) (lf 3457315))))) (node (node (node (node (node (lf 548899) (lf 3162407) (lf 548899) (lf 548899)) (node (lf 129205167038635) (lf 136355146301546) (lf 129205167038635) (lf 129205167038635)) (lf 1679437) (lf 58830516477995)) (node (node (lf 1187977) (lf 3441009) (lf 1187977) (lf 1187977)) (lf 3959840803) (lf 14295916691) (lf 140203773485263)) (node (node (lf 101715094462613) (lf 13422362631) (lf 101715094462613) (lf 101715094462613)) (lf 1126003273486385306) (lf 122610245066955) (lf 2023639)) (node (node (lf 10805829785) (lf 117659824472116) (lf 10805829785) (lf 10805829785)) (lf 1153025970560958624) (lf 123710025195679) (lf 140204578824383))) (node (node (node (lf 565253) (lf 3359031) (lf 565253) (lf 565253)) (lf 90673421238059478307651620) (lf 8707854109071898132676) (lf 1126029664986939562)) (node (node (lf 1220629) (lf 3391869) (lf 1220629) (lf 1220629)) (lf 34638441930775) (lf 1098995421161226388) (lf 141303419363537)) (node (node (lf 120409073885339) (lf 16912449543) (lf 120409073885339) (lf 120409073885339)) (lf 16980091061) (lf 68725718605901) (lf 8523833451)) (node (node (lf 11208532131) (lf 136351656640566) (lf 11208532131) (lf 11208532131)) (lf 14295834821) (lf 9371954918371161129118) (lf 17249067233))) (node (node (node (lf 237585) (lf 3457347) (lf 237585) (lf 237585)) (lf 3154468903) (lf 16040845519) (lf 15906726093)) (node (node (lf 117110136348821) (lf 1187973) (lf 117110136348821) (lf 117110136348821)) (lf 66524279119897) (lf 8120885333) (lf 13651140118577370775602)) (node (node (lf 10805813403) (lf 14362001425) (lf 10805813403) (lf 10805813403)) (lf 12819325087) (lf 139103053766813) (lf 9372081034554964132026)) (node (node (lf 11745419427) (lf 123158724870216) (lf 11745419427) (lf 11745419427)) (lf 7047028807) (lf 1013431976714698912) (lf 3350935))) (node (node (node (lf 647215) (lf 3318163) (lf 647215) (lf 647215)) (lf 62125695688749) (lf 132506252353741) (lf 69826572574799)) (node (node (lf 118208171548823) (lf 15704563818) (lf 118208171548823) (lf 118208171548823)) (lf 1515673) (lf 8120967193) (lf 2007221)) (node (node (lf 6375858207) (lf 98966247473176) (lf 6375858207) (lf 6375858207)) (lf 12819341473) (lf 53332690034719) (lf 9445872513899808129212)) (node (node (lf 11879620745) (lf 131955757547606) (lf 11879620745) (lf 11879620745)) (lf 12175256455500821782594) (lf 16510730438) (lf 3326223)))) (node (node (node (node (lf 1597573) (lf 3162411) (lf 1597573) (lf 1597573)) (node (lf 129205167022243) (lf 138554572243056) (lf 129205167022243) (lf 129205167022243)) (lf 7315628109) (lf 109412288176133265261412394)) (node (node (lf 1204243) (lf 3391859) (lf 1204243) (lf 1204243)) (lf 31339638464533) (lf 14698569923) (lf 9372026984762365821102)) (node (node (lf 828750302635262088) (lf 14362001415) (lf 828750302635262088) (lf 828750302635262088)) (lf 68723570860085) (lf 9224371956933029675162) (lf 1693419988264484920)) (node (node (lf 123705863938201) (lf 131953475846196) (lf 123705863938201) (lf 123705863938201)) (lf 13356277955) (lf 140202833862863) (lf 9445881521099734106334))) (node (node (node (lf 1613957) (lf 3227961) (lf 1613957) (lf 1613957)) (lf 15906218155) (lf 6375989319) (lf 62129722712141)) (node (node (lf 29139004497941) (lf 3506557) (lf 29139004497941) (lf 29139004497941)) (lf 93696104730988573316399126) (lf 6376054807) (lf 1153054011731837136)) (node (node (lf 120409073868947) (lf 10200743953) (lf 120409073868947) (lf 120409073868947)) (lf 1564735) (lf 68725987057693) (lf 8255266875)) (node (node (lf 1351717) (lf 116560715481146) (lf 1351717) (lf 1351717)) (lf 43435608825923) (lf 53332690051105) (lf 17249050865))) (node (node (node (lf 1417361) (lf 3490127) (lf 1417361) (lf 1417361)) (lf 11879702699) (lf 62128917192783) (lf 16980517101)) (node (node (lf 7822230220957683957892) (lf 12214255621) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 136901614297269) (lf 6510272537) (lf 2056439)) (node (node (lf 10805813397) (lf 15033171985) (lf 10805813397) (lf 10805813397)) (lf 17114325175) (lf 139103322218701) (lf 1711436586065690684)) (node (node (lf 1433767) (lf 138551887888456) (lf 1433767) (lf 1433767)) (lf 110514274869385) (lf 1153045214430625952) (lf 3211529))) (node (node (node (lf 1695889) (lf 3490145) (lf 1695889) (lf 1695889)) (lf 1450159) (lf 8855446076609906966672) (lf 13503521126143666798638)) (node (node (lf 118209782145171) (lf 16644087928) (lf 118209782145171) (lf 118209782145171)) (lf 1531963) (lf 52233044189211) (lf 8121147479)) (node (node (lf 14966595743) (lf 117657945423896) (lf 14966595743) (lf 14966595743)) (lf 12819243169) (lf 52232909938767) (lf 69826438225983)) (node (node (lf 96768164659336) (lf 123159932829786) (lf 96768164659336) (lf 96768164659336)) (lf 129206509478091) (lf 135255903748262) (lf 3211543)))) (node (node (node (node (lf 1335443) (lf 3457325) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 139654889193596) (lf 1417261) (lf 1417261)) (lf 14832738507) (lf 131407546245323)) (node (node (lf 1812127763) (lf 3375481) (lf 1812127763) (lf 1812127763)) (lf 11363464594523139899412) (lf 6241820741) (lf 13577312605488510992464)) (node (node (lf 50031738707987) (lf 15033171975) (lf 50031738707987) (lf 50031738707987)) (lf 68723570810909) (lf 1810525) (lf 136905708437688)) (node (node (lf 1335331) (lf 102266795671606) (lf 1335331) (lf 1335331)) (lf 1613893) (lf 122610245099679) (lf 9445881518900173848766))) (node (node (node (lf 581639) (lf 3440955) (lf 581639) (lf 581639)) (lf 12684992677) (lf 14027448519) (lf 68727060930637)) (node (node (lf 86321931657363) (lf 3408255) (lf 86321931657363) (lf 86321931657363)) (lf 1107989974287310998) (lf 1108007568553951430) (lf 1153054011731607728)) (node (node (lf 1286173) (lf 12214255633) (lf 1286173) (lf 1286173)) (lf 69823216705583) (lf 123709890978005) (lf 16980599003)) (node (node (lf 11611185315) (lf 128655343566906) (lf 11611185315) (lf 11611185315)) (lf 118211393167559) (lf 141302345490653) (lf 17248952545))) (node (node (node (lf 1417373) (lf 3424599) (lf 1417373) (lf 1417373)) (lf 11745452199) (lf 101553310987325458780586000) (lf 139104396091565)) (node (node (lf 30238650343447) (lf 13422862408) (lf 30238650343447) (lf 30238650343447)) (lf 12416639129) (lf 6510256201) (lf 16980582645)) (node (node (lf 14832345237) (lf 16107044881) (lf 14832345237) (lf 14832345237)) (lf 140200551866551) (lf 8265136760400524181660) (lf 139105067180253)) (node (node (lf 12282355879) (lf 123159530176596) (lf 12282355879) (lf 12282355879)) (lf 936859236700815496) (lf 15906414757) (lf 3260685))) (node (node (node (lf 1433759) (lf 3359083) (lf 1433759) (lf 1433759)) (lf 16174686381) (lf 5704933443) (lf 17114734831)) (node (node (lf 7896026202252887867526) (lf 1187975) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 94905178115550791936065562) (lf 52232909840411) (lf 7986667575)) (node (node (lf 12819095703) (lf 131951596797976) (lf 12819095703) (lf 12819095703)) (lf 12685025441) (lf 69825364451359) (lf 14093884496544365527102)) (node (node (lf 1400875) (lf 138553095848026) (lf 1400875) (lf 1400875)) (lf 120410416439491) (lf 61030211084387) (lf 3277083)))) (node (node (node (node (lf 1089541) (lf 3375413) (lf 1089541) (lf 1089541)) (lf 4094042157) (lf 15906513101) (lf 131407411765419)) (node (node (lf 14161191059) (lf 3473785) (lf 14161191059) (lf 14161191059)) (lf 1098981675520925844) (lf 121510330671253) (lf 13577312604388730732592)) (node (node (lf 102815008792731) (lf 16107044871) (lf 102815008792731) (lf 102815008792731)) (lf 16980091067) (lf 53332555816989) (lf 8523849851)) (node (node (lf 2886000675) (lf 119858981978166) (lf 2886000675) (lf 2886000675)) (lf 13490495683) (lf 140202699579551) (lf 141304358969585))) (node (node (node (lf 1630343) (lf 3309887) (lf 1630343) (lf 1630343)) (lf 1433647) (lf 14966972619) (lf 16175177963)) (node (node (lf 117110136283283) (lf 3539327) (lf 117110136283283) (lf 117110136283283)) (lf 1515577) (lf 1108007568553853078) (lf 974931)) (node (node (lf 4093911069) (lf 13422362641) (lf 4093911069) (lf 4093911069)) (lf 11732412989545260630046) (lf 121510733455565) (lf 17114816699)) (node (node (lf 1482917) (lf 139650460008506) (lf 1482917) (lf 1482917)) (lf 14430036163) (lf 123709890896033) (lf 3195139))) (node (node (node (lf 253969) (lf 3490139) (lf 253969) (lf 253969)) (lf 16040452263) (lf 132505178595529) (lf 1957999)) (node (node (lf 87421443301523) (lf 14630469637) (lf 87421443301523) (lf 87421443301523)) (lf 12416622745) (lf 5704851481) (lf 2072821)) (node (node (lf 2080595991) (lf 16912449553) (lf 2080595991) (lf 2080595991)) (lf 140200551833759) (lf 1826911) (lf 139104664527069)) (node (node (lf 12416589991) (lf 138552693194836) (lf 12416589991) (lf 12416589991)) (lf 1663051) (lf 16376168612) (lf 3211535))) (node (node (node (lf 139273) (lf 3285391) (lf 139273) (lf 139273)) (lf 3959857203) (lf 6107586579) (lf 140203907735727)) (node (node (lf 1677910037) (lf 12080701492) (lf 1677910037) (lf 1677910037)) (lf 855787295844155546) (lf 104576584816600607743361050) (lf 16712130743)) (node (node (lf 1318945) (lf 100067638165556) (lf 1318945) (lf 1318945)) (lf 855787295642878112) (lf 105785658228184424395685918) (lf 141304358985951)) (node (node (lf 10994736874783114616866) (lf 136354475212896) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 981897982156300482) (lf 59930565173291) (lf 3178789))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3211559) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 102816082649251) (lf 138554169589866) (lf 102816082649251) (lf 102816082649251)) (lf 7315497035) (lf 109412288176133265261609034)) (node (node (lf 1319057) (lf 3457393) (lf 1319057) (lf 1319057)) (lf 3959840787) (lf 14698602707) (lf 140203773485231)) (node (node (lf 6789122479188201341064) (lf 13422878792) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1126004372998013082) (lf 120410684874907) (lf 2023607)) (node (node (lf 123705863954585) (lf 119858847760436) (lf 123705863954585) (lf 123705863954585)) (lf 1153024871049330848) (lf 123710025162959) (lf 140204578693311))) (node (node (node (lf 1122437) (lf 3408183) (lf 1122437) (lf 1122437)) (lf 11879686315) (lf 1695823) (lf 1126030764498567338)) (node (node (lf 29138736029715) (lf 3416479) (lf 29138736029715) (lf 29138736029715)) (lf 93696104730989123407855654) (lf 9003002017000365523092) (lf 132507191877809)) (node (node (lf 102815008776339) (lf 16912539772) (lf 102815008776339) (lf 102815008776339)) (lf 16980091053) (lf 68725718605853) (lf 8523833435)) (node (node (lf 11476967587) (lf 138550679928886) (lf 11476967587) (lf 11476967587)) (lf 14295867589) (lf 9371954918370892693662) (lf 141304224751841))) (node (node (node (lf 368657) (lf 3424585) (lf 368657) (lf 368657)) (lf 4228243499) (lf 8781650092566125297862) (lf 15906726061)) (node (node (lf 6641530511650192507012) (lf 10201636888) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1405189058262908952) (lf 5839167513) (lf 2023669)) (node (node (lf 10537361557) (lf 14362484822) (lf 10537361557) (lf 10537361557)) (lf 17114325179) (lf 123709890928845) (lf 2072701)) (node (node (lf 12282290339) (lf 128656283091016) (lf 12282290339) (lf 12282290339)) (lf 7047094345) (lf 1153045214564941984) (lf 3449251))) (node (node (node (lf 9961593105864873607174) (lf 3342687) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1369121227842879504) (lf 132506252353737) (lf 69826572574767)) (node (node (lf 118209782161559) (lf 16107044869) (lf 118209782161559) (lf 118209782161559)) (lf 2039993) (lf 8120770585) (lf 16443416757)) (node (node (lf 10805829787) (lf 100065759117336) (lf 10805829787) (lf 10805829787)) (lf 12819308721) (lf 69825498701911) (lf 9335178535360133824700)) (node (node (lf 12416491657) (lf 136353804124246) (lf 12416491657) (lf 12416491657)) (lf 12175328513094859710530) (lf 16510730406) (lf 3178773)))) (node (node (node (node (lf 1204359) (lf 3195179) (lf 1204359) (lf 1204359)) (node (lf 837765199746654370) (lf 139654083887216) (lf 837765199746654370) (lf 837765199746654370)) (lf 100344827939109294114947140) (lf 109412288167125515646877738)) (node (node (lf 1543675923) (lf 3424627) (lf 1543675923) (lf 1543675923)) (lf 11363464596172608782372) (lf 14698569875) (lf 1974385)) (node (node (lf 1269787) (lf 14362402902) (lf 1269787) (lf 1269787)) (lf 68723570860077) (lf 9224371956933029609626) (lf 140754200477940)) (node (node (lf 15100813469) (lf 136351522422836) (lf 15100813469) (lf 15100813469)) (lf 13624713411) (lf 140202833862815) (lf 9445881521099734106302))) (node (node (node (lf 73735) (lf 3277113) (lf 73735) (lf 73735)) (lf 11879686309) (lf 7449862223) (lf 62129722712109)) (node (node (lf 46732801155093) (lf 3539325) (lf 46732801155093) (lf 46732801155093)) (lf 105015642742935) (lf 52232641470487) (lf 1153054011731837104)) (node (node (lf 837756402579759250) (lf 10201735192) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638576148527) (lf 68725718556749) (lf 8255135803)) (node (node (lf 1315075282931302404) (lf 117660227125306) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 47834058006599) (lf 6510338081) (lf 17249050849))) (node (node (node (lf 1679505) (lf 3211601) (lf 1679505) (lf 1679505)) (lf 11879702695) (lf 62127843418185) (lf 16175177933)) (node (node (lf 7822230220957885309060) (lf 12214902838) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1515703) (lf 8120885321) (lf 2023635)) (node (node (lf 12684894365) (lf 15033573472) (lf 12684894365) (lf 12684894365)) (lf 17114325167) (lf 139103322218653) (lf 1711436586065559612)) (node (node (lf 1499303) (lf 139651399532616) (lf 1499303) (lf 1499303)) (lf 114912455614601) (lf 7181459523) (lf 3178765))) (node (node (node (lf 1302663) (lf 3514795) (lf 1302663) (lf 1302663)) (lf 16174686383) (lf 1728595) (lf 16175194347)) (node (node (lf 118209782210711) (lf 16912523388) (lf 118209782210711) (lf 118209782210711)) (lf 94905178124558541550665770) (lf 51133398278171) (lf 8121147447)) (node (node (lf 10671579287) (lf 119856968712216) (lf 10671579287) (lf 10671579287)) (lf 17248542897) (lf 69825364451415) (lf 14093884496544902529118)) (node (node (lf 101166211170440) (lf 128657491050586) (lf 101166211170440) (lf 101166211170440)) (lf 120410282221763) (lf 66528037642313) (lf 3227927)))) (node (node (node (node (lf 1597587) (lf 3178801) (lf 1597587) (lf 1597587)) (lf 3288703019) (lf 15906480331) (lf 131407546245291)) (node (node (lf 5570256915) (lf 3408249) (lf 5570256915) (lf 5570256915)) (lf 11363464596172608667668) (lf 6241820693) (lf 13577312605488510992432)) (node (node (lf 10404224882845128286226) (lf 15033491552) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12685107381) (lf 53332555817045) (lf 140754200477880)) (node (node (lf 2617548835) (lf 109963377180726) (lf 2617548835) (lf 2617548835)) (lf 42336097181763) (lf 140202699612367) (lf 9408965512754617893054))) (node (node (node (lf 1122439) (lf 3506491) (lf 1122439) (lf 1122439)) (lf 15906218149) (lf 14966989007) (lf 68727060930605)) (node (node (lf 117108257235091) (lf 3441023) (lf 117108257235091) (lf 117108257235091)) (lf 1107986675685179542) (lf 999917328870719638) (lf 1153054011597390000)) (node (node (lf 2214830107) (lf 12215001142) (lf 2214830107) (lf 2214830107)) (lf 69823216705567) (lf 123709890977997) (lf 16980598971)) (node (node (lf 12148056227) (lf 131953878499386) (lf 12148056227) (lf 12148056227)) (lf 13893181639) (lf 123710025212065) (lf 9482770506747171700960))) (node (node (node (lf 1679517) (lf 3359067) (lf 1679517) (lf 1679517)) (lf 12819226795) (lf 114912858317001) (lf 16980484301)) (node (node (lf 47832447000599) (lf 14227767301) (lf 47832447000599) (lf 47832447000599)) (lf 16711622839) (lf 8120967253) (lf 2040053)) (node (node (lf 14832607389) (lf 16107315312) (lf 14832607389) (lf 14832607389)) (lf 140200551866543) (lf 9298167940976811278492) (lf 141304224719069)) (node (node (lf 11879637157) (lf 128657088397396) (lf 11879637157) (lf 11879637157)) (lf 110514207752328) (lf 16376496324) (lf 3293453))) (node (node (node (lf 1695903) (lf 3391851) (lf 1695903) (lf 1695903)) (lf 16174686381) (lf 5704933395) (lf 16175194319)) (node (node (lf 7896026205551489900678) (lf 10200743943) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 94905178124557991190806554) (lf 104576584825608357357961290) (lf 17114800375)) (node (node (lf 14966579351) (lf 136349643374616) (lf 14966579351) (lf 14966579351)) (lf 17248526513) (lf 69825364418639) (lf 14093884494345342271550)) (node (node (lf 58827831877675) (lf 139652607492186) (lf 58827831877675) (lf 58827831877675)) (lf 129206509461699) (lf 61030211084363) (lf 3522845)))) (node (node (node (node (lf 73733) (lf 3391797) (lf 73733) (lf 73733)) (lf 7315267629) (lf 14832738501) (lf 1126030764565946570)) (node (node (lf 10403111059) (lf 3187075) (lf 10403111059) (lf 10403111059)) (lf 1098979476296204436) (lf 1098999269653364932) (lf 141303419363565)) (node (node (lf 120407194837147) (lf 16107233392) (lf 120407194837147) (lf 120407194837147)) (lf 103916399665309) (lf 51133398294605) (lf 8389615723)) (node (node (lf 6644097059) (lf 123157516910646) (lf 6644097059) (lf 6644097059)) (lf 13758931139) (lf 9371954918371161194702) (lf 17249067257))) (node (node (node (lf 9739988966106397196292) (lf 3350935) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 3288719403) (lf 16040714443) (lf 132507057873101)) (node (node (lf 99516339658901) (lf 1089543) (lf 99516339658901) (lf 99516339658901)) (lf 31339772813337) (lf 9076798001593970114710) (lf 1007715)) (node (node (lf 6241394717) (lf 13422960712) (lf 6241394717) (lf 6241394717)) (lf 11732696719070564040734) (lf 139103053766869) (lf 16846250203)) (node (node (lf 12148121765) (lf 116561655005256) (lf 12148121765) (lf 12148121765)) (lf 14430101703) (lf 141302345474209) (lf 3219847))) (node (node (node (lf 385041) (lf 3277149) (lf 385041) (lf 385041)) (lf 16040583343) (lf 132506252353743) (lf 69826572574827)) (node (node (lf 100615582834835) (lf 14630821978) (lf 100615582834835) (lf 100615582834835)) (lf 16711622837) (lf 8120868889) (lf 16980549845)) (node (node (lf 4228112411) (lf 16912621692) (lf 4228112411) (lf 4228112411)) (lf 9371806279240076607646) (lf 53332690034775) (lf 9445872513900345131228)) (node (node (lf 11879637129) (lf 139652204838996) (lf 11879637129) (lf 11879637129)) (lf 58829979623499) (lf 134156257886372) (lf 3244303))) (node (node (node (lf 270353) (lf 3309935) (lf 270353) (lf 270353)) (lf 3557187603) (lf 14430150867) (lf 17114718443)) (node (node (lf 3825410069) (lf 12214255623) (lf 3825410069) (lf 3825410069)) (lf 1126004373065261226) (lf 104576584825607806998102042) (lf 2089207)) (node (node (lf 10625473221738958618640) (lf 102266661453876) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1153025970829459632) (lf 123710025195735) (lf 141304358887647)) (node (node (lf 102816082665643) (lf 138553498501216) (lf 102816082665643) (lf 102816082665643)) (lf 1053955576194228418) (lf 59930564976683) (lf 3195173))))))
set_option maxRecDepth 524288 in
private def p2368195 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21c28088a30f9622c43b9832d070914060448087169a1d3a16ccb850e120b3403680690b4a140416c4b8f96e6254c5c6c7410da52e2e5c28963059a1ba437586f312b624dc36c8aee97132ae44354b87859a01b4034853f0a9216925c2c2cd08fe013c02585890b261c042ab86df0e621b4a1e9c2cd0116021c042810b021a12cc24e83d296ef1c0416cc47f0da50b3616c82cd16ee253a5b9c72516e52dde4a18b7709aa24fa5bdc0af05250b6616c82cd0b6a2dec4ad86d517071bec3874b81854e2dfe45b8b7d913620a25bdc943059a136c5bcc93f16ef022c04283b907b1289e0738a26963f021c04282bd058a24bc073810a85b30b34027804b0ab615fc2ac42cd92860b344ad84c5128d0b364a38943010a0b3404382d902162de216cc9471286131c175892e859b250c166894f0982251a166c943128e2ddc4a185b5059a251c5bc8087010a012c4628b1f01be0b64066810c963f021c042806911ea03e404c82eb02190b361668087010a01a447a8b1f01ee0b840864b1f85961b9458f42cd928e01a447a809901f22ddc37e82cc96f3131c4974b77898a256a5bac5150b912d26044808505ae2d225b9c65f0edd2dc6247812e96df074c2f64b6d87fe144a546c70115192dae2b3876e96d31cf43c74b6781ae24ba5b2c4530d392d8e229869496c31cdc17f47bd91421ef25afc3b907a9290e521806696bb09ec15442e385c607ca5adc0ad05211f3e3e7804896b3073c59f47bb8f6a255a3dcc7bb0f712b06372893290ff1cfc2438ac08cdb019c33687e310ca21fa5abc5250a4e01225aac1f703f613e427b8111022a0f8c1ef8a3c96a71b3453685e496a312042864b4f8e3a1d3c45187cb116228c25a6c309070d2b8e2328ae296970b3c5a4c1cf03e12a861948aa0968f107420c85d6968b07442f54b43890e11fc2ac4b418cf207442f34b3f859e0aca59ccb39167b153432b875e9673192c59c4b3b831e153c2e34b398ebe1d842a78aa096270efc5894b37883e0ea259acb310cae1964524805b16670ca43b14b318ebe1d841938a48965f1cc439a8a130ac627ca596c16902ea0e0a524c54514912cae1a7867d0f292ca633d845d0d692c9e1728b14964b0edc2f24a6d8cf229b2591c2790d6d2c860618108963f06f414f465582a2108c32a4b1d864a2a5258dc3a3143d2c661c685dc962f06f40f94a1f8dca287a58ac19102152c4e33b85e4962307042f64b0f83a60ada586c1bf0bb12c2e33a85e6961307041534b0786662b62582c1c10bcd2c0e3a58b01952e228a57fc6f915fb1b5c38a48559136215257dc6f90e212be637c871495ef1bec38a483b8c861d9a19ec067067a1f8443e883a95eb06f42ec4aab859e2b72433c2db1555218644f88608fcb0c5c14d47c590ce019c3e287e495e70c341784af18dfa1c42577c2d30e292b462438ad095db09ec1494aeb8c9e016a574ca290e9d2b9e1d285d695cb194c35b4ae38c9e1ada570c6530ca92a263838a88945328a44104adf9452214a56ec34105692b6e0e785e695b3159c378877295af166c56ac6890f192a260e78a888db71dbc54b886884b7096c03d42cd859a1b6c3894ad3914e207a568c57f0971195632a805a94ef1bec53b4acf877212ea3e3c7c711311fc644f87f0959b1dcc217877095970dcc1804ac98cca1dba563c27907092b1632e85e495870e9c02d4ac18b220fe42894aaf8e022aba55fc2e70e212af60d382108573073c15c4abb8e9e225c55cc8a711492ade36c82e70e292ad651c881c9567157425c4ab185920ad2557c47f0b1212e2556c1bd05352aae13c8386955319742f34aa7859e0ac215cc2cf05712a961fd85128f931f244114aa384f207c2550c32700b52a7e36b871090a3229c4284a9d8db62a6e17187149533225454bc8b311612a560de86e505352a4e1ce801a9523226444d8884951f0e942ee4a8d8b2612fa545c51b0e9d2026449880890631f2c4184a8985920ada543c79b0ebd2a16011802105252a0e1d283da9503190c399876094c7298c40f4a7f8e0a29f61dc85ea94f709f4186828e94f318d431b804894ef11fc25c4a758bba1764210865100b529ce2ee85d908420ea23cec4430f3929c6345844300f529be106862694db19dc03d4a6b8df21b4a534c6eb0ee121d645988748f3b097c03d43f58dee1e743c643eb824a04b409583f500360804103805b07d601ea1fac12502560fbc1fa805b03fe01ea533c79b0f2129961ac835700f5298e453889694c325c40578988945b28b40034a5f823a0c0252ec1ad0bbd296e1a3879694b302941494a57860205e42864a55825a1432529c0d7055129463b18a4f8d8e1e32526c6ff0da5292e247848d003529262a1805a948f18843138239082e016a522c6870d0a01ea521c7dd148301243dfc7bf0fa11ee63dc8006947f0fec3124a3d800e01243dc889f0f9d28ee44a8a3991662092325c65900b51926325864900b528de1fc85970a1128d636f876694670c5c1804a318de60ccc3b84a2f877212d2516c0670f7a22843ee4a2b8fba019a514c7c71151289e16a810a944b1224245801a944707242f54a21839e17aa50fc1bd0bb9287650b849f074a286e50d89e309c2270250dc4cb099e271250cc997099e266a50bca171432274426589d49433135c26289e2942f276c4f384c113f9) (ReplayFast.packedGroup 6 0xb04386827b112e225445388b3103e209415581c103e207bc1bd81ad14b2043260ac6fb15f9304618483771821304e0de86e50fc9304614781ad03d52ebe0b48379175d303e2c9879696b31c1c5ac4c0d82ce05140c94b1580822c52605c9db13a2285c269896b181301045934a9383662a4a603c31706360332602c78f0f2211140bb807a980711e44e94c018f6a119c35a4bff87da0fdc02d801b06362ff6090830097f71a5c5fcc74d17ef2ae44414bf58746175a523c30705fe05245234bf3857a0b044c1831706f92bae3288aea97e31cfc3104bef839e0aca5f6c28106660bc25f5c6ed0dde266a5f4c1d305752f9e1db85ea97cb1c1c56d4b97972e28c25f1c3c1086a110c3584be186020bf43a0825904212f7e2a9855100b52f762a6854f00b52f6e1a580e305692f6639d874313792f5e4fb873d136129ce5398bd5805a17725e9c02b036628925e8c41d08d12f3e44686c4979b06cc2ec425b8076096a5e5c67d06ae1e3a5e4c26f0cfa1ad25e3c029005a12925e2c27d04f626525e1c47f0945299603d8a650b3a1e423edc89f0fb52f061c783fe977b00a401684a6977709f41474bad8216043404c80f896d709ec5294aef8e3a2daa54dc71d0e951c3e577894f09361d5c387895f0a7e2a6a387c70f0dae2bbc24d873f0df2012c02787470ab612043694aef859a2eb2429c89b10a52b0633f878c8e1f1be4560870f0f622bba387c2cd0116021c025804f0b961c3c36c855a95df254c56087570936145457789430a6a1e7c4a7895f12ae18ac38f89630de2159c5818b7295df2b04027804b09221ecc2ad4ac18eae126c29c853f129e2a6e26089428eaf1d5c4ad8a9b0daa126c39a89470df62e1254dc51509361d5c4ad895f158224dc4a386fb090e2bbc36c8a9b12661b4c39f874312a624ec5dd873b12c52eee1868b4f0cbe255c5d5c7b1162d2a6e577875712b61b644a386fb15352bbe166875712b6022c043804b009e2eac2ad4ac18eae256c1668bad128e1d5c4ad804b009e156c36c86fb15dd211e44d88468eaf251c3ab849b059a2eec56082cd0116021c025804f0b96156a560cac112ae012c0278bbd09360b345ddc5351776253a5dfc6e30da52ef63da855a8eaf251c38287568ebb19745884757928e2b044ab849b0e6a121c04580890da61d5c3ae86b6977713843e5893e976b1c143694bb18e4a1dc25c2c4870da52b0656082cd0936121c38484b901ce24bc25a83b909ce24fa5b3c1b303552b065c2895f16ce126c24382cd0a2a24dc3778bb50e0a12d41dc893f15821c3426d8b9312852b062438705096a0ef449b8897112a229c45988a5104a14044a9873f15820b045dc8932958314044a9870501a224dc37788c511ea2b044b1871d0e9e0c245dc8933171609ec49d82a9065a0bfc5d8820d01c2006a5dcc6e50da52b06377867f0f2e0cb4154827b158229325dbc2e506f92ed624d8487059a2ece38284b8976301a447a8baf81e22e9e04f8300970b126c29c894f0a7e135c4a14b678bde2de23e5c7050f952c7e54c876e962f1be438747bb8392179a24dc49b0096013c2ab8559170a2e9c1668515175a256c4af87bb162e24ca3ddc47f0e0a022c04385cb0dc62ebc454889b11322c7c5b387ba963f2e4c58f8936975f2e2c49d87b512ae2e342808952962f022404282db162d2eb6045808717571ecc2e54ba9865a0aca5d3c2cd0116021c2e58ba712c61bac5d24ba7859a022c04387a50b952e16166808b010e012c027849b0aae172c5d289470936013c0258b850ab12e963d9895a95071e9c49f449b95061ebc24d893f0096013c3d385548937126c5418ba10f5e253a5d0c4e112b52a0e24d895b059a022c043804b009e172c4a7855517421e9e045808515051d4e444888689371be436e804b009e1c3c3a987590f4e155424d86dd0bad126e24d86d297471bfc3874ba189c224fa5cfc1ad0bb12e7638084b4973711fc25a4b998e021e323efc7330c3d1e563ef80668f271e4c3668794971f0b940834b878e0219d43c64b6d8dfe1e42436c86f10d92d9e3868b850bde251c49f87cb88fe28ba280c71f0c561d2a1e9c017025a2db216cc3a10bad0b361e98b8712b62e6449b879f0dee14044af82d9128e0b3428a8b9b065a0d1c49d872305021f2c5c5874f12660c2416f8b8e8f971b6445187cb104a1c4c37a82bd05d22d9c1544b9b87a62e1c4ad879f0112021c173838497331e7c0448087069a0b4c1c24b8f8112021c1be8781070d2e2e391830d0e9d2e1e16c8947059a2e160458085099e2e6a280c2d9059a01b4034853f0a9216821e9c2d9059a01b403485a70a6a16a216cc2d907a62e2c5c28b8712be258c2ae85150a010b661e982d9126e2e2c5c28b8712be258c166855d0a2a0af45cc895b08fe1c1438e808b01121b8c5ce87cb11621dbc3b9865d066624ec35a8b8f12ad2e7638e808b0112021444a88a30e1a1d2c31486b712ae17bc5cdca83127d2e6637d86d90e1d041603488f5020a02640784ab7915e1f263e4828e87a70b341e9895b0df62ada5cbc695172b22c4459888087a716d44a783d309ca0b9449743d389ca138449783d3127d2e4e0438085057a0b041618933125e030c0864b9196021d3a5a6cb010edd0b6616686e3170a2e1c4af89631716157428a82d90b6a0b3c280c71d0112)) (q (ReplayFast.packedGroup 6 0x1054102805b14b3052c1804a2585ce2bfa0b3c07b02ce0c02452c4eb1216250c39e879f13b617bc37f89bf0f2e179c2f281cd076e01ec443c1730601209623285c88cab1d8432a8762903f18fc320805a89d731844ed8a59137e30742758b59133231844ed86ef14b2242c4a188d9190a275441289d904f20dfc1c283170322260c021827b05821c3444b88a7103e3132412cc8513aa31844ed882509d62d644cc86ef14b226fc4a088d71212250c46c8c1313060b043868897113a226445388891136229440f8887116e30a4627826304e61a6c34b844b0c52289461b89dc944b0b0413d871d14d20ce419d80670fba22843e88a2514f1313e5ac899918c2276c3778c1313060b043868897114e207c13d8c8513aa13ac52c890b128623641c2819100863132614cc8513aa31844ed8a59137e32045ab47db8fb6019a60bc37f05ca3032522c22d042120964ef8c6113b629644df8c1d0e7a13ac5ac899918c2276c3778a591826260c160870d112e227444a88a7111222cc40f8887104a32144ea8c8713a230a4131826d04e6305c39e827b12862364627869b0d2e11243148a4513ba0c745ee8764948b18a4485894311b218ac4eb8c7f031201ec522858d0f2531fe39e838106120c6c147805b035a31fc522858f0f221724363841f0bbd31fe39e8c7e985309ec485894311b20dfc1c2830903220a3c4b58043035a035c61481e8990f1c042c48790990b31844ed8a59190713844df4c7f96d2187c36384130bbd13ae63089db14b226fc2758c7b93b21ed463e4c778a5a0c543a74c758e9a1d2c18a83130a560122124c24b04920a9a639c33b0ad61dca275cc6113b629644df84eb183b0b9463940ad815a0c5414844eb98c2276c52c89bf09d62d5e26789d0944b0c543a7888d82820a42275cc6113b629644df84eb13ba1ebc63e47d798f601ea275c70518fe277c3478c610e8e1edc64085ab0e3a12ac4ed8b5913321bbc52c89bf1216250446b890911b231d4315863713ae304c4c1827b05821c3444b889d1132229c444889b114a207c4468887116e29a43b78339067613ac60e82630d36112c03387dd0fc2228443e87d110c629e42bd831516ae1d3a275c55d0c56275c3a086291216250446b894311b20c2418d83190e9e1f5c147805b0a2a06540cd81ad144a1b142ed84eb082614244e94c7598fe277c3478c610e8e1edc64089db16b226643778a59137e31d41318697110a226c44c870d18c70b046314c758e3a2664377890b18ea31dc60f4c819216250c46c865d0e0a17942f383bf077a07340e4807b0036162c0c4812701d605ea63fcc6113b629644df87a518fb13844ea4c7b98de0c023ebc6370e9e0a3c14881af0282200c3eb8a7898f301243ebc8650fad31d63a089d70c561c744cc86ef18ea31de18483790e9a2fcc45487c70e1931d61be819118e7139c4b54c7182aa171260fc37d0b72063c0c88189175e307c1804c6f824e006a60ec741183a0df42dc8191175e12e2636c71f18d718ac3a64c698a36274a633c6f90e2d3196357841d0d69318e609898298c31be41738a9f18be274452c89bf0f6613244ea40a180360c0405086d297f32fe434a4c5f85ce305262ec7430e82274c4eb85630a36316e5b98b010a011c5e173871698b3063c1c14c578e3a1d3262ac6dd1669314e1dc8c518e0a17923dec7bd000d30366068382989f1974617c6ff16d1296652c82e713b60b944b584d313a21c1452c82e713b62d644cc82db13060af44e8827b121623641dc8c2b0bd6070461747bf84ce01243df88189893082c17f4c318746177259cc6dd16712966624896b1862296426989db0e331b5c38c4c4994b230c42558c4f0d8e1c646244c4f94b230c42558a9f1891115e22b83b707a931361bf81f30612312e0d6828e980f2f743b14b158082301c58a4c498082236450b8c07181530de18e8bdd0e6e1d92603c191021a301c1c04c058e7a301252ccc310956296461b8c0a988f026c0a380cc988b01040834c378df230da621c1a905fd310631485d8987f2e5434b4c3d8082042a61dc7210a361d2a61bca59186212ac57e8c0a94b330c42558b59121629643668c3b04da09cc1bb8c3d186d30ee36686c716b22664609898304f6242c4a188d91876277461c830906360c6402d83a3168e175c2ee86290c8a06b44eb871f0e9a22a444d8821051e0afc4b58c3580820f6a52ccb591332304c4c180d118621bd4255890b187e09b4139837b06ee30f407a8041186a29644ed4c3f96b22664609898304f6034461886f50956242c57e89db05821c3444b8895114e22cc40f8825055607040f88c1100820df40b480f6987b005404f8ba705fa1d041084c3580821c545d686c91869301e04c8c0698771cdc18e8c3986fa2e9c0b480f8986f03e461ac16f060130ce32e879698632d644cc890b11b227441dc87051856304c60a85eb1306276c0e0827b058230be377870d112a22cc41282ab01a212ea616c37f070a0c6c0b6819298571c145118a24985307041554b538e0a0ee41be8c190da22d4c0b684be984f1c141dc804103e607c41ec81a5039a289425d84b501ca10dc03d4c258c52176a611c4610b89308636886cd0971307e56884b9091604c2606cc0d060130765128c1b841a0bfa25bc6cf096d30661808c0d06f9305e13c89d894b3) (ReplayFast.packedGroup 6 0x2a4c5f385dd03920e74050437b91b2250c4858145144a276c3ee816706f609b460989d50d1201ec1808c4702de31146484ab788062adc2ee4a938366075c3eb85ea8fbb27545128c9313b5059e1be81670f6e1b7420186570cb2323402d41678d121a2c0b345c180820432201c5d70bb21f741d181bb00b50516275894311b2051420189bf18ce276c2f789d904f21abc35a8aeb06360e0c0c78a1717a210963828b12880705143488b591332109438d86cd0e861cf44e989df0de629e44ed8403062e260c13d82c118a6179c4e881c10ade1dbc45b889b10520aac0688c0a8807109439b89dd028a2d644cc873d13be1bcc366890b1286170413c826d13b231742f385e513aa07741db8403070129e636686c9157d17060a2837f05ce0b944ed896b18a630a2212c14511b210942e083710e32276c62989d1142e2c5461b45c1884a0c744ee831713062d644cc827b0632250c46c831b00b60c240a2890b185e277c38e8c6713b60b041d18c53142e170436385d70bba18a453c45c18746179c2f281cd03920edc1d9807b003606240938385060e076410886450bb510960a2890b128623642e0826d04e60c0417f8c4b084a084436381c9036617a42ee83b70746229603d811d00b517060a2890b128623641bf82e705ca276c2e0896a828b13ac5ac8999028a09e41bb89d9114a277c3798a93137e17bc4ed87a90f6627744ea8c5d16312a4e0a2827904e62a4c36486cd0e821cdc2f381d70bba176455bc3a30cb52a4e549814504f22364485837704e609b44a1842506020bfc3638705142e1ebc6448211088e06cc6184a9391b2242c5ac8999028a0ddc13c89d9114a277c37989430f521ecc37c89dd13aa317421247dd8bae17641ce81b317fa006a0a2c4eb144a276c0a289bf07d717bc63d43cf857a318a0a2cb59133228944ed8691128623643ee89df028a0c2418b831d06360de418c898313ba2fcc02d827b0e3a0fac4ec83cf0d921d044eb83a30c56177453cc74d035a2ada458c89b10410fae3da8c8a879f276c4ef89dd0e3a09ec18486ef13b21edc23083a3079e275c315874d1152228c44d88b3104222c4147876f035a15742ed84230b890f3e1d18461189e191436385db0bce076c1ed4145944a276c1f587b518722754485894311b2324c17f830106fa32541e78145039a0724358881f14890fae51289db07d60b944b58c83144a276c1f582e512d6236448589430b8310942dfc7051851111e02d865b0242175c54985d8884b179c0e68c8487d728943ee890b12860df41f586cd0e6e179c2f287b7039a0edc201c18900f50fae5128b5913b20df446c890b12860c0417f814514f21ebc2dc85bf0b8206445d7844707d608b432d83a307a20ee460543eb85fe0c045ff805b074610941e8843b07d60ecc2014bff991e06ec6308c84888f0bfc106820b040a1f5c0b38bff088d29e617f894314f2306464a8041039a07240f98c4d8376084243bc8a710ed1f763d18c4d13b11a46275890b1286236432e87dd0d2209e413989d918ce276c2f78c2f137e277c32f89d718960c6c02d83a30c8a175c2ed86c703ae179a625c741148e0834139826d0fae0c0463f85e90c8a077402d8c0d828a0e02348c7dd0cba13ac4a188d9181a0c6c18c805b18ca276434889bf0bde319c4ed469189d61f7432e8c0d0636250c46c831900b631944ec8691062e260c18e89dd16b2266413d830918ce276c16083a3185e277c38e865f0e9a275c45486451136176c4108c4a981b1f741bf82e705ca276c4b58c0d192f139c4df4c0d8fba0dfc172896b05ce276c32e8c0d19071b342f28c81877230a2606c7dd06fe0b9c4ed82e512d6250c6068c811853134c4e847dd9286236461489d904f21ec43da89db13aa1f7418d831900b6320c32e8c8b88c61ac42108a1718eb0ee41e847dd985227643d889db0f6a27542708c8a8fa31c7463b866900ce1f7445087d118ea18cc3188048991730a44ec87b50f6219744df8c8b18731b3461c4c8b937e30a44ec87b513aa1ec44ed82790cba242c4a18c8b19260f3c3588c951886073452282fe992b07c40208c18879f09e422e837d02ce07342f483cf03e1323e0e681ff04c1322e61489d90f62276c3da89d504f21974485894311b2322c40f8c8f19270b94648c4e512d5323e1be8c8d83163062645c6b105fe118c22e82050416016c52f807a98531974275890b12862364614826d04e60ddc45289df0cbe275c3a08b1913b617bc4df8c8998fe191402d8c850d9e0c0417f8121041a186c00d87d7073a0e4a642c5e70bca310c3eb4c7f8e820bfc10687d70bd217940eb8c618d8e176258cc90b11b21be42f385e51886075c36b8b1901411f5e1db83b30fad30a627586910cba2d644cc894311b230a41848317063a0c6c1bc83191306277402d827b189a277c32f871d13ae1d34454889b104231842f78bf3051e26fc0d686450746176a630cc290cba31344ef865f13ae1d0418d894311b20c6402d89db0dae313e322861f0826175a626c4eb0f3e1e944ed85ef0dfe26fc61cc5e50772285a614c65d114a277c32f89d714f232043d989d113b630a41728c3789a625aa614c4eb0cba22944ef865f13ae29e43d989db0bde26fc640874116b2242c61c8c0a94f31d04452868f1286236451287b70dba190c3b382ff0c3e))) (q (q (ReplayFast.packedGroup 6 0x274448584cf09a626fc4b5804117590dae37c816683cf0c7432a838682cf0284485894306860d1403d816703ce09e453686b505f710d42f241e793b2059c050834113320d1c4ef86f31216250c1a1834500f60cb40f382bd05ce0b941b482db13b625ac4c1827b09ca27541b58375113622dc3b882fb11490dd644c837b0e1a116c2f789be86d70dd44ed41e793b2059c050834113320d1c4ef86f31216250c1a1834500f60cb420189db09d627540f38737063a304c4c1827b05820dd429c836a879f0efc2f641e793b602841a08999068e277c379890b12860d0c1a2807b065a277438e844714d222dc44d889918260f3c4c1870d04f617bc0f383b7137d111e050844713b513ae20184ea8a7322dc44d882911320a9c38681c10bde2f9c4df42fb865a242c4a188d90ee22ec439389d713a61a0439b83f90c3e189c537864905f6292c2a2851089d716ac4ed80a1068226641a389df1216250c1a1834500f60cb42758c13079e260c50b827b077e079a275c0a1088f242c4a18343068a0dd403d440382ce2a7a1f5cb950ee10dee41482a901ae27442c385ca86f3062c1c34377888a10dc35a43718d5e10e435b436b94d21ddc5d887270aba275c4e983f90a721d8c365850882cf02841b5816713b60d1c4ef890b12860d0c1a2807b068226641968c13079e260c13d837506e2079a1bacac506e30edc1df8b57137d079e37985e50bd61a040e089d7054e2dfc5d841e18d02187a0b3c0a106d62bf207ac04107b1028627580a1137e03d413c89d90bde051651289da81eb02844df80f50df21c145ab89da81eb02844df816713b630740a280a1137e13ac0b389db0bde27644a1890b14da03d446c8385031205b40b48185142e010c0f98bd30971059e38b80f5814226fc27580f507d6276a07ac2e715f902860a2894311b2028418d831900b6078407a86c70df21c142f08a1708c20e8c1ea81e50bb903d605081e106ea0dc41368279062e260c18e89dd16b2266413d83191286236418d805b0612059c0a28691153e0e8c4ed80f50582277c0f3844307721a3450b864508c2176c41081ad0f91079e1d185eb03be075c1bb41e3911221e20f0c16718ce028418c894311b20c6c02d81450746078c0f086c70bc217745a381e707a90786172896b13b632041d185eb03b207841bbc5db083a0f520f1c16718ce0e141bb8a170e0a078a1bbc0a116b20c644a188d90636016c0b38b150312118463a837a83c7059c1c28c6701420c6c485894311b2285c1dc8c271856064c6168169097d03d60b381451216250c39e86890d161bfc6028a65181502860b381451216250c46c87d7014209e4136827303ba078c1bb837908061b1c3668c0701e9100e5f3868d0e820c0430b82fe86f323644a1890b028a059c3eb80a106ee319c4ed827903c60774139826d16b2266437789d506f21b1c366840301ea0c0432b876318aa052c2aa437997ce0de434687370dba190c3b0437784da1cf434486ff00f6221c3c840a19286059c63387d7028a242c1c1882313b2111c1bb87dd0d9a0282452c71d13b91f764a1890b028a059c1c1837718ce2d643eb882313b2111c05086d10e821f721bbc68b06ed208e485894311b229b4596816d18161c141dc8c2b097d111e4ea81670706250c63389db16b226643778c17088e1cf44ee8c5d13bd1f5e4a18167121623641bf838104da09cc3eb818f0312016c03d83a308c20edc1e847d79286242c0a2816707020dfc136837716b2266463389db04f209cc37789d5088e0de43828a16888f250c46c87370dba1d843b18c550cae05442aa437993be2764485894311b2277462e87d686ef1cf434486ff00f605b43c84167828a2d644cc894311b2059c18b831d06360de418c83771306016c51289db17e60e8c41184470d4a1a7c2eb85db142e1b1c1dc85eb03b60f52411c1670636250c46c831900b61a440a2830906e60ddc18e89dd144a2d644cc89db06f22fcc1d18317130609ec3d2846113be208442088231822178c1e848218e3a1bbc45788bd0e9e1dbc28a85b98aba1712223c9d904f627741b98309121623643db867f0efe275c38f862b0e9a22a444d88211822178c50b8c2b1739059e51289db02ce1ed44ea8c931286242c0a28a6d04f20df40c2816916a6285a0b3ca25028a2d64485894311b2059c36486d10d9a1d043bd87370f6e1f742dc826d04e61a3422d83b717ce07240ef8be107aa0e8c22347dd85ca1f743468077076e111425a837a8fbb0b9403a825d14fa0dea2dcca2502ce1cdc0a2877b0f6e1b343688b5906fa16e40c48191145e0dee4858a1c82cf28940a2890b128623640b387a50f5e02841bd826d04e61f5c363840301ea0bfc45281b314891f5e549830105fe185c346821103922f9a30bc6170d0208342ed807b073a31ba07ac403114a2ada050cb5912160b94050870518162e9c07a40a1828a242c4a188d90fba0284365830105fe1f5c346845b076e2f9c0f083d8943b03dc60547d7828a242c4a188d90d02083403d87d702e605bc25f8c0a81431f7420188a50d1a2f9c0e481d901420e742ee48a58c8e185c3228681114a0c0a3eec25905fd0dee5128b5912160df40c88baf18161c1460f4167944a276c0a2890b128623643ee816704da0dec3db86dd0806190c3ac868d157e1b3c3828a1c957f) (ReplayFast.packedGroup 6 0x222a62ec6d10945313e23f8bd898971a6c184826306f9311e29683110e9d30e61878c318c6e1d32617c3a5185b1b8c2eb4b89971216ca615c5cf0f8130a623f849e97c7023c06d483b8e6620ea0d0c1a117c528a65148b8a984f28a41484c1f874a129260ec43b07fd1fe63fc8508983318f42eb4c17891e1b4a608c51d1821304e227862d0d29304608884f88ff305cc288417f82fe1f543fc4c0b828e026c0634c078f5a268a185c27d061520ee36e883a86170c2c4464b5b84fa0c2c5ad4c05861e1d3410d82ee97ff0cdc19a8a2a95df0a045774bfd882211a25f9c933001e004c008884a97df132c4f54be98a5231a242fc51b0ac62e2c5808772812b057404a81188a6714cc3e1885e97cf004442e4af190660bc215ac70905690b4e16986d915e12f8e2fe81fc97c30e942ed4b2b8e122caa5edc9db09021b8c2514bd98dc60e9424f4bd78742127a5eac98b0cbe26325e9c7350ec61d8432c8a4888ef27ec32f89f888eb11d423b87bc97a306a41074bcf904e22d41548773166703445594b31966619245984bc188e227aa0e9c1d3077e2e9a3f7c2a904921fbc06d4b1f8e122c7a598c73516612cce39a854516651c4e46d88c705d21bec3894baf88ea173c3f14bad84fa0c2c058829082db05b41c14ba78026003c01d44078c12101c3084b7f812204625abc63d0bb12d56324876096a710f41b54b3b8cde179259cc65f0bc12a0636e8a80966f039c0844b2f88fa1f02525c6df14952cae23f8b1f81ce12e258cc5cf08f6210258acb1f0e192c4e5a38468856b039c15a4b07906a216c50e82ee95df0ccc1544ac5916a1dba55fc44307812ade37c85e4953f120c1d08392952710d42344a7d866e0cd45214a71822a28f2532c6d914c9292e3998a4b0aa615443248a6f95421d824a5c94b0026003c008884294db09f44204a6585d21c4a43ac81510ea28743044a518e521cbc4fb4a4b8e661d7c3b183290c911fbe3f78794948f210445a4a4582fe1f0c3fc4a3f8e521c9c4d84a37965e27f2495c281054d249e4fe851b13e5248e2cd859d0025247e21b844107b1246e10688bc922f1b9c06283230539244e03680690b49243e12c825d0355242e0e885ec903f207c30f490780f210f4313888f041d2406391871f136923f602980510aae2ef247cc7210e3e27ba47ac5a313462dcc4d048ef80562f522d1c6f306661dca2cfc5a300ee167a474c7230e3a26f246fc4830da5228645088df09c2139c4b848df938a13944b448a193fa25dc27189ca9137228444d48c582ee03e206bc96f01ae2672450c8a113c6134c4b848c1894a055424f48b381da0ad2453c7210e4626c2113c2270c41228626584e512d9219643284cb1111227e421851b10c9226e4fe89e7099a25da449c03d007617b2448c3fb0725223e30f822d0c4d079e3d681e685b31b8c16c488b8f5e2ce21e9c74307a5006e474801a9113236c444487d91b221f2438c8cf10e121be477886e90cb238c432485d91da217242cc8f310b1215e4728856909b2354426484b9196212a422c8c71089210e46f8842907f1c1c5f4407d8df2288a03dc8c500f5010e462883e806f009c01b402f804e010a00fc07d005e007a03dc8c100f5004e009807a8023004403d400f801e01ea00dc91f00352226487801a90fb242c00d48719202006a437c9270035219648b801a90bb248c00d48599256006a42bc91b00352136483801a909723f400d484591f2006a421c913003520fe47a801a80e301c400d406f80de006a01ec03d003500ee01d801a806f00dc00d407380e6006a01cc0390035012641f804880cf2194033400790ca001a3eac87d0fa91f0e43e87c28f83224c3e0482d912620b2400c89310011fbe44987ee8fd3224c3f4480f9142203a3ffc8a10ffd203644f880c900b227c40247e391361f8a3ecc89b0fb121064538bce9073229c42c4833914e20ca3f0c8b30fc120564598856828721040a147fb908220e2218c86f08611fde437885c881f2224207438b91120e2a112c8890449068e44481a28d8b224436247e3911e1b123f0c88b0d89174e43885d288632134218440f9096103a1c5c84507151f66421838a844b205411241a38ff6068a0a1c7f70285019e3f180668fab1f8403340498fb201223e9c7d300911f0e3ea8048800f1f0c00347c18f82001a518c74114dd28763968b5483cf1cdc0f348bd8e82291a32ac0870ca9229601e8be287a7123c1e948998e820bfa43cc6f318e520a63788aee90471ca458348218dd61c323eec73114a11f5e3838bee8f930b445ed479d8f462caa348c7af1675185e01e8a7081b700c406d4269810209a20bfc07f02fd02ce01080b28bc31ca451842678102099a0d7c023035d070e01981c288ab020c22a403f8e7e28da00fc01f007d16fe38e8a688a730b6c60944eb81162f42236c6d9178511ae0168b36878300f41e04469811611a2223c08b08d9100e045846a818f00a406340cb8052032a064c0290191033601480cc808700dc0214193810e064a1d4c03d0f3903c601c80f081e700e407940f7807203da07cc03901f10dee01683a8819f00a406743758e7e28fa1b5c4131781059e5ec8bd681430dac4ed816701420b942df896a81430dac4ed816701420d041a2870513a20dec4ea89d109a60dd40c8896a86f70dac26589da86eb)) (q (ReplayFast.packedGroup 6 0x1d3a0aec801035d023e39b876680a7197c5d8402d8ee62b343e240298e6e1d8a004c00911da1b5c477401d8f621c6200dcc270e99002600e80290056002446583170531003633487da80171bcc19d82a902c61dca004c00d00160024047801b00a6006c047802d11aa0034005800902ba139c42242df862630c203dc6f306760354154402d801a002c004807b02ba21140168027001a002c00483d709a60ee4444415d85ca0d8203dc00d00160024029c8e3113e14a466e80528037023c03d88f3119e00b4013800d00160024015801b04f2057447182df109a119c0f68c010bc60f520aec01b09ca0574463401b8e3a0b04016800d00160024015801b092e23542f78821112e2ae4612874a892f00340058009005a009c01585dd0dc623642628cc485bf00b4006800b001200ac26d887d0dc61772028c481094d0076006800b00120074028415d85ca3302047c00900160034028c86f0dba23ba00ec8d300a2233c03d801d011e232a07ec52f0e95023e014802b0dca0b6c14f401d91e61ca419982810de6230c45f800d00160074004830d05be0dcc42e808f052220744588a97147220c445485bf0b462b34154824905e230145c5874d02c61f6c206813b0f9d023e186872906660a0437988c3117e125c5c58b4f1152228c5be8a9710620aa42d18acd05e2023c07e815d095a1fba24bc02d0052003400580090a2a125c43e8ca30d961282388c2a9156a0a421b9c7b318cd0d860148027194d0b7e0148027057a0afc65388c680a301ec47988d30e52233c19986f3001a002c00488e305be212c42f884300a2014c5c588a3152e2b64444848716be23b41738af680a7003400580090a522ef4240887c80a30024006800b0666238c379872910be210c186874700a22e2c2948cdc80a31b2c36486c711c61ca419982810de60144006800b00a600244518ab9152e20c456c85a305e222242ae810f0a1a156c36c88c5179d0b7e37282de85330b6c14c42df80520034005800900560b7c14f885d05ba1394422407b919e00a4006800b001200ac1b988e510ca21bc389832d0f021e1c1a3834f06a21e2403d858d11fa1c44465829f06c20a82388c009001a002c2cb88430b36236c23c86f50b1a227c22088d30e461574388830d149a241c42b4a4d8502230c45f801d160e2df458882a691fb23f436b88ec8e270024005800d06e623bc36386c90e261e3a47ec8e30dc6135c46c48c585822172432c6dd06e623945c78009118a1e6c398800d001623f442e8a4d0d9e1e3c1a7835100f6163443248fd971e236c3cd873100a2014c37b878f069e0d4403d85970b1a238c26688c714ca23f42aa83650ec52e3e3cd87310e0232fa526c731149923961b988e496db1b3c368878c8e230af416088ed0dee1c425afc00d0016002426b8cd491cb23bc0058009001a1b1c364878d0e271e943cf88e310ba135c66e437399a60d4438988e516da0034005800919b2217443288cb06a21c042ce87910dca00a4015829f06e60a82472c8cf001a002c0048cd30e26336442e86ef06a201dc02982c1171e22243808cb10b3a1e443cd87a310de006c2238b5f0e1a225c55c867f001a002c029800911ca0ffc280889f090e33425afc02d004e003400580090bde2d7a5c7ccd30e262e3c4774b6d8f4a163c5b64b8f8d8e0034005800919b221741a88029004e336c463818519ae1e440bb8b8e99af12ac006800b0012335a66ec6e310f9336e006800b00123364269885c99b30d4437b879f0f22163c2ce88e311b62f1c36c84c111b12f1e3cf8b1691fb00a401382e9020d1c4e36486d10e621dec39d8bc711c623f446c8cd90956135c47684d90e250b7e014802b05bd336646c88e30982236a5e3c73b00a21e0c3bd87310da21b2466980530312171c5e3855896bf2d7c4264cd78f4a2192669c68b19a533565e3887c99a71a2403d42df85be0a7a668c00d0016002428a8509113d333e0e6826184da0982666c1cb06920ac2665c339049229a2664c20b0c412ef6006800b001214542948bbd10f9331e0c883849983009c0158cc0998b22241dc83d6998705e40b98302998309e40f94cbf8f1e16742cd834f00f5294e37a8a52997b1f844514cbb887a144265cc6470c8a016a115c30104560c1a65bc69515221c3257ac6e515e932d60de86470c8a0a6c14f815300b510b636586c90a1a144c0ab841500b500d601a8a41085932ce380859b0d121e5a658c7a5190d32be0b780f0885b10b4656c1651455029e053827f05212b0e25184a502ae2b0a655c04107ad32a600880130071329e0c8810c994b19bc2f34ca3805200b42544ca189ce13444f34c9f874e175a64ec4650b99326e23984f8993302640634c9584ee1aca531ca630521324e0cc821903f9066e0cd81ae990b1b8c6424b3783222cda647c5250a4e29f2646c8a3102a13da645c7fb115d2cde1688b36991306442e34c85890214d425147c58f8a15ea641c39108760f02640c54f0ec531fe2e385cd086e100a63dc58b0b0e2e9a63ac729066a31ce33387708c97195c3254c55950227bc4728c5498cb0bdc30284fe95031b745408643005600b42ef42cd98ca021c04582cd0b9931be36f8549178531a61d38402944f06445134c65810e022c2e54b558e662d52631c6c70d9612d262ac73518a92a063998a810652) (ReplayFast.packedGroup 6 0x1cac58c47898e4633023bfc70115ad1c5e33c8b308e2b1bc43c4470f810622fa37dc705159d168e39485a28cd31c24459446d8e522fb212dc73d17950686384866881170b3c666408984360682043c25517a101f60d388ca80db027c657406b964a01a6021800f00260044449404f8086096a026c011145100a618e80288087010c512895a8087010c49f8a830f4e250a025c3331255010e1e1806b009a01b402787150dae1c5c49b8043125e1dfc32d868d0f522e0c1e08ab680871c54045808900861ec435b40438e2a1c3c4ab804312a601a44af87a914f2012a034c62b00f9010e37d804f078624dc1bd87150dae1be42ec80690085012e3d4877c80871be4387804b008606dc49d846d12263052034c087129e1c5c37d804f078624dc1bd87150dae1c3c034806d090a1b4c39f85a514ee32a249bc087129e1bec1d084d512851c5e38a86f70f3e1c5a37dc087129e1bec36b8ba08df71bec38accbf12b51bee49b89470df6175c497877f0bba01ac0368bc70d1a179c0ec8714927701b400c81a5078217aa49bc0870992253a3bfc6290c861dfa499c70306aa0aca063c015018d24be314864d0eff01f44af477d8dba1d7a14fc6eb0ad22b22042c731150d01f603e877d010a256a03ec77d12b601f44a18087129e136414f892e8efb01f454189428eaf1c8c186801a85c702bc15f8290853f0bac658408581120214171410581860b8414f407d8f4e041400b83a1090601f4043894f174224fa03ec70f16a201f2082c1050dfe1e9c49f86e30e8e01ac034804d00da013c3bf81cf126e1d5c4a383c10dea179433f86750cb62bd45f9877d178e256a3bec67512ae17bc1608ae68eaf1e9c082893b00861bfc49986e309561d5c3be8a9d12b51df653b8b830efa1b4a3bfc93b00861bfc49f86e3010e253c03685e70bd60f042558757174229dc3bf8b829277022404281b3177924ce036848508fe010c1e08a22820b1e9c082847f18cd04164b1871d01120214082893b153a256c5a48937184a168c45a8ab9198224cc171c1bd05c53306186874c953b1e9c65f893e820b021c4a787a7127e0414654407d8dc601b43878a9d094e0e8402183c100f92a7637186f900962be454e891385d6031a082c7a7127e1b8c04384ab0e0a1d5c3698743122632fc4ad8b49020932fe04384e1129d29de236809914ed32a6264894698cf021c4a78947099224fa627c6ff0e7a1b4a612c70f010e253c2ae8567128e04162368c15020a29da573c6e3010e253c026804f0cba19fc33a865b12ae2b9c6128cb6955307045544c31841a1882546c48715192e960e382b2972700540664b7984f60aaa585c34d167d289e37f8b0a89372e443b842cd8a522a6a043c2cd174a021c24d808b16f2250c513893f0b8a01a40368ca91862313c2d44a27859a126c5bc894318ce257c0458087010a1e943d987b512c6256c4ab871d0dd617bc27384cf0b8a24bc4a3855d144e11fc49b8b931042225454b8b730e0a168c4a9893b19771d045df4cb98a4e1494520449b96f2250c29a849a96f30b343d9895b15072a0c26d8b79128d32d6298874e9963021c042804b021a042c04c80cc995b1d041804ca98f4a0b32653c703069a1e42651c667067216fa63dc48f025a1d0c2864c678f5e0b323b4c3fb0a110e6e1cd840e8ecb1da436487649863022c04385c50afe2a0c4a34c2588a624fa5efc12d06092f760968510948f11e45238788950713142678a8312852f4e086810b013203e25dec1c903d90e7e322839f0c3e110c1c94abd86820b2402a8bbd028e053451982fd06fa1b243a0824d157a0a6a5dec2c90dca0a725d3c2790d5d215e37f873910ad2e3e3a0820d0c492da6372829f053617642ee8153084208e402d4b5f848631ca5aac74b0e9e18d418887ce96a311fc36c849e966b108c0ab805a965f11ec5974b31839a179a591c3510f212c763cd87310d162c461a7878e90eb1cac43a4871926e0044007801310e12c1e3d68b2295ef030c373829c95d7119c3da85cc8c73012443d86388ebb0ccc2f0875d054d10b62408cbb16a1032e36782b3056e05d4079409d813a032a004c00908592b860048c7a95870024654464b8012192a55ac00919712a860048b54949700245254a75801232d2537c00914dd29960048ac2949b00245e94a4980122cc20e9c00903a528a60048ba69237002448d4071801201c240fc009103d01be004806e8073002401c4073801201ca01dc009007500f6004803c8cab002432a41e78012079a483c00917bd23f60048aea91e700245ee48bd801222f2477c00915c123b60048b349117002444548e580122a82471c0091491236e0048a7480b7002402d46498012192246cc309052923560ab814b0605234e393856f0edd233e20983fc9127002444948cb8452083a462c2db1639230e39888c486d31b8419283691185231e16d837e918b1cdc1af419382a2064a461c14d053922fe2148cac833b06740e1489f859e0d043eb42d38f660b4a437ca2914f521963a086831991215e33f878e909715bc5b948458d421722421c0ef05751fbe22f86ac8f8b0d545b447898e4e15bc3b947818d921e42015c34d0fad009e28484450c3d00260158009004e0b3c0e781ee8e270b440738adc8cd3039c568449785a206441be4361831217120b1c5210e42)))) (q (q (q (ReplayFast.packedGroup 6 0xcbc1988a2a853306f414c488b8f5e32044454871802234c23cec7b519391e5e20c841f0b991bbe1368349070910b629f84810dc629343be86430c9605240a9842d0a220dac25346e99a6a1bbc374429d80b60c8414e46eb88ce172a374ca710dd62fac4d48d4719f226643e5899709c229c45f586eb1352351c67c89990f3a1ba403b87cb133e2abc0b487a519c11bb633f87968dd32fac53886eb1352351c67c89990dda2cd43748871077e351425f4d478b3616744384cf997d633e41dc84db132d33e637589a917d61ba425a84b70912122c01c8d4701ca345467c4d4789be259a6a2cd150bc9350e0d98a72995f2e7425c83bf01ca28a2538c6ef1a6a1bac4d486e9107b1a2c598433f80ce20f419f47978e721e5a421c11114e11e763778d3517d61ba437589a91086349c3ce8351084a21c2421c6ef1a6a2fac37589a90dd216742cd871710e120fe2ce859b0099074e3c98caf057620fc0e941d583aa0aec42184b31215341e186878919160bc2042cd0701090d7616a835d1a83038c1584d3b877a00f2657c0ef1a29210e42182bb195e345469d80389a7f137c26d896890870d744214d3d927e17aa695c3bf06960d246954d3b877a17b269cc587080534de1a083009a6b0b3c5acc1cf128f251c5ac4d3384a21aca698c00f00262162697c44502f2097c0084d2d8696013c164834914520ada695c0111a4534a634186811451248e40087d2907f1674077835d00ea20fc2f18923097e122c0374d278cea1e8c3c94d2585961f5a691c3bd077e3486007803c9113004c00780111111074e0ea81d3097d303e39d8c0e819334840aa8cd1019134860a680c91a3f016c68ec3a7093d053602b814d0806171268dc5e703aa01aa68cc2cb16d1345e66884a29a2b1a243458a289247248c24484be9a270ed425b4d1186aa1cf43cb4cb18b0a32c2602c26f0d610b9e37182e6848b065c12282191809343e172819102111b6e36d85b2801b19ac00644bd86a21e3a14ec0bf053912de25b84bc8647148427e432186460c8402d4c05838630140d74d0d8da2189c44780869a171cb439589b08197032c0e3803a9617073c3838b0a947b061c1ae80e302f50bce17b82f3050a0a1c188830f147932e63658483090a0e9467a8888957f179c55f85ea991f1bac3978897112a2ae454b8c751972323c3328573126d323e19b88bf0e5e323c3ed8b549973225454b8c75112e2ae445f872f0ee62b342ba87db145632e45aa4d0984120042683c7631a0b0ca43254d03839206aa680c90f0bcd33fe345878e99fb06d42ec4cfb86360c6402d4a4387be290a67cc1c90bd92cd623f86cf166a17ac24185e708860f04242888919ef1b2c1d28cf58366177259ac47f090a120c0e48888951713a44538a8a8087010c59a400980860022570c04315c1192e021864a98ab010c62a4ab580862ad2550c0431541292e0218a4a9503010c5404a75808629d2537c04314dd29960218a64949b010c5264a49808629220e9c04303a5246e021891a903f010c40f401180860042007c043001d004e02180129247010c49141e78086079a483c043120d23f602188fc91e7010c47948bd808622f2477c04311dd23b602188ec9117010c44548e580862392471c04311c5185e021861691b7010c46d402f808600ba1d4c0430751016e021805a8c93010c3244cf38dba1b5c5084cf18dae1b944c74cef8086150429e805a99db11fc2524ceb8e621cd44fb42a1846e0a825f3c04300262f9a674c73f0c3d339e0218ce70b3a166c0074ce7808616742cd801112462172672c043120e196a5b4c043037a2da2671c6cf05cd33862e385cb0836100a66fc48b01e1337602186490c41211634f8844928f010c38382b70bd6251c2f34cdb97ee1a5266cc43f090e144c546850919af052c53b4cd599a612e423f848b0191334e04c80f0910f05e44434cd18086151c2a5805a999b332450a872113ed332638e872713e9331612b820e85cf010c1d28bd90bae17744608423046e016a00ec2e70039330621d839107f932fe00c83f7042132c602183f300b614ec08f850c995f03b415d4ca98366243a633c07500f20f0400b80f298c71a2c3cb4a7782de29da623c4db130530e62908a9a984b08143104c15858625f2608c7b5174d301640287fc97e706442e54bed86a20d3c5f94be984ee0e1a5e8c1790b912f2e02186af0d5a09dc23288f311ca1d92075c0eb00dd2f1e0ba80a2977b10cc5fe4ba1916a17825c1c33305020ab25b5c0dd00dd2d3638e8a9b0de62d325a8c1cb167d2d260e481ee964b07542f34b1990822b9e45a87788cdb05e436385e70bca1104027442b952e20543b9876f09ee092c215866c95af0a045434acf92fe0a044be4ac3882a0ffa54ec3b918c52a1e65e874a9507144c284814b025d29e602a855a94ef027c0974a298086003c561496397d2275429089ec92bf039425c495b83960aca4abc043041622f24a7c35b129d254e2cd86850f19253e343878e928f05d41d44943808207ca49fc25d009924ee07784b8809b010c026475d85021d72497c2bf125d232e37188ca91eb010c0a3805a8ebb1bcc3ae485f8e4630121f4c72310bd0e7e39488f482ff0fa41cf407f80fe05fa49bc6eb0edd24be37a8b6a92271c8c62348cb8c9e327a45fc723187122ce3978c108f4f) (ReplayFast.packedGroup 6 0x222e36e888a945f1c145174c9d8e863272377c2cf0ddd33962118ce492a71ce44a94c638dfe318a671c6c719c533763998cdc95df1bcc5774c558f5e3152386c6e90e191ea639a87a898371d0460d4dab8e8236aa4b6c70b12d9386e3838a20885b1cd42164cbf80f232fa58ec6ff16392a063d78a80919f0e3c46740438472010a65ec27d0a521c8c65e8b8a92870b944a14e198c861b742ec4ce98c7a33a270bc09103f9385635b837108d1384e20f85d695fb364403e862485d70bac57e4cdb99b61d2a01dc1a5007536166c289ac9c2308bc11a83829c1f13144ec4cd78a12335c2894e0d837608ea388c0d901561c42524c73b1491382e1a7835117cd293e0a4805a94931e6c5278a489c13110c21f839300e5381e3d28ca696471e945914e05956a185429d811f028d336639d844319b1380e1fc888e9c0305ac0ba810a9bff09cc1be4d078e46341a287c0570846143a6fec34f0f25293639d835900de123c5264dd1882a144a607c7231ba12dc63808c0e8e5b1cb45b84dfb93ba13144f44d118e0634426fcc18f0b9137de1728384929f1c0c4a74db787f636da448c48d11212f7e070803886eb08145ef837510b1014609780509beb139426f89d49be72624272896497bf08145ef4a6d8e5229b2065c487019537c64ff84e512f1032e246848f01952d761608b5c9bdf08340d54d9b812602ca0b6c17902d9095e12b830096e309f43f0450f8a122dc42874ba599f60d0c1c146698e120b3c5d286691b350ad66aa82b51141376e67d8dda9b471d2c3c48da29bdb1ed443341b18362080c11d4deb85ca06441c34de987f6223a6f3c3f3171d37961f9815500b52f1e5268bc7001d378e36f8c289bc31cfc5c78c1b1bbf0fcc67d4ddd86860d145f347138e121c4a6edc73f06020bfc0928d3f840a016a65ac31519691bae3da81910dd51eae3d58764992f34fc64b896a9bb3369c4fe4dd78a6214bc3e740df81be00e252ecad315721e2453d862914b937564c082c1132d374e4c182c113313746186827d05dd2d3e1868b4e9a6f33ec69b4dcf863208b417f46b38cf61aca581cb030ee13706246850d0a1204941f7805a949b04b4526822b0602144c6778d7902ae10542ad400984560024180429d85ba0a725f3c00f17cd21360088013001e2224267884c9a9b19cc1058bf0989335346244d798a6e35e2674c3f90ce233a26dcc3431b8129e602c8a7898fb31f426b8db89b9b1234009812b0a251f263c886c70ec10ac63e482b09b9716f41c14dc9938e13844fc4dc799f60c0a3d4c6d50f513716222868c9b8716042c280129b8309c41c14dbf8e7e36da6dec73f1b2131f663e89be99ff1bfc67f4dbb861a263a6dcc4db138936de24687f9004e36440094db58dee1e4261fcb730cbe30fa6d9cd571b6307440084daf840206aa615cc2b0f2936b6506865f142936a66d489d89b5708341834af7862e2bda6abcd57002136a6506852913f5369e243857f0a1125b64b68ca109a62702158c04d14520ac26d0c62b0d2d0e7e1cf8da11369027e04f80389b4b1b3c36687f89b4726ec4d985291359159e2b38a1297832f044ef4da196e626da013c73f004d367e06084a29b3b030468b402787f2009a6cdc03900762a9a118c2310655366614082f49b2f1cfc1fc85810a11365617a8d9385de36260af8118843f1a6c10f8694986f30dc4f389db1aeb131c4bb4c379aea30dc4e841fd85ea0bc412381fc981b1c8c6c4490b82923032449c281134901a6034890b1125298e531870c8133026401c4d918c3e09643124d8f85820b144b34d8d934626341608290825304a403746ed8dfe1bb214dc1b90535362e21f836a962b1ba458a4d89861a0bd26c3cd0917e104be284812f0a212b3e5e28ace9b0b0ccc4cc412f82e604ba4b6c96d099e25a26c1c9fd12ee13644ed4d81866626926bfc9ab09c226ca37ec6fd0da535f638284b49aa3081431245938b2635426bdc175145123b64dc8b8b131d1ea63d488ec9af314ec02d4d77931a14044c54d7380ee35ca6bac4df098a25b25f9c7a517e534ce12f8d329ae701e41af4bdd8e86123c5ee4d5b937228145088a0b1ab6263a635c74f0a52275c63589d89a0f09f46834d718dd235645094d6f899e13144df4d699ad2277a5eacbd513250dee209838f06f535b64dc8a051416263c13e862b1a0d35ae4dc898f04fa0bc26b4c9cf098627aa6b3c9a90582264a6b2c38d0781358e20c84689ac3123424780729abf357c39487251369357e4de872d141135763748d5d142504be04d812e9abb1bc44f34d5b8c561e226acc6e90de626926abc20703550d5e1ab8359002129566a58a549a9b097c12b862094ab353450a450b94aa277a0a3c50b0da2143a097c147025d355650d89cb13ce13244fe4af384fa2bca6a9c9d908e227926a8c4871739353e39a88e50ecd353638e8725140d0a6e373829a95ef0b7457b4d4b8e3a1c7c504456793ce159c4fe4bef94022fbc5094d49863a1d9a0e3c1c70355278e4f18d4912d613344ea4d498982131c4b849e393c6274426c896c9a8f1ba44d286f513cd2b5637f8ad49a8b10641bd4d318e0a12ea67cc4090a6532760928153060932060ba816f060d2e0e3798b8297d7015c02c832a94e31ed45f94a5589ae1314500857f13d51da639f848d0ed129362478a548663)) (q (ReplayFast.packedGroup 6 0xfe39d859700120fd41ab8e6d00121b5c37b8599060600fc246848f1c8d00fe73680090dee00fc36b8e3d0b2e1cec284851314f238e408f8e1300b50d5e3cf8e668607004c4a3403f80121e6436a8ba2801316642cb8e6d0e7639fc2438701001227f44ed830313720d5c50887230a520d6401f8be70f922a3407780e5134a25dc1408bb9145100fe2438e6d0e7601dc34283f910fe00fc54181230ab6143c30f4a29931e0c3415f80af184d1f261ac80091cfe165c37683bf1c150d661ac8e7f06061f242cb8cd90e0217923e4ce7f077e0d6673f859900122f9c73689db06b22a34072897709b227f21acce7f0b2e0c0c38084870e760ef466b84b886af165c1ab8a4906b20d5e1818e7f0b2e1cec1ab8cd90f362e621abc0090b2e39fc380873b0b322f9c1ab8a668607002473f87010b32165c3e483031d022932181c7c91cfe1c042cb8a5b0d120c0a21dc8770c150f4e32886b0801339fc2cb870107a610ec0048cd90bc910ee0048e7f0e760d1c65943d380120efc73f43b19bea25ac26b897086b3165c2cc83591cfd00262cb85991cfe00241acc4870e0208a41a886ec801300242cb83b11cfd0d5e243873b02ea05c421d8a8c8453003c72940099cfe121c2cc859707a608a400483039cfe165c2cc848707a608a45b88e6d0e7628a40958ac30a1a006453c8dcc84531c041ac8357002638da004c5970b3239fc5b88701145204ac004873b0f22121c28687590a26362c5618b6f0eb60c0c11485de945328a430b8a8c917f0fe43678e030c4e2a0c00a820e8e2322fc6eb871094931a145244e818d0a296a3e4c5970f9139fe7368a169ce30d744b84e6993360b044c24e5193460b044c64dcf98f2200c0d748e382320bd23e4c79b0e760d1c18e87910f921b1c6e788e30051164e092864a86bb1bfc70d81cf15b60d7430b4245848a0bba1d8c701090e39b439d8c7d0b2612e41d88cd696df238c5b74c6391b606ec02d45998b2e1cec63145979ce2165c2cc8e690dfe003c728414f86fe0e1467d83210472053c195443b8876144a082c6e702090a8602182a0950701dc1fc8a82982b363c60a8964987b06ec0f5443b88760e44561460d85ca30f2305c60b0c1939f61d98392849b093403e4687869e1a1c3c94a4d949a2f9a73dc6e30bb139e63cd8a4a9b2b07d46ca4d899b120bd273bc02f03d939d6325805b0ece08d42ec42e185c22da2739c38104620e1235fcd230bc9182e35f860a9c7b392c1b585d71c5638f2631c34f18c539c637f883c9cdf0c64135837c9cdb1bfc39d8481177d2ede0c28bb699af335c1ff8ac300ae29da735c3910bc90f061e085e487eb19d41fa4e698b2e1664009412f890204bc2514e678e76165c56a4cff869e33fa6dac79f0e7616641a88db49ccb1a0c59849478782393216bc1cf05ae251a731ce4b07223932730c6830c4d397e03a8e2896832d040084b918e3a2e443b74e55888211142f24e299c520c1a127c253049e179a58bc25504b2179a4f1c9e31caa1b2c3d9c7b3162d39764e4865f138d396e1e585c487a71d0c09683d318f5178e2f186b09ba307247244af985d22be21e9cdd107a53966726804f0752179a5e3c257178d395e12f868c93c7278c2438e5493c71be417589e29c9f1be47274e558e861b5c5354e538026004471b4e518022393e01e80689a7b17ac2f2825d0d1901a669e806888ef11dc5004e4d8bd624fc2f2489187660e744484e478782391c5394e4b887e10ec2f24e498bce110c2f54e47807617aa722c4350b95390e3a1825698b3316447e4e418e3a1dcc5808c5689371c7424d4d4d8c7a35325d2c26b174938fe1028ab50c4938f611b85d7082e016a581c71d16050b8e13d82e2846f177411b85d69c7702bc14a4e398846196a71bc03d007212fa5bdc2bf16f537363a1807700ea04ac0378dcd042210546e341cb84de072c0f8425784ae0c1271ac0ef1451111e1ec83d70832111a067c155019d2b0e2898ac30a1915162a288e31c67192c718c1bb0bb12c3e0738b0e9c5f08d46244b8197021dc2613cc270e9d38b63278bf49c57015c02a865a97bb01540df88da90b32f7442c4e2984560842713c3590f21389613d87e2949b0d640958dab00ea166452683fb1b99388e3918729142938863da82710c7a19cc35744eb8d6a13ac3574e1f883a111a70ec2730376250a6e0c2350bb5061e0c385c69b7f0e8c02d4d6d885e10a434c4bcf88ce03d2572c46315c91f4633587d08e2322fc3884bc78e862f1a523c727148d0d6e2448e1c83ab0d6c0ea4b6f8e863702191c47306452cf61fd8dbe957b1c1c5b7494f8e72253a4a9c70112a50c7e18f8abc91171b743d7888b167a2392215c72708552d563798bce85e71c8c17947118e462d5237ac6f50e212f1e0968bc6920324046b641d38e06074a6a4c7371a91296e39e8a5a948f1bc45234cb78dd232da5cbc729172d38761de8d7c94c71ba453141d58d160752657c705195d05360aa814c94df1b745374e058b0a381259fc34b167d31263a08c488f931cc43e44dcd8e8637326a1c0191a8532e623f8cb886471c841914cb18e7e32c25e5c7b517951d5e13e875694eb1b9453a4a658dc62992701c73f1c052d763748b5c9647163c59140098d9200226a8c7411aa1256e383895a981b09f46064af38e462bca51ec58f1479) (ReplayFast.packedGroup 6 0xd441c140e9937a09f44c9403981d200e243ecd0b136a1cbc4f7477d90fa1df274ac44509653a4e0c887b5070d3a4611988f297d32fa44794e8f8cba126a5f4c32717d13a360c885cc8f5715243d54b978cbe2e5a3fbc2f70fee13f2745c3251d131ebc3b24b0d8cb22c326a2c3cb1a8920de2c688369d0f1cc44454e85888a16825cacb9516e520de2c780368fef1fdc41b4d41888205dc01b4abf85aa3502339c019157d093635686af08be233c12686228077006400a803b0bb119c63388673006d3a0e65887f89d03122c5da4e7f91521f1c3864e6d8da239ae310843f0c490f3e34083ce8917122c244806e9ccf05e401b4e538182055c25142e985d22bfa727c59d006d384e2b18b4c9bf302ec0374b6199f60c023bac31d16c10cf627a877502be091c19e4b7b84f62dea63dc76918f601ba552c48d154934ee3a0820d0609323628d8c8d187534063da8df899ef12142418cf700dd0d862c5836097bb07446804a8f877a25b66be8587096734c42598d7c837f25b44f3897709a2272a064ce090dce03244658bdd00b606fc17380c5114106fe70486e7090a120c23f8e1300de279c4bb81b709a22a3a064ce090dce03244bb81bf090a120c23f806f194206dc547ca8f139506fe70486e705ce22840628d1f037e177470482e71a761b9c45080c51a3e06fc1d08e47054208b405e8d0300dd34ee70482e71142031455a8af49a3f334468f4d218b1630840b4c1690b89170e21e8400819338243738e1305ce22844b680c51c8e2ad415080bd1a4216245ce8d3b077e06dc06485dd00b2127420187a50b850a8637384a305423392723c6e70bb2175c0df8e3d874e016a062c6e7018a152c2514d219c121c14690806f036e1eec71bc90f1b8a1a342218d7c9a4300641d08d209c271b9c242848308fe01bc4b681b7151d382661b8dbf1c023762701c97509be2762700c48b091201bc3828a229bef161c2c58e4c9bb330dc3828dbf1b0712ec6be81771bad0ec61d88d829baf39547264dcd986e1c146df84bb1afa05dc69485e49b7f30dc1dc8c97992e25dc4ed84dd139529d616d8a749b6f27142b189ce9b4f36dc4ed8c7d1ade369c4e84db79b6e31f46b784db1b4e27026dbc9cb098613546ec89e695bf11cc56f84989b6b05dc5e94d8b8d021a0c01b4d2d868a00da690c7051a7617947048d3c9a27016c2aa82731bd533762f38e490d193366247848d00dd335e51f876e997301cc2108a1e97a31ebc0c48bd10701311632f8a0a853709e40f540718e0e34b4692406f80de01c2039c2db122e0c8414d407180e601c401b4bfd8822187a44dc63d04f218fc622866f0d622ff42f2843508d20374629889a97fb311413c866f0d62284c36687050c3e27ac2198bfd01ba207e269897a8c7f19bc02b80590c7e1ac4208881e988b1ed465c481f8c3e207c31186cd188932e6337863d174d32ce67d8345070531160438ca4984b1c1c0e78ca49847276c29089f2980719e433b803697eb2b8425f44a98f5e23941c044a189421b2c254481f8e82207a5bcca111722284a118c381070a242c1184b338d9a1b444af4adb8cea314a563cb3315dd0ea62398a86856f1c1456d8b85039e386c1d48175056d01466778050954300c40198b7911fd092e3b7824b0ee529be1728ac691eb190c39988898efa175c43ec41f14dd217639987630a9e2a823bbc49f0946108447a46b98eee1ae43ba484d8c660c4c62b40698c622a6a026c2791801003e008800f0026393a01ec6df0a92128a01bc0110026003c01e803710ba1be40344037801e01340088013007a2fd44448037109a13141eb83a510f92fd638285ea92c7133c4b14be7874a1b8c11b890697af01541028cdc97831b343238c2497730ee425b4ba38832107c2e44b418a8e308a070c0e501c22d0401c44b38e0a12cc0bb8e4c9733395472681771a612e1670d83bd0cd12aee55d870c96e31b8c5eb48599b6e21625b7c1f905dd0f067358e4b07812c6e0e48abe960b22dc5be8aee949b2f040048b05149a2742582ca4d18052b0e20f805a95831c9439389ee85370a6c02d4a8d834a2afa541c1cf14fd29e63268c2e92c72cd424f451792c627d44ff851713b91aa62c38d128d4b174442043ff9c960ffa2f1ce1d1b7d169e02082e514920f6470083b31a41118e5f28e1b06960ea21eac6dd00b6192c5fa40dd80820b9452482791546250c02681bb008209e41728aa31286118c0c2805b01ba00ec1d9839d07aa169c01f838702ea054c08345a78d4a1aa42f286c70bad037617280b501b9118e02b8463074623f42f183d48b43168400485a694cf166c5ce4a5b83161702526c47308e22782524c1cd04da07c2514cb1b06411f263d188668f3f01e403a826d03e2013c1be40dd81ba06146224799887211142e5422989720394114475799720b9a39dc6f90bcd1bde4dc8757131d1b56170897685330b6c5b440bf817e0a62320c4e1139116663928b14844f190411386ae8b2f1bfc560430388b630d2004c3031cce00222c1c53b1af2143e0dd88da80131cec00486ff0b060c0c3c88b231cb10fd631886330fa50d6638183550f2103f631a80fc86af2c1415343038f4a002201fc1851bed002639d859700121bdc01f867f0f3e1e3201fc73b00121bdc36b8b85007e00242cc83571b6a1bdc03586171c99))) (q (q (ReplayFast.packedGroup 6 0x170e19e809b0b8603dc4e545c3878606fc1a9c2d516b107fe3668a20813726e404d87410e7a1b340e78b8506a633720dac403086a161c5cd409b867a1b44173809a81ef1b44173409b93721cf450989a5067a282c39b8741140a1d0c4f9809b03fe27f204dc6cd0e821d0c2e186d101ee35f41df8ddd036a026a07bc6cd0e821d0c2e185870b16377401b80f70135170e1de80cd153e2e6c2a385c28b6f00dc07bc20701ed07fe508862b0cbe384a04dc6d10d9208042c3858b006e16dc24f84a3074e37e404d8cfb00b607fc17e45b78a8e33442da85b71749080636686d10d9235f425c83bf013e026407584a3006e151c66881ff19f60bf20dac6d11afa0efc36684b90d92080424f84a3074e053402d8403036a34846d942018a8e334467d81b504020bf40b78db28c371d0439e86cd036607245ee8cdc867b26e43a189f30e82281439e8a130e6e2844475892114162564364871b13b6308c28084731152228c54b861b13ce0cf45b980530aba158c2b98575065a27f45c289a5067228ac4698d430a72263c13d87e3175e17443de84830119234e3688a2e867b26e43a08a050e8627cc39e8a130e6e2844611850111462a5c30d89e70da235c419e855d145e2c7c64b433d93721d0c4f98741140a1cf4509865f0e6e2844315871b1846140445581e30d76181c1f086090de6228c54b881513b624844ac833d193521660048858917f1bcc5c0437580120dd2448c48b17e91bd613d86f490971bcc750476985023a5a30dc6f1109512260938e5e890b1204756448389122a3a098c6f111a503362418b70817b120c066406f817a01ba090c12100dd046e08d806e824f049c03740ed81da01ba05ac0b500dd02de05b806e825b04b403740cd890a01ba04dc09b00dd0236046806e802f005c0664123802e04c200ac015026103c600a80f081e7005407940f9802a03e205dc96b12de058c4bc4051831e31fa007ca750c8e003c67786e30a161cfc02881b3039206ac30d812e80a3191c285800f00a233bc24086e3156a01bc05d84a2801f0024321850b002218a4091800f144a28444dc898f13b625dc186827d015e131c00d89e7057e269430ac4631709123e15e8afe801f048c321848f001e28446798af8801f00240078209944a284a007c00f04120ba44fe420984120ba44ed42098c52190c28580090022003c6d188a3152e0ba44dc84d5139618542d189a50e0e073c1044615801215742b384870e0a257c7328eb4891f0ba44c7444789ae260a14ec9ff09ae2772091c00f0e16048c1d842099cca2cfc75a41238e16003c31e8c7d142e010462983b90d02111a05ccd790e7e3a0a051c12300dd004671188e91375003e00780a307f2186c05c801083071c145984011802203de0e88b668173028c30a800f0c8e32c436787ba8147003c3238d790a161cfc05180b90c4e021c07b8581117e179a07bc0111b4a179a05cc00f0d02381400840a384123982007c6470a162ad4007805100de02ec642405189021b8c39f83fb07420142007c00f0c8e35e439f80a300de0fec4488da68147190c004800f0c8e35e4285873f156a18a424781230a1a365c288855d0afe161430a803701461b1c3728b250305028e323873f156a003c321850b0c8a18a40918d79091e14342c280090afe157460b8707030602e4051829d01ed060e0c1873b9bf628420c1cd5d0e76060c2628505931e284c4dc85051349060e4d6898313be36140c1473b930a27ac4cd89af0a0b0ccc0c1c30d1c81003e39f86d7001e123c535400f8c8e35e439f800f00de1da41fd8dc30df22c5c730400f83061b5c285873f156a047c37c86d30a0e003c3408d0d1c91060e36b86471af22ad44f186cf090e14140a383f90c2a0f042f38ab70e76069400885dd0306396a282c73f0b0a1604282800f801e342473049e38c8e35e439f85111b2e32c430a80370e77074439d450b8a1631ec4f1450b978e142c2c28581156a049401b864519f6390a285c009178e157455a81250e7e19143148c9d18f6142c4fe8a1313b60b3438e88a3152e34dc0048a131ae21dcc1968dda8a1731ec64e8009178e157455a86290dd235846d58e410a1536ae0928dab02f20c2439f825710ff00dc43f8a169ac32ad4092873f065a35845e38c9d18f6028431486e90aba3aec38e8c5711462a5c3b7865d1d713aee004850a8faf1f5c6b34eb989b6135c4e28c53142d36ae39f8d6186120c02697cdab1a5e28c263dcab5024a1cfc3238c7a993b190c55a81250e7e191c4ff8a1109ae277463dc48119de144430d8305193a29925e3cab5024a19145e38cfb1a752f1e39f8ab5024a2a94323864318f63584037804302aa123c5e34d6198f61d0c6b083f90a26052c096805b02fe01ba75bc1910b893ad601b868100d538ce02a86dd1c650546211838106fe0544119805a9d67073c5534eb19a6a268a757ccb915e93ab606085410945384e28d8e1295d32ba41474eab877a12ca754c1791cb13a9e50786e914161bcc16b89a29d4b300c2f44193870e0dfc0b581929d3b0ef42f248f991f23a745034ac19582282439589f69d4700dc07284b69a0b1d8c682875e9d430ccc1f44e9f80ee06242c58ce09d3b1cac4fa4e9b839229fa41fc83f1b89290e1f08a429d3315344724d859b0a277a74bc33314a5342e051806e936b) (ReplayFast.packedGroup 6 0x2a407b806f14261cc45088739140a18ac04d86cd0da21624557896d077e068c112898f018a2da457a82e1143e0a8416583a719aa12742018d20844b1e240e9cc8b181d068e2c4832d0f4a3a7c68a87928287282c05480f7139601bc509873114221ce4502800913e6026c17689210b56114c1e284e311420d7417089a5131e356c45188ad106221b46068c0f0b66044c088832f00fe19841db40a983fe282c0378a130e62284439c8a050c5600244f9809b0e36308c3a588ab114602a450289db08e61c6c40a84f707c20f7c1f184f9022a044c4ac892111d628745058a110c561b240a187c110861e5410a830f04ca08940d685dd0bb2108432d414392b2248447589db08e6205450e86cd0d920a142e888750cba179c6298e9d038229cc0d681a28153282c0378a130e62284439c8a050c561c6c0048c230e96228c40a88311156078c45789db03fe27cc04d88eb1242256415d80a9050a17440fd86090c1e198c27a8142815315740f18a13001227cc2398a0b0e62284439c8a050c5623ac49089590e3602a419181150222074c0fb81f905e61584217842913fa181c0de85cf13960e6c42142f38d9a1b4451587bd148212d42e7839907560e2a0e9c60b0c1e198c3308c2a815315742558a130e62284439c8a05001227cc475892112b21c6c1f183df09ea02a4179832d03a62694140832f02870bd4187814283a71b445f2877b03a5050e1f183df05e60f84521833f06223662054c4f507c20f8c0fb81f914561f5452187bd10c60c44054857d0b5e050a15dc06f14261cc45088739001227cc4ed81ff01360bb40b081650aca24044fe81bd1396137436a41ff941601bc509873114221ce4502862b075e1c6c0048c230e96228c40a883113b627cc4f38479013623ac49089590da207fc15d89a50b9e1744218856d0ae20cc44c782e11bb10cc62e885cf10620c341ab8115066110c623c88eb1242256438d84c709f213dc4bb8113022a0f841708dbb06610f36368839d1cf90ebe0378a130e621ce404d82ed075e3abc6ad43af8d9a1b4436483af0a2a2f640df84a3019a2c6c05b43af914620c4456809b1a6a26941408d4700de284c00489f313ce11e43988a110e722814475892114162564368871b05ce272c0df82e1131e0c343f085cf0ba20d5c0898115066215b42258661075e0ede1f0843086af20544188c0d0c0a13f2198c2810f821ef43ca833116dd0aee4f989e708f21c6c61181ff134a351c56b41ff8d9a073c5ac85eb05aa36fa0dec6d1077225b2037c06f13b61dac04d82ed11d6248436686d10e3606f42f585e51c3607040e6865d134a35642f08281066622dc45a88bf16fa2ae415e8b8316d203440ff8a051b8a356c5d784bf0e6a279c4f98a4701b217443dc8873098617c20ffc7330e7e284461188ec837b01bc4ed809b05da1b340de87330e7e39940d58a1113e6308c69a89a5066607fc5b4898f11da0c3445488a311622a5c17187150b4625dc4f3855d1666348a0ffc1ff05ca25da0ffc6d101f637320dec06f13b61dac04d88eb1242282c502865f037a0f0c1dc85f113ce3574439847103fe08f669a89a483ff20141d983b70d921c6c14083330bc222dc5be8baf0fc617443dc82bb011a0af467a81b303920f340f741bd9416281432f806f13b61dac04d82ed11d6248436686c90e36350c0ff84ab077a1864539808d134a35640d681bd05020ccc2f0898f116e22d44588b7d175e2ae4419883916f6356c39a89f308e629b42e887bd0fda201c1ab80db170607040e1823d19b90d5e2ba811318c90aee3b586cd0e360d5c45f868d047a070a0ffc9cb0986279a037c76b0d9a1b2407b806f09622f940e781ff16b2110c16a8d650bae184c66e8e5718ce0aea258c76b1aba279c04d82ed1416269419985c3075612c4502865f176222dc45a8b7d1572186c39a8d5b16d20b8415e876912ed186e3b589e713961b44364874509a225dc6aa803d807a152406080cd0c96347c282ccfd016d12c63b58d5d13ce1b3436487330e7e06ac50889f308f215bc38a88b7116a215455c84b101a206fc6aa82e10c3614142f386290bb2076c59345c381360ccc140876b13ce0bb4366871b0bd6179451181c10cba22fc2f082bd116e22d45b48b7d1572263c5c1892f01a225dc2e1861b8da21b24399873f0c2628442ec82d911da06ec05b8d17124d170e04d82ed0d9a1b443648d3d1ab601dc7258735153e02dc2518d0b0aa604ca037c76b01361b3436885c30c3226946ac806f17322e6a037ca0b140a197c04d85e1116a2ae445b8b7d06661dac36686d1077e0ef403785e7166207040e48037125603ac15e8c2116d205cc4c78d0b057e02dc4bb406f8da21a34654861b15ea01bc150461b8d1a32a403a809b05020bb436886c9131e356c39a861b184216946378df90c9638c468f461b81a22f7c15482bf12ed18665f281ff170a110c72b45c383561cfc4f9873314221b3473286d10b8612ec61083bd1a46162c0b9817913fa342c5c2806f134a212c4c745c38d9a0cf469486be867b1b4403b8eab01d506ae36481b30392176430c81aa823700e408d8d0a81371b4419e809b05ce272a04dc5c3134a26e43a08a0514161d0c4f9873d1426026c4f3856f067a1cdc508862b0cbe0f0c30d81bf14221b443648b4d0a2a234e25180cd016d)) (q (ReplayFast.packedGroup 6 0x1c663e986fd8db2066c420448f90661e9c2fe848e8db313bc597819918191a961868ab90e461d3c3c48ad30d4a29ec0d687470012145c3718c408d4b0c341768ab90d4a2a2c391874f0012011449386d785820b14738899e8d4b002455c8723061a1d3c02289270d4a0d7616082c5133a0d744b746a595721c8c00489ed18ee23743a3830d0e9e145c37184910f121034314801d10662b4c13e8a7b0522088463c87d30f9e204c3f487f10f4627c463689ef0cc61ce40538a5d074e0e846ca866c891f210c17a419b8442248c0cd42e983ea06a45d482ee85af0afc58285a285a7018408c4045808a0c3456986d915721e2431485d9035a123c5dd404595a62ae4186827d05121be41b9804500ba1b5c3c486290bb206b414a82eb14c101762948b8a808b0dcc02289d515721c8c186874f0a2a1e243148c770a56235c00e8ad304fa1b5c2ec81ad17760a5415e87190f62276463582df167a1f0c0d987eb05ae023405982bf1331011655c83730e8e145c5c5401d80ba256400e82e9014a01744ac804512822ae44aa82d3126a01144a0805d12b21b645698ab90e460c343c4874f0c52145402386d9057e24b417586cf09450ba6022894100ba25645698ab9061a09f414886a512aa0b4c49a82bf05d224b2169c6d9061a0bb4169894d151631b44a4895109021cfc37e46a5857a1b643d88afa80bf1b8c0528b9f0529017655c87890c521a9402289410dc62b4c023cb9f14f5011655c8b8b0a522534022837312b1011629089490a522534569830d04fa137c496804508e2124c4a2829103420b0449a404584fa0c3429084df125a2524294894d15a601140558291058224d40d084c512890116374872304fa210455c878900be01740228833008e1fcc408811901123032023c6e90e4609f4420804715a60c34400819b17761a961608d351269128637183a50942145435285de8f671ebc525458380b201542ac45579cfe1d2a2a2c4df12f5143e40285450b06002440285451756284c2ab897b1bea15144028cef0a82143a2a2c0090aae25ec40287b30a8a0024403ca2508451ece0048535100e1ecc50948078012137c4ef48058012155c4bd86e30dae277c3f2c4df14251f8643280368aaf00242ab86e30a7e33bc2a0853505d21f822abc009144a284c4ef87e51c3a35e42ab47e58012289450989df09b6273a3f0c1bb11b6108a2a2c6dd0a891d165ef8d0a8aaf135c500453d868636f41f98dda8847284c50087450fc2284c50086e30a7a13844e784cb17de2cd461488c10aae30bc371842318522fba29ec6e30fc2120440287e50a7a127a402c6e30fc2175a3f2c7e1001e1f923f7ca910d391f9611b865a8fc3284c5008745142628041d2878389c2273a3bdca010e8b135c4ef46fb839e07aa014c6dd00510ac6383895b05611b5600c866c846b08d40a9805a8d7f2c0461c46b393de14844eb46a788c20e8c1ed46a58c521d42336c6210c4a10fc1fe440f8d921e3c336878c872f0e5c207468d891617942f383bf1b6111de4f8865f13dd10f64cf8a0108ee17820e2c1c504ae1434288843d006d07160958a5681cf01e40e28d568117039c2b08b2b0116161c01b41a38dfe1e9467f81a28cc702cc0018e168cc31c9c33285731629186e39e83068c331d0c18344298e0a10a437d460f8c961d92302c8371c4e00da2f8c1bb03d9170e11682fc8b37149c3e9458f8b122e747228ce08afb097c6bd4571968e100a0e9c1d3171515b645488b710f21f422b2c51b08f232343008a86894b302c25245618e12162c49d45058cba2e4227ac59b1c9d13ce3da827908ce1ada276ccd1191113763d0873d04b620dc3c643ab8e0a0eaa221c1890f6a1a9c2328cb28567163c22142718f460acc13842af8e0e0abc2f644bb805e2a8a258c7a30d6512762ca8591006d11563da8c030fde09c2221c3511a4d09c6601803704e21aba141c2830d4910c63828e01097510be3828e011a6210a625a80e51bad0f1620d846881c30ef41df870501c10ede1a4834b006d0ebe13b805a85f720dc3c942b38f4619d437f82fb0d59095618b831f05920d0456e82b3013e28cc17e86c904aa06a462687e4813f027c0b78014813f027c0b7812287570efc25a439b831226d21ccc2c104f6002a113c27b05820c544468aba810f19bc36486c7194a089c043438b84f22e9c35887b517790d5e3748cca867f06443da8a6e867b314c1dc86cb1d2a2a72198ccf705cd06d620c81b4865f15dc564432383220b441c2426584ca21f2187c9bb0022002445342f3874e2392165c64907e6353a15dcae30dba193447285d90eca06ec47941b7836e02f2150ca2f1d36122a149c58b01ca2ee213fc6970d3217bc22a42658012357a0ffc27f01560a4a0d1c8370f21050e40581c281371b24060864b0bae0e9c1d0850500b501be366806f142607fc04d81f501ee050c6108ce70f062cc20a1c6cd067a34542f28b311a4503de0d98d02815305840b28d6a8137026c176806f14261cc439c80a903fe282c7578d5b114620c445581e3131e2844502862b001227cc38d80f7044a059460684ed09ea050c217860a8287282c5088a050c560bb4475892112b2263c6ad82251156228c19681e310622e1460689a509e613d4198860e81ef01bc50987311422002407b89fd124e050a07bca0b03fe) (ReplayFast.packedGroup 6 0xac02288331426032c6ac89a510820ccc05d40cb84fa011455c830d0f122b4c14a862901fe2eec15e80cb12ee02bc4ed81cf185e12ea065c0fb05462ae4391830d0e9e1e242068ad304fa0a540108141003a00e4520882b058e2eea05dc5fd181d00e6569827d061a0a5455c87230e9e05043c48bbb00560114419821b10be0bd40af80910072148471d81190fe620b405d8a1306660b1a05dcad304fa0c3455c87230e9e20cc3c4885f007238ec2948491065a18cc10a80ff17760af43a380df047a25c44b980bb19d2032c71080b9006d08f619680890a5230944fc40df8582037a01ccad304fa0c3414a872310662ae43c4821b05ea0244087885f02be0cb4319874f028218a407f80a517760af43a382ed047a0b0416280b30fce1fc408c84e9151600e406fc99f067e363a01cc03912d6145c044c2790f6a0c8a01cc2ed0dc602242ec85d703660e8468580df007225c44b986710f6a093211ec0ff15721e240228633140a09f4419885f0056284c1998c251349024e569827d061a0a5455c87230e9e050428a8789014a2eec022801d1066124c049823d0436217c17a815f09de04643f987e901660b145ed89f2847b024c2498141081a00843e187eb01660b1415f823c838f058c05940ff808e0c345698bbb008a282c1608eb081131b3c05e81b305d2071a023c01d10662b4c55c8723061a09f43c4874f18da0b7c20680470922022429382d317760a5401087c318f21fac40980ff0cc50b4e0238ab90f12093e31481ad1cf502263598ab9008a1e243148723061a1d3c28a804709222b4c13e89f300be2f6a023cab90e460c34022802b0e8e1a3c3a7851518da00744198ad304fa0a24176824f0dfa23ac50989f31ab6276c02e873f0e2227f440680891aba3564243857f034214344bb810f008e38ea044cab9003a011437e88eb0056276c388880d0fe21c8c65a8a13049e0c343a7878910662b4c13e86ef052a124c05582d31082022417846fd849e1ace55c872305be0c34636874f10661ba435986ef02763034023819902ba2042377c02315721e24391830d0e9e103416f8c6d003a20cc13e87c318f2066c3fa8803102621040d78047012e06646c942d395721c8c65a830d0e9e1e24419827d092602ac420811902be0b4a359c6e915721c8c186802b0e9e1e2420682df18da00744198ad304fa0a245dd8295057a0b1401081410f8631e43fa87eb1026198c24980ab10820b4c19687d701130cd419b808911c50b4e6078af305a60222127cab90e460c34022874f0f12103416f8c6d003a20cc569827d09d2058c2938c2311ae24243e18c790fa61ba43f58813048e2eec14a82c50cc5091e55c8723061a1d3c2938789081a0074419827d0df9011e391830d04fa0bc46068247192500ae0238045046200ac36481a28057011412782311416011c391830d05da1c6437782bd0f4a002455c8747051218ac3a881a30a2a308c368802b12ee064464488370f0e128c1c28381018209ac195402b857a0afc01589a48d0f16243d286870d651c66569830d04fa0a440528045049e08c45058009008e2ae439187190c561d4428a8c2318ba068e37f87a503461a943448e0a8e3308c402380450ddf28142cbc7390f4a1bfc33f86a48463011c3d286ef106e08c439c85968d671ce43d2870112a6123e59180368463011c377883715a60c3413e8723157208c42478291014a29ec0d687a5001201143a785150d661b8c2508c89178606fa377cad3061a09f43918ab9008e093c118848f14f62a143748009003a20cc3778a0313de24643c4874f05be103418587188ddf0d3c02387a510ad123e3d282bd058a1d3c2478837069e09b41c2819112e6253c6c7448f8a2a0b143d2848f0e72329c6448d8e891f145464489728463011c3d2824f15720c343a3828905da31b424782bd05820b144d18975069a0644191823107021bbc1398a3d065620dc01b82fb02ae10e42e4448f861a2ae463686e915a6123c53d48638dfe215659882fa891f093c00489f111ce247400e8ab90e460c343c4874f0a4e123c1fa480595721e2424886e90c660c34391874f081a16ac00e8ad304fa2a1453d830b0a660fd4400848f0db300040d7448f881a00744198723061a09f424786d91081123e39185d10c66123a3c6c37f17d6053a127c723049e011c55c830d0c521d4433a85150dfe0acc47e878d0e2e20da3c6c6ff0f421e4c3c68d008f631b1c36486a48f1f1c5c01b478d88be3962127c675049d1e0636387808daf24844758a2c849f1b5c36680470f421ab4357845f049e0acc01b46d7808e1e8437f86a58f1e1e341a7883688830acc22a435d88821792023c009008a2b4c55c8723061a1d1c3c4874f0c52145c49386e30d4a1b5c1ae862b13e2011c00482c1058a26744b78279069a2e9c1b8803f0cfa252a1aecab90e46002436b89ed18ee0114186874f124e1d1c28b89ef0e721ec41ae88dd0dc62ae4391830d0e9e1e242068629003a20cc569827d14f60a4452e822101260e9c1d087cf0cda1fc46ca47b180122ae4391830d0e9e1b5c4f68c7711ba011449386e90f12103400e8ad304fa21043d8819b14f51ec6004835c8daf00240228ab90e460c343a7892705da2a2c36b830d05da2ae454588e1122a1c8c3a785270dd21e24206801d10662b4c13e8a7b0442))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c342f78955067e09e43da8ea9051330f4276425b83fa24f426d8940849f07f4273893c849b117c01b42478a8e1e7211ec7a50b1d06de0fe81b684430cb419f403d8dc600f210cc1fd09c224f20feca7f03e725142628331128101362338bc9106e013427982790cf600dc0c4839b008617220e5c73d0f42137412d867b0c09071e2a481b999ee2f620dbc4cf127906660db8ce3127a133c0cc41b7928213140cc41a18602066e090805a83331c144a2415d8d9e1b1c68b80c11a3d04ee0c882cf181201042e08e1d01c61a9c02d815302aa1e7c01b845b123e3ada065c5870755030e06580c282331e8c37083250e6219543e44105865a349205fc119064202fc082411980ae041647e8af4817734d405d40cb836e0412061c0c30dce04140dc8d16817724d416082c312620b8449640b98c7a19bc05c8c190d92188205cc66f0c422fc431186cd0826330459d40ad89b6133c59a8940814f1dc43b781650146029c515894902622512053c91102622432051c5770ae6278202ecb5f04cd0116007850f0e8e011439f8a25142606cc2ed85d91cf61b2c4ef8027014e137c3fc897b06f6250c70e82790172108a022c00f144a284c022805d12f6137c73d89de80bb003c2878b3d00ba27ac5ef8045144a284c6308e7b13be135c5688a0080bb01140078a25142639ec26289de808b143c0078cd900ba2cf439f8747144a284c57e83f3015a108c0dd805b014602ec065850d0afe27ac269897b05ca01142e089ce819728945098df9016a15144ef40bb944a284c0c7818b140213944bd40ad944a226a053cd87121e21c2044c8970e190176007805d1bc22e3c29e834507f221c202ec73f0e8e289402e80890845017639f80ad19b2029c6bc812d00ba377c0e240ad86320dd2053c3fb167a35446bc40898a1e33a46a6805d10e20fcc1a28dda80bf09cc02d405d971e2162022ca130073133c4f5402b8dc623f43288d9c80030114044802b000200e4011801d10662ae4391830d04fa0bb45008a8b0f121d3c110840d0f861fd402e805f000606646c440458056011c0008a0f04f2011450982890f6a029c01580470002283c13c8039035a2b4c55c8723061a09f414880a5015a02ec4bd802f015e07b44ef86e30152128c0e480bc817700ac0238001141e0c3401c81ad15a609f414880a50f6a09e40c882e5067e024c0f5804f02ea0422056c0a504f2250c4bd80af0942277a054c54b0dc6236a053c2bd058a359c05d897a811300ac0238001141e0114509883315a62ae4391830d04fa0a243a7891302760c2c50082f1058a359c196808912f5017601c883301590006000805d007220cc55c8723061a1d3c05380a9015b303c0cc805e815300e40118ab90f121c8c186874f081a088400e805d0002029c3e1882f0fd601140238a0b01f606b40158ad304fa0ccc0cd82c701960a4442084931b35029e0228047141620cc5698723061a1d1c13e828905da04d4296813b061627f417882bd0f6a06441968e72800300e40d6883315a62ae4391830d04fa1d3c00080a70a5a04ec18582f1065a09e407f80de814f2ae43c48723061a1d3c206803904421ba4011801d106609f43e187d30fea200436c823d00be000c0cc82ef05ea0cdc08c405f80722ae43c482210e460c343a7840d003a008c6e7400195721e24391830d0e9e1034374805d0072008c023801d15a609f4144891d047a27c405389fb00be124465a800103360a344208d8d0342354a02fc04713f627c455c8789061a18a4569827d13b2017c64240a7808e1d1c55c87890e460c343a780390b56093c6d4405d8072008c023802b008a00745698ab90e460c3413e805d1d4e282c48e89750f121d3c11e82c509be02b4110840d09ca14ca02ec0a700ba2ae4391830d0e9e1e243148039035a02a473d8c9113a902a629484df12e1017655c8045014e1e24391830d0e9e103401c8629004606b4015801d04fa25dc49389fd09d2017463b89db033609e406588410152269416781f317c200ba054c03900462ae43c48723061a1d3c2068221003a1f0c3fa804510660a24176846d012e046404a80a905ad032e0e38d70814f01140fe897703961d1c14482ed0196269415f80a681971ed416780ca814f07f4022897715a609f405680390046007441989a50666303c0cc82191b9e2ae4186872304fa011401c81cb03fa2b4c4bb80ad014e0a4405789db1ab220cc4d2846d0666303c0cc8219049e1d4413c81ad05120bb4292815d0fe604640ad80a900f600dc5be88b70ef2197460081cd1ced07f60e58ad315721c8c186874705da1d3c0fe830b000107f63da8289057a032c6c740018dd21c8c13e801d0072008c55c830d0e9e1e24206819b1082088463c88130b5620cc5698291092614cc11e84ef0002242440281fc847b00e455c878904421c8c186874f081a008c00e82470b35072e3da8ab90f1218a413c8370838f09e407fc2cf0df5024e0c880931d25032e13c83b7070a1e340c484f3006e00bc0e540bb8112064474983b70127117c1b886b506ee010c422403995a609f4186829500422eec023801d10662ae439187890e9e10340a0809300721f0c31c87f50fd602ec37482c5108217f417782f502be02440e38118817700740238ab90e460c343a78789081a2b4c13e82950042050401c86390126) (ReplayFast.packedGroup 6 0x18bc1f183e108760cd414288bb10da04f428e84f1099a0bda09ec45309c616cc09e8113022215da09ec2f505ee04f4266421f8e62284c2d58a370d76173c2e88b73116a20e410e843b139508764f9871b10ee20cc2d5868f00de23ac39b8731146e26e4509821f089a114423e86290c96182409a86bb0d82173c2e88287187e08741778d351b010a1e28b828688fb16ac368847c843f16ac51b873114261cdc4dc89f30e361a3c03788eb0da2087c19a88b90ea61a54314847d985e276c26089e701060ec219ac8771072335c35c86bb0d7a0cdc19a86111166151221dc9f30d1e27f4037871b08a6137450887370e62284c10f847d182618b41ef843b1105087e317821f1106220443b8a970c121aec66b44dd8c56249c66d447d91d61c6c39b87311372284c28b84eb07c20a1c28e88b30d7a1b0c23e8b730db612ec45a813d09ba2bc2143c3ab099a124c35c8287116a20cc17b44eb89fe13ec275851d07e1198e5ef84b88cab154448388e50cb21d8231cc6cd0d8e3412302c4930755166e21183aa803b007436b4577803a2912016c01d19f100a6014801d005915b6014801d0ad9151600e8029148514f600e871087eb00741fa4533803a1efa28bc029003a210a006c029003a0032277c01d0052323a215c029003a10aa275c029165d1396014870e806b007401a4475805211d226ec029003a2ffa266c01d005229f2265c01d0a6501fe014807e800f00a400344bb80521ef2250c0290f81124e01487b8885b00a400e8a2a885300a400e87948847007401487da882700a400e87d480cf00a400e8066881f00743e14049803a01221f8c01d0fa50f4600e8a40875700743e74375803a00a43e8431782f2171a187c4450b510c2e6688bc285d7224c4dc42e7862e32b215dc2bb061d0b4e0c280e5021103b670789e4812b0bbc17b8139012902fe3d285890b8d022e2c3858b006d00ce0c88aea805300a4175892105a60c2a014c30b017e00a465c88fa8053241417589210052139c47b40298116247418582eb1242241401988cb04f200a449286e905ca0e6c55088270002240c67d8e93075500ce045891d05d600cc490408b920a0b9c47d82eb12420dd448a85ef07a2022c07643d185d6248401489250dd20fc438642e7817e32e418540bf920a0bac49080bf01db133c48640bf920a0b9c2078929017e00a4492871d05d624841ba8915061611fc38285ef0dd20f4432e808b10422c5444a855d147212e45cd8aa1077a03b418586e317990f461ba89150826162c1e8441385d624841ba8915061611fc38285ef0dd212e41e8856101ca363c5508a3b10410f461ba891507a21c145988036881f24141ba891507a20c2c34787a5155e162474f8d150f260d3c01b43f1912e22540008a391206227c550408b861611fc175892105820b1447f808b11ed0b9e173891c87a30c2c065c47f01950b9e48282eb12420b9c1d5c4e112290b9e18586e30bae0e842ec88cb0376016c0d980bd1bf2345a05fcaf511f500ce16280bf11ed00c670a876504ee241a014c3ab122a0c2c0148c2f006100a61d58915061600a4488848105ce00c6175892109c22412014c64d123a190c48c80290f3624a432f82eb12420eac48a86290dd2158c5b988b90ea6132c01889050bde2d8a018c757061500a6175892107562454326891d0cae239432189190616196448386df0dd200cc018842d00521d8c48889030e6224a42b18b73116e2df45c18d3511fd0eae185888b0f5e152436882e707561d94326865700a2192a1d5c30b11161b4436f83270652347a169c3a505a502fe1758921073623fc16080bf11f50e6e0e78be508c62afc601403b807617aa1bac2eb09c224821b9c83d01750c2e185890d06e60ee41ba4377877210ba1bac2eb085e38221b9c90905d6248426d89048617242417584c512410bae1b98c5f121a245437c82eb099a23da16ac70905aa2c3a174c6dd11e90b4e0d2890d098a0cc448441a58e0a0ee4629833d0bd60f442ee81a50872122c25942c7933213144cd42bb914e1cbc4fa42ab9ade270426d89d0849f08341028127023a0fc402d4219830a2dac30641f389d610d435a41cb8bba0e3453940bb89ea32ba00ec01d144a2562056c675081d020637f81ca803b020410c8955003a070469a893501761ba40e681c915ea24c413d81f3127a17bc386889514720aac06880ad09c2133c4a6894515c22eca040c21912aa02042f7893d03e700740e4824f125a07cc151c48b01070ee421440818c5208644aa80bb0102020c3f7870c849f137c26987571281086610c87b5049e25841518675174d0a8e10c87b5049e258402682ba849f086412789410f6a09e4571825b12ba1c74151865111fa33440c78aeb057724f412789410432139c056802b12590a8e3da8279003a070469a893501762e9c1b886b70cba24fc221893905020ccc45f425b8c9a23943d5424f843213144a284db09be24f449683b9179d08664a684d70996250459a84e105ce24f20fec6cb0076122a0dbc2790575066613c8ae2803b06dc12d8b35128a08644a6824f125a0664374848303fa225c44a8a970bce1b8c01e865d1d5e2574498801d1272313c5da8b8d12c2352c3b8876f065a08842ae8201036638da0fec1b7128a08644a6824f125a10bc1df825b05ca07f449e81990176)) (q (ReplayFast.packedGroup 6 0x28e4029877313de157442e87330d8e0d2c4798bd7111e26c466085ed0eba073c4ce434b8f5e1d942e4818f0c910b2602b854d0c1d09463d788e506ca15342e64231820a27dc1968231076e267412882c913e10c7e2a6841d0ec90b263268bca84ab0d0c696425180e2261c13d8c550cbe1c9445f81c11116091e36685e6846328944f986e908be116c4f889c30bde1c3444a8a9700a63152082c32d00e2261c1a68347178a26c4743899d144a27cc03889870dd227d41188827054e070437240898bde1c32023ca2513e601c44c3836f04a20d8c08282470f620d1c1a88837136200dc22f845b13e2270c2f7825513ea011c04442558e6209543ee4247865a28944f98071130e1ba44fb827913e20b244458c550d9a1cdc029824713610b264fb8a2513e6041413c89f10892098c1968071130e23744fa8ccd17ca267416482ed8bde270c62982e186620b764f084c513a50b2613d86e91042225c44e889515722b4c3a98a9714720b7c113869d19462b3400582af8c6a166a12ace910ec1041613c89f1065a28944f98071130e1ba408289f51502222c62a8e8715821b3439b8ceb0cbe26c4534824784fa22dc5f285e716fa2c244ce410586da09441b78105106e172a082c74706da09441b7832d00e2261c4fb8ccd04e604140bc85ca820b28944f98be5133a031445b8b7d16ba1b04068870501161a3425c40c5944a27cc37487730aba172a038c07113e228944f9870f13a6091c4b784d309ce2cd44e180c511fa13ca079c279118d032609086fc81871c142f3407180e21d5a03dc331138501c6038899d144a27cc18f853d13ee0b0c1fb8821112a28e454b889715721d1c66685ab0dd22374176833305022bbc03d8acd0016034416e819116420b844e940718e0e01c44d8834104a901c651289f3063e14f44fb82c307ee208444a8a970e8e333434786e9020a16fc3b9865d08ee01c42bc89e11a4a1c1c1a483b71a560f3c55e82af112101c6347853d13ee0c7c51289f30e8e333408282c307ee208444a8a970b7e11dc32e86e918ea03241768897157216ac46e82e10052274c2558d2500e232e4544807301860d2c1f680f300b2331431140c98592109c1db82b1019114f618f859713de18ac29e8a2513e60b0c1fb870d112e2ae43a6830905b62a521fbca2513e617bc4e182db07ed1d5e29c89b08a7b14e4453431f918a27d2064ca2501910b9e19889d280f726c451c8a97144a27cc374807b05020d5a12acab1063e095404f82e6848f064412383211bd90b8663a84230a790b0e3978a2513e60b844b782c31a322672397c72f130d1d160c88041045e2d040f7805a8e5f28944f982c10e4734d44ce471984f23a4a360ca2513e6278426281f1099e274c36089c28e2328944f984db06ee270a387ca2513e6137c170896e8e170cc44ef897b144a1f92083c2e5016a041a1b3c1c903661bec1b381ec8dfb0bf418086cd162e084237dc1b316911a9633786b082d305dc0b4448f8dfe123c3d286a4891f1bfc344868b091d07ce3d186ff0cea07ca372c6ff0bcd026e251849f0182026c1d38e7487ef1b941fb46f991fa3252377c6ef0a4a148446b83d08ddf23744e9852f07a11b9e51289f30db3137c4e946d78846227c1cc899c817f064405f46d5912e011c277898680f725bc4d882c30ed20ccc140807b005112c61a78351006e0d8c02184b08d87019c40d46c199a206e2355c6e3183d147e1ef851f09ed0de6172837885ab0b54245456784f237aa2a9c37d0d560e022a8c7b504f231645d340698a5601a228ec7411c7d121635f8714802f005c5ef4025804a008424c41d583aa13d21fbca2915590d66093830085e72fdc3a742cb8292027a101c0ab016218120a1c73d06b1001e003814283e709e40f985e4807f0d4401f413394a228fc4de412f88fe292c73c87b30266080c48385510a7e1d6c097847f0e6608146a8866d19820fdc2b38d7c8407292c23f81330dbe352409741338dbe1472097c47f0dbe1ccc0978a3505e6127a097c12f0dbe1ccc2a98203026602dc38288de82670b9423f8ced05a604cc1d08744845f0304117412f8dbe1ccc29f8485059604ba101c551120e14fc39982030da908be1728a5a83e3286c3858331142d038e0718eb283df07bc11781f08d7b199421646bb867231ca35ccbe51339028e0518422897b01e403a85a083471cc43cd87610ec62c740d186bb13ce1ae4325855313b612f43c5815105ca35d225ec6ff097a0d742d046b98dfe2b5435c46bb8dfe1dfc67386b99c161e42359c6430dc638642eb81bb074e241c472883a806329e401846a78dfe1a2c2f34673951a1762338c64b0c23239474440318c9a1eb446588e504b600c22a2c1f903ee15122f8c1fb0925159e66185a4874b2f9c1d2455f80f201d44a3451d8eb2367c324447d88fe11f2278c5d705e628d2271ce31120d13761de8a9e899b0344156447d8d9e113405e44518972053464c4233846617c2226c1c90ce50f4e02a83d3045e236a21dc51705ed101e0688aee874b0e946f143e1884a300c5928036866b03040ac4287944a0a1a17aca0513160b044d04287988a2812142c74319b204b4288421f8c6618c41d5421d93fa279c2b3855f001227ca09ec21f0e62284c39b89b90b5628dc4f988eb0e3620cc41c8877043a182420386111396) (ReplayFast.packedGroup 6 0x4144fa86910c9505962f08722820b01ec4f88a2513e600b432e8071130e16ac08285ef13860a8417041058e3a0b0c51289f30aae1c3444b889d112a2ae43a98a9705be1d3418a810481af097c0bc8445006d01ee016807b0d421a8c3da80d70b9a1e642e5804302da0e0c12f803681af01ec0c788fc80f701ec27989c281471ed4412861080f71ed4016865d144a27cc038898704f219d40db8c030d6e27dc4fa8189088626c400088b50b7e139c1968a6f12dd01963da81b6808f09ec1ab402d808e00b44f88551005a27c403284671386011c51289f3067e139c4b74065805a27c43da8065008623f40c785cc80cb00b44f887b50d5900b601689f500ca1cdc445406580ca00b44fa87af014601c44c38a2513e60b144b780c51d19019601689f501ae0594167899d00ca09944d8802d13ea1ebc0518071130e01ec19988e50696222c0ee824682cb01c44c38065005a27d43d7804700be059403d86b882cb00b44fa80d79d0e27da03dc9b104fa09944f7868f08ee0ccc59c88bf059222dc45a8309116220cc122828e80cb00b454089f4805b011c51289f300e2261c46e8747005a08c44fb8ccd01ae225c36a8ab915a626c448d807b05be019203dc2c3026a0c543a7874d196a050431489d3052e02f437181ad171a177c5e08e3c80cb00b451289f30e8e028c0238071130e237466480d7112e227444a86d515721d4c54b8a3913621d0448d807b0c52187c310820b02ca01943a783090602066e1058205049e00dc1f68cbf0335019646e8635075621841e88747199228944f985ab0dd21454265824300ca092c262857a848728944f986e9085a109c332803706c2029a0b2c20b040a1d0451289f302b60e6401b899d07da32fc0cd8d3680f72ae43a38cc9144a27cc03889870b561d2c08286650cce0594297840913a6227c4ce839900ce206c133807b0d3905963a38cc9144a27cc038898711ba1b5c1d541058e8e332451289f30dd2237449b85bf020a0f440b2884f00ca2d7c13f4105944a27cc29784090486274a016c74700e2261c4f788f9020a035c44b8ab905be31b428083150a2a00b20b2c1650dd20eac1e88423103201746b64105808e04144fb402d93de18ac51289f301461a3c2d586e911ba035c23b8897113a225455c8753152e14045b9855d0b8a06440918491005a090e34a807b8bde01ea091c6e712dd038e0688bb281471a3c51289f300e2261c374844901c627d411889f7199a035c44b889d112a028c55c8753152e16ec16f812313de11dc3158c6d0a021a5434c83150bde01744e1881903721bba091c07101c627d411889f7144a27cc46e80d70daa26c466688971572011c128874d0612090c176812284871d04121805b040a2262121c41d17f9048e2248a2513e601c44c380e313ea08c44fb80d7113a1d4c02388dd0daa26c405185bb04a21a7413182c3196e199c3328ccd112e2ae43a6831506121d2c48d874105be225451c8a9700ae01540918433086a187c1218d37092e04844b78a9f0dcd090e51289f3133a17941cc86c70d9e10b418087770ddd048e3a08a5f12ae00da06bc2c301ad028e0718231199a27dc51289f313ea11243478071130e1ba444b889d112a2ae43a98a9705be048c4f784770c56014c5b986950d3215740b285ef048601744e182a10146205a091c23113ee28944f980e313ea01c446e86d51362225c55c8ccd008e09443a68309054e063c0c4812308b210743f041238e82016c447820508660ff409182fc854f28944f980e313ea08c4666889715721d34184889d0ea6112402383830702098c34e85ef13860b94629834c84a31d0431488650c3e18842198411040a00dc67d8a5f00b508c602381058f4a218a071ce87144a27cc02389f701c625bc082823111ca137c2a684610832274c4e186df12c508c63d7831f0706063c2de805b0cb21d92082c7af008e09cc4798105063e017c31c81dd0bcd0416071896f020a2392071c0e3144a27cc0388987133a0b043d7804703220b9402f838108c21074208831d138626c43ef85ef13de208454c8b3881c7038c4b78047059e041402fc7af11ca12a41bf818f00bd041651289f308c2139c4e140e38f5e011c1688191064612a422c826d01c600da023c0710e5e011a062c7af0a92153c479854d064e344a023c32d00e2261c2d58a2513e61ba408289f7046227d4666804704a227c422f8467076e09544e1899d13622f140008827116a0e641ab80c484a3011c51289f3020a27dc11889f5199a0cb403889870b561ba446e868f04a2225436a8a97147226c42df834104aa199c4ce845b04f6002c4e180c5899e00a2023c2a7020a08c466689f7008e27c40628250854f28944f9810513ee08c44fa8ccd065a01c44c385ab0dd223743da89f104a2225c44a86d5152e28e44d885bf0ee62b341a08667133a09ec0058b5d054e10a40148809095e21040e1c19f038509464f880d7944a27cc41085ef1386314c36083311c3a30da062ca2513e627d41968071130e16ac37488dd112a1b5454b8a39136216fc1a08667133a09ec0058b5d0052035c0c880c4808f011c35a4231808e1ebc11882510d6a27c2128c231020a27dc023832d04a20d2c38d888a869728944f987af0696225441085ef1386314c6f5834d866230da1a5ca2513e61ebc16486e9152e))) (q (q (ReplayFast.packedGroup 6 0x28946aa41d5944a22820e2ca2513f906a651288ea83372894502417f944a26920a1ca251415035e51287b6818b2894508409f944a272a022ca2513cd00b65128a16802b28944c74013944a25da008c1ed05ca00ba004c0090e060d5415c400986aa1cf40048011005a0bfa008c0090e7a0d54009801504b23444381801103aa12f2008c01300121cf41aa801504b21e9400840159c52084402a809e80270d5439e80090026081c00a40139902004a00ac73d002a20dc703401580120d540d48933002a34440a1873d1a2a05bc565401582ee13d46a08e851579004e17f8015060d003e00788f900122952007c00f199a19fc00940278c42066c30f4013801e333400d87210576031438d848f0dfe2cc45128a1109ea07c2008c7030f89003e38d80090022004c022812d041a003c31388bd07f20952007c01300120044022812d02560494007850b171e141c6f3802700b600dc717890e808b002400882c300270114009871d0e3612341fd850f0a210116512800900221c6c0228e4306020c1469d820519b207146bc8cef10fe33640bc81750a263794685404581ae1c74004804481af035c0048011063233ec1f98a3102fe0a1206bc00900221c6c06b83f90c3a095418340d78012004438d80d70a26051c66c820d0c4a010c69d40d78e360024008829d1a5e0a1467780d70c32082c24e82b10e3a011214ec205060a08e431240138012004438d83fb091a2a94288817f002637a20bfca25142235e4677829c802711141028d5104720bf4661825f0025003e00480110e36003c0bf812c801f140c00480110e360834007862485871c6c0bfc12b024a12341fd850b1c7e364402d817f006d0ac6512873a854f1c9c27f4231944a23ac4dc8a05022a0444118407b8e6e11fc03d41b58d9a1b443648aaf1786127c66981b502d1065e5128ca08327064c3b24105832e041214bc00900350a3e275851909f509fe30485450c0d094e45b856d1051069e0d38c4c84a3158c1228ac4849f0e24250424b8fda2f8a123c445087217120d4c73d0352310c165861a848b2ae461d40b381660a52042c5ab010a08242b1801b0f521b7439b855d043a0c7424387670b26143211dca25137108c61f183df0c0906e613a823a80f71b745da401b803601ea062c3470dd9006e06289f7144a006c4f981b90b3a07c2062c01b0ed6167c06281b9803608c42d281b90e0a3952118c1b90e0a077641e84f48373006c2cf8e850b421bfc1ae40c582ee006c4f68a2513e61384062843083431c1474e4197963a13d204ac19d01290416398879b163a1bfc082407b803627b451289f309ae01ec4e941678dba1cc43cd8655010b1b74398879b0109059630f8bbd0d6104ce0cb81ae801b00342f041238e021e8c09184f50cfa2c42091c7a3170d04163c8835115aa00da062c3b91385029e1068e6c802b052400a407b803627b451289f309c207c43e589c280e30b5458f402d85960c1a00dca2513e600b432e807b13e2006c2ae80a713ee035c03887af0b6a33241618b150bde270c0dc89d309be13144b7871113c101c651289f300e2278426784c505ce270a038c07100f628944f980a713ee006c2ae802d0cba022c12e8253018a0e141c182bd162a04cc18e8ccc80e301ec51289f3014e27dc016801b088a157432e8071130e06440c4896f061e00dc49f82c504b2031458a81330eea3332062c9f1144a27cc2f78a7f1385029e00d802d0d1620da00dc0a713ee1e9403d89f1005a01c44c386890d16123c33f80370e361b44675816713de06244fa827d061a18ac161801b014a171c67086ab037a160c36040a780f627c4016865d144a27cc038898711ba077406289f519920b0c082862b0c6e18d44f78165048a048c0c8823103421a04123899d04f6092c1e880a70b7e22dc5be87c716ba208406885ef0c1a270a125c135062a016c5748d51035a233c2ed40a780e200b432e807b018a27d44f881050c5627bc0b28a2513e609140ee8123034233ec60d80a70bde270c61782a305b9029e038802d0cba01ec06289f513e2041431589ef02ca28944f98cc9058609140ee8123034233ec3418c1b0e1a225454b865d144a27cc3748681006e091c4ce8339014d091e16882b0834301c4016807b13e203144fa81050c5627bc32e816503ba048c0c882470341029e053848b0e0a257a123c05900ae3344371824b0b8908c60ee80c513ea0414091819100e200b432e807b13e218ac4f78165046218d431b85ab11ba14540d084910dc6132c2e280cd026a091c02c824b8822347c5c780bc848f34fc33641a193a628944f984db098a270c15089e0824728944f98071005a01ec4f8862b13de19740b2824512de048c0d08cfb0db21b8c64f412392de00b403882470246306c66886e3017a08146a882fd087e233c2524247944a27cc67d85470db1068651289f300e200b403d89f10c5627bc32e8165048a08c44b786d900e20682122c68104a9068660d80bd048e09141d0866d040a0682122c6e30489091e05e86e3074e09162538c0b0601090e0c485c682cb05944c34231930e1d040b2c9b1000222d40b240c583ba28944f987af018a06444b782310c22137c4e986df0ebe1b4468e4231944a27cc062819112de152436c40c5944a27cc1188549018a274c26f896e84631ebc2e341dd8c52) (ReplayFast.packedGroup 6 0xdc08d865d0bea0ff43588c530342179c3f18469162607240fe847308361b24094812184b2140a08dc6330e4a06a45d8849b116e0c241868315116208ec1fa834510022edc00982bf16f604cc45f4073818a33cc1098b070f5a175c33b877d060a1b44259802c806319e438b81cd04de17a435886c7060a175a002c629000a03140de80310476031437181c50662232c16c807308fa09e46318bcd002a37e400088b50236011445288231c3605fa08dcbcd0e0a109438b8b13006e1ac408d865d0bc205fa018c005018a06f437182b5038a18a44658cfb05b200c42128255011f38c46318bcd019100c616c88cb19f60cc4371876b033606a402282b9006205fc29c847d1c6209e46318bcd002a22940908df904a61bf46858b7d065a0d140688ea503820ab2018ccfb0bb20d04383855f0812069c17e81270242300c4a3805b0bca10d41e940058dc618a4002831d0902023a002c0050c52066c19e8031050e050c61683a7074208ec25484b1038a158c3718d351c620e7c2ec805b116a06cc09a808d09490016314819b067a00c414381430c5e30b41d383950e4a08ec25484b1038a158c198809f0dc606a4002847b0b9e0f8c69a8e31073e016c45b88b5026a1f6441c813d06ba0eb414781f90226108a258c6e309e112a6371844309e112960d4813d0be20d72240c9070dc638c219ec9070dc618a4718403b8e0a0a8c1dc833d0075111e2308bb4801309ec11d800902fd0d76317862d07550c06024887b0c750b4602284c103890ad631482b5047609f457a8014856b0ad41ae817e856b0ad4180871300590ad61808629056a08ec170827d05a2005448b8e46856b0c043148af7002a09ec0bf82d1068230bc15a435d84f614e400a435187ba141a180c013038a18a426c8145185e075217dc12b060109d63d6831d04262c1c3b28677078909662528481006d08f622187610ebe12a447242138f5a2e9a0dec19b0c56050a0dcc377047902fe13a8cfd0d5e02fc0dd81b8817f0964109404d809a262400a84d709c2260c1988980809b2c2c3d280bf009a1bfc33a885482cf0cfc60a404d817e1e9400a81bd009a059c60a8447190e06441ae82fb0f3200da0dec98d002a17bc2478981066206f44c1823d898a261205fc015069e0d445f680bf182a013428c898d0bde1bfc344806b130102fe1a7883717da1e940c880bf08be17242588566817f2fb41a78837017e26040c887a5002a26342f781670f322db411e4167802a01342238837182a26140b38bed017e0ed6267898082cf01344c28015088e20dc60a87a50a22131413984ed130502fe22d8bf2809b01341da898512fa1e9400a86e9131a144c44b889502ce02fc55c8a3913220cb41a7834717da20dc4bf8acf1256294c0e0896503221bfc2cb86890bda35dc21a8b748a271c3400a43b5931a00541da80bf0e190ed62c4835117da144c4c086a908b60ed45f98cdf14cd144e25580150786139c26d896513060644091cb35047901363d28279009a2614091851d17da1e14289451d8b12349a026c04d1302133c00a451984f21e945f6867b0a27117c35a44478f4a0d3c1368510836b13844c441679d0e262400a8167088d02fe743889715721a3c3d282971322144c4c28c870e02162434386c91aee145429080bf13062f0c55781b5173630a466983cb02d1144e34785130f4a1e043c98991112e2ae414b86ed0d161a246bb80370a2a14840c489830b920cc42b84513906e0054136851305ca134a289c837069e1e9400a83850322134e26989648a230af46638c1484d30b941c38153021101c6045807080bb0174134402786c6009a1f6c72b07d9143e02a851c89d313a42d4450d89d21692285c4e90ab114262748554880313a4200401b8a22006a283c5090035140e286801a825304a400d412d825a006a27fc541003513ae281801a823f047c00d4125824a006a095c12b003512f629f801a87df0fbc00d44a98a86006a252c595003512862c2801a893b160400d44978afe006a248c53b0035123629b801a890f14d400d43f987f2006a240c59100350fee1fd801a87e70fcc00d447799b2006a230c48700351116240801a88871cd400d443f8e86006a218c73f003510463a3800f18ed09fe395827e827b1cd409e42538e3e094a023c2c1008d102600c867287fb1c742b643f78e423232128c72104a1026e36f809a81271ed4049405180ae01420abc15714b10e7e161839e804f1d0401343ed88e6147a197c6f1065d080e010820287c31c1c1f043df8f5e2fa21e7c6e31a3d0d261a48b50815b1bfc056404b8de6012a026c7a30099039e03a80e682a3010c0a8425d84ba20fa1d8c70716490e0e3708b0c86df0d0c737436d9be203121b1c74118610b1e163817e86bb162c59943579c06050a1aace6900890d366f980148697375404f43279ba60512191cdc903350c7e6b38208861f35fc11d4307943205fa182c38d1a890bd61ce8caa828f051c00d42ed8a26006a175c7290ee50b9e51282f4843b289410e41a3944a068a09eca2502790b8651282ea803b289400e406f944a01ba16eca2516f106fe51281be85ab289464b42cb944a0ec2164ca250ded0ad651282b4858b289470542c3944a356215dca251ae10ae65128d5c853b28946ad4285944a30da108ca2511d9081e5128d4683db)) (q (ReplayFast.packedGroup 6 0x3d60bf8c1501ea0ddc0f8420386520f5200bcb93002d07be0bb827904061ac20bbc67701b905560c28c0281eb0ddc07a82bd00822c9c0c88bd302ee1d1416340f5857a07bc020817f01ea116c0e6803703920f5c1ce821881eb305415e815501ea07be0c8804106ee07241d9821917a505560208191021a2c9c1bb8a4903de0f641ed8bd3042635040b4874502aa107c285813884271ebc47985cc8407117406e41d98f5a09e4583865311de23941bc41d7824a006a0e7c43f0a0d06661f7838f1b82016a0b9c43f025a140a00cc019077a122c1c94139891a124402d40818f6a0662002cd350009003612a8380800b00140068081087e222c06281bd0c5204e4246849119f6016c13b87b506e21adc12a8dca82730204002800d087e222c06281bd0c521154088c7b50942090a071c45f093a172205fc43f05f502060068081018a1cdc4458004815b36e401b40918672108a040c081008a06f4056800d000a18a40188425006e1ed413c818915c632ca040c1bd01020824056819b000a15bc04882090ade0aec0a2852108e61cac0bf862915ea005413d84c7002602fc27b85fb04422c6205fc839116a04c2048c081057602b40a2852108e6066c395817f0c5217d42fb8af509ee0054712885a810306f4006808100090036002862901c611040cd80bf018a18c431982e104760994056814502fe06a410482bb0666003429081cf116e05cc18885e10b462b3410f866b0aea108a006c2bb041202fc06280e305c208ec13280ad02fe00140cd86290222115400685cf0ba217d42fe83330bc205140d48629116e22d4429883300020bdc1778cf102721d242eb821f072a124c0488498801b056c0d486c50fc61fec45b81d706660bdc1778139001a087a088c00501c602b40a2862908e2011424b81110d9207643da85d708aa06245d18c6283b304443648005015a05142388045092e038c31484911a02119c2eb845506f6047c0a34111800a02b40a28471008a038c3828471008a125c237811105da140c24681d9096904462388045092e11bc3da8111031e12442e341db857e004a0ecc3911839044653b84b8817f1d1c00280e30f6a1a3c170823b04ca02b40a2817f033606a43148cf31d0e08f410482bb08e60ccc0ec80bf002606440ed8111080a1034205861107be0af410185fd03af1f8c45b81d684070ccc23981a904060bdc08a81130bc222dc45a885316fa2ebc41c828309320aa425d83ed095a092a101c8331741076e31482150446086c47982ef014620cc2ae8ae6817f08ec0bf80051d0e082419982bb0c52038c3da874719e608f434782e104ca02b40a2819b035202fc08882150446086c47982ef1d1620d400a88b105c502fe314800501c61ed43a38cf3080a184447280bf11e5076632e8bca83af17e42f0411188e60c042918111039e20d442d82f70bfe13f2071c0050c5206f406280e31d160e0c47940e3847605fc00281bd018a3a1c1048333015a0514445844308e60aec3d7819b028618b43178cf305c209940d48629002a075c40e80e303b20a2c0b987e3175e174410141d99c6223cc2ec8765035a23620ebc8310e5a173c2e885fd0875038e199862d0c5e18a45d6835d01c60c243b28515039e22dc59c41cf88e62ebc3f185d10bfa17ec28b87f681c711cc14880ab02e62ebc07187e282e720d445b82f105de044c08885f903f20eac3bc85730845038e2e88492815b1b8c0028629015a06f40628549193e1842056c6290dc6175c0028629015a0e9c37180e30a96318a071c45503121ed42e3827902d902b60028629015a0e9c3718445090e128c11a85d8815b18a40568441041102b61d3825b018a0c8400a8cfb0476000445a882702fe168c2ae856f008a11fc07180150f6a05fc5c18aef03820af415f82790512004a002c005041205cc67981bd0f4602b20b9c00504121bfc31481cf0bb2289c33a85d70bca075c21a817283af075c35841cf800a08240de80c50e6218a42eb879b0ef905ce1e58b12827b05140e282cb09aa00b401d809e82370bb4281841507fd00163b58005020f0ae430a82ba800b066c08d81430c5200140de80c519e604f402988b7116217640d685d71c622f3457a8015028a0ad4083807900ea05cc2638b7b008a05fc3828e59170905ce0e2801305ca29240208132820f05140e28173028a06b40cd814300a622dc458876b034e05fc5bd801316fa33740e081db055a0344099839d07aa062c08341a78e0e073c66e413d9c6217642eb8bcd065a04f40ec8079034e084c11d833302fe1c1c0e78e4884271cdc6a488d51585076619685d7028a07641c68d6508d62e146a4817f066608ea0ecc76b1a7a05ce38282d0827b0cb469a839d07aa05fc1948333019208ea08dc76b01de18a400282b50336046c016832d04f200c40a281c5084a2e1401b817f066608ec09e81c903fa05bc2eb85d903b2079c0628529042638b41ce8cfb011d05be38286c9091238a41de816f02e612fa109c1fd039200c421280370ed603bc13c81a71d56122409386c9087e0bf4589856306121414358413d838a29fc099c4d5013d004613c8011053503be15c82bb08c6073c07783e0823718a4018814500e60b44212811b006e05fc23181cf01df03bc55341298982011208dc1c50a5209e43148af5002a1c940d48705084a) (ReplayFast.packedGroup 6 0x3c062806b0b1a06443d2807909da0c9c29081d70f260cb41a3823b061a1d44451883105de07d45f984590866196c39c862683af163434284391c72172203cc273047237aa035c0df009a0b0415f801300f20714035809f0992011426a814508fe02ea035c07900ee1bfc344806a83471b7432583290345044e06f81130b56077c00a82bf0026075c04f833103cb0ddc01641d781be077c00a82bf01ea050c08985ab063e18a415e81e5156a190c00780c501ae075c2ae821d0ac6118421883f905da052c28341d788a60f0c09a82bb084e09bc33381d71536228c4568a9710da21e403f85b283af145428d852908620fe40a2847d03ae006c6b9890a84df384c5a6876f08620fe428a8529116a0514000847d03ae08ea0f2c11301ea077c0a1845301be005415f827b03520aec18f8629057a0b9c143872504de03141418c5b0a5a079413b428381be044c0ef8015057e004c2d582450439073e196833302a2073c11d42778e4a2dcc62d88b5117214ac55c875305be14cc34c41e5878609ec2d5833903c909be392814308a60f0c00985ab0576192c0c5808503cb1dc445b8b7d03da1c141df8e491caa38040e084cd097d021632583290cae18a4196833302460e0411d82630eb21a640428b9483bf044c0ef84e10695077e0ef8c15022608bc26b832683bf305408984e10696010470e85e308ae016a089c0df02260b044c481df06620d2c06584cf130903e602a80c10616345c08480f90179077e15e80df02260b044c48c1503220c9c0ef82e7156a08c4020845b0b82247c63841df864e037c08982c1057a26240f28991182a064418f80f51ca20aec2f98e2b03be09bc02d8e3908b21712137cc151c3a08c626d834a83cb195c1184113838a044c18f80f5156a0a1c173864b018a003c06f8015057e004c0c8827b02860aec03c80770c520af413780591c3a09cc61e8239024607040e4837d0ee22c0c1af88b7116a14545be8ab9055a31b418a81e50dc611f446941e58a2a037c00a81a905760c7c19381df0a4214bc0f28269008a120c0b9426f956a0b9c32580c501ea037c00a82bf002606440a182bb063e016c71c845908420c0c0e5832703be1712134c6cb1a8611da0f2c47104f603641528771116e22d45d78ab90506124c16f83aa83bf157424e852118b5072e371847d093d044e0e280df002a0afc009819101ea01dc15e805700aa044c118865b04d22f4c02081e503be1a0472485e90d8e05740e5426981be005415f8013048b0efc21742438c521d04218861304760ccc000830d116a390438a855d04420112118c07900ee222c461805e8227037c00a82bf0026044c3d7811586520de2089c05700aa03d4314865b018a0af406f8057002a0afc0098191063e048c089804500aa037c00a82bf0026045424e8e55090a05740a241158d02011402a80df002a0afc009819100ee0af45e98041022a22d438a849108620fe41218288822b1a0406f8015057e004c0c88ab900022a6c11d85150e82171421984351462179412d815d090a0c9a089c5870d02088207ac62901be0af413c864d11fa193c31e813505ce03d40898115002a071415f80930025045613c80df057a305416080931311044e15d831f05ce003c13c80df022630541608991084a062c18f807900ee037c15e8985022a22d455c8a9b0e9a0b3428a8309064e0cd41be835f048a049208acad910460cb44bf8cfb06f9044e00782bd002a031413d82bf0026062c0898123084a0452091c32d06660df467d823a822b16ac10e80450ee6390445a8309061a2ae4260823b1536051409285150669044e2b18e130aca109402240f5884e18a415e8297009a1e8c33d82c1029e2ca435a81a9018a0cb41a3809f0892117c11d81c50a3630ec1128d07115607ec0fb81f904620454089842d003a0e5c1e840df857a05fc60a80f50696048c4d1827901be26a43d1803f04e21934327814f069e00dc1328093133d037e07a834b02fe138406f42438d9e141a10dc037180600c460288cb08d1060e1fc861e81bf05fc0c189a70246268c13c897d182a1ba415e899f01be06443da8e9301020cb467d821b132a000445a82eb0aba171a0c1c76b0246268c13c80f502fe25f460a82bd180e1b7432681d906e2060c4cf80df0322028c74941838b562c4a091c17f01ea0d2c134817f182a064407a834b0d1e060c4d484cf09b60d5409189988307090c0bf826f134e09dc2df865d03050a2e02d81250a050a261e0844d111e11dc09c85068443068438285e70392122c331418381ea0d2c0bf8c15099e0d540c1822084ef09bc4d3817f182a064407a834b12fa0af445a8001099e136c4ca835513322cd411a836f044109be0bf8c15032203d41a5868f0f5e133c26d8355133215246f18c890b9a0e9c69c424381ea0d2c0bf824304d313844cf426589c205fa12dc13908ee094e1fc849d0a0d092e67d86e304460e9c05e81b30bbd090e0bf8c1503220cb407a834b057a133c26d835513321b8c59a82351bfe08e471842358dc60f3c060830a84470c6418d83ce844305fc26d8307133211fc382808b019608a210fc3f30a0d028e3da88e506520c744778e9908ca35cc6998e670145086e184817f0dd214541ef8043134e3a3c357421984f229c438284650972171c13488e51685042e0858db50b8d)))) (q (q (q (ReplayFast.packedGroup 6 0x17e13c88ef0f5a0452027c0df182a076c00a4019824a34ec0ac8477016a0fec00d400d81be003460a82c100322ad4323804f0dc60304117834b08fa014e2708d171311013e0068019156a0c9c60a818b057a08c4026c0410b82183437d809907660bd200cc01901be0034160804d182a01ac15e8bd501ba0d2c02784db064d013e47e80c101ba11f4371818b0212394c46085530baa05d4027829a80330064193805306620d2a029c019064e1b8c06f800d0582305415e80530ca223f40c5805f1312059c3da8cd1062e03e202fc04d132619344c888fd01820f0c37186291c2611f427f84a280a70f0c06f800d0582014c00c8327182a01ac15e81b50322017c32c86570806084a02fc1910dc638ac23e83cf04e608e461e823706fa07241d0804f02ea02dc084405380320c9c37180df001a0b0460a806b057a18f43228ab50c8e062c11780c10696100c270898919a203e40b4810880870ddc1aa401981be00341608c1509b606e41a540178082183407a810d006e005c0a9879e801b01ac06f82bd002a09ec15f801300320c7c15d800d04f2193447e864f0c7a003c062818b02460b9c09a8013035218a402182550476000418687891a0e089445a8e41115205840fb81fb03f22ec456688b1084610b430187e70ffa1f8c0d78475012e02ca021c18b04f218a41be8385067e0c2418d869f1c8208ec2ae821d044a061c0fa8ccf006d003600c82bb063e037c00a82bf002609ec0358629057a050c02f800f018a02140e280d7001a06140c58037156a09b417382871c26010c4518a9710f22ce45b981130476157410e814f02a210fc23084170a0d010e062800f0e9a0a74184825506fd003602f8019010a035c062800f002a01ac31482bd008622d455c80010e9a08ec184800c8087017c00c808501ae0714062800f02860aec18f80df002a09ec0358629057a21e4021826d006e044c0a8838100a60ccc11d831b19f62ad420b82e7050e2dcc709855d043a11840e74053838a014c3b9819b0aba08742b18ab50862118408f8502822718a4196825500a61dcc3b88acd0476066c2b18667082610b418687891a0e089455a87f5101e22a4649813511622dfc14a4043838a003c1c38385008608e4196825500a61dcc195819b0aba08742b1814908621184281408580be031400c800f02860aec18f80df002a0afc009806b0c520af40c88085006e09b409488b5023a0df4196805302262ad40cd411d857a18a400a805f001e006406280df057e004c0c8806b010a00dc1368129116a0aec18f8239023a08ec19583330225047600c805f063e18a40628043057a005400780df057e004c0c8806b010a00dc1368129116a050c15d831b19f62ad420e811d05cd04a655c80010e9a08ec184834306f9044e3b987710aba19741108b311492073402286cf0d9a01042f4856f19061244283408581be005415f80130322017c0628019001e050c15d831f04f601ac314815b010a044c1848c571152228c5be8a970252191455a8cfb029208ec199822505d631d4566855d085205ec40480d1033a0ab2094c01900be0c7c31480c502260c2462b88a3152e08e402180df002a0afc009819102860aec173865b16e610742dc411381be01ac00a82bf0026006418f82bb0286017c00780c5010a064431482bd1bfe044c55a805b05ce38e420e8421023a22d455c829d017e30e40a28331039504762dc8b7282270af406f8015057e004c0c8806b00320c7c15d814300be003c062808500ea18a47158243023a22d4089808b01ea05341694113808a044c2f08131017e08ea08ec0df002a0afc00981911572000454d823b0a2a047405f833518720c9a089c13502b606a43338665085a044c45a8ab900020b7c54d823b07a2149405f4113808a044c1998a5f0475044e3b987150aba124408f850302b205ec23b81030df502160ad827b0c520cb412a81790476000418687891a0e089445a8e411152014c3b88acd18ea22c40cd865d082610b455a87f5101e088409a8c93008a0a542b78b7e80bf037c00a82bf002601ac15e864b0cae0ca402f80850f5e153c6f5826d006e2f440ba8c0908050216321801900d6017c72b832d063e0b9c39280df002a0afc009864b03160a1c1948143057618a40e28e1f0ee222e43a98085013e114c34c826306f21d640f68705034239642f38171039202d40ac408581be005415f801300820d9c2d3405f80320c7c32182e701be005415f80130c96062c14383290cae050c15d806b057a017c1be81c504c609b401b808508a6027c1988327025203d6072860c810b1c943148699010a0faa00cc1a300d60b1415e801904f2193c3d1814e803301ac16280df002a0afc00982bd01ea0714089870103ba18a40a182bd00d6037c00a82bf00260b1407a81c502261c040628297187622ac3a98e1f0032098c13981d7084230d404f845316ca1a640378c3283af1bb432d4019857a01ac06f8015057e004c16280f5038a044c3808019030e20f401b4187830a2edc0728239149e05ea00cc2bd00d6037c00a82bf00260b1407a81c502261c043228417084220f400c8037030a2edc0728beb02f61cf424482f901ed044e02284c9013e0cc4260832681eb06443d2838502a209b401b8837030d01ae31480df01ea044c14b804d058209ec15f80130346) (ReplayFast.packedGroup 6 0x3c15e82df0c6e22ac4518753152e1dbc3b885e10aba0cb411d83c70d32098c086812306fa036c23b80570239007e0018515009e009c0c882bb063e010c062800f013e050c00a801f06260b7c31b88a317f22a5c22485b90edd007e28a804f03220aec18f8043018a003c06f801504f606a400682bd003e22dc45a88b916fa00043a9823b006a039c34a869b000a18d4131853300b6040419c82410a420ab40a280d1019a1b8c125815d1a1e0df45c680b7014e095201ac043018a005418f82bb003e22d4000823b11721d4c43b88b716fa14540278191001e003406f82bd0892112c2278035009214840a280cd0dc6171402e800502021d041258c4902ba221c0458b8d09d202f4123836280bb15740d4840f0fea0fc40008839032209ec34b82630a6604a403083390482022c156804501a211e406c8a471a1e045c05b82a7032a093a024c0430352012442485ab018a003c06f801504f6003402782bd00b6132c1738005175e36841f28533047e182a01ac3150a4e00d402e401f8a2a013c0c88043018a003c00a800d01be0af435d876f0ee217842ae833b0476007c22485c4803f0cb409085ab035203ec073801e82430644202852f0a4a33ec0a2843f1bfe057437184450da5039e18a852717f200d602d8004803f14cc01a83d10d361f342168885003e15cc42383c9092a132a03fc6bb0ede13943b8405d8e9a2fec4518a970d761dc402e833b0d85000e0138043013e01fc02180df002a031418f8b4f04760aec0a1800d009e0af409081350d26000c5a680db03662f3407381c90d8e337209ac04302860c7c15d80c501be0054006804f057a04d462d8003033504d60218143063e0aec09080df002a013c00682bd0006010c0628143009e0af417380050a0222ac3a9869701b6098c08641218896010c06f8015018a2d3c11d804f0322003415e843f00b60b9c002850118b62c0c455855d06720cec3a981e300ce206c1e38da104c6099c091810d042e123423b83510c1501fe02180df002a031418f8b4f0476013c01381910576003c0a1800d057a01fc037800305ce00142808c5b160622ac2ae832d0ea61a64131837d0246092c18d810d01b61234134811d8a0e06640b9410d836607240f54003818a2d3c11d800f04f606a42f9805b10ca018c06d876f05ba2d3445b88b506260c5431a8839081e01243fa800280c706cc0e48dee8007212406d808d008a11e427b84f90fc60e241f385d300c6000c08b408d8116023206dc55d0ade0114046c48b09061c14331407f969e08ec0c881a901f6336c002805b0202023403f88b511722ae43a98c4b0e9d01fe35d876f0aea15cc03f408d99b600145a7823b0e8218dc31a827b03520cb412a8771093622dc45a88b9062a2df441c875307a2103c34d87ed0fea14cc1208061055a39ac10681e107ba32fc046811701b613f425784fa820309cc18c82051c19016e0c880d704aa016c18c8dfe80b71d040c8813901f20fcc67d801900b503e63a08d91171e00dc23b84a10a0d035e3a083f90a1e2e3c12d407f99b618dc31a8067085a206c1e88267062a0bcc34d402785760c7c02180c5001e050c06f8015001a013c15e81c501f2011403f810d0aba158c2b5856908c2009c06b842d06721aec45a800104760404581811d0009040628a8529012e051206bc00d00860054062831f038a037c02782bb001e03e402282bd00fe04342b18461004e15740a181a901ae145429685290a560f440a282df11462a5c2f080970475035e0068043002a031418f81c501be013c15d800f01f2011415e807f021a158c23080270ad215ac2ae8143013e114c06b8705169e08ec08e82e7000a140458188ab11460cb419c8753152e108c34c881704c604f402e838506fe12e410a810114c9047643281130d02095401b818501ca0456095817a8227219421883630c3e0fe41fd83f304aa00dc67d8358804f15ac2b1855d02861974143876d026a10c430f862107f20fcc0fa811303a608ec013825516c1044e21881a90a2a14b4295850307a2043c01386371a0e08ea086c143013e071422980c5001e06a408981150a2a14a4295851b028a118408683d106260b7c31b88a31c822a5c1998b730ede08ec0cd865d087e21940138120821b050c04f81c508a60314007811d116a22e400087530476043421f81370cba0a1c09a815b10ca060c01b41378d2a1a6c00282630dc603346148bc3074e030405b805b19f606c209ac6670d79047635d88790d7a1dba08ac1130b661b6c43588690cce199455c8a9705be2a6c43c82ae822710442968b8880ff011406b81c5018a003c0be807f062a104409f813711462a5c418881508da08ec2d782dd0ee61974143832d0e820e0430f8cfb07ba13ec1f9407f838a03140a181a901f6044c2d6856b0ad201fc3338339160618d431b85768227035c0e2814302fa031400780fb0b62044c3a782dd1146199c3328a9710f201fa089c309061a0e0411d824504a90436037813d0dc62f3474040f98992027a07ac68103050376212821a809b064402640b58dbe003427140b38f5e37ac3b2827311e5014e04582288087010c37180df0582003402782d9179a02f405b83311c62014c1a54097888a1b8c16c8bcd02e502160bb8ba680d711fc36f8e31120e026a021c04f064e136c1a584c50085)) (q (ReplayFast.packedGroup 6 0x1463d6864d06e21b74589404f809e019436e864d179a122c58387ad04f20dc45d38c031c622c4c1018b2d02da2eca027c8c5009e01445408105012601dc16a888b0166029a027c105009e005c104806b01260b0a035c04f012601ac038807b86ee0b2a038c017028a04cc0e2406b88fe013c03880df00d501c600b81c500060824027801500fe005c00981430662027c229817f04f60a1c0cd80050352158c03d8b73047622dc45a88b906660b5c4588b7d10ee1e9c3a9892b01a603545ad8699048209fc0cf8006809f1acc00b81c50dba190c5e6814509aa010c151809e802f005c0828e8703e1005e02780170ef6013c00b8a0106621e0a027c8c5009e036c00b81e500e2013e02780db097a111404d40dd9a6a000a027c04f01b6005c0f8837718f901c600b8c7c809f013c00b89fb06621902027c0db06a61acc19880170006037403888b716fa1f1c0f8830f01ca13844cb8aef0096013c06881c10d9a30847248cdd00ea1432072c0891389013e359833101b611f402780df8cb2339404d40dd802e01ec0f840db802e07c400b82cb002e0e940ea404988c2096402440958e52012c577828106660252024c0490a0604ac01b4071873e158c21e89b2802f005c028888b0d9a0d2406d813b00e20aaa06dc28515060b52020c9d909b6272200bc05111161ebc46280db03220b9402080b30b9a171c0538437002d02ce74c87550165029e0c886dd0f5e17342e384370ae1010617281910f5e0aac7198041014d036e0288a81050a01dc16a405191161b4436e87af0a92071c24f8051074e19c2026c2e5009903660e1804a819b1c14065847f0f96114201ec88b0da200f2061c145038a135404f802d0e020b2c09e83b9034a0a8c62985eb0baa243c344825d1d4500c605c803100f902ee0e080c2816b04ac2508502814f23cc085407798a60ee438285eb12da34f424581fd00ee1aa407886590c9623cc0c682468147118424b84b4812f1184517409397ca2e1412f81a680ff1b74221844680e711dc0b9406f86460ddc4b9401b824a006c24f40579302139c4b2401b80362d4c281404f8dbe175c71883a7120e239451a404987f2141a021c4d9002500fe3828d82806b14841d4400d80020ccc45a82ea800700d401f8003001a0124027403f807e00d4021804500060034279809f00de121c02b406f800600343da8ba70086000c15e804f0e32064401f8297067e028c062801500de33ec11d8001116a003c19687b5063e00d4103865d0ef21574644406f8f6a12345f580e304a900fe021804f001a000c01f80c50f5a09e46798ba70bae07641b88177036e358a024c1ef03d900fe021803f0476013c0068003006a09e415e81ef03da0cfc0498254807f010c01a8045009e003406f8015000600fc18f856f000222d42d1403f84f200fa01ac00304f200340278035007f1e8c01f8270806b0124001800d009e0af401a82790e0a01bc59d863f15261a9201ac2bb063e01240018043001a013c15e800500de07140398275018a01fc01a865d180619e412880e5068a096408a4035857a013c0068003009201cc0378043038a1c1404f82790d62025c12a84690436106c20c80750f76122c0b78c290069025e1df8c5080ff01bc0c280dc80e70af4027800d000601bc021800505760c7c02480df047601fc5d3815500e501fe19981c504f200543d680c5003e0c34683884b1c821974087855d0d620e2c628814708362a4a039c043057a013c006800300de012413c86b71c2a0e1c20c8beb0836378c3a3807280df09e40c887190f6a0cfc6088093180615f42c5821880c31eb41b28d7306be1d941e28d328093000c00681ef009d007e0008ba08007000c0278377003e000c02782bd0099007e00183310059000e021800d009e000c00f81c503221ebc05988e50dba1e5c2eb401f803e0c7c0218003001a01240a286df00c2352411d8143013e114c06f804f00fe0b9c0028b9700de12c203fc5ab025e07b2030c0030086012405a81448093010c0994027840a354412a84eb1b8d007e001800d0f361cc43a3804319e62222001c0030086007c39e848f004d007e02180c50006007c02440278dfe20f4006804f03da009c09e4049818a005411d830d052e0a7454585970389007e021801504760c3400f86ff107a027c06f827b001a013c45488b1052a029402481c5091e1b243688bcd1c62023468b804500af130c19340498086027c02784c9008a009c01ac4d5064d009e23e80ba803f0a5c0218015001a06b414685d90bb61b243718395091e0c9c0e2852915be058a001c043001a013c18f802700061974143801f0c46187c36486cd0e8206ac7188e65041d007e00f837b0dc601747188cd0803f176c2eb81b30d8e399404683c08007009c15d831f00860314007809f028600540d4800d009e037c15e80030a2a007c037803500ba0c9c29885210a5e0f44024807f00ae1dc2024c04f001a01741938043018a027c00a88b5000208ec024849700b7130c0224057818a1484298800f028606a4196833306720cec11d80570aba1dbc45a88b915721d4c07e853300b6001434c405d8dc611f42518e3101820f3a02bc515032206a409080490a42149c0a283d1085a072c2138c690b89012604b82690a0e140c1bd812b0bb6175c0d986c71cc605ca01ac191018a) (ReplayFast.packedGroup 6 0xa404780c5028a01140028484811f01341554075803601d4198802b037d01d63da833111961b8c23e85671ca6318a01fc56f001900ae00d803f009e00ac03a82d48103136c0754075805601d4212805b8e0a014c04686cb1a85013e21287050f1d00fe21287050f1e11fc3da87050312162c2e384b919a202a40ba8e1080671afc082402b83121ed4233858b0b95001e00d803f000e082400a801b047600ac019809f0102121c0a2805b009e0312040c01b022200aa027c001104e1c14230856100be101c0bf403380a20cc40228145098e00ca015c007002a08ec00d804f1806001c06280150002209c104802b0026023c0bf83b1010200da047c769009602ec0224081818a00540008827084a01143b4805597ca05fa015c007013e006c02a802b008a01f62618144809f300c062823b0002209c1048c53008a013c0bf8769006700cc009404f8e0e346a003c01b000e00fe01f8345009d00fe3da8c03007e063c03e403f8f6a300c01f807d91fa1ab43578465075d00fe3da84910636038c056403d8f6a020467d856680231c1421f8bbe800f00fc03e89eb103e00fc00d8029141201f44f580db132626f40008827061a03a4478802b0066277c526803d067e26a4196892b0dea070400881ad14f62074418872d019e173c2e881f9000d01f601f801b00a201544e784e712f500fe00d803f00fa2614269802b00660aaa03ec05100aa015a01fc03f00350156230870500f900fe02a803f010e04ba019c4670f6a1bac01984a1092204e460186f8810f034c19884cf01a900fe02a8087011e00fc155408f810e01540008091098a26ba043c055066206fc015c487088a1ed4644802b0942115202ac7b500aa1184028870505aa01f64b680e100bd015624b87050dc6121c6448bc30906017c2e38099031e031a014c7b5017218f4710807d010e1762005c001116a209c13e8333003e002c1248028807f1ed423388b5050a1bac019855d092204e408288fd0cba3252018c6e311a5006e077803f0062051400d81c50412005402a889f02fe09ec047863d0279023e2398563018a066c0028251006a18041fb405588e608242b180c50a360054347823b0422000418683e9197a228c413814101ea17d40474031807e006c1048331038a158c00a80c504f200f40bf884b04f608ec02a80450062066c002814b04a100c6337863d0e82059200dc03f0036082406281c5028a14a40188005059a22a45be808f01a200b2047c279002a031411d82c910de02bc0d68013128603fc0ad401b807e0824222833111961b8c00a80c504f2318c01e80c109fe05fc002808f043a003400d823a811f1b8c4658c6309fe11140628705084a1c5c12c8037023e051c281836b087e129c05282c880ab232c67d86e318c609e43828425017a1c5c2008255006e137402a8181011e1a7c65940558dc6232c63180550e0a068405e87bb01910346382871704b20342084c4e101a9006e21f801a807f00fc03d40d1887e10942308255006e04ac176850302ae1054068403184f219bc31e86a50182044c0188b570bb61b1c1e585e480f700b403d8c7c807f1b8c4658331007e318a060c66f02bd00fe23e81f103aa00fc172818b01820384084409181d600044d64069912e225455c8a970822213403480910755057e31e815e817b1b8c31e8b8d179a02f20afc43102c9026e04d834102be0eec334416b85fa0bfc60586c9178505a6222848700fe059c6c5803704aa255a0b3c43104a5056e0ad801080931d0454d8c3b0a2a01220b0c1cd0d060d0c1058260812304541ba8105020215a4048415f8e122aac1a48e3481eb2054215815f01e9056e0bf81c10095003e00786ba806b003c01a4017802e0db2023c00f008d0556007832e82a7003c2ab4151802e201a0a7c00f073100a60078028829b005c6d6414b801e15920a4c00f044d050600b82dc827f003c55d40fd801e03f209dc00f184d04de00788be826b005c715412f802e0ac2094c00f1969048e007829e8243003c49b400b801e002a08ec00f05bd04660078b54822f003c3f14115801e21e2087c0171685042e00b865a820b003c3b74101801e1dc207ac00f09f103ce00b8a0681e3005c4d340c5802e0312075c01713b9039e00b8a0c81bf005c4ff40db802e285206ac0171399034e00b89e881a3005c2ad40cf801e0bba05ac00f0ea102ce00b89ba81371c241a4809a816319d437f82b304f21ad438b824c810b10fc04240a7801e18d429285568137022c5cd40978e821c142418e65011600dc25c80eb041a3202049ca39152e0ccc56382ea810b03d43f0407f887e02d203bc0eb02f500f601e839b005d01c66878b3701a20aa40bf400984fa0022032c00f062a14c40588c2680c3003c18a8abb0282298a02fc49708c212e2028c497012d013e21f812b022208ac09c403d84f22d2a007c00f002f005c032805f002e193458386dd179a1eb4174827906e22e9c11e8051007a2b9402788e508021d843b286d117ce14240678c03079a052c5968d0a80bf005c3268b070f5a09e41b886dd059e0edc1bf8b4711c900f608c803c809f1eb402f8084807b09e43d686e1064a0b6c43380f306d2079c0b588ef00c209e43d68ae5010a23940c94017809e005c022803d028a00b4035c2850986013404f403d809e0cc40f6803d037d))) (q (q (ReplayFast.packedGroup 6 0x94371847f01962f0c1118255019a05ac58b808a8033011c382816100c6122c0468cbb05a90036382865d034231443dd8b31077e348c04582550312049c03b40018016000c1048015018a08ec00088b5003201142b78131001a197402a4019818a000441387050c2a05fc00f8aa90095002e001800b008a004400c806b02890066198802b037d002e0088003000a082400582870032125c2308705087e006c6e88e4b06b604b4176401b88c21c1421f8d3d077a046c09585b7025900660018209002a031411d801f1a6a05fa005c011001605a40178cfb0032035c0428255017d00660178cfb0862191c55a8139031e04940ac8019004d002e001800b008a00141048143002a031411d827d0002209c45a803d18ea0554033841310161fd469a817f001a2bbc06c8095095e045c41a400b802216ac0018209002a0314255801b04761854005817e805f123432283f301ae03e2013c09d04ae013a00dc49700360164287864707f60fe412a802680371d0423084970272006c145402d813605fc23f822303220b9411a807304e606ec1b7832d04aa022c0808137116e07045be81e900e2040c25b8daf077602da008c107002200b400181c500220514017814500860712017c00306ee04ca011cc53026500460018005066200540f681c50c2a05fc382833108fa1b8c10480c5009208ec5c68bb5037a0a1c128843e800700440118003011e0a12001c0230006004424786d10f4a00142c48a2f05aa06442c74029891e1b443d28c89006220dc0e886a68047000c008848f0662001400786c90f4a1bfc41e8837037e13b4010c0791c61003e24786d10f4a16240658b9d1d3e00dc30b8dfc80070374001800f025e000c043400f8006004402380d50102001400180e70022011c06a85ef0e1a225438280db1a6a03c437480cb08fe1b8c2418571012602cc04b8255176a088c01180f3004205342cc8cd10aba38c411680f70401000e06e800f000606fc1988284801f000c008804d001e0ed44c2400f80060044026800f0072273a007c0030022013469a8029005e003c1558011009a0b940c886e9000a1b8c23e82230076009428a8cd11c6237fc314832d02a62c0c2f78e5c804b11f401d86e3004900ee3718063006233443238e30801f1ba401f85ef001e233401d403f932e270401f89aa80771c3400784ef132900be008804d055600ae02682e508fa121c018844d021a09cc0ae4029800a00a2012c031093e01740e481b31b5e0e9c0854003800600940158011008e015a015c6150056009401d802f12f61c2c27389ce805f1c1400880050082011c017800f0bde25a426f89bf01961b8c23f8483009215c44d5822304aa025c5da89c71cba18ac010851519a22d34718855d0466072410040218022032c12a870506c205ac58b8036801f09ec374870d00c2225c44a8ab915a62a5c51c811d0042003a023c70505420ee46fb404192ce137c4cc833109ce265a01dc011004a011c02882d4804b00ac00280110322017c01d80251192264c4c085ef0e1a13bc4bf8023188d00960028011032200ec02f802b0c2a00944e785ef0e1a225c00089bd0046136c4ef40238196095401140258022014c012400f801e053c054403b8e0a00ea012c7050dd20ddc122848300d2020c0328255014200942f7806f11462a5c02d8b31008219742458bdf1566048202dc24506ee016a037c52106ee058c2808309138e306c0b0808c804b148423986e90e1a198444b889510a22ae454b8a39004a01d403d406584f601bc4d5852100ca17bc03f4083803e003432e855d044101fe374870d014e198409f8895061a0c4c54b8a3911a20f4403dc00f029e10b2037c8d7135a26fc277808880d30ddc4cb84db1331014e0088705019611fc11a805304d60b940e68c3c80bf004438284610146017c1de83bf17be014c020c2e504da0432015c0050056001430a8041141d00ee1498c530772020c0d2803b1b1639341d18135021e091a020c011000a268c4c6870505ca0ddc1228041032211fc11a804900a60dbc4db4047892e001424386e3019a2f0a00bc6ff00d100460f88011002e004406f83770211004600881d506620b2a008c1f1008e004437f8c7d00d311fc1b94047802207c437f82a318a60ee45a2868909ea3a8a008c1f10022000e15e82b7000500460088989069a0ddc2708980802300440ea833100f5004630a8705000a054437480fb06ee011c386807b0dc611fc03f80e50bde265c024830f00222e346db851b18b601ba024c27b00020ccc08c404786ee185438286e9112e225455c8ad300022a5c51c80210122047404c85ef138a265c4d5812300d2104408a8047085a271c1e88e650c6a012204cc11d00420ddc04c814f008e052400880a98cc2029c2cd401188c20ddc03d8011061d02664cf8265132d02461bb800500ff19044fd402388fe088c03940218042008c57688cc80e711fc0c882e51bfe08d2013c43f0632009c60d807280eb047407e812907a1013e03f8167006d00f62bc833705d500a64f280ed099e00a2015c97506ae139c014c3311391006e230821e800f0c4c0d7400581ba00143d18007016200b419881ec800f001c00282b3009d001e0028adb03e50016077807500560a14002803d0035001603a802b050a006c003802b00ea01346b4833f065a) (ReplayFast.packedGroup 3 0x132402286e30e722dda000c1070002002c0088005000608240a180c5000e0114006809f003604c445a8ab9032e004c2618145004a006428a85010335006e04f8045000a0a1c0df807d003311f401d400d866201340a284c70025001e00180150002227c0bf827b001600440028209018a003400c81bd0336006c2b98575003e05142908c39006a2c0c45485cf0ba20ce4458801d085a02ac0ff87ff000e04ea00fc00304120014008800b0002031400a8019037a066c00d855d001a1c1444f817f04f61b8c23f80cb005a033411184b904aa0c2c03685c31c61006e0028003001a011c3828143018a316c0198515028a)) (q (ReplayFast.packedGroup 2 0x27c0628015091e1cf411d830d0b2e00240de800d016a22a44588291014a002c24786d10d921e940108d16801b00040018005000e0cc40078045013e1454014800b89a2004a003c001000a000c00380c3066200040f6801703a9001e0008003000e051433f81c50982008c022400780060714198809f0002) (q (ReplayFast.packedGroup 1 0x1e9424781bd00121b2439e823b061a002c0a28521016a22a44588a7b052206b40578013004217642ee84210215002e0008003000a001c198800f008a) (ReplayFast.packedGroup 0 0x29901ba000c00a80c5000a000414b80070b2e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2368195 : (runProg 6 (evenMask 217) (s2368195,get4 s2368195 0) p2368195).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h44 h58 h64 h84 h89 h96 h114 h115
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u32 := (R u96 Z1587 96)
  have u108 := (R u44 Z2223 44)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u116 := (R u115 (R u114 (R u84 Z2677 84) 114) 115)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have good : Claims4 f s2368195 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3491,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1035,Z4146,Z1035,Z1035⟩,(R Z1902 u69 69),Z2712⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3826,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 Z1229 57),(R u121 Z2096 121),(R u115 Z2844 115)⟩,⟨⟨Z554,Z3950,Z554,Z554⟩,(R Z1477 u89 89),Z2305,(R u121 Z3037 121)⟩,⟨⟨(R u96 Z768 96),Z4051,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u96 Z1636 96),Z2410,Z3247⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3566,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1076 6),(R u70 Z1950 70),(R Z2748 u113 113)⟩,⟨⟨(R u65 Z412 65),Z3868,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1320 u89 89),(R Z2165 u108 108),Z2888⟩,⟨⟨Z612,Z3973,Z612,Z612⟩,(R u96 Z1518 96),Z2335,(R u57 Z3111 57)⟩,⟨⟨(R u1 Z811 1),Z4072,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u114 Z1727 114),Z2430,Z3298⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3620,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u7 Z1116 7),(R u71 Z2002 71),Z2783⟩,⟨⟨Z460,Z3898,Z460,Z460⟩,Z1379,(R u44 Z2224 44),(R u57 Z2927 57)⟩,⟨⟨(R u6 Z651 6),Z3993,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u96 Z1561 96),Z2362,(R u121 Z3149 121)⟩,⟨⟨Z898,Z4103,Z898,Z898⟩,Z1794,Z2481,Z3321⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3750,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1158,Z2048,Z2809⟩,⟨⟨Z504,Z3923,Z504,Z504⟩,(R u84 Z1415 84),(R u44 Z2240 44),(R u121 Z2979 121)⟩,⟨⟨(R u7 Z701 7),Z4013,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1614 96),Z2384,Z3206⟩,⟨⟨(R u84 Z985 84),Z4123,(R u84 Z985 84),(R u84 Z985 84)⟩,Z1866,(R u115 Z2637 115),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1043,Z4161,Z1043,Z1043⟩,(R u6 Z1920 6),Z2722⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3830,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1269,(R u121 Z2104 121),(R u115 Z2849 115)⟩,⟨⟨(R Z576 u108 108),Z3957,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1481,Z2323,(R u121 Z3041 121)⟩,⟨⟨(R u96 Z775 96),Z4055,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u1 Z1659 1),Z2414,Z3256⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3575,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1089 70),(R u7 Z1967 7),Z2753⟩,⟨⟨Z428,Z3876,Z428,Z428⟩,Z1345,(R Z2169 u108 108),Z2899⟩,⟨⟨Z619,Z3977,Z619,Z619⟩,(R u96 Z1523 96),Z2341,(R u57 Z3118 57)⟩,⟨⟨(R u65 Z830 65),Z4076,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1741,Z2434,(R u96 Z3303 96)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3670,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1129 7),Z2011,Z2787⟩,⟨⟨Z469,Z3907,Z469,Z469⟩,(R u96 Z1402 96),(R u44 Z2228 44),(R u121 Z2931 121)⟩,⟨⟨(R u70 Z667 70),Z3997,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 Z1565 96),Z2367,Z3178⟩,⟨⟨(R u115 (R u84 Z928 84) 115),Z4109,(R u115 (R u84 Z928 84) 115),(R u115 (R u84 Z928 84) 115)⟩,Z1822,Z2485,Z3339⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3758,(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R Z1189 u20 20) u32 32),Z2059,Z2820⟩,⟨⟨Z512,Z3932,Z512,Z512⟩,(R u96 Z1420 96),Z2276,Z2999⟩,⟨⟨(R u71 Z717 71),Z4020,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1619 96),Z2390,Z3210⟩,⟨⟨(R u84 Z998 84),Z4130,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1879,(R (R u115 (R Z2643 u113 113) 115) u116 116),Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3521,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1053 u69 69),Z4165,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u70 Z1935 70),Z2726⟩,⟨⟨(R u1 Z373 1),Z3841,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1292 u58 58),Z2117,Z2860⟩,⟨⟨Z590,Z3961,Z590,Z590⟩,Z1491,Z2327,(R Z3100 u116 116)⟩,⟨⟨(R u96 Z784 96),Z4061,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u65 Z1679 65),Z2419,Z3260⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3589,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1097 70),Z1979,Z2761⟩,⟨⟨Z440,Z3880,Z440,Z440⟩,(R Z1369 u89 89),Z2196,(R Z2908 u116 116)⟩,⟨⟨(R Z628 u69 69),Z3983,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1546,Z2348,(R u121 Z3132 121)⟩,⟨⟨(R u84 Z872 84),Z4081,(R u84 Z872 84),(R u84 Z872 84)⟩,Z1774,(R u44 Z2448 44),(R u96 Z3308 96)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3708,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1144 71),Z2025,(R u114 Z2792 114)⟩,⟨⟨Z474,Z3911,Z474,Z474⟩,(R u96 Z1407 96),(R u44 Z2232 44),(R u121 Z2940 121)⟩,⟨⟨(R u70 Z674 70),Z4005,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 Z1570 96),Z2372,(R Z3183 u58 58)⟩,⟨⟨(R u115 Z937 115),Z4113,(R u115 Z937 115),(R u115 Z937 115)⟩,(R (R Z1846 u108 108) u116 116),(R u57 Z2506 57),Z3373⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3774,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u96 Z1198 96),(R u57 Z2067 57),Z2835⟩,⟨⟨Z521,Z3937,Z521,Z521⟩,Z1451,Z2285,(R u57 Z3011 57)⟩,⟨⟨(R u71 Z726 71),Z4024,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1624 96),Z2395,(R Z3233 u64 64)⟩,⟨⟨(R (R u84 Z1002 84) u116 116),Z4136,(R (R u84 Z1002 84) u116 116),(R (R u84 Z1002 84) u116 116)⟩,Z1884,(R (R (R Z2671 u20 20) u50 50) u51 51),Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3546,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1063 6),(R u70 Z1944 70),Z2735⟩,⟨⟨(R u65 Z396 65),Z3860,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1316 u89 89),(R Z2142 u58 58),(R Z2883 u64 64)⟩,⟨⟨(R Z602 u5 5),Z3969,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u96 Z1509 96),Z2331,(R (R Z3104 u108 108) u116 116)⟩,⟨⟨(R u1 Z798 1),Z4066,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1698,Z2424,Z3291⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3596,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1103 70),(R u71 Z1994 71),(R Z2776 u50 50)⟩,⟨⟨Z453,Z3884,Z453,Z453⟩,Z1373,(R Z2219 u108 108),(R u57 Z2919 57)⟩,⟨⟨(R u6 Z641 6),Z3987,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1552,Z2358,(R u121 Z3142 121)⟩,⟨⟨(R u84 Z882 84),Z4087,(R u84 Z882 84),(R u84 Z882 84)⟩,(R u115 Z1780 115),Z2471,Z3317⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3735,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1152 71),Z2039,(R u114 Z2797 114)⟩,⟨⟨Z490,Z3918,Z490,Z490⟩,Z1411,(R u44 Z2236 44),(R u121 Z2975 121)⟩,⟨⟨Z682,Z4009,Z682,Z682⟩,Z1576,Z2380,Z3198⟩,⟨⟨(R u84 Z979 84),Z4119,(R u84 Z979 84),(R u84 Z979 84)⟩,(R (R Z1850 u108 108) u116 116),(R (R u114 (R Z2589 u113 113) 114) u116 116),Z3380⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3806,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u96 (R u84 Z1207 84) 96),(R u57 Z2076 57),(R u115 Z2839 115)⟩,⟨⟨Z526,Z3944,Z526,Z526⟩,Z1462,Z2299,(R u121 (R u115 Z3027 115) 121)⟩,⟨⟨(R u71 Z732 71),Z4030,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1629 96),Z2401,Z3237⟩,⟨⟨Z1019,Z4142,Z1019,Z1019⟩,Z1892,Z2704,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3495,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1037,Z4158,Z1037,Z1037⟩,(R Z1904 u69 69),Z2713⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3827,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1231 57),(R u121 Z2098 121),(R u115 Z2845 115)⟩,⟨⟨Z555,Z3951,Z555,Z555⟩,Z1478,Z2311,(R u121 Z3038 121)⟩,⟨⟨Z769,Z4052,Z769,Z769⟩,(R u96 Z1637 96),Z2411,Z3251⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3570,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1077 6),(R u70 Z1951 70),(R Z2749 u113 113)⟩,⟨⟨(R Z417 u89 89),Z3873,(R Z417 u89 89),(R Z417 u89 89)⟩,Z1322,(R Z2166 u108 108),Z2889⟩,⟨⟨Z613,Z3974,Z613,Z613⟩,(R u96 Z1519 96),Z2336,(R u57 Z3112 57)⟩,⟨⟨Z814,Z4073,Z814,Z814⟩,(R u114 Z1731 114),Z2431,(R u96 Z3299 96)⟩⟩,⟨⟨⟨Z189,Z3625,Z189,Z189⟩,(R u7 Z1118 7),(R u71 Z2003 71),(R u114 Z2784 114)⟩,⟨⟨Z463,Z3901,Z463,Z463⟩,Z1385,(R u44 Z2225 44),(R u57 Z2928 57)⟩,⟨⟨Z656,Z3994,Z656,Z656⟩,(R u96 Z1562 96),Z2363,(R u121 Z3150 121)⟩,⟨⟨(R (R Z921 u20 20) u51 51),Z4104,(R (R Z921 u20 20) u51 51),(R (R Z921 u20 20) u51 51)⟩,Z1799,(R Z2482 u108 108),Z3325⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3754,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1163,Z2049,Z2810⟩,⟨⟨Z506,Z3924,Z506,Z506⟩,(R u84 Z1416 84),(R u44 Z2241 44),(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨(R u7 Z704 7),Z4014,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1615 96),Z2385,Z3207⟩,⟨⟨(R u84 Z988 84),Z4124,(R u84 Z988 84),(R u84 Z988 84)⟩,Z1869,(R u115 Z2639 115),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1045,Z4162,Z1045,Z1045⟩,(R u6 Z1924 6),Z2723⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3833,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1281,(R u121 Z2106 121),(R u115 Z2850 115)⟩,⟨⟨(R Z578 u108 108),Z3958,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1487,Z2324,Z3052⟩,⟨⟨(R u96 Z777 96),Z4058,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1661,Z2415,Z3257⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3582,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1091 70),(R u7 Z1974 7),Z2755⟩,⟨⟨Z431,Z3877,Z431,Z431⟩,Z1346,Z2170,Z2900⟩,⟨⟨Z622,Z3978,Z622,Z622⟩,Z1532,Z2343,(R u57 Z3122 57)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4078,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1746,Z2435,Z3304⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3675,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1130 7),Z2017,Z2788⟩,⟨⟨Z471,Z3908,Z471,Z471⟩,(R u84 Z1403 84),(R u44 Z2229 44),(R u121 Z2933 121)⟩,⟨⟨(R u70 Z668 70),Z3998,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1566 96),Z2368,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u84 Z929 84),Z4110,(R u84 Z929 84),(R u84 Z929 84)⟩,Z1826,(R Z2486 u108 108),Z3341⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3759,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u96 Z1191 96),Z2060,Z2821⟩,⟨⟨Z513,Z3933,Z513,Z513⟩,(R u84 Z1421 84),Z2277,(R u57 Z3000 57)⟩,⟨⟨(R u71 Z720 71),Z4021,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1620 96),Z2392,Z3211⟩,⟨⟨(R (R u84 Z999 84) u116 116),Z4131,(R (R u84 Z999 84) u116 116),(R (R u84 Z999 84) u116 116)⟩,Z1880,(R (R u115 (R Z2644 u113 113) 115) u116 116),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3524,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1056 u69 69),Z4166,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u70 Z1938 70),Z2728⟩,⟨⟨(R u1 Z377 1),Z3854,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1293 u58 58),Z2124,Z2871⟩,⟨⟨Z596,Z3962,Z596,Z596⟩,Z1499,Z2328,(R Z3101 u108 108)⟩,⟨⟨Z787,Z4062,Z787,Z787⟩,(R Z1687 u113 113),Z2420,Z3261⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3591,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1099 70),(R u71 Z1988 71),Z2762⟩,⟨⟨Z443,Z3881,Z443,Z443⟩,(R Z1370 u89 89),Z2214,Z2909⟩,⟨⟨(R Z630 u69 69),Z3984,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1547,Z2351,(R u121 Z3136 121)⟩,⟨⟨(R u114 (R u84 Z875 84) 114),Z4082,(R u114 (R u84 Z875 84) 114),(R u114 (R u84 Z875 84) 114)⟩,(R u115 Z1775 115),(R Z2459 u64 64),(R u96 Z3309 96)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3710,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1146 71),Z2028,Z2793⟩,⟨⟨Z477,Z3912,Z477,Z477⟩,(R u96 Z1408 96),(R u44 Z2233 44),(R u121 (R (R Z2945 u89 89) u113 113) 121)⟩,⟨⟨(R u70 Z676 70),Z4006,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1571,Z2374,Z3187⟩,⟨⟨(R u115 Z939 115),Z4114,(R u115 Z939 115),(R u115 Z939 115)⟩,(R Z1847 u108 108),(R (R Z2511 u50 50) u51 51),Z3375⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3793,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u96 (R u84 Z1200 84) 96),(R u57 Z2070 57),Z2836⟩,⟨⟨Z522,Z3938,Z522,Z522⟩,Z1452,Z2289,(R u57 Z3012 57)⟩,⟨⟨(R u71 Z727 71),Z4027,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1626 96),Z2396,(R Z3234 u64 64)⟩,⟨⟨(R (R u84 Z1003 84) u116 116),Z4137,(R (R u84 Z1003 84) u116 116),(R (R u84 Z1003 84) u116 116)⟩,Z1886,Z2700,Z3445⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3550,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1067 6),(R u70 Z1946 70),Z2736⟩,⟨⟨(R u65 Z399 65),Z3861,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1317 u89 89),Z2148,(R Z2884 u64 64)⟩,⟨⟨Z607,Z3970,Z607,Z607⟩,(R u96 Z1510 96),Z2332,Z3105⟩,⟨⟨(R u1 Z802 1),Z4067,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1704,Z2425,(R u96 Z3294 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3610,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1105,(R u71 Z1997 71),(R Z2779 u50 50)⟩,⟨⟨Z454,Z3885,Z454,Z454⟩,(R Z1374 u89 89),(R Z2220 u108 108),(R u57 Z2920 57)⟩,⟨⟨(R u6 Z642 6),Z3988,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1553,Z2359,(R u121 Z3143 121)⟩,⟨⟨(R u114 (R u84 Z884 84) 114),Z4088,(R u114 (R u84 Z884 84) 114),(R u114 (R u84 Z884 84) 114)⟩,Z1783,Z2475,Z3318⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3737,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1153 71),Z2042,Z2803⟩,⟨⟨Z496,Z3920,Z496,Z496⟩,(R u96 (R u84 Z1412 84) 96),(R u44 Z2237 44),(R u121 Z2976 121)⟩,⟨⟨Z686,Z4010,Z686,Z686⟩,Z1578,Z2381,Z3200⟩,⟨⟨(R u84 Z980 84),Z4120,(R u84 Z980 84),(R u84 Z980 84)⟩,(R (R Z1851 u108 108) u116 116),(R (R u114 (R Z2590 u113 113) 114) u116 116),Z3382⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3817,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 Z1220 57),(R u57 Z2081 57),Z2840⟩,⟨⟨Z527,Z3947,Z527,Z527⟩,Z1468,Z2300,(R u121 Z3028 121)⟩,⟨⟨Z735,Z4031,Z735,Z735⟩,(R u96 Z1633 96),Z2404,Z3239⟩,⟨⟨Z1022,Z4143,Z1022,Z1022⟩,Z1895,Z2706,Z3483⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3498,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1039,Z4159,Z1039,Z1039⟩,Z1905,Z2719⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3828,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1234 57),(R u121 Z2100 121),Z2846⟩,⟨⟨Z556,Z3955,Z556,Z556⟩,(R Z1479 u89 89),Z2313,(R u121 (R u115 Z3039 115) 121)⟩,⟨⟨(R u96 Z771 96),Z4053,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1638 96),Z2412,Z3252⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3572,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1079,Z1952,(R Z2751 u113 113)⟩,⟨⟨Z421,Z3874,Z421,Z421⟩,Z1328,(R Z2167 u108 108),Z2893⟩,⟨⟨Z616,Z3975,Z616,Z616⟩,(R u96 Z1520 96),Z2337,(R u57 Z3116 57)⟩,⟨⟨(R u65 Z821 65),Z4074,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u114 Z1733 114),Z2432,(R u96 Z3300 96)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3627,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1122 7),(R u71 Z2004 71),(R u114 Z2785 114)⟩,⟨⟨Z466,Z3902,Z466,Z466⟩,Z1391,(R u44 Z2226 44),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u70 Z661 70),Z3995,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1563 96),Z2365,Z3155⟩,⟨⟨(R u84 Z925 84),Z4105,(R u84 Z925 84),(R u84 Z925 84)⟩,(R u44 Z1807 44),(R Z2483 u108 108),Z3328⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3756,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1167,Z2051,Z2814⟩,⟨⟨Z507,Z3930,Z507,Z507⟩,(R u96 (R u84 Z1418 84) 96),(R u44 Z2242 44),(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R u7 Z706 7),Z4016,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1616 96),Z2386,Z3208⟩,⟨⟨(R u84 Z989 84),Z4128,(R u84 Z989 84),(R u84 Z989 84)⟩,(R Z1874 u5 5),(R (R u115 (R Z2641 u113 113) 115) u116 116),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3517,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1048,Z4163,Z1048,Z1048⟩,(R u6 Z1925 6),Z2724⟩,⟨⟨Z368,Z3835,Z368,Z368⟩,Z1283,(R u121 Z2107 121),Z2856⟩,⟨⟨(R Z579 u108 108),Z3959,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1488,Z2325,(R (R Z3074 u58 58) u64 64)⟩,⟨⟨Z778,Z4059,Z778,Z778⟩,(R u65 Z1670 65),Z2416,Z3258⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3583,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1093 70),(R u7 Z1976 7),Z2756⟩,⟨⟨Z433,Z3878,Z433,Z433⟩,Z1348,(R u44 Z2177 44),(R Z2906 u116 116)⟩,⟨⟨Z625,Z3979,Z625,Z625⟩,Z1534,Z2345,(R u57 Z3123 57)⟩,⟨⟨Z845,Z4079,Z845,Z845⟩,Z1747,Z2439,(R u96 Z3305 96)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3686,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1139 71),Z2019,(R u114 Z2790 114)⟩,⟨⟨Z472,Z3909,Z472,Z472⟩,Z1405,(R u44 Z2230 44),(R u121 Z2935 121)⟩,⟨⟨(R u70 Z670 70),Z3999,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1567 96),Z2369,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u115 (R u84 Z931 84) 115),Z4111,(R u115 (R u84 Z931 84) 115),(R u115 (R u84 Z931 84) 115)⟩,Z1829,(R Z2487 u108 108),Z3352⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3762,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u96 (R u84 Z1194 84) 96),Z2061,(R Z2829 u51 51)⟩,⟨⟨Z516,Z3934,Z516,Z516⟩,Z1428,Z2280,(R u57 Z3002 57)⟩,⟨⟨(R u71 Z721 71),Z4022,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1621 96),Z2393,Z3231⟩,⟨⟨(R (R u84 Z1000 84) u116 116),Z4132,(R (R u84 Z1000 84) u116 116),(R (R u84 Z1000 84) u116 116)⟩,Z1881,(R u115 (R Z2646 u113 113) 115),Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3531,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1057,Z4167,Z1057,Z1057⟩,(R u70 Z1940 70),Z2729⟩,⟨⟨(R u1 Z379 1),Z3858,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1294 u58 58),(R u44 Z2128 44),(R Z2880 u64 64)⟩,⟨⟨Z599,Z3963,Z599,Z599⟩,Z1500,Z2329,(R (R Z3102 u108 108) u116 116)⟩,⟨⟨Z792,Z4063,Z792,Z792⟩,Z1693,Z2421,Z3262⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3593,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1100 70),(R u71 Z1991 71),Z2767⟩,⟨⟨Z448,Z3882,Z448,Z448⟩,(R Z1371 u89 89),(R Z2217 u108 108),(R Z2910 u116 116)⟩,⟨⟨Z633,Z3985,Z633,Z633⟩,Z1549,Z2356,(R u121 Z3137 121)⟩,⟨⟨(R u114 Z878 114),Z4085,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1777,Z2464,(R u96 Z3310 96)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3719,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1148 71),Z2033,Z2794⟩,⟨⟨Z480,Z3916,Z480,Z480⟩,(R u84 Z1409 84),(R u44 Z2234 44),(R u121 Z2973 121)⟩,⟨⟨(R u70 Z677 70),Z4007,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1573,Z2377,Z3192⟩,⟨⟨(R u115 Z942 115),Z4115,(R u115 Z942 115),(R u115 Z942 115)⟩,(R Z1848 u116 116),(R u114 Z2586 114),Z3376⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3801,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u84 Z1202 84),(R u57 Z2072 57),(R u115 Z2837 115)⟩,⟨⟨Z524,Z3942,Z524,Z524⟩,Z1453,Z2291,(R u57 Z3015 57)⟩,⟨⟨(R u71 Z729 71),Z4028,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1627 96),Z2398,(R Z3235 u64 64)⟩,⟨⟨Z1004,Z4138,Z1004,Z1004⟩,Z1889,Z2701,Z3446⟩⟩⟩,⟨⟨⟨⟨Z35,Z3563,Z35,Z35⟩,(R u6 Z1071 6),(R u70 Z1947 70),Z2742⟩,⟨⟨(R u65 Z403 65),Z3862,(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1318 u89 89),Z2161,(R Z2885 u64 64)⟩,⟨⟨Z609,Z3971,Z609,Z609⟩,(R u96 Z1511 96),Z2333,(R u57 Z3106 57)⟩,⟨⟨(R u1 Z804 1),Z4068,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u114 Z1722 114),Z2427,Z3295⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3611,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1110,(R u71 Z1999 71),(R u114 Z2780 114)⟩,⟨⟨Z457,Z3886,Z457,Z457⟩,Z1375,(R Z2221 u108 108),(R u57 Z2921 57)⟩,⟨⟨(R u6 Z647 6),Z3991,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1555 u32 32),Z2360,(R u121 Z3144 121)⟩,⟨⟨(R u114 (R u84 Z886 84) 114),Z4089,(R u114 (R u84 Z886 84) 114),(R u114 (R u84 Z886 84) 114)⟩,(R u115 Z1786 115),Z2476,Z3319⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3739,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1155 71),Z2043,Z2806⟩,⟨⟨Z501,Z3921,Z501,Z501⟩,(R u96 Z1413 96),(R u44 Z2238 44),(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R u7 Z697 7),Z4011,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1579,Z2382,Z3201⟩,⟨⟨(R u84 Z982 84),Z4121,(R u84 Z982 84),(R u84 Z982 84)⟩,Z1852,(R (R u114 (R Z2591 u113 113) 114) u116 116),Z3384⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3823,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1223 57),(R u57 Z2083 57),Z2841⟩,⟨⟨(R u44 Z531 44),Z3948,(R u44 Z531 44),(R u44 Z531 44)⟩,(R Z1475 u89 89),Z2301,(R u121 Z3029 121)⟩,⟨⟨Z739,Z4048,Z739,Z739⟩,(R u96 Z1634 96),Z2407,Z3240⟩,⟨⟨(R Z1027 u5 5),Z4144,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1900 u69 69),Z2707,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3500,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1041,Z4160,Z1041,Z1041⟩,(R u6 Z1915 6),Z2721⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3829,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1235 57),(R u121 Z2102 121),Z2847⟩,⟨⟨Z574,Z3956,Z574,Z574⟩,(R Z1480 u89 89),Z2320,(R u121 (R u115 Z3040 115) 121)⟩,⟨⟨Z772,Z4054,Z772,Z772⟩,(R u96 Z1639 96),Z2413,Z3253⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3574,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1086 70),Z1958,(R Z2752 u113 113)⟩,⟨⟨Z424,Z3875,Z424,Z424⟩,Z1344,Z2168,Z2895⟩,⟨⟨Z618,Z3976,Z618,Z618⟩,(R u96 Z1522 96),Z2339,(R u57 Z3117 57)⟩,⟨⟨(R u65 Z824 65),Z4075,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u114 Z1736 114),Z2433,Z3302⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3654,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1124 7),Z2005,(R u114 Z2786 114)⟩,⟨⟨Z468,Z3904,Z468,Z468⟩,(R (R Z1400 u20 20) u32 32),(R u44 Z2227 44),(R u121 Z2930 121)⟩,⟨⟨(R u70 Z664 70),Z3996,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1564 96),Z2366,Z3158⟩,⟨⟨(R u84 Z926 84),Z4108,(R u84 Z926 84),(R u84 Z926 84)⟩,(R u44 Z1816 44),(R Z2484 u108 108),Z3333⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3757,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R Z1184 u20 20) u32 32),Z2054,Z2815⟩,⟨⟨Z510,Z3931,Z510,Z510⟩,(R u96 (R u84 Z1419 84) 96),(R u44 Z2243 44),(R u121 Z2982 121)⟩,⟨⟨(R u71 Z714 71),Z4017,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1618 96),Z2388,Z3209⟩,⟨⟨(R u84 Z991 84),Z4129,(R u84 Z991 84),(R u84 Z991 84)⟩,(R Z1875 u5 5),(R (R u115 (R Z2642 u113 113) 115) u116 116),Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3519,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1051 u69 69),Z4164,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1926,Z2725⟩,⟨⟨(R u1 Z370 1),Z3837,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1291 u58 58),(R u121 Z2109 121),Z2859⟩,⟨⟨Z580,Z3960,Z580,Z580⟩,Z1490,Z2326,(R (R Z3099 u108 108) u116 116)⟩,⟨⟨(R u96 Z781 96),Z4060,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u65 Z1673 65),Z2418,Z3259⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3585,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1095 70),(R u7 Z1978 7),Z2757⟩,⟨⟨Z437,Z3879,Z437,Z437⟩,Z1365,Z2183,(R Z2907 u116 116)⟩,⟨⟨(R Z627 u69 69),Z3980,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1545,Z2346,(R u57 Z3124 57)⟩,⟨⟨(R (R Z868 u20 20) u50 50),Z4080,(R (R Z868 u20 20) u50 50),(R (R Z868 u20 20) u50 50)⟩,Z1751,(R u44 Z2442 44),(R u96 Z3306 96)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3690,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1142 71),Z2023,(R u114 Z2791 114)⟩,⟨⟨Z473,Z3910,Z473,Z473⟩,(R u96 (R u84 Z1406 84) 96),(R u44 Z2231 44),(R u121 Z2937 121)⟩,⟨⟨(R u70 Z673 70),Z4000,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1569 96),Z2371,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u115 (R u84 Z933 84) 115),Z4112,(R u115 (R u84 Z933 84) 115),(R u115 (R u84 Z933 84) 115)⟩,Z1832,(R u57 Z2505 57),Z3372⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3763,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u84 Z1196 84),Z2064,(R u115 Z2833 115)⟩,⟨⟨Z519,Z3936,Z519,Z519⟩,Z1450,Z2283,(R u57 Z3003 57)⟩,⟨⟨(R u71 Z723 71),Z4023,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1622 96),Z2394,(R Z3232 u64 64)⟩,⟨⟨(R (R u84 Z1001 84) u116 116),Z4135,(R (R u84 Z1001 84) u116 116),(R (R u84 Z1001 84) u116 116)⟩,Z1883,Z2664,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3545,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1060 6),(R u70 Z1941 70),Z2730⟩,⟨⟨(R u1 Z386 1),Z3859,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1295 u58 58),(R u44 Z2130 44),(R Z2881 u64 64)⟩,⟨⟨(R Z601 u5 5),Z3964,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u96 Z1508 96),Z2330,(R (R Z3103 u108 108) u116 116)⟩,⟨⟨(R u1 Z795 1),Z4065,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1694,Z2422,Z3263⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3595,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1102 70),(R u71 Z1993 71),Z2768⟩,⟨⟨Z451,Z3883,Z451,Z451⟩,(R Z1372 u89 89),(R Z2218 u108 108),(R Z2911 u116 116)⟩,⟨⟨(R u6 Z635 6),Z3986,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1550,Z2357,(R u121 Z3138 121)⟩,⟨⟨(R u114 Z880 114),Z4086,(R u114 Z880 114),(R u114 Z880 114)⟩,(R u115 Z1778 115),Z2465,Z3311⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3733,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1150 71),Z2038,(R u114 Z2796 114)⟩,⟨⟨Z484,Z3917,Z484,Z484⟩,(R u84 Z1410 84),(R u44 Z2235 44),(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨(R u70 Z679 70),Z4008,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1575,Z2379,Z3196⟩,⟨⟨(R u84 Z978 84),Z4118,(R u84 Z978 84),(R u84 Z978 84)⟩,(R (R Z1849 u108 108) u116 116),(R (R u114 (R Z2588 u113 113) 114) u116 116),Z3378⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3803,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u96 Z1204 96),(R u57 Z2074 57),(R u115 Z2838 115)⟩,⟨⟨Z525,Z3943,Z525,Z525⟩,Z1454,Z2297,(R u121 Z3026 121)⟩,⟨⟨(R u71 Z730 71),Z4029,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1628 96),Z2399,(R Z3236 u64 64)⟩,⟨⟨Z1013,Z4139,Z1013,Z1013⟩,Z1890,Z2703,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3564,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1073 6),(R u70 Z1949 70),(R Z2747 u113 113)⟩,⟨⟨(R u65 Z405 65),Z3866,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1319 u89 89),(R Z2164 u108 108),Z2887⟩,⟨⟨Z610,Z3972,Z610,Z610⟩,Z1513,Z2334,(R u57 Z3110 57)⟩,⟨⟨(R u1 Z808 1),Z4069,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u114 Z1725 114),Z2429,(R u96 Z3297 96)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3613,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u7 Z1113 7),(R u71 Z2000 71),Z2782⟩,⟨⟨Z459,Z3897,Z459,Z459⟩,Z1378,Z2222,(R u57 Z2923 57)⟩,⟨⟨(R u6 Z648 6),Z3992,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1559 u32 32),Z2361,(R u121 Z3148 121)⟩,⟨⟨(R u114 Z889 114),Z4102,(R u114 Z889 114),(R u114 Z889 114)⟩,(R u115 Z1789 115),Z2477,Z3320⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3746,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1156 71),Z2045,Z2808⟩,⟨⟨Z503,Z3922,Z503,Z503⟩,(R u96 Z1414 96),(R u44 Z2239 44),(R u121 Z2978 121)⟩,⟨⟨(R u7 Z700 7),Z4012,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1586,Z2383,Z3205⟩,⟨⟨(R u84 Z983 84),Z4122,(R u84 Z983 84),(R u84 Z983 84)⟩,Z1860,(R u114 (R Z2592 u113 113) 114),Z3385⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3824,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1226 57),(R u121 Z2093 121),(R u115 Z2843 115)⟩,⟨⟨(R u44 Z543 44),Z3949,(R u44 Z543 44),(R u44 Z543 44)⟩,(R Z1476 u89 89),Z2302,(R u121 (R u115 Z3036 115) 121)⟩,⟨⟨(R Z760 u32 32),Z4049,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u96 Z1635 96),Z2409,Z3245⟩,⟨⟨Z1032,Z4145,Z1032,Z1032⟩,(R Z1901 u69 69),Z2710,Z3489⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2368195 ok2368195)
