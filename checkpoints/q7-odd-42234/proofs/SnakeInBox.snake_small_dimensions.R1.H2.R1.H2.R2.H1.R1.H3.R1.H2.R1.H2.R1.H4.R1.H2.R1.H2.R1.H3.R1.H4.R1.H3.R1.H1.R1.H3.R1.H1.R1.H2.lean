import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s2223197 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9445818464107210014896) (lf 155653) (lf 155653)) (node (lf 127004935774371) (lf 3391845) (lf 127004935774371) (lf 127004935774371)) (node (lf 9371810785588751548574) (lf 116561655005256) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 8265118743802991411352)) (node (node (lf 139273) (lf 1720444884026638398) (lf 139273) (lf 139273)) (node (lf 90673421238059478307651620) (lf 12214255621) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 47833655337027) (lf 139654620758136) (lf 47833655337027) (lf 47833655337027)) (lf 122610245099727)) (node (node (lf 84628054252200188107210772) (lf 3227913) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 846777897163456660) (lf 16644104312) (lf 846777897163456660) (lf 846777897163456660)) (lf 5167996997) (lf 66527500755045)) (node (node (lf 12819095703) (lf 3359035) (lf 12819095703) (lf 12819095703)) (node (lf 1414164371881811994) (lf 117659019165736) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 121510599237781) (lf 139104396091565))) (node (node (node (lf 172037) (lf 2039929) (lf 172037) (lf 172037)) (node (lf 89462576903014139050622984) (lf 3285391) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 106115691421873) (lf 128657088397396) (lf 106115691421873) (lf 106115691421873)) (lf 1810525)) (node (node (lf 1220629) (lf 70927023808577) (lf 1220629) (lf 1220629)) (node (lf 3154468903) (lf 819205) (lf 3154468903) (lf 3154468903)) (lf 127008023060679) (lf 53332555800609)) (node (node (lf 7969822190145161576584) (lf 3227925) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 855785096552431766) (lf 12886089792) (lf 855785096552431766) (lf 855785096552431766)) (lf 15906611405) (lf 66528037642281)) (node (node (lf 123708011454623) (lf 3424579) (lf 123708011454623) (lf 123708011454623)) (node (lf 95509714830349899516968988) (lf 119858847760436) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 1540282755446259734) (lf 69826438324327))) (node (node (node (lf 40134926082057) (lf 2072763) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160357) (lf 3449251) (lf 128105521160357) (lf 128105521160357)) (node (lf 9445602264933595480224) (lf 126458467762266) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 123709890928845)) (node (node (lf 7822230220957683957892) (lf 141304358969585) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737416622121) (lf 1187975) (lf 35737416622121) (lf 35737416622121)) (lf 114912455614661) (lf 123709890896033)) (node (node (lf 1286173) (lf 3178785) (lf 1286173) (lf 1286173)) (node (lf 35737953443865) (lf 15704662122) (lf 35737953443865) (lf 35737953443865)) (lf 13893198023) (lf 1117020816129196200)) (node (node (lf 1351717) (lf 3162443) (lf 1351717) (lf 1351717)) (node (lf 9298023808194401632412) (lf 12214632502) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 66526963769431) (lf 140203773452495))) (node (node (node (lf 918828892453732484) (lf 17249050813) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 96218878664867) (lf 3473791) (lf 96218878664867) (lf 96218878664867)) (node (lf 46734412161093) (lf 16643981412) (lf 46734412161093) (lf 46734412161093)) (lf 53332690001951)) (node (node (lf 100615985504407) (lf 9482770504547611443392) (lf 100615985504407) (lf 100615985504407)) (node (lf 7084346957107568115856) (lf 14228185172) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 58829979623499) (lf 1612349146718330950)) (node (node (lf 14832607389) (lf 3522863) (lf 14832607389) (lf 14832607389)) (node (lf 106115288703129) (lf 117657945423896) (lf 106115288703129) (lf 106115288703129)) (lf 101553901283135817486237712) (lf 62129722712109)) (node (node (lf 810742502202318980) (lf 3359067) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 69823216672815) (lf 131953878499386) (lf 69823216672815) (lf 69823216672815)) (lf 136903762043093) (lf 111225898279995991998988336)))) (node (node (node (node (lf 1204357) (lf 9445818463007429755056) (lf 1204357) (lf 1204357)) (node (lf 100617059360931) (lf 3408231) (lf 100617059360931) (lf 100617059360931)) (node (lf 35738356260913) (lf 13422592072) (lf 35738356260913) (lf 35738356260913)) (lf 52233044189211)) (node (node (lf 1187977) (lf 141304358887615) (lf 1187977) (lf 1187977)) (node (lf 15906218155) (lf 12885426181) (lf 15906218155) (lf 15906218155)) (lf 56630687899719) (lf 140202699579551)) (node (node (lf 88520954929301) (lf 3260685) (lf 88520954929301) (lf 88520954929301)) (node (lf 1396149973103861798) (lf 17046757502) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 7315529805) (lf 62129454243913)) (node (node (lf 1318945) (lf 3277117) (lf 1318945) (lf 1318945)) (node (lf 1548349) (lf 126455112319016) (lf 1548349) (lf 1548349)) (lf 120960776315028) (lf 9298240007368015970476))) (node (node (node (lf 1220741) (lf 141303956185305) (lf 1220741) (lf 1220741)) (node (lf 89464347826477860678582280) (lf 3457393) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 106115691389089) (lf 139652204838996) (lf 106115691389089) (lf 106115691389089)) (lf 53332555816989)) (node (node (lf 83417800140907063963435012) (lf 70926889590897) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702699) (lf 15704342533) (lf 11879702699) (lf 11879702699)) (lf 127008023109831) (lf 106389051217826615441096736)) (node (node (lf 50031738724379) (lf 3408153) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339772813353) (lf 14228267092) (lf 31339772813353) (lf 31339772813353)) (lf 5436465223) (lf 132506789404873)) (node (node (lf 7084274890716363292816) (lf 3260741) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 103916399665309) (lf 128654940913716) (lf 103916399665309) (lf 103916399665309)) (lf 122609976533143) (lf 69826438324271))) (node (node (node (lf 7379382255801213173892) (lf 1925339) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118009301034123428) (lf 3187075) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 4765294659) (lf 138553095848026) (lf 4765294659) (lf 4765294659)) (lf 139103322218653)) (node (node (lf 47830433718291) (lf 141304224751857) (lf 47830433718291) (lf 47830433718291)) (node (lf 62125695672361) (lf 11275395112) (lf 62125695672361) (lf 62125695672361)) (lf 128107132035271) (lf 8302034753247350751392)) (node (node (lf 4093911069) (lf 3195173) (lf 4093911069) (lf 4093911069)) (node (lf 94300641405253634983526424) (lf 16644186232) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 16040714439) (lf 61030211084331)) (node (node (lf 29140078370853) (lf 3211601) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738356244511) (lf 136351656640566) (lf 35738356244511) (lf 35738356244511)) (lf 66526426882073) (lf 8855513644349823500462))) (node (node (node (lf 9961593105864873607174) (lf 141304224653533) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204361715875) (lf 1105925) (lf 129204361715875) (lf 129204361715875)) (node (lf 97926681115943859833552900) (lf 131956831289446) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 69825364451415)) (node (node (lf 118208171532435) (lf 3219847) (lf 118208171532435) (lf 118208171532435)) (node (lf 8855301943827363070096) (lf 14630838362) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 12175328513094859710530) (lf 1612349146650951718)) (node (node (lf 4228112411) (lf 3375413) (lf 4228112411) (lf 4228112411)) (node (lf 136901614280857) (lf 126454038577176) (lf 136901614280857) (lf 136901614280857)) (lf 123709085556937) (lf 68727060930661)) (node (node (lf 56627600613411) (lf 3490139) (lf 56627600613411) (lf 56627600613411)) (node (lf 106115691372719) (lf 109964048269376) (lf 106115691372719) (lf 106115691372719)) (lf 123709622509721) (lf 141303419363561)))) (node (node (node (node (lf 1335431) (lf 991285) (lf 1335431) (lf 1335431)) (node (lf 6715398561535624495238) (lf 3539303) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 35737953509409) (lf 136352864600136) (lf 35737953509409) (lf 35737953509409)) (lf 12765570287955624935450)) (node (node (lf 1204243) (lf 1153061708313116862) (lf 1204243) (lf 1204243)) (node (lf 12684992677) (lf 14227767301) (lf 12684992677) (lf 12684992677)) (lf 98530627489893313900199942) (lf 9371954918371161129118)) (node (node (lf 101715631349911) (lf 3211535) (lf 101715631349911) (lf 101715631349911)) (node (lf 1396149973036613654) (lf 11275477032) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 13758980293) (lf 57731273269289)) (node (node (lf 35736342732825) (lf 3375425) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723839311931) (lf 138549740404776) (lf 68723839311931) (lf 68723839311931)) (lf 1761367) (lf 69826572574827))) (node (node (node (lf 73735) (lf 140754200363224) (lf 73735) (lf 73735)) (node (lf 92919941079177) (lf 3195253) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115557171361) (lf 126458199326806) (lf 106115557171361) (lf 106115557171361)) (lf 68725987057741)) (node (node (lf 117108257235091) (lf 70926889525313) (lf 117108257235091) (lf 117108257235091)) (node (lf 11745452199) (lf 16643981317) (lf 11745452199) (lf 11745452199)) (lf 8486466157489704943750) (lf 106390194929469984315408416)) (node (node (lf 10404224882845128286226) (lf 3522841) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 66524816023607) (lf 14630920282) (lf 66524816023607) (lf 66524816023607)) (lf 7449731147) (lf 128108608430249)) (node (node (lf 1335331) (lf 3227975) (lf 1335331) (lf 1335331)) (node (lf 139101174472885) (lf 139650057355316) (lf 139101174472885) (lf 139101174472885)) (lf 999917878962077846) (lf 140203907735783))) (node (node (node (lf 630801) (lf 2072701) (lf 630801) (lf 630801)) (node (lf 8560118009301034107016) (lf 3416479) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13356277955) (lf 128657893703776) (lf 13356277955) (lf 13356277955)) (lf 9298167940976811278492)) (node (node (lf 47830836371475) (lf 141304224686273) (lf 47830836371475) (lf 47830836371475)) (node (lf 91882494582086001678942224) (lf 12214919222) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 128107668906181) (lf 9445746396616225063072)) (node (node (lf 10805813403) (lf 3309863) (lf 10805813403) (lf 10805813403)) (node (lf 136901614297269) (lf 17046839422) (lf 136901614297269) (lf 136901614297269)) (lf 53331750412361) (lf 1630362445917274154)) (node (node (lf 88255274414894044026257412) (lf 3424597) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 69823350956087) (lf 109963645616186) (lf 69823350956087) (lf 69823350956087)) (lf 48933972287513) (lf 1974385))) (node (node (node (lf 1302663) (lf 2089087) (lf 1302663) (lf 1302663)) (node (lf 1053944579064422562) (lf 1089553) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 117111747322053) (lf 131957099724906) (lf 117111747322053) (lf 117111747322053)) (lf 69825364418639)) (node (node (lf 7895918115861830975622) (lf 3326211) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103916265447589) (lf 1106020) (lf 103916265447589) (lf 103916265447589)) (lf 120410416439491) (lf 131407143297191)) (node (node (lf 86441664369572614550798358) (lf 3506485) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 136901614182553) (lf 138548666662936) (lf 136901614182553) (lf 136901614182553)) (lf 8265082710607389065360) (lf 68727060930605)) (node (node (lf 30239724199971) (lf 3375457) (lf 30239724199971) (lf 30239724199971)) (node (lf 140200686117023) (lf 123158187999296) (lf 140200686117023) (lf 140200686117023)) (lf 136904298930389) (lf 132507057856721)))) (node (node (node (node (lf 1597603) (lf 827477) (lf 1597603) (lf 1597603)) (node (lf 22542605918217) (lf 3457387) (lf 22542605918217) (lf 22542605918217)) (node (lf 96718788228421268288176160) (lf 119860995244116) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 14967087323)) (node (node (lf 10134659219) (lf 70927023841377) (lf 10134659219) (lf 10134659219)) (node (lf 3288719403) (lf 14630469637) (lf 3288719403) (lf 3288719403)) (lf 118210990497987) (lf 53332690051161)) (node (node (lf 119307817394325) (lf 3326223) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015642742935) (lf 12215001142) (lf 105015642742935) (lf 105015642742935)) (lf 14832771277) (lf 66527500738633)) (node (node (lf 87045020344130017658339344) (lf 3506497) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 68723839311925) (lf 105565196386356) (lf 68723839311925) (lf 68723839311925)) (lf 12617996333166656798742) (lf 62129856897103))) (node (node (node (lf 1122439) (lf 1153058409375531192) (lf 1122439) (lf 1122439)) (node (lf 101716168335497) (lf 3252619) (lf 101716168335497) (lf 101716168335497)) (node (lf 141300197728417) (lf 138552827412566) (lf 141300197728417) (lf 141300197728417)) (lf 123709890978005)) (node (node (lf 117110136316053) (lf 70926620958785) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452263) (lf 17046683653) (lf 16040452263) (lf 16040452263)) (lf 99135754491495030974873608) (lf 141302345490649)) (node (node (lf 837756402579759250) (lf 3277083) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35737953542185) (lf 1187940) (lf 35737953542185) (lf 35737953542185)) (lf 14027448523) (lf 136904835670185)) (node (node (lf 11208532131) (lf 3424585) (lf 11208532131) (lf 11208532131)) (node (lf 139100905971869) (lf 116560447045686) (lf 139100905971869) (lf 139100905971869)) (lf 48934106603593) (lf 140203907735727))) (node (node (node (lf 1679505) (lf 68726792364093) (lf 1679505) (lf 1679505)) (node (lf 58826892337187) (lf 3359103) (lf 58826892337187) (lf 58826892337187)) (node (lf 1613893) (lf 139653010145376) (lf 1613893) (lf 1613893)) (lf 69825498701915)) (node (node (lf 84023517546408279781031942) (lf 141303956119745) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106114751766697) (lf 12886007872) (lf 106114751766697) (lf 106114751766697)) (lf 8560262138234951729288) (lf 6778560549)) (node (node (lf 12684894365) (lf 3457321) (lf 12684894365) (lf 12684894365)) (node (lf 101717107875993) (lf 102264782405656) (lf 101717107875993) (lf 101717107875993)) (lf 62127843418185) (lf 1941613)) (node (node (lf 99517413531813) (lf 3424599) (lf 99517413531813) (lf 99517413531813)) (node (lf 34638576148511) (lf 123157785346106) (lf 34638576148511) (lf 34638576148511)) (lf 66526963769369) (lf 62129454063665))) (node (node (node (lf 1695903) (lf 1720445434923434046) (lf 1695903) (lf 1695903)) (node (lf 4094042157) (lf 11274616837) (lf 4094042157) (lf 4094042157)) (node (lf 954875284410613892) (lf 136355548954736) (lf 954875284410613892) (lf 954875284410613892)) (lf 123710025195679)) (node (node (lf 31338296188951) (lf 3482023) (lf 31338296188951) (lf 31338296188951)) (node (lf 103366442524836) (lf 15704580202) (lf 103366442524836) (lf 103366442524836)) (lf 1053962173398221003) (lf 1071984270166769830)) (node (node (lf 14966595743) (lf 3473719) (lf 14966595743) (lf 14966595743)) (node (lf 1531963) (lf 102265856147496) (lf 1531963) (lf 1531963)) (lf 8855446076609772716176) (lf 132507057873069)) (node (node (lf 88859811084653856798556166) (lf 3490145) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200551833775) (lf 131954281152576) (lf 140200551833775) (lf 140200551833775)) (lf 136903762026649) (lf 141303419314353))))) (node (node (node (node (node (lf 286725) (lf 8892402629997261095088) (lf 286725) (lf 286725)) (node (lf 100617059377319) (lf 3424613) (lf 100617059377319) (lf 100617059377319)) (node (lf 9371810785588751483038) (lf 117661166649416) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 9150593986187843141784)) (node (node (lf 270353) (lf 17249067247) (lf 270353) (lf 270353)) (node (lf 11879686315) (lf 12214902838) (lf 11879686315) (lf 11879686315)) (node (lf 56629748359235) (lf 139654889193596) (lf 56629748359235) (lf 56629748359235)) (lf 140202699612375)) (node (node (lf 84628054252196339615170568) (lf 3178765) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1499191) (lf 16912449543) (lf 1499191) (lf 1499191)) (lf 7315497035) (lf 57731273498697)) (node (node (lf 14966579351) (lf 3391803) (lf 14966579351) (lf 14966579351)) (node (lf 11584834534455803985946) (lf 119858042454056) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 119311307415701) (lf 1135039063399416012))) (node (node (node (lf 303109) (lf 8658034777) (lf 303109) (lf 303109)) (node (lf 89464347826477860678582308) (lf 3375473) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 106115691421857) (lf 131955623329876) (lf 106115691421857) (lf 106115691421857)) (lf 53332555817045)) (node (node (lf 29138736029715) (lf 70927023743073) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228243495) (lf 1089636) (lf 4228243495) (lf 4228243495)) (lf 118211393151171) (lf 70925010313249)) (node (node (lf 7969822190145161560200) (lf 3162391) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 104465886920854) (lf 13422362641) (lf 104465886920854) (lf 104465886920854)) (lf 8707854109071898132676) (lf 62129453998121)) (node (node (lf 106113677893785) (lf 3457347) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557187765) (lf 123157382692916) (lf 106115557187765) (lf 106115557187765)) (lf 122610110881991) (lf 61030076833871))) (node (node (node (lf 79790579942186610048679940) (lf 2089195) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104447385737) (lf 3473785) (lf 128104447385737) (lf 128104447385737)) (node (lf 9445602264933327044768) (lf 128657491050586) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 139103322218709)) (node (node (lf 1237015) (lf 141304358969569) (lf 1237015) (lf 1237015)) (node (lf 62125695688745) (lf 10200743943) (lf 62125695688745) (lf 62125695688745)) (lf 119310502125765) (lf 141302345474209)) (node (node (lf 2214830107) (lf 3277089) (lf 2214830107) (lf 2214830107)) (node (lf 66524816023593) (lf 16107044881) (lf 66524816023593) (lf 66524816023593)) (lf 14966972619) (lf 1117024664621220008)) (node (node (lf 24741763391523) (lf 3195211) (lf 24741763391523) (lf 24741763391523)) (node (lf 1564735) (lf 126456051843126) (lf 1564735) (lf 1564735)) (lf 53332287348761) (lf 140203773452463))) (node (node (node (lf 253969) (lf 16980484317) (lf 253969) (lf 253969)) (node (lf 102815948431523) (lf 3506559) (lf 102815948431523) (lf 102815948431523)) (node (lf 55530505183301) (lf 16912449636) (lf 55530505183301) (lf 55530505183301)) (lf 69825498701903)) (node (node (lf 118208171548823) (lf 3162371) (lf 118208171548823) (lf 118208171548823)) (node (lf 8855234388183685070992) (lf 14362001415) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 58829979639883) (lf 1612349146718330918)) (node (node (lf 1302559) (lf 3178801) (lf 1302559) (lf 1302559)) (node (lf 136902151184565) (lf 119856968712216) (lf 136902151184565) (lf 136902151184565)) (lf 101553901350691461298487312) (lf 68726792478821)) (node (node (lf 1368103) (lf 3391835) (lf 1368103) (lf 1368103)) (node (lf 69823216672799) (lf 136351925076026) (lf 69823216672799) (lf 69823216672799)) (lf 119311441764505) (lf 111225898279995991730552880)))) (node (node (node (node (lf 1335429) (lf 1024121) (lf 1335429) (lf 1335429)) (node (lf 127005338427555) (lf 3424615) (lf 127005338427555) (lf 127005338427555)) (node (lf 35738356260897) (lf 126457259802696) (lf 35738356260897) (lf 35738356260897)) (lf 51133398212635)) (node (node (lf 1319057) (lf 141304358756543) (lf 1319057) (lf 1319057)) (node (lf 11879686309) (lf 12885991488) (lf 11879686309) (lf 11879686309)) (lf 47834057990211) (lf 9371954918371161194702)) (node (node (lf 84122774184073) (lf 3293453) (lf 84122774184073) (lf 84122774184073)) (node (lf 1396149973103861782) (lf 10200743953) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 6241755205) (lf 62129454243881)) (node (node (lf 35736342749209) (lf 3309885) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738222026805) (lf 128654135607336) (lf 35738222026805) (lf 35738222026805)) (lf 118761551593620) (lf 1135037413930401964))) (node (node (node (lf 1351813) (lf 141303956185273) (lf 1351813) (lf 1351813)) (node (lf 89464347826477860678565896) (lf 3482023) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 141300197744825) (lf 119861129461846) (lf 141300197744825) (lf 141300197744825)) (lf 68725718605909)) (node (node (lf 83418980840616371454885892) (lf 70926889590881) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11879702695) (lf 15704563818) (lf 11879702695) (lf 11879702695)) (lf 7896134315035445444742) (lf 106390194929471084095537184)) (node (node (lf 50029859659795) (lf 3424537) (lf 50029859659795) (lf 50029859659795)) (node (lf 31339772813337) (lf 14362001425) (lf 31339772813337) (lf 31339772813337)) (lf 6376005711) (lf 132506789404841)) (node (node (lf 8264866511433774596240) (lf 3342661) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 139100906021045) (lf 131953475846196) (lf 139100906021045) (lf 139100906021045)) (lf 122060287959238) (lf 69826438291535))) (node (node (node (lf 7379454313395251101828) (lf 1925307) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560081976655523119240) (lf 3219847) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5033730115) (lf 139652607492186) (lf 5033730115) (lf 5033730115)) (lf 139103053717709)) (node (node (lf 30238650343447) (lf 141304224751841) (lf 30238650343447) (lf 30238650343447)) (node (lf 62126769446957) (lf 12080021511) (lf 62126769446957) (lf 62126769446957)) (lf 119310502125705) (lf 9445746397716005191840)) (node (node (lf 6241394717) (lf 3227941) (lf 6241394717) (lf 6241394717)) (node (lf 106115288719541) (lf 16912449553) (lf 106115288719541) (lf 106115288719541)) (lf 16040845519) (lf 59930564976683)) (node (node (lf 55528357437477) (lf 3342673) (lf 55528357437477) (lf 55528357437477)) (node (lf 69823350956091) (lf 138550679928886) (lf 69823350956091) (lf 69823350956091)) (lf 53332287332425) (lf 9372026984762365821102))) (node (node (node (lf 1302673) (lf 141304224653501) (lf 1302673) (lf 1302673)) (node (lf 837765199746654370) (lf 1089543) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 112713432342723) (lf 136354877866086) (lf 112713432342723) (lf 112713432342723)) (lf 52232909938719)) (node (node (lf 118209782145171) (lf 3227907) (lf 118209782145171) (lf 118209782145171)) (node (lf 1482805) (lf 15033171975) (lf 1482805) (lf 1482805)) (lf 12175328519692063703115) (lf 131407277777095)) (node (node (lf 4228112407) (lf 3391797) (lf 4228112407) (lf 4228112407)) (node (lf 106115288604825) (lf 128653061865496) (lf 106115288604825) (lf 106115288604825)) (lf 132505178579145) (lf 62129722662989)) (node (node (lf 30239724216359) (lf 3178845) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115691372703) (lf 116561118134336) (lf 106115691372703) (lf 106115691372703)) (lf 136903762043081) (lf 132507192074449)))) (node (node (node (node (lf 1597575) (lf 1024101) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 3359083) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 70922862469153) (lf 138551887888456) (lf 70922862469153) (lf 70922862469153)) (lf 1558296054712582170)) (node (node (lf 1543675923) (lf 2105473) (lf 1543675923) (lf 1543675923)) (node (lf 15906218149) (lf 14228168788) (lf 15906218149) (lf 15906218149)) (lf 98531217785703672605851654) (lf 9371954918370892693662)) (node (node (lf 119307817394327) (lf 3244303) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015777091751) (lf 12080021521) (lf 105015777091751) (lf 105015777091751)) (lf 14832738507) (lf 66528037642341)) (node (node (lf 53328528777241) (lf 3408193) (lf 53328528777241) (lf 53328528777241)) (node (lf 33539064504365) (lf 139649252048936) (lf 33539064504365) (lf 33539064504365)) (lf 52232775720983) (lf 62129856929871))) (node (node (node (lf 188423) (lf 140754200363192) (lf 188423) (lf 188423)) (node (lf 128104447402149) (lf 3277173) (lf 128104447402149) (lf 128104447402149)) (node (lf 141300197728441) (lf 128657222615126) (lf 141300197728441) (lf 141300197728441)) (lf 68725987057693)) (node (node (lf 117110136283283) (lf 70926889394241) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226795) (lf 16644087928) (lf 12819226795) (lf 12819226795)) (lf 1646665) (lf 141302345490653)) (node (node (lf 10404368998033204142098) (lf 3162395) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 31339772715033) (lf 15033171985) (lf 31339772715033) (lf 31339772715033)) (lf 6375989319) (lf 136905372803273)) (node (node (lf 2617548835) (lf 3342663) (lf 2617548835) (lf 2617548835)) (node (lf 139101174472877) (lf 102266795671606) (lf 139101174472877) (lf 139101174472877)) (lf 122060220711062) (lf 132507192058063))) (node (node (node (lf 9887797121271134814212) (lf 8658067565) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1400875) (lf 3441021) (lf 1400875) (lf 1400875)) (node (lf 13624713411) (lf 131956428636256) (lf 13624713411) (lf 13624713411)) (lf 1826911)) (node (node (lf 47832446984211) (lf 141304224555201) (lf 47832446984211) (lf 47832446984211)) (node (lf 91882494649641645491191824) (lf 12482723847) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 128106595131529) (lf 7315726437)) (node (node (lf 10537361557) (lf 3375401) (lf 10537361557) (lf 10537361557)) (node (lf 106115288719529) (lf 92369177608216) (lf 106115288719529) (lf 106115288719529)) (lf 62127843434569) (lf 1630363545428901930)) (node (node (lf 95119098552483) (lf 3490133) (lf 95119098552483) (lf 95119098552483)) (node (lf 69823350956079) (lf 116560715481146) (lf 69823350956079) (lf 69823350956079)) (lf 66526426865689) (lf 70926084202545))) (node (node (node (lf 1433735) (lf 70927023726655) (lf 1433735) (lf 1433735)) (node (lf 1417261) (lf 1187973) (lf 1417261) (lf 1417261)) (node (lf 7822338331541218279556) (lf 136355146301546) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 69825364418591)) (node (node (lf 7896026202252887867526) (lf 3350935) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916265447573) (lf 15435874311) (lf 103916265447573) (lf 103916265447573)) (lf 129206509461699) (lf 130857454854342)) (node (node (lf 10805829787) (lf 3359031) (lf 10805829787) (lf 10805829787)) (node (lf 7084382990303170461848) (lf 139648178307096) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 8855378520966094717072) (lf 110016824881924623227781164)) (node (node (lf 56628003266595) (lf 3408225) (lf 56628003266595) (lf 56628003266595)) (node (lf 105015911309487) (lf 12885721152) (lf 105015911309487) (lf 105015911309487)) (lf 123709622493337) (lf 132507057856689)))) (node (node (node (node (lf 873787397950718084) (lf 827445) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786663433) (lf 3506539) (lf 26940786663433) (lf 26940786663433)) (node (lf 96718788228421268019740704) (lf 123159530176596) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 14832853195)) (node (node (lf 10403094675) (lf 70927023841345) (lf 10403094675) (lf 10403094675)) (node (lf 3288719399) (lf 14630821978) (lf 3288719399) (lf 3288719399)) (lf 127007083520195) (lf 53332690051105)) (node (node (lf 6789122479188201341064) (lf 3424531) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 104465954168998) (lf 12482723857) (lf 104465954168998) (lf 104465954168998)) (lf 15906513101) (lf 66527500738601)) (node (node (lf 106113677910173) (lf 3522881) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723839311917) (lf 109963242962996) (lf 68723839311917) (lf 68723839311917)) (lf 1540282755513507862) (lf 62129856897071))) (node (node (node (lf 1237127) (lf 2089213) (lf 1237127) (lf 1237127)) (node (lf 128105521160359) (lf 3375481) (lf 128105521160359) (lf 128105521160359)) (node (lf 7121298999747529801888) (lf 139652339056726) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 121510733455565)) (node (node (lf 117110136348821) (lf 70926084087873) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040583343) (lf 17046741118) (lf 16040583343) (lf 16040583343)) (lf 99135754527523827993837576) (lf 123710025179297)) (node (node (lf 981871590655615122) (lf 3408159) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35737953542169) (lf 15435874321) (lf 35737953542169) (lf 35737953542169)) (lf 14027448519) (lf 1117024664621465800)) (node (node (lf 11476967587) (lf 3457353) (lf 11476967587) (lf 11476967587)) (node (lf 7084401006900703232156) (lf 117659958689846) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 66526426882133) (lf 140203773485287))) (node (node (node (lf 1417373) (lf 14020102025498287898684) (lf 1417373) (lf 1417373)) (node (lf 58827831877675) (lf 3383707) (lf 58827831877675) (lf 58827831877675)) (node (lf 46734143692867) (lf 15435874404) (lf 46734143692867) (lf 46734143692867)) (lf 53332690034719)) (node (node (lf 87421443301523) (lf 141303419248833) (lf 87421443301523) (lf 87421443301523)) (node (lf 132503030833321) (lf 13422362631) (lf 132503030833321) (lf 132503030833321)) (lf 8560262142083443769480) (lf 13134568226422339960868)) (node (node (lf 14832378013) (lf 3506473) (lf 14832378013) (lf 14832378013)) (node (lf 136901614297257) (lf 105563317338136) (lf 136901614297257) (lf 136901614297257)) (lf 62128917192781) (lf 62129722712165)) (node (node (lf 774711505958748292) (lf 3473751) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 69823216705591) (lf 12483067962) (lf 69823216705591) (lf 69823216705591)) (lf 66526426767385) (lf 111225898279995991999184976))) (node (node (node (lf 1695919) (lf 1720445434923302974) (lf 1695919) (lf 1695919)) (node (lf 7315267629) (lf 11275378728) (lf 7315267629) (lf 7315267629)) (node (lf 954875284611965060) (lf 138554572243056) (lf 954875284611965060) (lf 954875284611965060)) (lf 123710025162959)) (node (node (lf 48930482233367) (lf 3514795) (lf 48930482233367) (lf 48930482233367)) (node (lf 103366442524820) (lf 16107044871) (lf 103366442524820) (lf 103366442524820)) (lf 1053962173398212802) (lf 130857387475110)) (node (node (lf 10671579287) (lf 3506487) (lf 10671579287) (lf 10671579287)) (node (lf 34638710399019) (lf 105564391079976) (lf 34638710399019) (lf 34638710399019)) (lf 1744981) (lf 139104127639757)) (node (node (lf 88859811120685952352403462) (lf 3514795) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 140200551833759) (lf 136352327729216) (lf 140200551833759) (lf 140200551833759)) (lf 136904298930377) (lf 132506789224625))))) (node (node (node (node (node (lf 548869) (lf 9445818464107209818288) (lf 548869) (lf 548869)) (node (lf 127005338443943) (lf 3539301) (lf 127005338443943) (lf 127005338443943)) (node (lf 9371806279240076607646) (lf 119860189937736) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1794139)) (node (node (lf 401425) (lf 17249067231) (lf 401425) (lf 401425)) (node (lf 11611234469) (lf 12482723845) (lf 11611234469) (lf 11611234469)) (lf 47834058006599) (lf 122610245099679)) (node (node (lf 84628054252200188107210760) (lf 3195149) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 34638307581975) (lf 16912539772) (lf 34638307581975) (lf 34638307581975)) (lf 5436448837) (lf 57731273498665)) (node (node (lf 14966841503) (lf 3440955) (lf 14966841503) (lf 14966841503)) (node (lf 1414164371814563866) (lf 123156577386536) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 121510330671253) (lf 1135039063399415980))) (node (node (node (lf 565253) (lf 8121032793) (lf 565253) (lf 565253)) (node (lf 89464347790445215167578120) (lf 3408241) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 141300197744829) (lf 136353669906516) (lf 141300197744829) (lf 141300197744829)) (lf 53332555817037)) (node (node (lf 46731190542357) (lf 70927023743041) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449600047) (lf 15435874309) (lf 7449600047) (lf 7449600047)) (lf 127007486173379) (lf 70925010214945)) (node (node (lf 1269787) (lf 3227927) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 13422960712) (lf 1515577) (lf 1515577)) (lf 1695823) (lf 66527500509225)) (node (node (lf 123708011454621) (lf 3178821) (lf 123708011454621) (lf 123708011454621)) (node (lf 139101174472891) (lf 12080414772) (lf 139101174472891) (lf 139101174472891)) (lf 122610110881943) (lf 61030076833839))) (node (node (node (lf 110512261243017) (lf 2089179) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521225897) (lf 3506553) (lf 128105521225897) (lf 128105521225897)) (node (lf 9445602263833815416992) (lf 131956025983066) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 123709890928797)) (node (node (lf 17044108140563) (lf 141304358969537) (lf 17044108140563) (lf 17044108140563)) (node (lf 62126769446959) (lf 10201653272) (lf 62126769446959) (lf 62126769446959)) (lf 128106595147973) (lf 123709622460577)) (node (node (lf 4093878299) (lf 3522851) (lf 4093878299) (lf 4093878299)) (node (lf 66524816023577) (lf 16107315312) (lf 66524816023577) (lf 66524816023577)) (lf 16040714443) (lf 1925227)) (node (node (lf 29139809902627) (lf 3342667) (lf 29139809902627) (lf 29139809902627)) (node (lf 35738356244535) (lf 128655075131446) (lf 35738356244535) (lf 35738356244535)) (lf 66526426882121) (lf 9372026984762366017742))) (node (node (node (lf 385041) (lf 16980484285) (lf 385041) (lf 385041)) (node (lf 129204227498147) (lf 3539327) (lf 129204227498147) (lf 129204227498147)) (node (lf 55531042054213) (lf 17046683748) (lf 55531042054213) (lf 55531042054213)) (lf 69825498701855)) (node (node (lf 118209782161559) (lf 3187075) (lf 118209782161559) (lf 118209782161559)) (node (lf 8855301943827497320592) (lf 14362402902) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 58829979607107) (lf 1612345848116068390)) (node (node (lf 2214846487) (lf 3211569) (lf 2214846487) (lf 2214846487)) (node (lf 101716973658265) (lf 123155503644696) (lf 101716973658265) (lf 101716973658265)) (lf 132505178595533) (lf 59930565189709)) (node (node (lf 25841275035683) (lf 3440987) (lf 25841275035683) (lf 25841275035683)) (node (lf 96111964126363120197550110) (lf 138550948364346) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 123709622509769) (lf 111225898279994892218925104)))) (node (node (node (node (lf 1597573) (lf 991333) (lf 1597573) (lf 1597573)) (node (lf 127005875298467) (lf 3457383) (lf 127005875298467) (lf 127005875298467)) (node (lf 35738356162593) (lf 128656283091016) (lf 35738356162593) (lf 35738356162593)) (lf 1558297154291458122)) (node (node (lf 1450129) (lf 17114718399) (lf 1450129) (lf 1450129)) (node (lf 12685025453) (lf 13422362629) (lf 12685025453) (lf 12685025453)) (lf 56630687883331) (lf 8265145767599913156766)) (node (node (lf 101715094462613) (lf 3326221) (lf 101715094462613) (lf 101715094462613)) (node (lf 1396146674501730326) (lf 10201735192) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 7315628109) (lf 66527500755017)) (node (node (lf 53328528793625) (lf 3277119) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738222026797) (lf 131952670539816) (lf 35738222026797) (lf 35738222026797)) (lf 120960574849172) (lf 1957999))) (node (node (node (lf 1613957) (lf 141303956054201) (lf 1613957) (lf 1613957)) (node (lf 97318121824421) (lf 3506545) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197744817) (lf 123159664394326) (lf 141300197744817) (lf 141300197744817)) (lf 53332555767885)) (node (node (lf 83418980840616371656237060) (lf 70926889590849) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12819243183) (lf 16107044869) (lf 12819243183) (lf 12819243183)) (lf 8486430125394151096454) (lf 106390194929471084095471648)) (node (node (lf 50031738740763) (lf 3473689) (lf 50031738740763) (lf 50031738740763)) (node (lf 35737953558569) (lf 14362484822) (lf 35737953558569) (lf 35737953558569)) (lf 7449747535) (lf 136904835915977)) (node (node (lf 8265006124671624773776) (lf 3162439) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115557138605) (lf 136351522422836) (lf 106115557138605) (lf 106115557138605)) (lf 122060287959190) (lf 69826438291503))) (node (node (node (lf 237585) (lf 1794235) (lf 237585) (lf 237585)) (node (lf 8560118005452542083208) (lf 3375485) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5033746499) (lf 15033204832) (lf 5033746499) (lf 5033746499)) (lf 139103053717661)) (node (node (lf 47830836387863) (lf 141304224751809) (lf 47830836387863) (lf 47830836387863)) (node (lf 62126769446953) (lf 12080701492) (lf 62126769446953) (lf 62126769446953)) (lf 128107132035269) (lf 9445746397716005126304)) (node (node (lf 6241361941) (lf 3211559) (lf 6241361941) (lf 6241361941)) (node (lf 101717107974313) (lf 16912621692) (lf 101717107974313) (lf 101717107974313)) (lf 8781650092566125297862) (lf 1630363545496281162)) (node (node (lf 55528894308389) (lf 3375445) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738356211759) (lf 139650191573046) (lf 35738356211759) (lf 35738356211759)) (lf 66526963769429) (lf 9372026984762097385646))) (node (node (node (lf 1433745) (lf 141304224522429) (lf 1433745) (lf 1433745)) (node (lf 1053937981860438178) (lf 139269) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 117111478853827) (lf 138553901154406) (lf 117111478853827) (lf 117111478853827)) (lf 69825364451407)) (node (node (lf 118209782210711) (lf 3252619) (lf 118209782210711) (lf 118209782210711)) (node (lf 33538661720085) (lf 15033491552) (lf 33538661720085) (lf 33538661720085)) (lf 113813212455107) (lf 131407277777063)) (node (node (lf 6375596055) (lf 3424565) (lf 6375596055) (lf 6375596055)) (node (lf 136902151184553) (lf 131951596797976) (lf 136902151184553) (lf 136902151184553)) (lf 132506252353741) (lf 62129722662957)) (node (node (lf 56628003282983) (lf 3342685) (lf 56628003282983) (lf 56628003282983)) (node (lf 140200686117047) (lf 117660629778496) (lf 140200686117047) (lf 140200686117047)) (lf 136903762043033) (lf 132507192074417)))) (node (node (node (node (lf 1335443) (lf 1024085) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 3391851) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 96718788228421268288241712) (lf 139651399532616) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 1558297154224209946)) (node (node (lf 1812127763) (lf 70927023841401) (lf 1812127763) (lf 1812127763)) (node (lf 15906349229) (lf 14362001413) (lf 15906349229) (lf 15906349229)) (lf 98531217821735768159698950) (lf 9371950412022486253726)) (node (node (lf 119307280507017) (lf 3260687) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015777091735) (lf 12080783412) (lf 105015777091735) (lf 105015777091735)) (lf 15906480331) (lf 62129454227529)) (node (node (lf 53330676293661) (lf 3440961) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738221977645) (lf 100067638165556) (lf 35738221977645) (lf 35738221977645)) (lf 52232641372183) (lf 62129856929839))) (node (node (node (lf 319495) (lf 140754200232120) (lf 319495) (lf 319495)) (node (lf 101716705222823) (lf 3309941) (lf 101716705222823) (lf 101716705222823)) (node (lf 106115557105825) (lf 131955757547606) (lf 106115557105825) (lf 106115557105825)) (lf 105181121517887267174711324)) (node (node (lf 99516339658901) (lf 70926621089889) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452267) (lf 16912449541) (lf 16040452267) (lf 16040452267)) (lf 99135754527527676485877828) (lf 123710025212065)) (node (node (lf 120407194837147) (lf 3195163) (lf 120407194837147) (lf 120407194837147)) (node (lf 66524279136297) (lf 15033573472) (lf 66524279136297) (lf 66524279136297)) (lf 7449731143) (lf 136905372803241)) (node (node (lf 2886000675) (lf 3375433) (lf 2886000675) (lf 2886000675)) (node (lf 139101174472861) (lf 105565330604086) (lf 139101174472861) (lf 139101174472861)) (lf 1777753) (lf 132507192058031))) (node (node (node (lf 1286289) (lf 8389501021) (lf 1286289) (lf 1286289)) (node (lf 32438747504683) (lf 3473789) (lf 32438747504683) (lf 32438747504683)) (node (lf 13624729795) (lf 136354475212896) (lf 13624729795) (lf 13624729795)) (lf 53332690034775)) (node (node (lf 47832447049751) (lf 141303956250849) (lf 47832447049751) (lf 47832447049751)) (node (lf 106114751783081) (lf 12483354682) (lf 106114751783081) (lf 106114751783081)) (lf 128107668971721) (lf 7315693605)) (node (node (lf 12684861595) (lf 3408169) (lf 12684861595) (lf 12684861595)) (node (lf 106115288719513) (lf 98966247473176) (lf 106115288719513) (lf 106115288719513)) (lf 62128917192783) (lf 131407546245291)) (node (node (lf 99517145063587) (lf 3359063) (lf 99517145063587) (lf 99517145063587)) (node (lf 69823350956063) (lf 117660227125306) (lf 69823350956063) (lf 69823350956063)) (lf 66526963769417) (lf 62129722695729))) (node (node (node (lf 1695879) (lf 69826438225983) (lf 1695879) (lf 1695879)) (node (lf 3288703019) (lf 10200743941) (lf 3288703019) (lf 3288703019)) (node (lf 918844288368394372) (lf 138554169589866) (lf 918844288368394372) (lf 918844288368394372)) (lf 123710025195735)) (node (node (lf 7896026205551422750854) (lf 3416479) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101716973625493) (lf 15436144742) (lf 101716973625493) (lf 101716973625493)) (lf 981897982156300482) (lf 130857454854310)) (node (node (lf 10805829783) (lf 3408183) (lf 10805829783) (lf 10805829783)) (node (lf 9150449853405433594024) (lf 98967321215016) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 8855446076609906966672) (lf 139104396091627)) (node (node (lf 56628540137507) (lf 3440993) (lf 56628540137507) (lf 56628540137507)) (node (lf 105015911309471) (lf 126456722931776) (lf 105015911309471) (lf 105015911309471)) (lf 136903762026697) (lf 132507057660081)))) (node (node (node (node (lf 1089541) (lf 696373) (lf 1089541) (lf 1089541)) (node (lf 57728185999399) (lf 3539307) (lf 57728185999399) (lf 57728185999399)) (node (lf 96718788228420168508112928) (lf 14227898452) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 14967070923)) (node (node (lf 10403111059) (lf 70927023808625) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 15033171973) (lf 4228259887) (lf 4228259887)) (lf 118211393167559) (lf 53332689952801)) (node (node (lf 7969714099905612644488) (lf 3490067) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 104465954168982) (lf 12483436602) (lf 104465954168982) (lf 104465954168982)) (lf 14832738501) (lf 57731139051561)) (node (node (lf 123705863954589) (lf 3547567) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723839311901) (lf 116560312827956) (lf 68723839311901) (lf 68723839311901)) (lf 1540279456911376406) (lf 69826572574799))) (node (node (node (lf 1368199) (lf 2072811) (lf 1368199) (lf 1368199)) (node (lf 128104447402121) (lf 3408249) (lf 128104447402121) (lf 128104447402121)) (node (lf 9445602264933595545776) (lf 123159932829786) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 139103053766869)) (node (node (lf 6641530511650192507012) (lf 141304359002361) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8781505959783715651750) (lf 1187847) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 99135754527527676485877768) (lf 141302345490641)) (node (node (lf 981886983952629915) (lf 3490079) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 31339638497305) (lf 15436226662) (lf 31339638497305) (lf 31339638497305)) (lf 14966989007) (lf 1117024664621465768)) (node (node (lf 11476983971) (lf 3490121) (lf 11476983971) (lf 11476983971)) (node (lf 9298023808194401697964) (lf 119858981978166) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 48934106603545) (lf 131407411994831))) (node (node (node (lf 1679517) (lf 17249050861) (lf 1679517) (lf 1679517)) (node (lf 58827831894059) (lf 3408255) (lf 58827831894059) (lf 58827831894059)) (node (lf 55530236715075) (lf 15704342628) (lf 55530236715075) (lf 55530236715075)) (lf 53332690001999)) (node (node (lf 100615582834835) (lf 9482770506747171569856) (lf 100615582834835) (lf 100615582834835)) (node (lf 132504104607917) (lf 13422878792) (lf 132504104607917) (lf 132504104607917)) (lf 8560262142083443753096) (lf 1892455)) (node (node (lf 12684861589) (lf 3522857) (lf 12684861589) (lf 12684861589)) (node (lf 136901614297241) (lf 109961363914776) (lf 136901614297241) (lf 136901614297241)) (lf 62128917192777) (lf 68727060930667)) (node (node (lf 810740302977712260) (lf 3490135) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 69823216705583) (lf 126456320278586) (lf 69823216705583) (lf 69823216705583)) (lf 123709622509781) (lf 111225898279995991999184944))) (node (node (node (lf 927837191354318982) (lf 14093889002892771967038) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094009381) (lf 12080021509) (lf 4094009381) (lf 4094009381)) (node (lf 1630279) (lf 139654083887216) (lf 1630279) (lf 1630279)) (lf 140202833862871)) (node (node (lf 48932092846103) (lf 3547567) (lf 48932092846103) (lf 48932092846103)) (node (lf 101167217803412) (lf 16107233392) (lf 101167217803412) (lf 101167217803412)) (lf 1679437) (lf 1908841)) (node (node (lf 12819095707) (lf 3522871) (lf 12819095707) (lf 12819095707)) (node (lf 33539064422427) (lf 109962437656616) (lf 33539064422427) (lf 33539064422427)) (lf 12544200349672429617172) (lf 139104127639725)) (node (node (lf 96218610196643) (lf 3539297) (lf 96218610196643) (lf 96218610196643)) (node (lf 7084410014100092207262) (lf 138551351017536) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 136904298930329) (lf 141303419117745))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 9445818464106941382832) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005875314855) (lf 3359079) (lf 127005875314855) (lf 127005875314855)) (node (lf 1581121) (lf 123158724870216) (lf 1581121) (lf 1581121)) (lf 52233044189259)) (node (node (lf 663569) (lf 17249067199) (lf 663569) (lf 663569)) (node (lf 12684992683) (lf 12483338298) (lf 12684992683) (lf 12684992683)) (lf 56630151028807) (lf 140202699579599)) (node (node (lf 84628054252200188107194376) (lf 3244301) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11437260579666835849238) (lf 17046683655) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6241787981) (lf 66528037642343)) (node (node (lf 8191210140627843104918) (lf 3522875) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 855787295844155546) (lf 11275108392) (lf 855787295844155546) (lf 855787295844155546)) (lf 120960776315076) (lf 1080994218401956012))) (node (node (node (lf 1122437) (lf 13872528070709319761976) (lf 1122437) (lf 1122437)) (node (lf 89464347826474012186542088) (lf 3441009) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 106115691389105) (lf 138552693194836) (lf 106115691389105) (lf 106115691389105)) (lf 68725987057755)) (node (node (lf 46732801155093) (lf 70927023611969) (lf 46732801155093) (lf 46732801155093)) (node (lf 91277957943850287122169894) (lf 15436128358) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 127008023044291) (lf 106390194929471084095537232)) (node (node (lf 50029859676187) (lf 3375385) (lf 50029859676187) (lf 50029859676187)) (node (lf 35737953558581) (lf 14227767313) (lf 35737953558581) (lf 35737953558581)) (lf 5436465227) (lf 136905372803303)) (node (node (lf 123708011454617) (lf 3227973) (lf 123708011454617) (lf 123708011454617)) (node (lf 103916399665325) (lf 126455917625396) (lf 103916399665325) (lf 103916399665325)) (lf 119311441649815) (lf 69826438324303))) (node (node (node (lf 6198790635083801870468) (lf 2089147) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6789194545579406164104) (lf 3539321) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1597507) (lf 136354072559706) (lf 1597507) (lf 1597507)) (lf 139103322218701)) (node (node (lf 30238247673875) (lf 141304358904033) (lf 30238247673875) (lf 30238247673875)) (node (lf 35737416605737) (lf 11274616839) (lf 35737416605737) (lf 35737416605737)) (lf 110514274869385) (lf 9445746397716005191888)) (node (node (lf 6241361947) (lf 3178789) (lf 6241361947) (lf 6241361947)) (node (lf 66524279021593) (lf 16643981329) (lf 66524279021593) (lf 66524279021593)) (lf 14966972615) (lf 61030211084363)) (node (node (lf 55528088969251) (lf 3178833) (lf 55528088969251) (lf 55528088969251)) (node (lf 35738356244527) (lf 131953610063926) (lf 35738356244527) (lf 35738356244527)) (lf 48934106505241) (lf 9372026984762366017710))) (node (node (node (lf 647185) (lf 16980353213) (lf 647185) (lf 647185)) (node (lf 102816082649251) (lf 57349) (lf 102816082649251) (lf 102816082649251)) (node (lf 97926090784102505085681668) (lf 128658296356966) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 52232909938767)) (node (node (lf 100615985488019) (lf 3195139) (lf 100615985488019) (lf 100615985488019)) (node (lf 8855301943827497287824) (lf 14630469639) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 12175256455500821782594) (lf 13208364209916567142438)) (node (node (lf 4228128799) (lf 3309873) (lf 4228128799) (lf 4228128799)) (node (lf 136901614280873) (lf 10201366552) (lf 136901614280873) (lf 136901614280873)) (lf 132506252353743) (lf 59930565189677)) (node (node (lf 30239321546787) (lf 3473755) (lf 30239321546787) (lf 30239321546787)) (node (lf 106115691405495) (lf 139650460008506) (lf 106115691405495) (lf 106115691405495)) (lf 136904298930391) (lf 132507192107217)))) (node (node (node (node (lf 1204359) (lf 991317) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 3506535) (lf 127005875364007) (lf 127005875364007)) (node (lf 70922862567473) (lf 131954818023496) (lf 70922862567473) (lf 70922862567473)) (lf 1558297154291458074)) (node (node (lf 1712273) (lf 17114587327) (lf 1712273) (lf 1712273)) (node (lf 15906250925) (lf 13422862408) (lf 15906250925) (lf 15906250925)) (lf 56630687948871) (lf 9371954918371161194654)) (node (node (lf 119307280507029) (lf 3162383) (lf 119307280507029) (lf 119307280507029)) (node (lf 11437260579666835849238) (lf 11274616849) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14027432139) (lf 66527500754985)) (node (node (lf 53330676293663) (lf 3350935) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738222026781) (lf 136350717116456) (lf 35738222026781) (lf 35738222026781)) (lf 990910679573102740) (lf 62129856929895))) (node (node (node (lf 1105927) (lf 136904835801273) (lf 1105927) (lf 1105927)) (node (lf 101716168335525) (lf 3539313) (lf 101716168335525) (lf 101716168335525)) (node (lf 141300197744801) (lf 14362116182) (lf 141300197744801) (lf 141300197744801)) (lf 68725987057749)) (node (node (lf 99516071190675) (lf 70926889525345) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040468655) (lf 16107217008) (lf 16040468655) (lf 16040468655)) (lf 8486466157489772093574) (lf 106390194929471083827036192)) (node (node (lf 50031738707987) (lf 3490073) (lf 50031738707987) (lf 50031738707987)) (node (lf 35737953558553) (lf 14630469649) (lf 35737953558553) (lf 35737953558553)) (lf 5302214727) (lf 136904835915945)) (node (node (lf 8265006124671490523280) (lf 3211591) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115557138589) (lf 138550545711156) (lf 106115557138589) (lf 106115557138589)) (lf 118761685827734) (lf 132507192090855))) (node (node (node (lf 368657) (lf 1144052859522465978) (lf 368657) (lf 368657)) (node (lf 8560118009301034123400) (lf 3391869) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1450199766641705027) (lf 126458870415456) (lf 1450199766641705027) (lf 1450199766641705027)) (lf 8265136760400524181660)) (node (node (lf 47832447000599) (lf 141304224686305) (lf 47832447000599) (lf 47832447000599)) (node (lf 91880723694654925561987088) (lf 12214255623) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 114912455598217) (lf 9445746397715736690848)) (node (node (lf 6241624093) (lf 3227943) (lf 6241624093) (lf 6241624093)) (node (lf 101717107974297) (lf 17046683665) (lf 101717107974297) (lf 101717107974297)) (lf 1712209) (lf 1630363545496281130)) (node (node (lf 88253503491431971867082756) (lf 3391829) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738356211743) (lf 105565599039546) (lf 35738356211743) (lf 35738356211743)) (lf 53332287332377) (lf 9372022478413690945710))) (node (node (node (lf 1695889) (lf 1153060608667254972) (lf 1695889) (lf 1695889)) (node (lf 1053944579064430763) (lf 1187845) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 117111747289283) (lf 139653412798566) (lf 117111747289283) (lf 117111747289283)) (lf 69825364451359)) (node (node (lf 6715326495144419672198) (lf 3260675) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11363464596172608667668) (lf 819207) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 120410282221763) (lf 128108608413863)) (node (node (lf 6375858207) (lf 3473717) (lf 6375858207) (lf 6375858207)) (node (lf 136902151184537) (lf 136349643374616) (lf 136902151184537) (lf 136902151184537)) (lf 132506252353737) (lf 68727060930637)) (node (node (lf 56628540153895) (lf 3318163) (lf 56628540153895) (lf 56628540153895)) (node (lf 140200686117039) (lf 119859653066816) (lf 140200686117039) (lf 140200686117039)) (lf 123709622493385) (lf 141303419363505)))) (node (node (node (node (lf 1597587) (lf 1024053) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 3441003) (lf 1384489) (lf 1384489)) (node (lf 96718788228421268288241696) (lf 117661971955796) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 122610379350219)) (node (node (lf 1234000593027235859) (lf 70927023841393) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 8707709976289488486564) (lf 14362386518) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 113812943986883) (lf 1843297)) (node (node (lf 101715631349909) (lf 3293455) (lf 101715631349909) (lf 101715631349909)) (node (lf 101717107859607) (lf 12214255633) (lf 101717107859607) (lf 101717107859607)) (lf 14027432133) (lf 62129454227497)) (node (node (lf 53330676293657) (lf 3473729) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738221977629) (lf 102266661453876) (lf 35738221977629) (lf 35738221977629)) (lf 1540282755513507910) (lf 69826572574823))) (node (node (node (lf 581639) (lf 136904768684216) (lf 581639) (lf 581639)) (node (lf 128104984289447) (lf 3342709) (lf 128104984289447) (lf 128104984289447)) (node (lf 141300197728433) (lf 136353804124246) (lf 141300197728433) (lf 141300197728433)) (lf 105181121531399715324264476)) (node (node (lf 117108525703317) (lf 70926621089857) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226791) (lf 16912523388) (lf 12819226791) (lf 12819226791)) (lf 99135164195684672269221896) (lf 123710025179345)) (node (node (lf 120407060603027) (lf 3244315) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524279136281) (lf 819217) (lf 66524279136281) (lf 66524279136281)) (lf 7449862223) (lf 132506789159081)) (node (node (lf 1306066984232058915) (lf 3408201) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 139100905971885) (lf 109963377180726) (lf 139100905971885) (lf 139100905971885)) (lf 53332287348821) (lf 140203907735759))) (node (node (node (lf 1417361) (lf 8389500989) (lf 1417361) (lf 1417361)) (node (lf 32438613270563) (lf 3539325) (lf 32438613270563) (lf 32438613270563)) (node (lf 111063963566275) (lf 138553498501216) (lf 111063963566275) (lf 111063963566275)) (lf 53332690034767)) (node (node (lf 84022336846697872777953286) (lf 141303956250817) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132504104607919) (lf 12885426183) (lf 132504104607919) (lf 132504104607919)) (lf 7969930299079227113608) (lf 59930162274341)) (node (node (lf 10805813397) (lf 3424553) (lf 10805813397) (lf 10805813397)) (node (lf 136902151184567) (lf 100065759117336) (lf 136902151184567) (lf 136902151184567)) (lf 53331750395977) (lf 1071986469458493610)) (node (node (lf 99517413499043) (lf 3408215) (lf 99517413499043) (lf 99517413499043)) (node (lf 34638576148527) (lf 119859250413626) (lf 34638576148527) (lf 34638576148527)) (lf 53332287234073) (lf 62129722499121))) (node (node (node (lf 1433759) (lf 1720445434923434078) (lf 1433759) (lf 1433759)) (node (lf 3288703013) (lf 10201636888) (lf 3288703013) (lf 3288703013)) (node (lf 954873085387358340) (lf 139653681234026) (lf 954873085387358340) (lf 954873085387358340)) (lf 123710025195727)) (node (node (lf 1253401) (lf 3449251) (lf 1253401) (lf 1253401)) (node (lf 103915996881045) (lf 15704342535) (lf 103915996881045) (lf 103915996881045)) (lf 1053955576194228418) (lf 127558852591782)) (node (node (lf 12819112095) (lf 3424567) (lf 12819112095) (lf 12819112095)) (node (lf 9150449853405433495704) (lf 100066832859176) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 8855446076609906933904) (lf 132507057873101)) (node (node (lf 56628540203047) (lf 3473761) (lf 56628540203047) (lf 56628540203047)) (node (lf 140200551866551) (lf 128655746220096) (lf 140200551866551) (lf 140200551866551)) (lf 119311307448473) (lf 141303419314385)))) (node (node (node (node (lf 73733) (lf 13724936103171109584948) (lf 73733) (lf 73733)) (node (lf 57727649128457) (lf 3342701) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115691421881) (lf 126458065109076) (lf 106115691421881) (lf 106115691421881)) (lf 999920078253801626)) (node (node (lf 84672462880915) (lf 70927023808609) (lf 84672462880915) (lf 84672462880915)) (node (lf 7449485359) (lf 15033475168) (lf 7449485359) (lf 7449485359)) (lf 127007486189767) (lf 53332555800657)) (node (node (lf 7969822186296669536392) (lf 3178773) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101167352037526) (lf 12885426193) (lf 101167352037526) (lf 101167352037526)) (lf 15906480325) (lf 66528037642313)) (node (node (lf 106113677910169) (lf 3391811) (lf 106113677910169) (lf 106113677910169)) (node (lf 95509714816837451367415836) (lf 117659824472116) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 12617996333166656798742) (lf 69826572574767))) (node (node (node (lf 1630343) (lf 2072795) (lf 1630343) (lf 1630343)) (node (lf 128104984289445) (lf 3424633) (lf 128104984289445) (lf 128104984289445)) (node (lf 9445602264933595545760) (lf 14630551642) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 121510733455517)) (node (node (lf 7822122132367603810436) (lf 141304359002337) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1450033) (lf 1105937) (lf 1450033) (lf 1450033)) (lf 99135754527527676485861384) (lf 123709890961569)) (node (node (lf 981886983818403986) (lf 3522847) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 66524279119913) (lf 15704342545) (lf 66524279119913) (lf 66524279119913)) (lf 16040730831) (lf 1080992019110232232)) (node (node (lf 93469629776035) (lf 3539273) (lf 93469629776035) (lf 93469629776035)) (node (lf 9298023808194401697948) (lf 123157516910646) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 53332287348809) (lf 131407411994799))) (node (node (node (lf 1679533) (lf 17249050845) (lf 1679533) (lf 1679533)) (node (lf 58827831861283) (lf 3441023) (lf 58827831861283) (lf 58827831861283)) (node (lf 55530505150531) (lf 16107044964) (lf 55530505150531) (lf 55530505150531)) (lf 69825498701911)) (node (node (lf 118207768879251) (lf 9482770506746634698944) (lf 118207768879251) (lf 118207768879251)) (node (lf 132504104607913) (lf 14227767303) (lf 132504104607913) (lf 132504104607913)) (lf 1663051) (lf 61029808136231)) (node (node (lf 14832345237) (lf 3457325) (lf 14832345237) (lf 14832345237)) (node (lf 106115288703145) (lf 116558433779736) (lf 106115288703145) (lf 106115288703145)) (lf 101553310987325458780586000) (lf 62129722712141)) (node (node (lf 810742502000967812) (lf 3539287) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 69823216705567) (lf 128655343566906) (lf 69823216705567) (lf 69823216705567)) (lf 119311441764553) (lf 111225344864161882050265136))) (node (node (node (lf 1187857) (lf 14093889002892771967038) (lf 1187857) (lf 1187857)) (node (lf 7315365933) (lf 12080685108) (lf 7315365933) (lf 7315365933)) (node (lf 43435608825923) (lf 138555109113976) (lf 43435608825923) (lf 43435608825923)) (lf 123710025162911)) (node (node (lf 84626873552489231146975240) (lf 3383707) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 103366241058964) (lf 16643981319) (lf 103366241058964) (lf 103366241058964)) (lf 5436448843) (lf 62129454243941)) (node (node (lf 14966579355) (lf 3178809) (lf 14966579355) (lf 14966579355)) (node (lf 1414164371881812010) (lf 116559507521576) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 121510599237829) (lf 139104396091597)) (node (node (lf 100616656707747) (lf 3375461) (lf 100616656707747) (lf 100616656707747)) (node (lf 9371810785588751548590) (lf 139650862661696) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 136903761928345) (lf 9445818464107210014928))))))
set_option maxRecDepth 524288 in
private def p2223197 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc726fcc2070de935e60128023003e33941a881e310661bf46be82271af22a326d6c65f10f5164e0678a81018616d42e485c30b8e164c07e8ab1153a2a346fa88cb1b5a2ad46fbc3c31aee35d26facd8719e136b644988d9119623544618a89156a2ab455c887b14b223fc4c8841708360e641668dad14f937ce25086f29be321dc6f7cd1b13e125ae0118021003e041c177896b125137b655c88bf1a4137ae6bb8dd89bd30adc03e49d193a21ac46f3c8f713e9379639388309bc719b43d388809bc3078c672452d8a5a21da6bec023003e1bf439c8d7c9bbf0d8c41a496b94a225aa6eec025003e1bf46d784bf0aba2ab26edc6750b59376640e8a7c9b7317ac6dc4dc599d216d4681cd03106936de2da8dc50b6a34fc2d78a9d094236da500ca511401375e3c080609bab32b44a94db199d6128455281ef14f236c41b68836925f27ec4974da990f62a346808a628ba7174c2e78da89ba7175c2ed8da9953a23645584da39b462ae266ccda91562224c45f88c111862ad45568a9d0bae173c2aa8a8d152233ac667847d0942194c3418aa515321e6431386ad0dd233644f84dc59522173c2e88a9d151a19f46e24dd190621ccc3968dbf155a2a943cb88789b9f36a455885b50046007c69f8831153a1bf42eb8a8d0e661ce45568a79117635ee11382cd12b235ec20d4dcd8e6620c26e5ca69199e20c432985af0a8e36fc43d8dc9913622944538ab5155a2a7439987270c8612b422885869a13175c2e78d089b8f224c6a8887b154a194c6e2c4a10b61370e3d086e89b832a742e78a91199e194c43d8dbf94be23dc4bb83089b7b11c42c34dbb92e6296c4c84d9d999e20d441886531b1e36726d3c5b51b4d36e66d888309b6f175c5464da7906236c454685d70ba2369a6d8c1e319b636c26dac8f7147d24ce5248932911716d444585ac9b6728fc52089949b5f1c9c39a8daf154936764a98d9c9b632a9439c8daf83de29e26d6ca791b571ce46924da98ba617646d3ca911a7e2a7245fc8bf117a2a742ec8ab08a6f21ec29b88789b4b20fc54c4da3908e2a126d0c3d10611367e2f385ac922319640348133122224d652589349b3b367453c836719e1367637e8023003e07bc1158aa5059a1c9c5564d9b9a0a12fa6ccc7351559365e1ab88cd106600741d88ce505f211140dc82330516076a6cac4ed08ad364e68e887a9b23165c29a88769b1f23fc52c887a9b1b0ec41a5843e9b170b7c2214d8986b6088453c4d8786a220d26c2c351106a17c46b24d839196360655a8d7f90262a826bec22714f135ee47c89969af312ec53c8489040e2a926bbc351063935d640b8a7c9ae723e44ac4d7188de161a6b7c72f1adb0db44194d6b9126235c43b879d155935a60dd826c949f29445274d678bc2359654888191541358e46c88309ac320545484d0f9a1e29f26afc5e1106d35761ad8d529ab70d5c534801d19ca350415b8213002a06e417c82fd075e109405f8d598bc220d2661ccc314b1355e69e8a9d032e2a246aac35707da0c726a9c207063d354644988d510f21e5c5564d4f8cfe16b26a6c8c51a970d8c4194d498dfa1c2c3888aad151a23042f588309a7b179c69e4d47913e351632c887a9a87194c2d64d4186960c7269fc5dd1a7b19f42d64d3b85be111269cc78d0de934de1b682df049d34d62f38cde9a670ecc0304d31869a0c7a697c8cd106934b646588349a5711f42d74d2994a2273a693cd1b136934961b388369a4729f4690c8171569347e44e8797104e21e468eca3b1a37296c52c4d19890e1b82001ca6d0006299c03481fb1226253e51c894e9a2f233468ac357106533b6419883106c617846768a7c930323fc4c04d119a220c8a689ca6f14d20d5c19083eb07d201f2688ca6f14d20fd41f9807c9a1f008c01082ef103a205c1c58a91156a2a242f08d0d919a342e1ab88349a132a445468d07894233aa682ccff12b5340e1b18cf09a0312ec67fc8fb137933f64408cfb93b2290452f4cf986c6235c4194cf7947226c267aca8d091212ea679c667091e165a678ca7d19df206c5504ced903a2a42674cce9156133ae2ef85ae99d320345504ce787621112672c351063d338e2f38ce18e4e337e46a883099bb20ec55a4cdb89421cb437b4cd994b6281a66bc0b906d221b417d4cd5918617f441a4cd381661622668c3ad00c1333e2f085ac9383270452489a4998f15246634ccd8eb61d3a665c2010e5e1bda664c7630e99284e52d8a12998f0aec03e4cc5940e330e52d8952998303540698cb8997f0c243718cbd92f232ee5158a0c997307d40fb8ca5994a001a65bc0cf061532d60f7830899672444482c05311d323a44824cb18f1e1b8a471c8e3000d32be003805311c629244814cad94b625ca655ca070dc11df63be877b00c132a61ed8878994f12842d544f189e2115a652c06911ce292c4884ca3922201a2650ca5b1475327e07285ae993b128410386f6993702cc2c54c9983aa0bf264bc0b90b1532564068bf299270cc4648c80d1781323e5da8c8d86862dda645c0bb017201845868b19065e2c82644cc89185a17546014c898b8217146034c87990e318463586ff18f1321e6438c5b0e0e317a643c7010e2631a22e6cc2f0b8231322ddcc870b76305c2e08c1a8b7717342dd8c2c990f309461b85b718a93216406880f1839) (q (ReplayFast.packedGroup 6 0x94010801f096e23b429286a50afa273c47a89b7097e1bf467644b78bce2a742f08a910bd62a340128021003e23b4292857d139a273c47f88f514b226dc43d86530d3a354425b48ed804a008400f88ec881700042058d03151125a649488f5139e15f43178cdc8817030c0028a950002102c6b2495d804a008400f819711db041c49488f5139e164e2be85258c5e188c6d28ab48817008c010801f199e16bc32988350a8e23b447c892d12de041c0cb8a9d1a7e2ae4292840b07a20bbc2c948ed90621bf42d7847d004a007c4ac89bb09762a346fa8d7d1b722a02292c47d106229a46e48524917f1144256452590621bf4012801f0a4a36a22c9c95d15011496418872d0e7237d45528a79150207bc6e84001952a001406180250042007c44985930002179c2f085eb105a2a745488a8d0a4a2a2446688d7156a25a4556452587860094010801f032e041c49488f5139e15f43178ab5117a2ae41e8831d150100062c98a95000a030c0008a89119a2ad46b088d7155a231455c88cd156a236454e889314de29a4012801f199e16bc329847d0a8e1494546855d096e26e447b89f50d4e188431385871532114434284ad00fa22fc540820f1a2522fe1ed884d1509149666785af0a8e11f432984a11a462a92000c893152a001406180250042007c0008ab9118622f454e8ab5032e041c494892b11ea23dc4e789f50a4a333c548862f0af9149632986830d56189c54c40018b2605ac1e18893152a00140618a6d0002299c1e583d107a62a1454080d91aee0c74492832314fa0d6c47681e314f2244c45f806911fe14946a18a5911162a9466c8a9d032e25ac1cc8e1091171eac43b459391262a5400280c3004a008400f85931512236446688c511ae2a7455a8ab9155a222c2f085eb15222a344b4c62f0aba15f44e788f5136e27cc25b8d750d4d222e0128021003e222c546855d12d22a44317857d139e23d44db89f3096e1a9c23e86530b6125a62ae8025003e333c2d7865308fa12dc6c789b4911735846678ceb0ca6151c43d8a5914be23fc47b895312ee25a44458a808b27224c54a800501860094010801f0b26179c2f085eb153a2a445468197020e24a4495892d11ea23dc47c89cf13ea26ec2be862f156a2324556855d0d5e12dc6bac6531aa311f42d94593912600140128021003e164c55c88c3117a230454e8ab5155a065c083892b125a23dc47c89951376106c20b82cd073229e453e8d251b561bf44d8ca8d0aba12fa2c9ca95000a030c2c98a91112626c454e88cb1a9f205455a4d4986a220da4d8c021003e065c08389b1124d164e54a80050186164c6674d099b1e249a4aec35114f9164e32988930042007c43d8a5911fe249c083819701f7360c54e400581f6164c0028ce88ba723f44ae4005952a001454480c301fa37142da889311b2231446b8dd30ba62a7455c8aad151a2a446848ceb093a333c552847d0ca6348e3cb887714b2297c47f88f712a6282c4b48a811b621b9c6be870b106e0db453c496986ae344c41b81e31af9222e6d88308800b0014540888b12d133665378a69041e33624abca4112ad344643d8d1b13fd25a62da8df4911700145408a9501fa030c0008a6711160f0c0b58d7701b229f449288ed122637b41e18d7714fa224c2da8a6d14ce0f4c1e58069150a1494688831d03c60d6c53c88bf11fe29646a1896910ed33666a7807c92d31eac3ce8aa5155a342446a8a9c917f008c010801f12a625a4110840905dd222e66c8ab9111622fc6bb8d2299b333c467283510b6a20dc37e81e31126008c00f8e1b14f2089c4a989b191fe29646a1887a800b2a5400289b1078a0f446d149b181fa03ec2da80c313622ae46d38db71b9e2a9454885cf0ba22a7454688310cfa1ccc39c85b1155a29e423e8d48936303f42da80c3106226c44528aad1b5e1ccc66c49b181fa16d40618d511b7236744d84d518b6a374466ccdcb13632a342e88a90800b032c54a80fd01f616d40618a6d000a299c6a8830507a20f3455c8cd91b6e230c45f88c100d22a9454e8ab5155a244c2eb88ed151a26c42488d751a93008c00f8d49059a089466286e49aa3224c2da8d51157236dc46188bf11822a9454e8ab5155a175c5468d7b1aeb29e46d58d749af7008c00f8d4903de35ea6a8ccf1112616d4011801f1c3629e46a88aa51a122a7446a8aad059a106c4c8899511fe23dc52c89571b8e08ac3918a8c9aa3386c53c889303de37044498d5111aa296455688ff059a264420d4e1b8b6a36ac5468aa10bae2a74465881315693866331887e9c2f1dfc4044dd78efe375a70ac3ed1a8134864668d209c272a14708c841156938261928025003e0cec1a08a7d14f233941038833154a1bf439c8a8d1a0338242448d01141d383e4198d6f0dfa1ce439a8aa5151a2ab42448e0d8f2e1b82705c86f0526076a704c6fd03c6081c39c8aa5151a12243724e05864a03dc4da8e0714fa0cf453c8e051065381e4ff89b512a60094011801f19ca35dc6c381e307d220cc37e8e0514f2089467a8aa50e5a1c9c5468aa1155a12fc3eb86da99eb29a4012801f003a1b74109801503720be417e83af017e17d467a4e058dfa009400f8d6f0e7233d45524d279a4e21e26c0ca89119a3602701c5f11ac138063cb86ff0dc537fe24485969bfb35e46784dfb87ce) (ReplayFast.packedGroup 6 0x36a61e2830a9b4f1bb41914da58c42368e22c858c9b3b07bc3724d99965a17846cbc8191651362639388c9106525ce4b98a5b124d361640d8b149b071e3437948e79496239a6c0c793196535fe0cb841c996732cc034478b8f16200a6bec0cf061932ae244855d0fb6288c52d8caa9af7063c1e7841a92070e2c20b48e59206014a471c8e511c535e612d825f0c1e1834094812f09ca138465743bf914a0f2c43e43bd877e016c1de4d7583720c5c17e4d6b840e093a699c3b51a65359e3da820b0de935961a9831a9ac331843e88715190e128460849cd895227326aec52100c219243c544738a3a11ca6adc019094e1bcc37b87b50421355e62685e7185d354628e84789a07340c6a78b7d0e2e30226a7c7230e2a2e1a69dc7b5100d349e61786ff1861348e60a871d18c9340e6818c5e9a432d144518b509a2701040834d0f987617846144d03981e1c745c64d019a02302c38e8b889a031c0c3828b7c99eb20ec41f8c810cb2311a678c17503021102676c8af114631fc674c83b190133761b581a7024133661d882fa99af127c3794a6d8f621bca533c5e30b5d274e1e2841693a30b7c21e41fd83fa09324e7c1ff063d26ee51589ba939b1ecc37949bd83c61bea4dbc7b10de926c61ed8dac931b2aa43b18aa092e30da4419496f83c60c7a4b4c8ff13aa165a479cab111e633c24aec65f11eb0f4443d48f3800229d447988f51231256632f8dad12ab33ec2cb49419482276248cc369106923ce0008a7511e623d62fc8d6491e735940008a7501722a842c4881319ae2ad2476ca5b13a91a9614882fc8d3b0b3411543e580d20f9448a8a211319165624486e08a5b248c52489408a5714ac29644b786be34ea07dc3a305f100060008ce8800b0c1420d400380d223cc48c400199e2030c00080cf1502000c192800501f203ec7048a891c0a23fc41a8a59140e03dc00e8d7719ca0fb455c8e0f096e2a742ca8ab50762365c17c86bf0372382a2cac0c30002033c5408003064a001407c80fb1c122a2470288ff106a03dc52c84b71c062a7225bcd7707da2ae41f583c314de1a5c6d68899156a0ec46cb82fb02ae06aa07dc0fb0b29102e2ae86ae81f7102c4498d7719ca0f0c07d8a8911b2233446288d7153a2ad455c8aad0cbe36b452c88ff13e21abc355855d0c5e2a342fa8a9081f70d0453c8207154a03ec1e188931afe2ad446488bd155a2ae425b8a8d0bea3592205c40b0b2b29f419d8d211511102e19288370dfa224c5348025003e35dc67283c3056e102c53c83411512236446288d7084a2a7455c8aad05f236b40dc8a59042623fc39689b51361102e37e8025003e36ac3978a8d1a022a92204ca0714b626d2001ccf10002033c54080c3000a0334001840b08122a241ab88330dfa007c010869d020e062407b80231a82339470383c307da0fa40f188ff1572365c5038e0f156a29e4113895b11f626f467a8aa50e4e1cb45568a8d112e165234ec92d11f225644dd8dfc881310240cb8a9d0be22a446c28dd88813008400f8107125a23e44ac89bb1af229f44b584090716384a2cac025003e254c4ad88ff11f629644de887b0b2a12ea205cdf51501000e00180fa88130e644b540039502000c4168409032e3602204c8930042007c083892711fe29642048a89119a231455a8ab91bee36b2204c01f0042041c49588f7132a249c47f8a59063a224c1e184171b5a2ae445e83f7156a0e4454240039502000c0cb8a89119a23141ab8ab51572197c40b8a7d106e1bf44628ab906ae224c011801f1a8233941e1842503c621ec17c8a59046623fc53c8953044d000e00f8021020e24b447c8959125623dc4fa892711fe29644498a8108122a2446288d706ae2ae455688371bf6197c542887b0d5e21dc6b583dd0aba1e5c0018d7d1519102600f8021020e24b447c8959125623dc4fa8995124e23fc52c88931502008c2058a7d12d60e6455a88c9117a2ab455c865f10f61abc43b83c307a610242aa8797063a000c6c4440b8046007c6bb8ce506a20f0c0f18837082e1bf41c4822705f208cc53c4001952a0014061800101f2102c6b38593864a20d2205c40b0bce17842f58a9d15222a3434e8a89065e0cec2c98a8114fa0f0c6bb469d9126009401088cd11ae1a722c9c40b0bce2a742f08a910bd62a343528ab9065e0d045408a791aba164c55246a59126009401088bd11821a7655a8aad0c5e15744e8857c8b27224c25b8aad1192353a25bc025003e157438487971a4e12fa205c893004a00842058a8911b2233446b8a9d156a2ab425b8a910c5e15f44e788f513e6350c35544b788162a241928025003e333c2d78653106e11f437e84b7151a157425d86af0a4b379c4dc44b781ee1cb439c8a7906660cf45408d5b14f9102e5378a69065e0cec1a08a8114fa29e46bb8ce5040616bc2d68547030a01f2000ca95000a030c0128021003e000420585e70bc217ac54e8a91151a12dc1e185931512065c292810712d22ae22c9c593139e274c47a88fb12e21a7454083571bf635dc6878a848b27009401085928a4b0f0c1e88deb150112de2f58a8d0bc22a442f38a9d096e2ae44ae8a89004a008447685250afa273c47a869d1aae2a0234ecced136e25540128023003e1bf46ee8227097e29e42ae8d98896f179c54e85e1152217ac546895d1512))) (q (q (ReplayFast.packedGroup 6 0x5440d54eeb9dd6309277cc54f09ad3bde39a88329deb3aa45ce49d9948227642cd4e4d8fb6281e7268a069de71ce47154a0b94be1e5c37f8a0a9de31ce441b4eef89e6115a776c8db0ade201a775c80d18391e165278a248f071e0c02f8784935b29244d64ee9840e0c6a505ca4114161b8a773c7171c153b961ed83809dc732a443c8ee187962ed276fc20d06453b7602e805b0f0d339e0678ce71dad10060c08185199d0ffe200807707fd3b6e339887a9db339446544ed7819e171c2ce4ed59ce221e2769ca0b1482297c43c4ed1820604040cb8b850082301a767c4ab0a7615244014ecd8c9a192c0304ecb8c8e19240304ec98cba1abc2948596886710cc212831a9d8f017402f83ba9d8b06142014ec3918220c2760c55d0f1e1c243ae87da9d7f0bf417c815d017d3af61f580e106393aee422884d17cd3ae6625884717ad3ade28d85709d6b0cb4759c3c506113ac639a8c8a9d5f20645ce4de9807a37a2756c029005a162a755c5eb1b993aa640e881b18393a9e2f085889d4b06042d9490f9492243a751c45309ed3a8662385f518093a7e5d2881d183932864668ca116292af63998abc9d3b0b343f24e49845e1bda501ca411405383e4a0859680ff01fc724863d1c1d3a6e52f892b948224aa738ce7114c13a6646288349d2f235c6f24e9591ae377a4dcca4113713a4e2ef8ca69d2325dc1854e8b81660bea4bec99d12f937d623e80c30b6501fe59c8d97167201fc6db4d219976276a55ec08f01122b0403784db09ba11b42584a6f811e02343c687a1100a1dd45a0407f9c9201fc50648699cfe265a03fce8b1c92190c59a8b3910d22cc431088710cb2210441e8863163a2d046fa8b451a4201fa52cca5b14b221da03fc7910eb62af403f8a6f1bee297452889e3142a3a3e6bc874e9beb023c046806d00de37946fa4e8d8f422d02745c85f1c913a2637f8e0d1c3a21ea711c5bf1c45397e72f8b149d0f176c4134e858f2e2d12741c7911d0339446fb4e7f945628a25a8c3cb10f121a64348b51169239f62f88e0e9cf71e5c2448e3592aa21da704c0cf065e27541e88ce79bce0c2a650c08d01160d8c6734b5196a221a2489c91300d12d46405880f169a190c59448699662015402c864f10d21942506c83b16a127e652c8ca1104d21a659a85b5011e02343108e35169217d42f08b25165a195441d89f9119221a43938863101121a64648b510b6a023c0468b3d0912165c4ed89dd145627ec5068a631cf621a440287751c122d0273dc8c916a2023c046808b00da01bc3c687cf10ee22043ba88a707862024590882f088539e61a88d8493f32d4432a8b451a42157435389f913f6298c6fb8e77907a2d0273ac4891ce7165c4ed8e71945628343704e6f8e4a209a736cdf709d139ae3c688049cd337bc3554e6787b621ec70f830a9ccb065c45c86ab147f28fc4134e6393f627e2730c06b158202e405980ee91ff23fc4f84e5f811602241b485f91c7939760cb89d51cb739543554e5986ae110a72bc0c30b35395647689f08d0739243418e0f00de01ac31e86430d19394e0358ac1021a02640774e518fb6393e52c8e4d94b6288a725c80b169938f605c81228d071a0c71e8e49969a204c59c4e4786a2205c58a4e459062390e41b835711bd3906045808901ca38fe1ae81209c7b383c037806b0c7a190c3484e3b8f1e1b8271cc8b50aba17543534d2b818634aa47dc8fb13f11a0e02a80590cfa1a0c41d86509c6f38d45a44a6781ca299a1bac37501720dda71ac80d167138ce2f6891890d3023c046880710d2200a718c08f011a2324393880691ef282c47b8a5f10ed38be04780891c5b128439685eb09b538ae2f588369c53065c3554e2783de1b8a712c5cb1c4715743534e21914a0f446df88f49c3f297c4bbca4112ed387652f8e1b9482282a709c3db110123ee6e488fb1459379e4ee89fb12f528fe6f38a3e9c230b341144e0f9652206459c49d5819e166a47fc8ff13aa166a705c2cd0fb9381e046808906b635aa6fbc79110ed2576453895c9beb1f3c40244f989f22c346cb85f91b6d13e627c8dd299170d9c41948f9831a1aba27cc83b01ee2d042da808f011a01bc0358ac100b22d446fb8c8b1bea2cd441f8b3109f2196440c8b290b06203440d8b49162a17d42f080b3164a2cb40788e0713b2276c47b88f914be2834704880710661e341b18877114e2c82704c6fd0e4e37b459e4e07958229cc2cb859b08fa12240678457167a2c6400d820d19c9381610686fa9bfb083437b4df59bea36da645cdf71916016402b878710de16046cb4df796822d4441f8b311bee2cd44658db69bef19646fb8b450f2220645948dfd14b223fc4f88db7112616d446685f516422c94701c197081537f644988769bef23246db4d99908220fc58e8b311a8b0f2c6a24c8b9b6e36646458b351beb17c46cb4c8b81ee0e246e9859100da01ac560805900ae29cc40d8819162a2ca417980b307560ec40788b1d1642065c41d8b510806229c1e5831d1b5a322c4cdca65082e23f647e899a9bdb12246f5c7a10dc1377632f88769bb3065c0208341020d374e4098b4c9ba3157445787e49b9f0d4417c4dcb8aba1f6a6e4c8bb0aba1f926e3c08d01120d6c1284dc58f421b8a6e0c34b088936e61a388269b6f20345a44db188ba120425d4daf819e) (ReplayFast.packedGroup 6 0x3d7e067859e9ebb3d745bb834716ad3d7619b833516a53d6e5e2876317813d6662c862718953d5e0bc81aa856b0ad415c81be9eab082c37d4f538e521bca7a8c5470a86115a7a7c03f007616ba7a6cb6d16d23b045ae4f4b8a7a15da7a4c5c713a93d1e0cb86ac9b333b846cc4f4587960f6c5da4ee190f6347c7704efb98ee1d8c6324e0d9a3e2f1c6fb8bc49b3b1e3c3a644f989f22ce26cccbcf11ea2eca570cae118e21d8c62f4d1f87b621ea584c55d008212f2582cb9318de36745e64b018d16152c348807703061f3437585ae95fb01dc349468f805600a417e468b8d1e01e43454af980ea01c43494af5830603c2578cde706192bb65768af10baa176c5b24af1980e17645ae4aed98aa2dbc2eb8c1095d311c426b4ac988da135a562cac915891c8638b872118c1012e044804a95cb2b945bb832f16a52b961a0832d16ad2b863ae876918b92b7662685d916cd2b666268627187d2b565b180cf17792b265648c2d0b922d92568c58b02be161a566c0eb06392b262e085d916c12ace00a8ab2958b315461b85c316dd2b0601f803d0df5274e192836906a22db45e3819713a52afe37f8b88956f2f041ae8b66956702cc557c2fd05f62aae14881da954f17d454dc72d106d29ee1e2832d082929ce0cb8341083929a61e2832d03de0c246dd841494b7229c6cc4a518e0e347a525c8991bb9292637f8e0c80372abc00d4a41952e292a51cca93149128de5458a40946b2a0c51c4a33956e28da518ca9f146928ae5598a3294432aec51849fb955628aa4f7ca8f144127a653f89fa93c729dc4f749e1954e27a24eecaa313c5270e53d89e093532a1c4ee49a39536270a4c7ca73135100e653889a2804f009c01c402f94d600ba00ec01d131d01f61548efa8097009c0254047804e011a024c0270091010e04080310085004e009807c8023004403e400f801e01f200dcafd0035292e572801a94932b8400d4a4195b2006a51ccad1003528de582801a946b2bb400d4a339602006a518cb09003528ae57c801a94432b7400d49fb959a006a4f7cac5003527a657a801a93c72bc400d49e19592006a4eecad50035270e574801a93532b0400d49a3957e006a039c073003501c6038801a807f00fc00d403d807a006a01cc039003500be017801a931f29a400d407580ea006a01dc03b0035014e4c78052800f263c003406993de01a2484ca21121123c651088f091df288447749a1944226a2475ca3911d5252e51c894a924b28e4492492194722482480ca39120124fe525893e933f292c4e1494994962522491ca491245246e520891a812f290404b491d94a224724ceca5113c5260e5288982930f296c4f042a7933a0a9a0dbc99d036d05c64ce817092c326744c34931933a24c248bc9fb122d24364fd890c92bf27ec4f4494593f62772227ca2b089d0a065158280903f28cc40f493f9462207a49eca37103d24ee51a881e889f268c227491d933e113a48dc9a1089d0a9e4b082a68503257c14041b7928a06da0b8c93f02e1245e49e8170922b24ec0b840979236025a486c91d012d01a648b8068921324540344053921a014a483c90700a523c64848052800f23c400348ef91de001a475c8eb000d356e0098d5a998300cc6604cb9806a32e2767c03f1d9d3b064578ec0957b17d455e4f1586e23c52169c08505a50b4604282d08333020c0cc40ab804202aa0e8c02303a1073e01181ce81b300cc06c40d78066035a0fcc03503f107ee01a81fa892300dc2484495806e1252249c0370925119e012846688d30094234455f810e157a021c01f008502b601080ac8ac7021c2b14561810e1582054c02101513d061b180fa9df702347a04eb7811e3ada720c5ed1c8122fe01f88be88e700b42394e078e5e381a6a8c02d1aa133b645a8cec8aef023c2bb44b1807e12c2255c03f095512be01f84ae895b00fc2564477805a11da025c039009515e604785788ae3023c2b84575811e15d22b9c08f0ae502f601480bc817f00a405f40c180520302171c08d05c50b8604682e085cf023417342e9811a0ba20d4c08b0351011e01c8046835f022c0d74049807201220d5c08b0355331e01f8cc681df00ec07740f1807603c2079c03b01e5084601e821081eb00ec07a42e5811a0b920f0c02b03c106b604581ac842b00f410a4213807a084a23cc02d08f111d6016847488f700b423d41df8056077a0edc02b03b5077601581dc9d77022c77d4ea38a223a8a75ccebb1d713d0e2e489d49e830a0c1724f3f832e0cec20b4f3d808a048279dc4a90df53ce672788789e6f200429f88089e6b0f0c43c4f33865632da798c4510ded3cbe6f786ae943328ac50c4f2d808a048a4b6ca4112d928565288a149e57054421f4f298e2a30723bcc56d0d991dde3bb877900c1243e48780689e4f12f425f844908d13c96332887a9217014c4f7890a9e4719a42cb4f218c4e306278fc6c510113c7644b855d1ca23772514ca29145627da78dcc271026307278cc0cf06560c346f3859e91d3069422048e791ce001a167c2cf00a623a44b249a79472269a78bc29d05360c2278ac7391e2717fc41c4f118e7220ca787c75b18413c3623e86f29e17393c3ee4f098c421aaa783c0cf16bd3c1667d89d49e07078c1864f018f4221da77fc4990b553bf649381049df311f477c4efb82e6)) (q (ReplayFast.packedGroup 6 0x33fc4cc51178de61bdc3da8210a22b01042328995137212fa071c0e30359444e2f6911186e220d2887c2cd0445443636688290d9129ee1668a7aa21717c4884c8151525441e40b8a32a20b122471d51038246047c0ba81ac93d3206c4f4504f89b2413c26e510193d2206c55150ff819e0c2c4bd894513a943f68398416a1f705e40d650f99526206455150f7914e197c6cc50f5876e21bc14982f8a1e722ec71150f18bba1622877c36921db02e417d50eb8b3a43a669086e4a1cf102425e50e583de033c244871100823b5c4ed89df1ae624c44be8229020a1034187505fa0be12f2871c48d091e3292870c3b70772018286fc56f09b5437622884b0a1b7033c5b950d99036319286bc39114d10e761ce81910839433618590cd079e243a86ac8a5077e393c77350d382f206a2868c351069e2b12233c50108cd433e59a8011001e28c2299c351063505be01b89050a6605bc65150cd86160a8c18650cb89021672864c20706b60932668cf6119a1431e00880130075222e336888aa18b16bc2a388bea187176c2e38c36a18317c468550bf8fe21b4285ec087010212fc59150bb8cda21da85cc669185d42de04c80bca16b152c3e750b385ba201271ac79d090a38d2858c713170d42be46c8f84a15b0414855c93113bd42a646c8d0aa14f0a3417150a59d4e162c32090a3898a114423a50a18c7216227eccfd91fc9427e36586d10a7a15ca844c3392111427670d8594a13721dc6fb879718cd42664e3855ea12f00c401a8aef039a089a84ac087010a1f8a849c3dd0f3e21e2846c1570da11a0e341908ca12300a40168a930c86163a341c08b011e1a0c368508f8c861622846c08b011e1b3a845c54f0da142261e590891f4621ea844c38b1f71421e5fa8e9317d9329e2f28ca6a10b1c9c41b5083868240ca7e8c5d71fa142062ae85d71faa3ef4357863320a1269e23489a7120d41fe16487e4a0fb0d040cb841aa0f707a437150798b0e41de229851108e941d61e5902e92032404483507391fa27f2838d05f096941be2408596829b06540a686aaa0db02842c6506b8bbe161a834c5e30b11419e31e85889ce31eac2438e711115419616487710fb9418e37e883689ef333c753809909ed3d8e0438f62a0c3167c82fc8ed136941763968df2953717fc54d4e3f81ca17b471f505b8bd6329a82cc98713e1415e1e58fa187163e8282ac3cb10f5414e3578fbf20a30634659504f8a7615d227bc5e11d4e161c82180bd08a2187c02e88490a8213da4a1c629128541361e5904b87163cfa0a5c5bf0aba388c0a586ae8ab315643af87da928704a43074909808212ea0ccc1991212250a283c6af0a0e1aaa824c20f0df5411e22c8fe4a08b082418d504382a6026c05e5041870240fe4c189929fa3010425e8fd1097d3e0e01b80311f062b6a81ec92b13e940ee65d86e6a0731e7c7c9503787be0f7465150358aa2121425e5033879640c61c8902f832e105a816cb15001e004c00889e89e4318bc790502b82b6048a814c0111385409e0088a2a9f7b18c47de50258126166a811c7a118d540862a886aea03f0284753501d8bc217e45b0501b8042007c0008102a03307146574095812a166a6c8c6711b21405e3388955111514ae331852aa02b2eac3cb8ba6a0272ea43c88baaa02311f425a500f8e5237ca806c65f0b35402e62790098f423142803cc530f223142135c1bd04d5350e4ba8a5d061621ec0618d42a00b2ffc1e28bcca00717b47c45001841a12a47f34fff81020214115452b8a561a9a7fecb19161a39045964ffb8bd63e027fcc79717e93fde62f879118b93fd65fb879117f13fce5b38c2f1fbb0dbc7ee4ff18bfe3e027f7c7dd0fb60b0c7b14fed8716063c20b4feb819e2d4a7f4c17908813f9e009800f00793f9602084be9fc71dac2ad87da9fc31ebc3794fdf8f2232a24b0c96114c93f762f688349fb7313c3cb8c529fb326ec4964fd78c5a3ef2712ce2516d93f562ae85d70d4d3f4e32980c3199d3f4622484949d071d6c2ae8e829f9f15743c887da9f9b17844184b3b96762bcc6594fcb8e4a30227e4c041032e04127e3c5e31f8b03942d64fc383da07a46524fc191ca3efe3128fbd8aae1a9a7ddc1830d213ee6166841483f7039418e41b3845608a40d981fa9f6f0b345394fb583de37127d9cc710aba30327d8ce630d4d3ebe4c289e51af20dfa7d6c7971be238927d5ce551c453ea67d48c1b0b72301a7d4c5b70b7e30027d3ccfb10ed3e966d68f3f1f4723f45324fa1859a0ce420a4f9f86de20e27cec3db06153e6e52e88769f3315242554f97859a37227cac53b0ae13e4e16187e29f230f7c1ee8cb29f1f20f46394f8d8e4e20ca140c1cb071a0b1c12d82809f1717e47c4c35d10693e1e0978cae9f0b17e47bd4f838aba12f27c0c72d10613dfe04380830d5d3df66268c2f0caa30fa598cb310026003c00889a294d30b345344007800e26aa7bdc36f10693a3e4c38a131d1d3de649a813085031d9c1404f7786ba20ca296c165025204bc0cc852d01ad3dd60cc88f112853dce01b852f09263dc600389b29edf2e8432a8b9e926b24d46514f6b9ed63db461e866918593db632c865f18553dae62c8c3b0caa312a67accf518a93da629e854709b53d9e1e2839108293d965bd871717f13d8e2ad855519653d8605d83af05f5) (ReplayFast.packedGroup 6 0xaa61f3834b00b646b40a98157070e10ec42582a91ad20be28d6c34b05f546ae16f8800a3531cd48d3c35b106546963ad874ca3472ecc5f38fb517bd468618f8911063911ce0af8473233f005c05f4f6791623d9a8ccc2fd05f205748cc519d85f2466e1d383a900c1466614a8060a32f1cbc692519586ce0da4023495f92be298a8c9c2bb080a01e43e551918b8e39d28c7c5e10b0d4636290816100c1054630f884d02e6054409c518b8f6619ec2a64f798c2a18340b481471ef146263af84e10e99461e2b785ef0d8d46163959183840a1bd20cdc8d7230210fc0cd8060a303235c8bfc2dd087945f64628d6ea2f72c64008800f002628d28bcce931a0e060c07751778ade236c3684025804a008c36d517594ea2c2c48551738f1a26f24f1cb0d0022004c00789e28c5b0c9c184455b8ab618b489a5171830203c28b7c15d017945b603f8ecca2c74574184830b03de033c5b4515d996a30c2668c2cb196500260048cd0a1c3002487050c78012431a800c00920013f9e0048fe680e700240394af980122be2038c00900e100ee004803a80eb002403a403d801200f27a7c0091e9d00fe004803e958300245604ecd80123b32765c0091d951dde00487769d7f002475f4d5d801235726ebc0091bad34ce0048d3280c30024030477d80121df28adc51f08e945663348876a24717dc08e50f582aa04e2518c81b13b928ae0049158931f263c466915a931f00248ae801b076201cc03a9163131e0c941b1835f06c20d2c51582e313c628d402d828f051620f4437883b10820bfc51087cb135202fc1ed8ac10c86278451885d914a1263e8b1915d076243d40048073131e0be414582e31d9a08fc51c8833224543d6004916322ba0ec403990f505c60be411f8d6d22b5458e004803d0076458c18f800922da01c403991679076459a8afc3b10852457a8b6c3b122c610f28b5c81913b945a60ab8440a2cf2104202516582b606aa8aed15d22c70d8c8ad515d80120ec4038803d007601cc8ae82df05ba45860ed82f8a2bb23441d8884122ba10f28afc15705f5457641d831f0809456e8a58a2aa2b31e343cb8ac113c1455e17d82ff06ce076a8aac55d1db1454e32f85b71c11454640c8a38a29720344ee51358cbe1a9a657c1cb038e32ba899c0cf02014486399910b8bf620c2884c5fb1f0144062fd913ca1f31cd441c50c191b24302551c17b01e127a63348df68d1f1cac6fc40298caa165a006c12d079205c2005c2c70396088a004c009001a002c55189e900120034005868f154600a41a89120a19303b41914ead87d603c2748c175088525be061896e957719a42cd4a9f832e040254bc5f1118620d2549c66910f52a3e32a859a8d1f2a8c0058009001a1a3c4f44a8b891243aa543c8cd10652a0e39790c894ff0ab41724a71842601dc0784a6b9a421672488c2b704250a8e5278992814b0a8c14d841480532a8c006800b001200a4890402d9bce1672015c5290ac500a60068009001600b453f802900560bf41b489e31d5a16d487c910115162a0c7488abb07a2442451980a5152e43fc334816d907e268a052c02d14fe00a401582ff0012002c006910914660eac5438a8322022a2c1e882fd06d2278c1b389c307123ab42da90f914e229ac89a85e70bd62a4c54f8a8f114e065c0209075132a264c4c8892b12ee260c68d8105020e0c240b683810a6e21ec06380a503d62442884c00d0012002c8858a41226a4422885d1331d5a197c8858a9ea2674404545889b15060f440068009001600b453f802900560bf41b489e305fe0e2475685b521f223d452f8a65128223f420b8197153e179c4ea8a969d233ab45518e91153e17c440c8a929d232a0c87c8029005600b453f82fd22662a5c006800900160da44f180cf22963a444ca82ff071244045458197082e453e459914d907628ca8a5d10115162a0c006800b00120f148a4c847135144ce0068009001644d441d9132a1f300b453f83250d1d3ab675690f8a28f23246f2514583d632ca893c2cd203315743f14a7784ee1052016c02d14ee00340058009103a28e480c85f9224d4066004800d001620747568a389203178c2c540439202010a1ccc399113610521e7c327079e035418541c9839240626d9cdb3082d19c633884850b2d240e19383c51205450e3c88878a26f05d407a51078e5e20da016c00d001600240169126a1231974810402d8012002c0069107001a002c004913722022a2c8488a9f1506003400580090b86207451c802d13461954704883b15754246004800b001a42448835141820625cc186513f83de122478c513d91ae1ccc41c513b84221bea1f1c7a7121d05b61f1830b02da21ea065c3e301960c2a016c02d005218f42c6513991e226224e8c8d113a144de520881d147244d62f08eaca1232074006800b001228e42f89090a2630bf420f82fe89cf112c273512f92fa0c3288fc0d50b3544068978a7f001a002c00491011456003400580092262447a897c00d001600248939101801600240069101005200ac8975133a21228ca898c02900560ec417f512f86c60bf2896c81314653fb61e48feca2570f7c7924e198f3a3862894c6551c45052620d81490829449e4088a2a9c6b19c471a51258caa43ca891c80f145544864068a2aa23f202c519511d8bce446e46c8ddea233)))) (q (q (q (ReplayFast.packedGroup 6 0x3a3645990308333020c0cc4b3b954a2cea732c3451cc92c864588b209d0b16fc8484e199146386273cc8a7209939de2e58fd69cbf16fc81a4e47889a3dca720c709220938be3d088789c0f1ed48c24de98f761bea6e9c5dd211d119e225846684d70ac413549e180aa0044007801313c128de02a8011001e004c51b4cd799ae371a551c09d1545371e02a800f002600445604db7971e081c6354d9780aa37a259cc0111fcd015602a8b389b0b0d2c1f6831a9a730f6c1844ca19256255c082896f044d327643088de969b196431386a6969301041a0822a968b06e437b4b418cbe37da1fbc3f706352cf62cf8cfb1b592cd6072834f063d2cb600a80bc96533afc8e7801523412c963918fce96430e4453d4b1581720d9417e4b119d4e02646674b0d87a218b2537c1e31a71296e8978a10941b2314418478b9372411c8c7468391ae3e7a286c8c51f090e7e2e08a8e837706ec0ed408fa2720e7a046c0b905fd022e0ff831a80ff0d942fb80b91e5901566e98a0d00aa36da037c79d0fc5015602a8b211026206c6508b4c80db0c346ea822680d73e146ef80bc80b3005c05e40579c3a21fa02ac08b00ae36dc0468db7011601b45968e4100fe015c20388710d0601546cb8ea70bc2016405e83511b0e01ac59e9085168a237c3c88e7680d70d4443887a114de2d044258d8480b301fc8c788710d0601ac0378059002e03ac23a8ccf1c5e1a4459e88491d1901b6047806d1b2d023e6db8057011602367038b3d14de374a036cdb714b62c943418b35162a2c340cb865f0b22022c02b850d00fe1e34453840710e22c441a080410e3a1b5c5a2806d167a12244b48927136a041c25d80a11b4501b603f808f011a01b4035806f0e4e201c3c586f30956114400b884b01e2161c201882d06391b5e38e80410682065c166855d0d5e27d44fb8957137239fc1158fe50dae372252dc5911b6e015c0458d9714b639e45534b1d81e2468258ace5f1b6d2af62fc90848a1b1a0c59a850d0b2216fc2e185b7164a2c34594835d154e296e59e8abd1d0914362da83030d062cd45968ffd0bae2c947178b3d0f2e29bc5a28b4d0e66391c41b427f84f609fc20e44f98a1a142435840898cc6408202bcdb7011613e437e8089165a015c7038b110e3a2c9438b8b4500de01b40358e7d0d062cd432f88a706a220dc4198a9b154e16d44648b0d14b62ca202bc08b0d062cd427c8089165a197c37e88a700ae2cf438286ff0e062c445a28b2506b6371c55e91bf1652077c2db8dab1d6217fc4648b0d14b72d340cb862f1cd2292a044c6fd00ae022452d8b49162a2cf43828b1106b6371c8df81de962b296c5a48e071c5e2c4438e8b2494b71bf438d87010e322c4459e8c9d1649022637e808d0112296c5a4871b0e022c4459e834d1ad5296e37e8351106e17ac59287030e3a2cf47038b1089f313e41e591eb163913e60458683166a229c03584f9167a20345a48a5b165a197c43f8a5f1c3616543718b2503c6206440d8e5f16522c542fa835119ca36ac55980f094b720345a484f9167a022c18185911ffa296c52f8a651c3623f437181e3201a47ae4208dd2a01b1a0c59a88a7080e21c4036806b163a100c8268533162913e604584f91622381c6db44f989f2374a718c5b720193616036806b00ae01541e0840305f20c6c58cc1b903b513e60458217101a2d24438840700da01ac02b883d1082100c6c28351063608340ed8aaf05f213e4430883494b71a0c59a88a710f1022e58c808b1622296c8f38b3d1c6236da8f4c76d11c9479e196870503de1b8c8f2ca1112fa3682718cdd314b62c640458b11065a0f443418b35114e206472f887916522c3452f8a65032e25dc47e8cb708362cb416685e1228e2d124ecc9d914bd296e6e98b1901162c441e88683166a229c3c68a5b14ca23f44068b4914de2cf47188b45059a41f45868e5f9032206c72f8b2894df1e5c5a288c914dd296e3418b3514b6374a8e1c7911e723b9a8dfc08d011209440dc824e9ca7229c32c88f4811736dc0458b4500da01ac0378e7d23863ac2045cdb71b2e1f4458c8683166a46fc592855d1ca62cb42df91e5161a17e41b8808aa3cb197c1e888a723c7065c6c78e6193e21aba729c07f011a0224036805700b2463c2f08ea708ea006422885af1ca6398441b81df0e5e085412351bf80fe2c641e8840710e21a0c59a808f011201b4035806f0bea36ac39c902d1062136c41b832711be11f41b88b0d1c962cb47538e53199e20fc3484e4b8cbe170c65b8de71ebd38de84e8a5e8d0738dc5a491bf0d0538de71b8e4aa3c319a46ff51df80823842668c2c519a119ce06686730b3536464768d1b1b2147761ea8170a37f46fc59c51db8e461a7602083410d3947661cd8414a3af1e445a84e378d06232c71b51d587a232da8e9c2cd08391a0e59c86831b6d47461e983d507c510462088dc8a39f0bf404c8ebea39b0634355423b864608ec18e51cb939215828e4c5c51ce9471e65d8a6114951e2e047808d00ae0164718878aa38b1f3c40151c39192374a8e0c1971cd146fe4658dd2a37b1c246e551bb8e1246428dcc669166139f640d902c8d0739f4341408b8116022403591b0a36f205c81643e187c21e7c43f51b591da19c28d9c1e30ded46c60918121013203d28d7c0b90b1135a626d90dd09b9) (ReplayFast.packedGroup 6 0x4c6698c8c7d1132314a98cc897115e316298bcc7d11362fe298acc370cbe3152989c5cd18c14c460ea92f4a61f1e4478e530d8cbe3132985c2f905fe0d9405f5309a6024bda936d26d186d4c1e9809305a456318a981c8b1115e2fc2980c81325ff205460e52fda5fa4bfc5af85c318354bfe2db85bd16c94bf66168c170b9e2d8297dcc5f25f3206461152f794da31fa97ad2f324c7204493152f398c2204c63f52f19016409a977d2090d914bb665c8308a5d74134974c81313b929b64068c6287b31c9c53643d787ae0f6465152e783da1e943714a2180222882972c5170a3a1b42971c2df0e56093a970c43d08820d540d551ed83aa47b296fc51d075d4b7632a85c10b2d178e2f191aea5b7178c96b80b90b1214748b690e125b307641804043832a065c02152d7817224028f7d1ef08354b563a186f89f0f04a47c3529f89424a7a969c2b704214b465c892cf96e231ec5848c56a41b083c191920d0b523d52518ca31205948162ef9204a59b162c56880bca5971ae43598586a4b71f0492d5297894e00fa906d0c90646483494b92c3007543261fd90c8a593065c62c52c781da0fac19152af89520fac1f492aea58b203463252c3894e1bea960c3531aa54afe1568804a57b20646144a21801e004c5104a7794ee0b1c11552bb87d6365c1a583e921220c7a957c011255d4ae60c48104a56f1efc3de9090a56b2ffc45b8c7ca567201c3ff828f05c1252e4a589068de31a2407686f10b654ac61a68ee8a55f129c254800f007d3cee10680110f823cea956c15903512906009800f00222902955c34d1aa54aa65f688b91859036604980d889db13b42a6851708ad4a9e0af80be805712ec01584be9dff424407582091dfe00ea952c24f049a0a2c1725075869a41d2951cebf017e016c0ed52a185160b8a94fc7310df14a7629d84aaa53717cc9168588a533083c1fc831aa52f1f043e19090a52b37c435643e38f520f8a7fec7a11ff90ebe1d783ad00c14a4e4b889190bfe1cfa948c5e10b554a3e39c85f506b620da946d28d16b60cc45ab528d868a0cdc5da50d38da2434c363528b8bea1ccc7615289850e09ba943c363152d349e6188363185e349c3cb88131872233441e8c33106a17d460192870be230b2943c75b10e21a5c451855d0fb6288c68d8877250b20fc7b552838e5a2a1a93ec8bb24f9488e9118876a5031e8447b8dc4a4ff1d6c619527d859a41f293dc1d505f149e67e78fa31ca549de9378c38a4eb2e7c40d8c2e9f331bd47cc86f6a4e7205c5cf52718be2236441a526f902630ba134c269002149b64068c2e8fef1fdc365526b83521b22934c4e119650dd617c837505fd499e1f3831a94ef09f453b5265865a079c6d05263901a2e92930c81324bf205c5d2525da4ba2e1c3878c5aa4bb1c0438d8b88833731543118c4680ab01540cd518d80aa46328cac0552329466602a9198a33b01548ce400980aa0022870c05521c1400602a900080230154008400f80aa003a009c05500253b2e02a8eca8eef01543bb4d5d80aa35726ebc0551bad34ce02a8d32808f0154023404980aa0122030c05500c11df602a877ca4b7127c37c525998922a4c641525780aa2ce40078013002200fc37c525580aa18fc31d8060a4a719546ff525182b243b2927c3450b92209a920c0b92481493614881dea4970a4c17f502780aa004c8134ecd8a8e152c702478980aa3b343c4524998fa0f445fc4ed58f2e1c2476a52478d961b3c28c8572a48b38ec65e830aa4872354755519b80aa466a920c05521da0bf4004923f852248f60b083c0a4770a541498300a05301540099028998f015418f86f7198e1bd291cc7850fb522a645488ad17f148de2d69235813203ba7a0c3d107b62ff47a08be4a467121c2a884bca4630ae41085071a0e21672917c5890b1a17bc23a522d80aa19043228060a45720646135229802a33941a88099155d489e2df8dfea44b21fc911ce1d0dc5015e3cb80571c014886452921f87a221fa90ec0550022003c00989a8a4372f3c4508be2a433204c5d2521786da20d446691fea42b283c4a285bf0cbe37fa909c1ef0e221b9287cc36d11ae43e2908c4890b8e3904690cd210b3d13d62a0845509e9483e39786f4a41b03ac191520b802e03c2872c17b21c9462e2548567231548260ab81a8a40f1d745d45205893a16aa901c7a11751480639b9034a3ff2e944098baea3fb1cdc40451fb85ba11128fcc1850d9947de02a88010ffe0b742b68ecb1a6621ba8fac0e900e10c461ed8310a3e715cc36351f18306061418e4d65840635928f7c18f1ec547b6100824ca3d7179c2d551d5841e1bd28e4c5471b2d46fe3d091e6a30b0c9c6d4513990362f6a87bcbe10ed22f6a872c09d0271438e19783c51d19431e38186ff181d424602a800f218d3c8637087050dfe2e32315cf21183618ac61e508383c60afc124450f8a72143c2ba507584060c6a54fc0a706762a7a826c0550022004c0078a3288f3136426d851708f1331e0c08cc6a08f01141285035808a093a819c2b9167140c607685ac9673015459c50218b8e4082732c40721ed2d0619791d48bb3176473247c791462d023e2c7c500f61f1a657c023195d408619690e4a01b00dc8714fc3806a3f0a7fec70d23913f9e3c791ba9faf229c8414fcf914e41d27b9c8b32065)) (q (ReplayFast.packedGroup 6 0x4f2e04d8588a5eb1bec2c48451007e02cc97a53c9a6ae1b144228403026e0ab415d807b07fe0f0c46e86b9268223549e3cd87268d1ae635b86b910094ee639493c691bb194c9d686932772201444988dd1d4e1ccc39a8727014222fc2d780c301ca4f1463a8bfd190631b45c88c5716e2304c71783410bae3a6c76853c590264e4e5ed8bf318ca2e1c6268b671b274e4c82a46c580f2364a09bc84526ae07841e1807b00ee0aec15b82ad1d46187c04d858909a204dc36293c50be2177439d93c7a77e1bea9e2cea30c3e026c2c484d10dfa4e6c9a08ea70bf220a44178ebb088a055409c801709561bec9e1d329267a4dec9e0d35114bd1b16268809b07fe4ef436253bf88a212aa9decea70bf220bc18f93bb813a03c2362c73b0e861bec228803f013a4aac97a4137a6ae01dc04d858909a20ab415b82bb00f604dc9dd85f126f2236c28b86c508ea005c22881390df605543a084b725e94eee9d68805084e20a421282fb25e904de9ab80770136162415682b7057601ec42281e107fe4ee42f8813725e94e6663a87a118d904de03b809b0b1217cc2ee85f109a204dc00b845101e21bec6988740826f01dc04d8073245e04dc02f83c127314ee69d6880510522372981d30317f222cc62953b7a6764ed64098c091782317462d8c2f24222d9a9d9c81b18c54ec65ed880d17c54ebe1b282faa75b133428b8570a29719dc8a541dd83ba0a5a9d5cf4f15f144ee397913aa753003c00d53a78b9630b28a5c013001e452c81353a583de32c29d1c89f18a54e8663e8c59116a32029cfc34b155d3bae468880488533bac40c880f18c1054e21584288137026c0a9539d98f62ff445d8c56885310a4368539ba632320c63d88a318ad4e6609c90e5013634c40ed82fea723054436443c180ba017c1e041e1909a0782988cc8318f622945fe451183ae0a5a0f0c5111b2607840085211819e48426f6c5a30955364e0c2817d0c3e212475141e19092211415982b700ee4d5c288801508b21bf47518d931bda134498881bf03824dcc39c87330b1220fc9c88893106a0bd40f0805b00d602f41ae83fea7234d3c32983c310f6297c5308a031cfe4e04631934518be2e1c9bf8ae10fba0fa49c6c2cd17e54e0636d881327014dd646f8834a6e720fc9a05311a6ea187a6f6cd930a223a8c42282ad057601dc9ab8019002a11d4256805d00be145c09c861f26e64c446f68893100a1cfc12088350bc217c43494deda622194c41f82ad057601dc1e186fd271a4e4443d8a5f1c364d446f65391907e005433a85e11d4e16bc9c8873503aa090441a88df242e206c9cbc81718c54e460e0883f0dfa1cfc0f0880501720bd446b80ef2722204c5ed8c5b17e631746268b8716ce4e5671793939f463f5a9c8cc1318ea31b45c88bfd18ae2dc471785d70682065c020938f9942297a9c6c83f269d4c4641f93110e81364e15d8d93098a3d526c9c5111d46211415b82bb00ee4d5c00c80150786116437e847500ba017c28b93730272070430f883f0ca63d5425586750b52168c2c48d930e4e1cbc0f08ce505ea20d4449934f27124e2e570938118c54e2668886db17b6317c5e08c5d189a30248aac79122a94e1e4098c829b2720fc6c993110e85364e15682bb07861bf4395880503c2224c46e842526960fa45768d9326854e1613381bea707225c98b538198ea1d6c63d537f970e316c62e8bc11c5e4df670e8fb4a6f721ec43c932f0f2e4cc29bcc8db10094dce9b99377830a05f430f53738022365c15981bea6ab0fec1fc80108a2321349aa88450a221344238807900f610149b98402a6eb054c2c453738b124dbc9b8c83f268d4dbe9ae80bb03ae01820a9c15302713b365d38b9f17462ec45d58b9b242a4d92644c545100922566448c11186e16fc62a44f789ee4a42288c079109a01ec422840508064d5400c8015078611d402e805f0a22145c09c861f109220fc32986810cee152c766826f112a4dbc994873f24c207fc0ea81bea6df109c46b8805106a10842c1936d85f64d1a9b5cba311322ec29a4cc8318ea4a0463648958dfa4d2444a887b25e6297c70d880d26994da640d8c5ea6cf006423a5365974e2e7c5d48e4117354d8e363842f0d91030608f812102ae03029b0cc4f17ba2fd45d3904b16d14d7e40e8baaa6bb0ebc9adc34b05f14d6626884c50b554d56426807b00f2006423b84d1108a101420193551a1623349835357907e4c1a9aac83f26114d4e244833319cd402e80593519c36204c9a6534fa67a320a805ca5f10f6220444c900a9bdb304c61c8c751bda31b29a6cc5d185e316c6f68c08a6834bcc536c80b14d9109e21584271009225644a934118fd225644a889f18ad364e6c992f2a6970d848764d939eba364c41353499902202c6415347a4c24ce2811d02318e54d1662e87a118b54d0e9628c80a6034c0499c53419132315299fc36724f54ca6609932918f54cf64098c64a677204c62f533998c64cde40d8baea66b320c61c865f18ad4cce409930da61a30ba998cc4f0cbe30c2997cc7d186a197c629532d98de2fd46278c311712319c5b487c726573e8c93e5329990630e463a8c5718da48547205327986a31f46348c7126424c963d08e72a64731f4634928118e13d367a68b6aa64331a42448c0ea63f31749408c5aa63b319498dc81b1761) (ReplayFast.packedGroup 6 0x48c5599137023d506e26884cd0d8d50665f28c6d18ea2f2c3d08ca8a82f187c36481730d7150565ed83cb17e5504e5f283cb17f950463d08b50a81f2f7c1e58bf6a81b07345d74d518c723542a05c3c517e55026a0388791c3a5022a03d4070f2e1e44633540990f2298473f87e318d2303c2ca8c34a80f31a43d08c7082172134085540586c60bea2a6c6770a9922b694888ad0b5d500e3998474915b1a0484848ab9156315c63f88b917f922ae4558bfb11663152455c8ab115a2fc2a00c18121214ffe5e2875d178d4ff65258bd4a7f34fe49fd8c53114a2fc29fdc8a3114e2fe29fccc5918fa22ec5ff53f7985220745d85317914222745fc5311a62e4c429fac2ad048d4fce0af816105fd4f0e03c93f2a7030d3417e52f597aa033c5ac5245819e491295fcc23183622ec5f548a9a57e22a463c88b117f54afe5fe8c7f116e31ea8c9c34f05f9042e424810a82fb060408ec17d013e01c2085c10b0c32047231fd261265110ae15d92be823b211408593570c7a15fc2c286390a3a10ac08e8733268e18fc1b18911875e0bea31fc3ff083f237c6c3411d88560474085851d21464d5c2bf88450b5618f492a85850c720f0c37e84750032107c9cd863f12224f0a58eca5f1c364d32488c2710e5e24448c9913a9223342c9cf842d084a077231fc40307fe237c03c88350f960c4c1ad86fb0e7d107e13887350e4e244431f82dd11ae20d46ef841f03b918fe20183ff030233949a3442f885e315c4538bfc885f226c44c8bf08857042c9ab83bd8c7a4d0208ec10b0a3a428c9ab863f0afe21142d5863d24aa161431c807b00ee0aec15b82ad275a0ef400b801908da1bec9a0811d08561cfc994926103b244c2215c8d7216504761ff81ad023a1cfc46f92f4823b1cd4402804b1056047458e43bd82164d5c31c851d214615fc42285ab24aa18f41e184590dfa11d426993410e661ce439683bd07fe10ac7c28ddf270110ae1ff82ad056601dc1e18425085e10ac14b91b12702075c5598072a703498462b8c391906197c9ed43bda7360ab415983c307d2237c9a78d8726f60ef49308a5f052e318c50181c127014fce03d8404a7e3004c9f7c00f209a4ba600892e8a7db23347ee4eeb85ba3baa9f5d19b05fd44b689689dca7d3205c5d5410b9092042a9f3d26327cb31849f1c81b17594f865e0833716cd4f7e70e8e2ea7bb0d2c00482f8a7a731d45e58c6d1f6a2e429e7cc27279720745d751a397ba468c5bc53c98af215326e3c7cb1b8d4d8e9b18c28a027404c5d853bb97ba1e5c5f050e5a1ca187a9dcc09b0c3d45765dd915d17014e5e6298c4f18a22efc9d28b84a7070ebc17f5317a62e4e0c4588bfea6c730542dc8c3aa5a331dc60a8c7d187631bc244878f1ce54b068e7831ea29738746f5501ba03629d2805d2d118251cee63b875d18f91b166108c171772300460f8b5f2422308a2d2cbed17d22fd47208bf8884f0e2c1c0411d823a0c5409141e180f60ff2085c84d0215054e3d08880826f3a8c2298074821720fc9ab86c503c221142d284270e7610148c9807b056e04dc085867525aa4d042f888d90df620d41b68153099a1cfa085c6c50e76101403d869326823a9c9e4840500f61a4c2f08ea72736194c15682b727160f0c22c86fd20161cfc45f836d0b5e20d491a810b084a43bc123921703824d3c43d8a5f14061b6c9cb500b8bc22be69a391af0b1248d405992970b5d1cee36283e90e762be4860914a95f31cec32986c50786116437e92c115f213442c1934106ae4d8c397932920164cf29b1d39b27164d3c43d8a5f14c2280c73f936303820bf49a34af98e761b14960865308b24d041ab85891a1610949dc93bb08da1ce49e98af8a7771cfc9949261279a08cc17c53b9a7364e2c1e186fd0e5a1cbc9a7887b14be29845018e7f26c6070417c9346a6c71b6c978cc0918ba2e1c6268b2518bd4b061f492f1279d1cee1f486c5277243049de936309a217cc3a190770c3e4eec960873aa6c71b1435c8ea30a724d8a9dec5dd25ed4ee61f486c527724f2c9a0835727ba13442c1873f265241dc30f93bd04660bf493053dd8d721624751845320ee01d439c93d3813246829e5d2f709a2178439d53b987d21b149a0872d20ee187c35c809b277a2ce437786ed0a9a145c2bc46b9a796187a213c5a5108a4d5c36283c3084e236c9e9840500f60aec15b82ad026e1ae4329867527724d047c2911b269e49849ed5203a4062e9a9edcc7517962ebc61c8c6d16e21e849eccf3327af387c44053d3a6ae169421390c12681109e2d288450d8a109c202807b05760ab49d6880511ae4d029e4c4c508da33ac04c8072884f169442293570d8a07849e493d30b064bc4349854b0a7a109c9a088d7100a10849b653d58f4238dc44052f187d21a042f0800f25e241329e9d34127a3235c68553cf8d02004c0078f4ea7931b149a087330e6a1c9c46b90771222342c30f858327794bde2d685ab212203ac251803e8b4b21149ab86c503c2100c1ff82bb056e04dc9e485a50cea4bdc2f89347279b162467291af016603c297bc07b25aa4bdc37d873b24c213442368589016601ca96ac4c5277d169603d88df0d26169496a873b0e7e178497ac35b10694b56262846d19d603ac03945a591be16942f093c68b4b4bdc97a84d10b46169496a92ab24c1))) (q (q (ReplayFast.packedGroup 6 0xf445e1537f97822fcc1e8937ea5ab0e8c9a551bf97e61d8c5fb515598622e045f68c33237e2eea838c48920e1371e9c28010847720fc11d4539a82a4dfa171d2bd18c908ee422937302164c1c29c823b268e1cb483b847500ba147402f872727361cbc22c86fd1b8e160c414882f05fa2acc96a81c1163214cc424938b269e0b8c32993891c1a4bc4a0e42e38c3e054409c844300ee0b8a6e3d39b0b1246bc05988492716455487286850d023d3c3298dc7041614cc07785af08fa4d3c7068a5f25e226e46098c7b17222dc462b855d2727010425c52f194c239fc40992f0a61f2c9462e51558b1221249c580b3235e4e6c9a793511aee4c3c5f28c1318f62f2c63a915518ad4c3e4098c4d18be3024617930f18b94d46a3480f09c974e2c9cd88df1b0e392c6318c7b17222ff4a0e91c318e9392e9cd8813189a30bc32f9392847714e49b99307108a042c11d8e4b268d3d5e93093da95fb01ec57e4e4b8e66500c02f87350dfa3d5c46b8363106a160c2fc85e105fa2c642998849269e4d446368c1317222f2ca0e8c3916e2315c2448e4aa6a34d4444c9358a6a34d4452f8813268a510a7abc51d00be017483b83c11eae160c41782fa9eaf43bc2c480b31eae43943428681095a16bc0778351283d3d5e42486fd1eae361c9a78511885e14427abc8490dfa224c415934f05f22c642998511a9564ff4a158d990f424cc211dc53926e64c1c422810b0a2208ec9a34d27821210ea11dd07708ea017428e873f06ce4b5411d8583105217e4a22823f08863d5c75d861e84771cfc2c491af109208eca4d934f26524cec69393b50cbe4d664098c4ca5ab0f0446f82fb1aa3160c41a4511a68e3544983847126e61ce41b183af156614442c292550602075c89645119aa24c1c23883af26e60d8c2688539021616248d780bb00c20be4142828b087614440d54d51a68e211429c937327361ce426888df1b0e1534a0b93591aa24b52a0bcc6d18c631ec5c88bfd17964f163cb91e6a5ab4e6c2a692d526b34e6c46f929327894b5699894872909354632993588a9b525c6414539a6e64c1c422810b08b21bf46a885f10a721cb4393872f20ee11d428b9417293e19dc96a854d268d513e9b48baaa7df5254560c20f063515362f890a11092505c33b86791b8e194c9c594a70166446c560807326221e3415a81c1269e366452f8a61140639fc36d944f18bd14e69b993070be242846a885392806235402e85170da220d408b948f21a514e69b993070be242846a8853920ee11d439f8517282e19dc33c93ef268e17c4059911b00e60f0499f4539a68e4c1c9b985f122364dcc98385f1214202cc05d8d51235e1ce426684c5108a042c37e931121a620ac9a788490f8a501c29c854d282e194c33c8877285252ae52f93d31c36468c40994a8a7b750749ed54a997820f6c9bf54a780be0d44299911b16320f0417c54a5a64230d2a51cbe518da31ec5c88baf179650740f7879719520ca46df54a1902e2eac5d38b7516aa2e540f7879706660f6c6df8ca8a93f19d4a0b549d96ea389c5ca52efa7a6320a30ec079013514e6751861d00f214e49774e4b8666392aa4dd0e50d0a1a0491a84ad0b5d52662b980790a7a1ae2a4bcbe718de31f45c98bff21ae2f32a4ac82b06ba434a872d0e50b59524e2fe911aa9233a64a47c363268d44e689c8b96a91b316ca45c81b174d52264098c5aa90f4cec4098b8717e6435c5e0548590262f6a908cbd117ba2f845ea8b59176648445ef548397ea0f145e1548197b64e9e40c8bd2a73b4c0c9ce4fa99f52300c9d38c169297252c61c547f8f2e2d4275ac1ef1d6950667d18b509ff341547fc8876a7a74f4c70e9418a823313c5ec941117e1430e5ef8c7518a22fdc5c58fd716d517162e290c30b92300aa3ecbd107962fa2a3dc5f3235d51e643d940f0f4251b2a3bc547095951d63ae87dca8630ebc1af82f89c1b3834a188bdea8e74824365409d813a00ea903d207175551c667f8a2ca00b40145f3546f97ca2f643178bd2a8db2f741e58bf4a8d3060ca34546b87a22f3a98ad315190151a60bd861ea8cf50fc43b54319bee2f829fed43116a22f949fe8bd8a8cb02dc2c4546387962f6432f8bd49ff33fe45fc5461869a0be2a2fcc4f0b2a301aa2ecc3113aa2da2a2dcc3313aa2daa8e9c7e304f61f6a795cbf523a62e220aac1551e5551665ea8bbb17da0f148ae5457976e37fc5e15455983e305c60d9227180145a60ae9168a8a73dfc599494b985a18bc60b41cf9296073aa28cbf9078a2f1aa24d4491771513e36d87dd271b4e345c3500d83ee034c806544da8464b12a25c099007551261e28beaa88f0ddc557544586be0bf2a21cbdb19522f02a20ca5d1a3d50fea1f8797178e347c5f0543f97ba347c5e1543d83a606faa1dc0770f9950e60ec82f8a723204c5e04f55902e2e8a11dc23b069a0c6c11981ff007a02649c04ac195823d549c886790cee0042a1bcbcf07a22eca288c0bb01660ebc030851100e150d62d780991e9d50ce8f3917aa8632ffc5f68ddd17e150be61c8c6d1bfe304aa16c3c5179550ae6198c51281e36b2a14c31d063600ec1049090a84f0f6c5dc54259f463f3aa11c80d2829508670e88808b8b2d842e28b5ca6f31ed416b9378a83f1a0434285af159a42448228f4ea83b2f941ed8bcaa26f) (ReplayFast.packedGroup 6 0x236c1d7843c874f0e9ca1c54dd86d6069c22254db91b6068425b46ad93921ab247cc053120a272c47c54d98f56123c37048f99946158447c54d79f464152356cca30ac2063c35654d58106021420d5029801e40a2a69c5290dc153462b58522a99f030c08054298696127424c92bb159a50a2a66c1ed0f5a1b8aa65c037006a1b928ecc2c723b106ee14281baa993233c43754c7970e389c5e054b98bba161aa57d2bb063952ae1a1834516a552665ee87a117bd5196059858ca86331c46288fb30fb5500e5f08ca9178d4fbe50c8a60a7ab17dc64b53c181ba00ea4b1c0bb12c5158e00189cb0ac5028e0518fc28ac712ec25e85050ac54ede31c947aa3cb32ec6585027a9723202754cc13091230e2725c1ef23ca3ed24b1d2550b1911ee007902685a7161c2c680b90c0504d6487896305a5042e5c28c511f6a2efa035c06b0a3a3aa408581350e5a1c9c397847b214611d42bf85850c7a18e494880191c964d1c9d1c363155d392e422884d10924d3c9a388df1232392a085c83f021514e629c8c648217042c983536d82ea491a987cf4520091b065c08c311c4e2eea31fcc1b0aba3002288c6c1088108ee5bf81ef1771042e422810b00d618e431e92550b0a3aa428e851121464a44424884d047611b439f863f06ce076417e4511821601ac31c863d0b0a15fc754851d0dfa1cd4a0190a300324a44424884d261e4d3c9a38aaf06a21442987ce95268d410e3b18bf288f71cb423d4f57903a2e8a754c61900d535466378b9318ee2ffc5e68be7274a32f475a4d27971a31a45e381ef2645348699d8c7a95f32e1c604930f189923769f48c7a915b0da49a347f790362e7235dc5950912348233ccea9173a20645d24453888220ac21d43bd9026529c62d4155a6b2315a0a8cbd116fa302c5db8eb517d104e644e93a2826b10a4085c3bd00d7042ca579373109220fc035930702aa114c4228019109a187c00b815108a211b4948846f0cf21aec397863f06ce026c09a806103b250c417e88df1aa1026e09c809b21ea016c8ab46bb8e7e1aec03c807728d21f2c7ab913a8d77187c04d90f50d7220bc9b646798be252643644155a60e1c9c39a8453108a0064426861f002e054422886fd252211bc33c8155269e1aec03b946904260c8c28847e98bf246ba35dc61f0272026c87a805b22ae4d1a0aac73511ae3e1446e90430b1220bc0aa843f08860a3403046798be21fda035c845109a1aeca57884926e6042c03593068cef0d8c17c406b8cee01dc03d84510032005c236846f00d61a4c2f08ea70b5e19e445688df0fd20ebc9a348ad906a44441ad80ee8fd301dc1b68d6505aa349c07746798bc201dc39f8af9041e14cc9a3406b8cee01ec236846f0ae601dc32986fd0cea17c42c4806b112623649a786790e5e4f549a3947b20ea4eda33cd34f0be24e2c329873f268e02ec3f493ef14ca23f433c8c751722504c5fe8c63238631ea33cc81317b62e1c62f8bf316422f02035c5f100d61b4233bd3070cee4e6c329845108a6006400b86fd08da11bc4568679269e519439793292782525aa32c8df23021cfc89d8f8b15ea3d5e6bb93468cf322b433c80611eae1cbc31f81d928613d5e45691810e7e44ec1ab8f57063a20a49a891af268d22b634285e1115919e68c08679227618fc39f835f1ec146062a587ca8cf30d5c7ab831d105251949a846778cee19e40095169989a22bc62f45a58b4a2fda8b0c81318111fe640c8c628fd3525c9f794ba8d7720fc42686bb26e652bc424810b0fd24c1c42294c508a2006400b846f0e6a237442288931eae1fe498e4f579a160d5c7c585e115ea0c7246ec3af06c646048b047f98e4e194c3fc85f90bc23d5a3fcc8930e4e194c2c4883506de45a416b8f570d0a22b23f4d307021652bc00b801926e6212435d884d298e1c9c39a87330ca61bf43f485f90bc22bd4422934f0a2235dca6447e9a6e6042ca57801908a6212435d884d298e1c9c39a86530dfa21149a794ab268e361c2998d770fd21fe4109946900f62374a0a8813282553269a7926127a952ae9a794ab1b31531e39a88d7260e531c4178583155e4d1aa63d48f106953162178c8318b222cc5ff46bb907e52bc33c884902164dcc33a8653109a1aec98388450e4e235439980170dfa17c42c4806b0da21fec8b4934f27aa226ca61c81317e54f5663a8c1318da30e4a0993d48d77235433c801729861aec983806b802e162441a815700d6045c0d454c38cea194c983884511aa17c42c486d10ff645a49a787270e6a1ccc37e931714be386c9a68813268e361c9e95169a2d201aaa60cc09183a17445b354b390ee1e84a595479869a0bea3fbc7f70d9135f65dc8d7d16bd502ea058bdaa62f51e443b52b5a56a320463c88a517f54ad698b92b4a97f52fc6408bfb114e3152a5fd4bf1142227c5f854bf98b222e45ff54bd891216e473954bb90f652cc6fb9388a9732f241e88bfaa96f2fcc47a8bc0991f323c198833516f552d629e854b100952ce5fb88f5178952c65d1936390363132968d36325a152be426823aa95b22bc00d54a7985e3024632934d242a3132a4fd2150b29526e1708804a92f501c43b5495978a0f445fb54879bee1e4478554458a8e152c37d541f84c606faa06c81b17514f6ea068b90a76b31ec3c88c82a71349245e3538597ea)) (q (ReplayFast.packedGroup 6 0x156aa66c70529992a7e2e78a9e969b22645a651f791b647da732c3791cc91a061a78680a9d30b64a74555b8dba556a775c7811dd51e262908788a4a716fc9295001841e4002987c379261d56262039588a9d72344a7555c78c7a161a6b2c3e91ac946361a58cd88b8b20842e24ded8a8e37b2273c50109cd11ce2c28472852b0a548c6479b920a2394651879b11c5411e1b59046ab8b020c042841c8f371e6cae1c1f30dc5570632f8f00ab7f0b4420c55bd980e2fa45cd8e7916b956ee1e58b5112c2109a6a8cd5118dd5176a2e8bc2ab73305c5f58b5f1b5e2ee2adbc5150f0d56d608791a0ab6717fc41b55b190322f6aad7c819189956b640c8b66ab57206461755a98bda20daad3d5850cf1569640c8c64a80731f463494072805354663286ff1aa1568e4048f370ae156865f688a71859567e5d18b99114e2ec2ab9d573175524ce49981329e0f3c1c60b559d997a3ed2acdcc1b113230a2accc1971335565e21b8250ab2b5654388870917195656607870b16f9564e67d89b0ab232314419515d986230d45c0870b22b9563e2fe958aab1b17f41b48838ab170dc441c5589ab060cbc5aa544996b60f145ab4e8da8922ee45f58b5f065e306c60b8beb17722d7c74695879b7636ba7cfc8d90bfa3e7aac2c351106536be1978dae8a9b4c442a6524d82ea06a278fc2df049e09440dc924d03be11141498f1eab070c9c1958b5aab030dc441b455797263e745bb452b832e3d144ca89f514be3f3c20d852b0d6244ac771838d071e0a7c2ab8cb2aaff20645e0557d8a421464404557b8e222e1a004c83f001155e640d8baaaaef313c45d8bf4aaeb206c5f95573973222ec5d15571974a1d6c5d4556f801e55b640e8a38aad703ac8d05569973e207460b55679f4639e2ab2c5ff1f11558e40d8ba2aac330a460d88a717d53abe40d8eaeaabf206462d550990325422aa5c8cb2a95470e3ad91c2aabb2fcc40c8beaaab3205c5d34009801254d28aec6c1197a4572922c4892489529e194833d16ad50ee0358586801300249a353dd98f61e5c64152ef98be1e5c63247f180f250ea29ccd1b2885002642293730a720d9c39c93070fe21bf4424878300d6555c97785e1231e20d431d92550012237a977d4a710264ca229cc8450a71186e1b18e988a734c1c9b987f10e7e17d49ee86fd10921e0c03595570b0e162c9cd80b30a720d8c9cd92ef0c7614e41d792550c360be40eb912d08ae11f424c95592ab61b8465d8a611026510ea218c648a734d3c29c8813282d556ea03878f18ed55669978d26a7bb4dcc98387f1108a0d44424878300d6555c9ee85f5251e4f542c3858b1b0e2acc31d88df26de4684aac80f128524a42aacc07707d655561098532a7bb21243c1806b2aae1bf439f955527ba4ca2aabc6390be2161aaaad55527bb17848c78d870c76495446f81d927b9555640994a6a75300449d4540398e22e345e3937d2805439e87386e0aaa733946bb81e307864f7c6585551a8962abaaa7c46518295536145828d05fd552e2fd8d86aa23003ca8855498382028417e512f819e44ba3f8c8490fe1551e6dd8eb4a26f02e41b485f9226d550e40d8b96a78f17f47c4514b837200f2717c48912b11fc6a9a93730fe2235c4148893108a1ccc37e8e2f17ca320c63a8c1327322ff45a88a5f1c3637ac2ca847d0b5630e2717c7f126e6235c44988450e661bf4983933d2296204c6048e2f091230ba8a5d29108fa204c717cc5d229638ba3f8d535260e1fc442293730e661bf4aa18be5190631d46098c5727324f1c99a8c392a8b12242df8e72a78f320c2f08ccf252220d4061847d064a37ac508897d1f3a4f1c5e555438dfa4dcc3998735108a1fc4983881318ca31745ed8c4d113252a49a38d870bc24c349a68e1d1e0138be62e94151c5d1fc69b993070c7217c436385870fe201aaaa0c4ad030254fe00b80eea84f509c5e9553d98761e84619553ba4062ec2a9ccc0d0f4230529a2d34518c954de61087a1185154d662d9533902631b2a8acbe518262e445fe9515179554c61458291088154be5ec88b9179d54b645c8bf480130024a1c47858722382c3c2885a9427284c511552b97c22de47058bceaa5331a4a93cbf9178e3ad45c6552598ce2fdc5e28eb51715548e628819716d55486618878f1869078603c81e0aa3f1e3c8d2551d946e0f148bd551b83b25182a8ccbf907162eaa3e4c07900ee1f22488c177030204821f8c35f12210fbe1f783f12099545e16c843aaa2b1224a89ceb5197a484a0b2c16503315446008801313b9543ea858c08aa1b163455782fd03ae4952a82cbfd18ae2f2c61c950516e1542e62d8dff185d542660f8c170b2a30021fec07900f61edc1fe8890aa0f2e1c5f98eb5178154160cb9132aa070694366496380b6258aa80c0df007553fe65d8e7f0f361b8c14d87dca9fb297c4bb8b409337266c71754fb9c3a2922a7cc291051a091aa7bca15234953d622c86da8d033f1459a81fb0d021a146cb523ba4764952a79c3a724a94b7e96b94ef25be4d2aa3fcc7b17fa51fc5f254f182ae056417d54ef8bee46baa76c47d0dc93fa60c28fe8a9d71e041d9886ea19f004c86754e986be076412354e7964e119485e54e387860f2c1ed8bfb29c62f22a72c08701061ac2a71cd3306a62742a70cb9720aa2e62a6fc2df06be) (ReplayFast.packedGroup 6 0x530c5fe56f18bea36aab77cb6d178e314c61a8be12b0f561c87156e9a7165ba463656ed9caa1abab75c5f922210e9e1b383a6add331ecb0b8c62ac1b2fe4b068bf6940f281c89356e790365442b72c8132dc731345b38bc117b625cc61756e197ea2d6c5f68be916f65b5c5da56df989e22cc5fa5515aa2a31b2b6ec5f50e7220c2b06cbf517e258345f656dbadae2dc2b6cc78300d52c262e1870b16115b5e24481ef0666033c52d9212a4af1c9c92b51838f7e460ab6ac20706b6331c77456d3919620c2b68cbe52d9f205c5cb56cd97a22f843918b78a5474a8c55752578f62495ab65d63317ed5b265fe8b911826315c36b8b70ad8f0da454d44cb86ce132ab62d4f103595b0eb4b95d0ad83235c68a56bf92ee58a2b5ecd6700215aee5fe83d117955ae62a3854b0de55ade15782ab0de91ade35b86bd10615ad66178bc11e662d9ab50d6a1184535f66be8c16ad5f320cb578bcaad67303c3c88c0cad633fdc63256af97fa0f44b4756ad86de2a6a7dccbff1f722e4ab55c74d27de21e2b54c03d007e1bda278c4a509e15a9e4668d6ead4b300c6038c0f0f8e3032b51c6f70de60ae43e556a18f223082803d00718b15a7e1e88dbea43f197c90f44cb906e132c127521f92aa487ab4cc6f720661bca665c72f0956332cb4c569d8a8a1504379569b8dea152437b5699895600f437b569790325442b4ac36919a940d639c8371206954e6a9c8c0aab1f235439a958e9ad323642fd95e31f3e35a2b49d66d16e15a463858e0aad1f4c446418c6318f62ff45c891c318e95a362778522ad172ed44528bc6aaf715a48694d019a0255ec604540da81a317278fc8d50e6a3c7cac78048aaf755ec62d568997e6226c9bf50439eb652541e89042ad0740b48148a3700262784b41917aad0f39f4a885685851a2022b41c04313f55a065cf8817187159fe50a89d6acfb004c0078011148227bc4f0902913f612243889324acf7204c5f2567990824c1a8d8c36f034e46c2b3bc157088959d62fe91112ce71cfc4185671986a22945f6566f981e22945f4566d90262d9ab35d40710f1408661c8c6d18262dc45c89021179559a65d3881718d952a6a548bdaac3f0b5c1f4961e95ef31b45c88bcb03de4d22554caa915ee2cfc659566795422bbc59b8cb2accb00fc01d85b29def0db446b8ef6ac4703941ae962303f5598e101824eacc3320cb2d965f9c3e3662b2ecbd917e22efc75a8b84acb72f945fe8b911d6a2f2ab2cc7352c85595e40487ff055e0b82b2ad1c110f5594e3b18ba8aca323248d454b3a9664e1443d564f814e041ab26d64d1802173c5ae564d8b96175c5af564b9796205c5ca47ef8fde093ab24c6af0fb2106ab23c4db09b2145c2ba5529aa522f82b22cbcf16f22f6c8f38bb2ab530da4ad4546b86163e74a35543fa87e3b84a1b887eac870dc4ad45523aa462fdaad7d5af183559061ea8f62ac7b58f46724f579eae306ab1fcbd1224e2de2b1ecd971aed58ee1ad8ef0ab2b56546348b890e46302aa91cc512a463ecc3575639aafe2ee2b1bd4072c26297c5308e1b1cfe3c845fa963118cd58d65fa928117ed58ce6288c71181a2dac36b8b8aa7bf4f7c6f5563198d22e243ad8ee6ac5f0c9c1968b74ac5b206c5ca562baae22eaab14c3270615589e5e08bc50eb62f1ab12c6af1bde3c02b09d613270a584c7809494ac47365c18f5621807600f418f561f888610f40ac81aa9b7f36fc43c561d98ca4bbc525561bab56305ab07cc832732583ab0cc8c11d61585e5fe8c7517962e443c795e4ac2b316c62f8c65170e1c2c9bf5613a80e21fab08d4c510ed583e6368bfd18c6320c5c891e717955836afe8be8ac17281c7054f1386d23c4a80cc709203158262ae9608a43f197c90f560999a21f8ab03c48d0dc12c262448b08ac0b198435747d78fba21a420e4167853a1f5c65181670d5d580e06888ea8327064c35555ff94be289c4fa95ff0d5d58060c786aeabff21fc20687e2abfb1e3c2ae8e410e123932afdc5ff2bf31ce4ac0500d864e25dc4a083cf0c5a0c2c8068596ab671cccad952e9801e004c97455f7a7222f2aafaccfb1a3d46c62fe91b0abe70cb46d0513384a20934155821492e7065c1978daf12e644caaf8c8fd24fa2d52af7c83f190538c652f89411c6157b65bd93a517693c461b38f10abd72d9c5e095e993aa379c6d75515aa2a30e2af3c1e30a65579637f8ee7140e389aaf1c36d2bc31ce441c55df8e6a562aaeec7090b2935a60238d689e3f0db478f90f8abb7379c7994807900e576675b8800abaf52145f255d586de17fc89e55d396e627545e655d1801e004cae849ef801e004c00889eeaba3004451c55cf8f1e3082ae6c739234d5686ad08c3aab972d944538b72ab932fac4598c1a9c2f15ac70b452b880e14aa9bdc87126f54ff621793fc9dff03b477f46d78bae1b5aab5c0152ad5007e041801ea41b0fe4906455b9146156a82bc8a520ad556e3818594a74b1c2c9d254ff8f86475296dc36525b50ea63e8955a85530ea415452ed8616035406992ec91f33dfc47c5081915e42027f7d0951fdd3c7e46d8f1e8f0b22c43c254bb90e252ea9fec87127f938be2df8e2e9b2722646c946d791761b5a80bc48f202d392e37f94fe826b021409a40438672392a00fc01f008548363e1920c964b228c592455b8b6e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21b42c744b1922211ac48c889306ba20dc37e881318f622f4466899d0d1a07040e582f9096213f48704911922231f469088bd08d63e22488ca5d13ae1d1432a869710e23374488939b10f6525c1e196c71aee303c06185bf0b3533761ae95fb181e494c2df8c69151e27060618d52922324441d8934b25f1244652e87450caa4fec48888770bf22064b50468d8caa1a32488c65513ae297424f96c7292d1a4e3a2938b0eca1d9c32a899d08d6246446688bd09621a364a1850f90822f82258cc7d17f20d4432a8aad15f62d0c10b874511ca241c25896c7093e250452f887b23a221da258cc7d0caa2ab457d8b43292e501c9918c6914be29940f181e903da386c18d831f29b2581c1e180c3121e23ac0c7812b02e1127e1a886970096303c2df8a8f018635dc090849792225b12235c5f925f10b667058e4f1dc50b56b589442850b060c06e41a3849e093416c81de833f01141b582052baa0b7c97190471672067c16a8293050a0a44b958445122223440d142d5808a02bc16f836b25c6411c10081de815f5df405741a38bee4c2206dc36b008a5d7412740af81b601141b5811f017202bc98340df902630fa06ec68d108a1a4a057c0df01b601141b5811f015e02e40d180dd131e27040cf849700260b542358d97206a10a209cc13918f233b462a446b808a0dac06d811f015e02e40d180dd131e27040cf849700260b541d89747119a10a206fc04506d6036c08f80af0172068c06e898f19ba11ac03081d905b2037c823446b88d6136426b87370a1e115a0d1c36b016a068c79641fd98f231ac6588c7281eb53a403040dbaefa036c05c858b29de14741f840db81b6037e39c842881bb07541d8930a81b7036cbbe819f00fe36ac21440db81b65df41b5804501ea3cb4bbc81a31b56037c848849d092e14ecbbb84dd002a037466c913303b20184238930881bf5df4bbc80db06d6011416a9047049e075410184b101be12642d4966481eb036cbbe836b008a02e405780b5021207f4a25849f09b2125c24c909101ea0b54b3141fd803207540fe80112eee127423c449fa89611ac1d7806105b25dea06dd77d06d60114398820501b6424424f977909b602bc29f8df91be603d206dc73106d601148f6977d01b606040cf80711e5a126c05a84db09b2145c1d7951700c1081610282d5049d5df62ff85f708515deebbd824f08760c6410a577b80f601dc16a824f1b2e10eabbcc36b008a3cb426d84d90346145c1d792d900c112c610a807b00ee12c2bbbc03b01ea07540ff824c896312c400b80f4aeeb3ba41038cc6aee70b041e3907ca4a30d8c7b050ab81760da42fc9251024540f6080903d0d5d253614980608cbb1a5c2c88c4b1ed6189c72e448b81423ae408090ab151d07e60fc894d12a2239c034865d0916165ab71c84517ad4e86467918689cf139cb7149a7901a317209cc1392741141628289a6aa9f30a4aa78c64aee30cbc5b7516ba2d65742bb7c80d18bd4ea600993a893f7004c007801113f55db65bd834716b552b600780130022433c92b94ad20995daea88800f00260044bb4c98f1cf95d9e45d974a8547309c5e98bb918462dfc1c88b210546216ab8cc72f191550b65f2942d2e31447e88f8beaaecb08346fe882b063500b660b8bd317723c1c01695b8aec7260c2134a07940e389ababd75719454d86a419360aec35974627575f83de08a2baed0472eb706e410a51ef829247ba136c28504d95d6616587610fb95d5e0a49756ae5f034404b4f938f2a3e4aa05c76105921f72858d40b178112fe0cb8b5c803f007c25f471b8e4231e438d8c5e8e431c848588b8eae5b1c4c63c8c5f0e32303a389c7132e5a304288fc81517f932365ec8bbf078a2fc2389c7132e5d1986330911e86630cc464645598ab25822babd4d519a224141c68414aeab0e3448251838e5e460aba9c70d18165d4638c8c5a9d1b2f4c7468c26ae9f2d4caf48b769ecb3d945f9574dac5a2f02ba5d57517314a661a89298ae6b15742428dc92e6a1ababa4c63f1845441660b8c231802441460f57478882045c21e5745840e496a38dc71b17195d0e62f8c4d16ce2e1c9c68a7317e535fe5ec8b591afe2f3ab5ad6b51749492e14a924aae831b8463656e398ea31ec6ce8c6c9e7b5b8c5f949c186d63cf2285c18d1ec5139e23389c109cd141628585050d4d5cfe24d8456ad6b2f04a0596b4ae7b2f445ed955b17a95cee616955b18995ce641e9340ae6f122476b49499292328a386c7010e1a3022b9ac18f19a15cce05c8300ae6315743a68a130fb55cbe38f8c08ae5b1c54630572b85b210ec1178296ae5331ec5c88e0b17f95c9e63d8c75234a318ab92cbbf1d662fc2b91d511101a11eab90c4f100255c7e6398c610ec631fab8ec7190e362df2b8dcc9517f55c6662b8bcb18722e445f28b71059a36bc6dd907cae2f35249a3571586ce4d1ab89c195082d5c4605096e4ae1f2fc45f98be90e2a372ab86c19716cd5c2e22a86f2adcb5b94a61570994264692b83c4ab0de55c164608f8caddf31ecb778bf8ae075b2463141dd84e20772b80c20725495bfe45e9346a1bb4374b2356fd86722d4ab7dc1ad02ae056c2c456f99736206c60456f796aa5bd640d8b66aa3b5bc49a3521daa3a4872058c0b10b1548ee2fc91af01720da491d85f906d2325c0358836ade7) (ReplayFast.packedGroup 6 0x297c440878d0dea078c108929d0a9e34ea94ec9db13be26ec4be830917822ddc5db8b570e3a11949c9503391aa1c9c3d886f504220adc69d86b711212d1639388d5106217c4983419d8e4e235441885fb191634d467c87e7033a2d1439388d52b0a322c67c8d35106217ec88b87e789564a7403d94e8833b1c9c46a8c8b2b0a445c39388d5106620c42f88c8b2b1a33e400a86f30dee1ecc81981e3033a1f9c9835005a00a4c3ca1b5635979e226c5f24f5b9eb62f2a77dcefb190558a661f8c490ec6310ab09cc3f103230623f3c7e705fe0edc87095b18ada595a3f3c2f30c9302fc0af886e833b1ec43c6872711aa20cc19288310be216d4ac28d352b1a33e43f393071082375c324819d0d9a194cad88bff179a30ec5b995e917cd56c6ad88beb1772305c7048b5eab6356c4987888114be25dca1f957eab8f2ef41e88beeaa0b53145e58f41266a3424a8254e98f664acaa3bcb61185a38a45f6546b976a226c5e554439872226c5f6543fa61e0c2269dd6b71a754e261c8885a9b3f19fc6cf53618b0605f2985c83111aa451c0aa53098dea200cb5b8210a53f1cd46924f31a18a22fc03c9234934b320c9ee887682e726944d5890f00a614d48e9415982b205cc0d64e89a33611c496b4dbb91ea0f44b5f8a5e96232efc32c8bbc847b4d1c05ed4e910be02f2074c9911a3626544bb8d991fa651aa05ec23d2c8653a445e85e1106e0d6c4658e8901d201241928d25119a224c94f918f1d4e20fc798903d08a212a423a805d00be02f458886530d2201dc172824b03c6210441e931d2976297c532897711fa36ec6d0830907b62f3a81ec5af0b56060c9844f31845e40f47988474a07b017402f80bd002a077a808d30b24693a2611e96430bc2349441b835b081a53a445e88cb119a224c94f901119d6333c23e865310824c74a1f8a5f14ca386c47e9385261e4d8481e8ba51d122eaa9c2cbe117b629245ee503da88650fc53288fd261e4d8481e8bf31d122fe26ddcdbb177d46160c19234a023030c11e96430bc2349441b835b081a0c94a7488cb119a22f4449929f107a210443e940720223b8e771943710f1404652f8a6512ee23f47dcd62928d636ee5ca8b57176a39e45d9487d98fa2ffc62c8bb1179a2f9c80291851b763ee2206c5e128ed08f6a7488cb119a22f494f85e10e7220ac397887d25b610340728fc714ce43142a38ad12b8e43ec3488e3f080208f4190440d8dfa232c46688bd112658d48b6918f1d4e116486280b70186018428f806b107a4c74808840d27114046a03897912ee32ec52f96130ca64a4423e86e1270a21e2206d4072e8e58a4b97855d144e288c4dc8d1b2c261034329869920224a42b1ac8bd0dfa232c46688930bc258d42d785ab0186194c41e931d280e584c52f8a6112ee39fcba393892c525cbeb978bf3174a5cdc5e0562997462fc4b9b8bbea7134e245fc8bab2c522f1ab97d72f1b955d1e5cd8be9176e5cde1e89628ae5f58ac3ad9627292a58a45fb572b80d6571ab31c621231d58d602f90a32c69103643b8879081a2fc432c8bee881b0f449c49495177a2edcb138bbf0cb21574a43840d252921f6a74887d2c6b217c8c7544396e62da45b38b6d16b24c3c744487d8e5e53a44158739218a510c43e963522da21b4a1c56358bc253a445e88cd0e7220ac39790c501d603b4b1a85ab11963a9c05d966321c25996a1c8060acc7147c237806b10825884348808b00f63b12b1ac451117e00fc03d808b1082100a43ec7390e5e4314a2180eb10fa4a44851805d0c9602f4753487d8bc21ce441f872f218a510c07694e910561bf446588cd117a224c94f86530d2201ec43e885f0b114d8e40d8b98a07b39e49b1487d81d6030c02480a1017a017402d847505ca006442081df048e078c41e903d280e58d4a8b887d16d1545e940940f244921f6a368c4f174e2f7443e8fa3209540f663e8bff18b230545b98bb10bae157419d8197207943162f090c4a9d31784b6e8fcd106a5bac397836706b651de8339443218b431466754438bc24c24985c079030622fc9485309a46a03bc2c480170c9611d294fc73511923f32833c58b259a026400b8ccf28ee16ba11cc0cf0b862a3a074d1791a0e3a4c04c80e920ce1a447b4854b04724a7a058c5f9016147a63b591e8a5f32504b9b52e3936a23b492951d18be25b4a86dd5e91799411e00c81b91f313ee65ff838b20963ee4afd8b729f1315ec2fc90db1a1d3cb646b8dcc832718a40c943cd8cc2034c4758913079a07ac160800b0292241a488c55d0a521a7c4a086290c4a33346ce81b504ea11343058905120e3d8c4d788eb09224094b97419b83363092346cc1d187e188c626462b8c56312462b8623184d12c6b268c070ba22d9224fc72f1065125e1ae90ef1f1602e42fc8b15106e08cc121831b0866125c091446b9a4212c463886550d1a11ac48c8893117a233463e8bf91222297c4a0849f25f2354e87780b910da438466ec4710b1d244682a884b17c11a36235868c8d271cbcb6a468dabf6303c1ae88371232441c37e8893117a31a49908c7d19ba276c7178cbb0786579c37244b186ba19542c8874508d620dc48c86fd102631ec45e84b1171a57ec8838c0f0b7e4c9a258c91108d62464449835d140220dc37e881318f61a4c25886db1032116461190ef0172)) (q (ReplayFast.packedGroup 6 0x24ac50a88fd21861ddc6648c4d17e62d9c5c38ed19fae2f6a3bbcb711722315c5fe8dd918250fd69a893771aed09ae3178351168a3e2455990e50e4e35242f08aa7157a3624b82802d19f23dac88a8f591da2331c1fa820d007a2abc05d884f1fc21ebc3bb84550eae06ec135828705f13b46ac288931a9216d41a885331aee08340618aaf01423b444938d1b11da21dc2cf91d98f1a3c32768d145228e189c5b88b911da22ff28a3cbf1170a3b445b2514596c62fbc5c18ed186823b427accf59190544566168c390c4e30aa872c62f06a22d147c48ab30e4e35242f08abd01e258f418f87b3041a00f425286f29f1318bc7bfc7272da92d16317835116893a365578099254518be393819d06ce34946c4862f0bc24c1a317c19d06ce36243938d250c5e17e4983462f833a0d9c6c4862f2bed363e4098bca8c5f1c9c67c802d033a58641b38d891d62224c0aa862f1d1a3dfc6c78bfd0c4e21345f74f7f96e2189c4268b629d1b30e4313884d1855363e3f786271d9e252e4268c4a8fdf320c99a821a8c5f1c9c67c802d033a58641b38d8902aa34942da87ef12963a34a37862f16e22ff499a95e88fdf1c9c69285b51d620d9c6c4961919f25bc402487ef1b1e320c61d8b731ee3561c5f34d8fad26363c7a0cbd51d9f53f44ae4d8fa4ee359e4ae8e1f1b5d1fbe4498b5b17fe2fb45e7865f019e26c452f897712820c447af81e308fa1fbc37c421ba9fa23d20cec621005a1c9c67c819d222a086c422970511823b0c945832506d23f342da848b1ace2fc45df8b65180e30b46c789df12fa36bc4238bd89b1f3b5c23e83d89acf2114416c62701bd1a1686688e489172dc45c88c5717fa2f2c6248c131872065c11c8041019e42b210dc621033a4454016872719f253142459085064a0da44168ecf16e22e445fe8bcb1906065c10d8d5b1d4e463c05080b301763d3c8bc8d67182641dc4e6904d0bae010434281071892249c68d8e528437320c0cb83d1266a30e46c785c3019e36b44c8892714be106c082897704360c3a767c621033a122c416908506d21c9c67c802d222a53143138ecf1e823dac6258bbd18562d8c5f795c729fa21ea7a0c621033a122c4168ecf210a0da43938cf9005a1624050884d10262d9c61785c31e7904de09b93ab00e2213435c4ecf8c420674245882d0c4e42141b487271ab63a9c8c780b301763d3c8bc9077139a5af406f8685909a1a14872482d8e4e4c2a245c72719f200b4310819d222a53142da85f90bc217d44168ecf1dfa05542fa85f90b6a15ec7a08bff179a2e4c6878b73182a3e245728197008204144938cad1b5e122c17f4f418c4e17842fc8f4116b62ed45bd8bed17de0ccc067865f109a36645e78a5f12ee3e727a0c6270bc217e45728f4117762ddc5ab8bbd0cbe364c4268bb29e8318c431985f50bc217e42da857b05d6025c93740ad8082065c49589771372041493284bd1fca3f4406384491ee1025e1e8895d0cbe297c5318a65125625dc4a08e6311fa406c7bf8b4116a62b0c5ae926523b241bc483892111d602b40698095012d3bf6a628b711722315c5fe8bcb19064cd461c8c131e82065c1978041019e363c77e4ecf833a17842fa85b50e4e33e40168621222a53147678019222e076c23e8451094a017c149858d0ae20284984878d02aa45145fe8bcb1906487c61c51458bf217840aa88210c4e45147b58ad4a28b16d42fc85e125393b3e7cc8b1903720a2c1498ecf222d20b60ce85f50bc21c9c8a2882d228e0bdc1488aaf16324e4e00c8f98a28f1c9c67c802d0c42067488a85b50bf217848a2882d05fa02848a381550c4e4e4c94e8f6aa72717842fc85b510422b5494ec84d2dc9455e5b9897317cd2b566258bbd16c62fbcae3832f15a9451e5b88bfd1796320c1979504a28b06742fa802d0e4e33e441982f3228e45148ad801908a2445a8a2d14500be5534ad15147833a18842c65145acae145cad196b705c144563938cf91b12451c46485f51d6e0edc179886521c2595c28b858c9d6f232443787811bae1dfc05d858d26ce455a56ac5b51d42312c6158b6317de2e0c56a8041114e363c0cb8efc833b1884016872719f24a749c9819d260e56a441f8d89228e2324420883d0d1a0c942da85eb139a3adc4378389076e595c2a791450c46312c5b18bef17ae2e0c6028fcf0e3a445293cc9b91fc945165f58bb916be30a45e9927918313ade80287591bae3adc0a08d3b25661e3440c8beb15222c9c56f956117722dfc6148bd318323084ae88ca90c4a058c53096ab1b7e0a042719144a727211441d862aa53b00b4ad75033833a4c1c8a385b5107e1c9cad4802d19f25574ad79033032e4e4cab08bb918524a7460c5393a726229cad25393a72650de40c8c3ea727065c40c8bc118ca4a7632c8e699cd2394a0ced679005a1c9c67c819d2d8e4bf4983883f1ed640cc94e8c2d261f2fc45df95e917b14a768198f6b25fa4c3cb0d929d2ab94c3e5ea8bd317662f9c5e78bd7114e188c72e529dabd22ee40cb95e9179a2ef44538e650c4639a2819d5ad16bd06760ce8369168b3624983419d805a18048a39306805b1c9c67c88d52b1a34d4ac28c8b106220cc2da85fb0be20c940ce8019222e11f48198b45108220fc802802d2c2656ac94e8c15179a339c5b9529da22e11f43348f231282) (ReplayFast.packedGroup 6 0x339473e4a978026004400797232d86277455389e10b6a20dc39c9029065a0b340f7930b13c62a5c9e28a20952f5b0cb9180110026003c01f9091152e33ac86785c314814c2e20396c32e4616d40098011001e009c8488121023e06240ab81ad152e28846d088a507a225dc4ca841aa1bf1ccc86f447ba6ee2784985847b0e025442985d37713c20044009800f2616006c9f9c6ff2a214c2e37e85b50022004c007803f004e42449f989ef08f233ac9f989ef0b6a0044009800f007e009c37e847926ee27844ee87051386136c2b790cf14824c2c2e189e2a7e74ddc4f087032a214dde0078b390022004c01f86fd0ded185e2c3861708ad4dd69bb8834a5c726e44a08e5f20de3292317c47d242514ae1b3809681374c1c62b92e317964dd431793f30e4e421404d852b0b114fce36e8b910b222ff45b8832f19060f4462b8b03156a31ec46f927d1f9a3fec4ca86fd18265c0c2eb855d0cc602b29bad34706ce4a7c9ba53ab891248545245377906e1cd446f462f98ae4b8c63694c518c6583c425862ea2f3162c6adc51d1d4d18be5c88705179607bcb30965b0ca625e49488cbb29d9026e62b92e30bc220dc5b88621298a320c5fe8bcb0c5e45e40238d5b0b16147423a8e931c5a194c2a7809b1e8d18be1b3823d17963bdc5fe8b71187218bc2da85f118ae4b8c4228c490caa57a44238be48c5f1c9c31751798e4e14ac1b3823c8c5f3b0c6f292e311aa315a295c52b01664d1a295c32516e22f2c295884525163b0c3d88c490b6a17842f886f30dea30e42458c5708fa078c1b186551e322eba295cbcb19062e441928b7101422d2c5818ab526ee18bc0168cf918ae53145fe92e3032e45e460985d70082041c493892b1a3614ac7298be5109a31229bbcbcb17220c945b8837311ae3f344188c390b6a17d42f880cf18264cd402081032282249c0f188ed0dee11f47af530b8bf257e2984d75b04a14b8e34b84ab987253142554cd38306334c078529d9bae02ec6e952319322346c43d93429b07201c6c192b29a7734ecb5b87b52bb1487e2d481832d3139b6b5c9699030616ba24ac76120fd11863118e331ff65934b8c87d11a061b742c88819181231945b38b870aba228c32c80411faa27d44f989f11372267468d8fe5097a1834230845b0a5e12544d7899f1cd9471e1b185331a8245be1068e8ca0670f0caf34123812e00f41a8903281c717841b490ab01723a8c08f8123119a038a8abc3691c7e07ec0bb96c4a297204c6245145a4621bda88acd1b195143d628e82ff27e6161432750e58d8e1b3c0ad81a8a143407c083506d8c86374c8b7886e9fc323642fd95e29faf2cbc4228b4e9f63197c32a8bcd108a2ef27c4c3310baa209a7bfcfb114c52c269718b088dbf0b34384855d0082065c35889f513ee255c4dc8e7f1c2212f436f90189ee31e5c3848efc9eb319a473d4efda38e1652751c5f9215648ec96b91af1bdb14743284d898be242826c1c57100be0b82691cefb108a58a2664c05b0ca1252e11c8b66812f362404b93068f5f09741bf4455871e5d52135cc830cb2312204bcd89005a055404b8abd0e4e42142f08d892e0a00b467c826b1ed64cd4302926f0cbe2ffc5e68b7312963dc2135c097210a178455e87271066224c2da8d892e0a00f40168cf908aa12ac135933c895712ac5b8426b8e4e33e4016803d2e0a362484285b51066224c55e85e1012e11543d786ab04d6297c5a2c9410fdf204c2cd8b67019e2f02135cd991b5a09ac42695c684d75bcc729826a8f5f1c9c67c89f11a36204ca5b445598762fb45dd9477013737bc47a40979efe3624016815510421c9c1758cf9005a00f484297051b1220cc4498abd154e178404d80971ed616d43d78c2f17da2e0480e8c0328ee0d0402081970e3a11523d7c72719f23624b7988210e4e0bac67c802d007a4214b828d891066224c55e8aa70bc2026c04b8f6b0b6a1ebc3f786ab032e5a4a3f7c9f513e224ac4a08d1b10f60f0c2998d77041a030c5578abb014245123d7cb931a462dcc60a8341032e1dde02086ab08ab27d44958ca10287552408340978b6a025c62c8bff179a320c61d865d16e5025e0aa8f6b0af616d456a809717da2eeca3b8def1ca5025e7b596f315ca122c22a89410b2e11f43bb8a5d14c62674731860d0c1e1aac35384ff0286065c04b8b568eef360cb08445593ea297c355895d04d7065c5ab421197e22efc5b28daf17b1026e8428abd0e4e20cc4498d892e0a00b467c826b01361e343d987b50422006422a801289572ff43f78bca88ab2acc2f08aa70b6a2abc0508581109a0fd48028f3d02aa115443c8a5f1256204c3bb4211954e178455985b52d523e64106904705fa2134b888efc81372acc2f08aa701361bd4379914b1bda12ac17c807905fa213487a85810c3d026e2f080190de61bd422884a504220374559950d0b02213404d861e84232acc2f0807704220fd42c0950c84d742142f08aa70e4e09acb85969d2e0d09ae8428abd0e4e3624b82802d19f21ebc135445597fe2f348ab8c3a84d71e34553907709be5434050884d08a900f6016872719f218843178d4906a25c146c48b45157a2a9c2f08f891566439403c826b109a21241fa84df007a1e3422a8ea320d911569a785e10b6a332201ec6f50de6083422a803c99934ff452f8a5d14ca))) (q (q (ReplayFast.packedGroup 6 0xfe008800f0026424459c803f02cd11ee096818b079219ac0669763122900fe008800f002604dc00d89a313c211e45208463146e0b3400e90cf11860cb401f80cf13c62464816847b1d6a452223dc1ef0022003c009813700361c2c4bc8d7308f6088a01fc9a313c207bc2318a37065a00440078013026e006c385830d12f232ec658803e9347118c51b8011001e004c09b84791482007486788c30242268c19696e7205a5a547c089e313de01048a489a9819e36bcaf4897b0ca624bc95c92469347004c008800f13ba2ce4848930a8ffb2aec3348fa688c70044007801326ee277201cc5f12d8500be23c8a410022004c007801d219e17c42fd89ef026e006c09089e126ae3d64598401d802600440078d37005e27bc008800f002604dc00d8a21007227843cb800f0022004c09b802f13de00e44f0801b27e6007201cc72d2d51007623c8a411442197c43b8a5f1c3611e452096070cbe00440078013024200e400e9091167221dc80b8a5f1282166c3718cc102cf28d46728a30805f11e45208011001e004c09b801b005e2784384816714421e5ca4f41678022003c0098137003600bc4f0847914822114598925313b632ec720803f908627ea017c011001e004c2598479005e332c4e1402f8022003c0098137003600fc4ee87150aba11e45208121007200740178b390ffa059c51088451bd22cc44fd86550eb61b5c51b88471352118c4f289f5144e250c3578fbf0fb612547c9818d1b01118e4228b3108f22904008800f002642444a0881b047240b470a8a3482cf1ff40208011001e004c09b801b13ba1c542ae84791482048401c801d005e197c51589a302ce3f942318ddd14c2298c73f8e6323a61f8c0a586af058641420b3c65f0e2a15744da89bb1372346c4fb8a2710fe052c8e98fe30fc61f6c4828166934746d44da8e5e8ffb0044009800f2d2e28e44f180110026003c10b8a3108f2004c008800f004e4244b1e913688f70734a884479aa22004c007801121be454209bc0130022003c09b90df225904de0088013001e00fc0138f4f13de055c867873308f628dc54b917b148211e42fa928b09b228843fe89a32df639f442481369cfb004c008800f004e42442c291231d9e278a3fec0130022003c23c8f4f13de009c01f89dd02ae433c23d8a372516288452087fd152e45ec7298a5f128208e473e89e288f32a5c8bd8a410022004c007803f004e3d3c4f7815708f628dc8678121147211e42ff89e322a628844228b310c4619548a78e5c88f30044009800f007e009c7a789ef0e6611e23fecf4f13de1ccc0088013001e00fc0138b39222e44b452090eb13c617fc78a90350ffa136a896cf4f13de1ccc0088013001e00fc01385eb08f1445e0088013001e00fc0138f4f13de055c867873308f628dc54b917b024217d494590df09b62884520854f07a2229c32f95fb23c6278a7a7d511152e45ec007801100265b0c86f8a411e9e278c87590292dae2784393803f16721bda875d0eb144211ec51b8a9722f604840098011001e445c519883f166219a4af488411351445e39a90eb14425b0c23d8a37152e45ec76790cf11aa17c441c8367236d3d3eb6185f9222e23248268f4f0e6a56027a7c00f0022004cb6185f91e9e2a5c0139137236d445e007801100265b0c2fc8f4f152e009caef8e7da26e39f2875c0130022003c69bd2e9229911ee46b847b21d633e469b8a411f9a20ec9804d3788f643ac67c902d0022004c0078d3713de4a2cab64d3788f643ac54b917b24ae278459c80130022003c0138d372052235cb6b89e306de20ca875cb390026004400780271a6e40a454b917b08f6495c4f081ef108a2cc409086fd0e6627bc88b8a4109121b948758a0f019e25144f192532362433a88bc47b00260044007883b21be4c1a23dcb390026004400780271a6e11ec816898f25d534de39a8d3688f7288423d9029152e45ec46b80130022003c86f8f851482278c79689ef222e433c2f88de52dae278288bcf2d13de235c7c289e3001e004400990df148240a454b917b024200fc32f913f13c21c9c88b4f2d8bea3cb286fc5e11e9d2a5e8488b3919ca5a1a23dc011002655ba0abc5fb21bd04860098011001e5c8c9e289e302420d74b104121a78a278c54b93a9001e004400985b52e46055c0908a21118224645184157a78a278c54b93a9001e004400985b52e463d3c52080272baa46c44f785bf219d0486007801100265c8c9e289e3225a4f144f18a9727525c8cb61847b0b6a004c008800f004e42448428121023e02e4a198157146606b4ac7883d2d054f1654b93a9001e004400985b52e463d3c520803f004e171c2e189ef21be433a54bc00f0022004c2da97231e9e290454b89ef278a4fc42df85c7219e278c465904d28675b0c2da80130022003c0139091023e02e48db53f1a78a5c8c2da8834a78b5c8c54b89ef001e004400985b51e9e29042e389e3225b0da45184a978fa25c8c2da80110026003c01f8027152e44b441596472da64fc2896c0130022003c896883b0b6a5b0cb91883f1f022784b6e90290026004400789dd1062424401f8ceb1482288434a8797278a433c2e189e31f0a5594a198a36a78b190ca0d8586952f004c008800f13ba2a5c51b9377aed24fc254bc0130022003cb9189dd21222ce454b930b946a) (ReplayFast.packedGroup 6 0x26402b8c0883a71cbc2c885f110764d5c39a86fd0b6a35dc1e1883d05c6501c920888114be250470d95092a1d02662c8877b0e5e4d5c39a86fd10820d9c960853319ca07641e180c303023b2c20180f1107a01ec04c869505f6074c886854f19fa41c4920c6692c2541c6637954f20e133f62c892d10b36501c67e40578e5e1cd44148591108216d46038c0f181630145db8c150bfa19a43cb877b2cde51f402b87fd03c6030c672477b86ce0ec48c682f9047e08cc21e877b19c948768b08c12a41f1e5c8ac51f9981e22ec5f451e794521a9a8f1c8bb0aba05b24d2c9a518d946e66378bff179a2e4c75a8be6a36f0d448d08077030255523dfd4f1035509a646d950283a7108c956401b83a6006ca1e420b801e082c13487bf057946c610582b50de9466e253918b8b5619ec8bd4c9b88ea326c038426380be098c8cd8386a2f716bc90f85aa8b8b171461b8b6f0b8e30428b5c00f22a319fc2d681750d911e262c4924b0f11191605d86450b111f2e15a91810f9615242d5514f96e61e445b5514d8526076a8a4d6b92d3144fe5b98b630ffa2d82897c659183544b660386591829448e6328c4d0cb230fa88bc02515413e3e6408c370ffa311a756c6f52d361f2a752cb73066e2f323bdc0991d5914560c28ea485a701cc21482958e5e43aa039c35f2122147c28a851b0a425194039877f10761dec1d882f921da0754038973f08ae161c02484a5252e433c14a8205001e3e3c16990eb919a352a7c7c8d3034247e421f42958b6a11f41af83b105f243b4397823f0c06210441f88d3087a0f0c9a1926d052a3e3c623889d18893e3e33485971282297c44096b1101a3e3c3aac79118f10a5678289550493203461f4073a122147c290946506be01cc10081d5037e09243c18755241e4d02124c72b05be0922039c0732122147c28a80712e7e0a5405c82f700924d041af872f2b2e352a867d2bb256101ce1af82fb05f202cc0ea8071219e1cbc9a0407180e201ca867c35f05f2075417d80b321da424428f85210a2a5cfc22b8587009211f425292970b6a081400790cf0f06210c9a08d4b0be25b54449884b10923dac9a7927721d62d945df8bd92bea3d7a875c5971282297c43d941d21bf204c3f78bc12b262f6a867c35f012e536c301509186be3d841d7966480eb28ec68d8e0d268501ce03a8073001d3c166408b6f188e2f245f18c370cd23c1468f429586be0bec1f882950a3e1632846c7350bf246a40249309049d1ed63da87b3001d41463348c48a09b270c5b385bd185d40d65ee8bf5178636bc5b4502d918a3452814c83b268d405e5b3871716a53e9e626871717093de6631871717213d3e1a88363138507ee1a781fa915722ac41d94be9e1f161c2c484711e0f02ec0304eed9a0e3a4c394918b243d231e463867d112139f676384749bd312b445f80172599377684690d29b17379c55d4d81817234de2f9908e99972a4c67d8aba92ab19a44aa8a92998346bc96b851d248100e67da8cbd00712ce65ff884517dd2cc61fc83fb2e8a003a344c6890d0e003a54bce1f1dc50a9643b82a510f529061b58d8a8b8317043554a3591962f345e1883f17822ef441e8eb1178a2ddc3828a350e6655fc5dc85f10c86423c41a8a3985e63ada51bc669297928d64188d350b6a17ec5dd8a3309122eda519c669264928c65e69159177528ae1b18a2191b220e24fdcbc717821bfc5e149ef8bce5b4a4f1c3fb001d278640d8c3e93bb573c61149c3985e2fccaf58bda93470d8c697498f8a3e161a48ac35105f51ac68e18563a4fa2d9a23cc5c31cb9102e60c8c2317723c1c3cb87fc85cb2da46348c4f1c06302a147c5e109421cb474982839ed2591a0b6c1970bae1ac209bcc090eb63032090cf0f18390306020856280730cd40f78d38805f1e3cb484027851e0b9200ec6691ef2165c22684e880370a0c125400f801e5c8a009c8b50815004616f87371dd9003e09080130022003c09b801b08f2290400e802f13c200e451088a3114a225c3cb90cf146e28cc0138fe113de1c242ca8a0f128a47840b640278022004c00781370036007401c8a21112e28cc45190cf114a28dc41e802f112611e452081212052009c51a90c11a164d5c2fd91b92cf9009e008800f002604dc00d802f13c21c2c00e80391442225c51988a3219e229451b883d13f6263c81684791482009c1818fb503de0ca48d88a11225e278a01cd687003a00440078013026e006c0608039146d030600e8011001e004c09b801b131e413445790cf250e45aa017c01d00260044007802f1442030451b96e7205a263ca5692872d8503060178a210022004c007801d026e006c01cc8b1229900be0088013001e007409b801b114a225c51b976b14650076008800f002604dc00d9091003a433c2318a3700722884b73902d2c7a45ec1e892e91466232c4ee802f2e3240a48e1883d13f500be0098011001e277400e90cf25d228cc46590912dce40b4b1e917b007228842318a37026e006c4f0802f0f2e479c0b389c2807f07bc6df4039803a433c01c801d219e230c23180130022003c01f89c3018240b40b3c367106903060098011001e009c84882eb02ce278c1b896eb0181059e0098011001e28dc23c8a41026e006c19d883510620d6c37e87390e5e211c421917b13de278490e924513f5)) (q (ReplayFast.packedGroup 6 0x30a43c8800715222c9c56f9307183a19e409088cd10820d8c14a8d4b1bbe2f4c9418b7f0dfa16d46008099183620fc2fe8c1916be19a4020816b1102297c52e89b9128228546d886710b3619cc66680c904be0974652416b8786471ca1340998f8e393c5924093984a4ae461087d1081630a43c88007260e19e409088cd1082447471982951ff62f4c60d8b7f180218fc68188a3164a3b645118bb91a363cd48e34007984a05ac003877b053a306c60f809916fe024c611870b26ae306495c8c2111461964940823b038a17ac33c81d31b0d071695c8c1f01262774610809916fe308c14e8c1b11461c2c9ab8c190cb237dc5308e7f28164a0411d8c1703a64ae461088a30cb237dc52f8e1b29b2581c52e8a152312298c731894115222c9c56f8d0b2aca16d45af87fd032619cc064879a800f30940b5829d1836024c9ab8c19257230040038c23183e308444988cd118a309c6148ec10cb2288c68d9496800f309460f9357183202640498c23257227740b5829d183618fc003873f1065028e19e810502060634051400798022dfc38592b918422a4456f832506de0d8c1ab8b5f2c9a3abc5ce8bb90476010487393a5090628245078a11142a33fc2e9897d2312089c1868f27038a031c003429d8cf223641b1829d0bf620d214ec40b18524d5c60c911d182e19a40498c23183e4ae46108c011fce524c5af416b984a024c611809916fe307c95c8c2117d60a745dc93a5142225f40b58eb51af90a76612809916fe024c6118beb059a307c38592b913ba4d5c610829d12224afc6e29301184e18ac1a8875d28ea1e145138bd31c360fdc0f18cb09b8b309441d829c9223024c6118099118624444588c270cf25614aa5873e9223230c60f809916fe024c611870b257230846e2802f144e386c48881669b8b024c61192b902410a7604c8b7f0126308c5f582cd183e1c2c95c89dd184230a4452829d144e297ca3a8b51090e309a14ec09318462fac61488a501322dfc1668c1f0e164ae44ee9357183230845488adf1c364b9c14e81670b6a244460d86591bee521c5308a6314ca1d8473f8e6311fa37148938b5f2aca30026e2c659114a065cb1281932c8249f2488c5fb0bce4412243c84117a50a760e9809381262324983416b96fe2ee411d95f282cf361c33c4093812602645bf8c1f2572308441a8831064a1bf4983867910760d44420836318522ee411d8bd31f6a32f4a1f409381324d5c60c8c1f2572308448885ed0bce306c0b59307107630a432c809319762984780829d2ac20d5c33c956b165206e495140939222179c60d9357183205ac983883b1852196404c8b7f02ce30042f68b5f0082307c38885b5257230845488b271bd63714243848303c60a7452f8a65125623f47408beb2ac20d040cb8105020e030c0498ce51f8621045ce8fed17a53a069838d1506ae19e4ab5918d07624b1c953886f0f7e1fcc222429da57254dc6148881078614cc33c416b81322dfc60f816718021c4495c8c21177205ac7da877a82d702645bf89110bda2d7c5dc8333183e08ec0b38c010082179c60d87110b6a1f4456f8a0f142233fc2e9897d246608a41138cb5061a0a7413b816b026a0f146d08d7d97a6211c6144911a57230849ab8c190b6a305c04c8b7f183e059c6008711091228cc3bdcc29081720ec983416781324d5c60c8c1f0bf617fc2f587331836569c5af8d7d16fd0266983867901321cd44648c8a81331dec33c8367183a4c1c60f93572572308c0e981210dfe20ec614809902ce16d44888ef30bfe102c60b41678cf2074c0b34099984622944518beb1836377c2fd80990bce305a3bdd3070ef620ec6144e51a3c6065c30386ae8ef719e4983965103a63c446c39585183e307461186ff2572048448888a511462fac60d96750bce1dea488cc012572307c4ee8c2326ae306461092ad182e179c60d97490cb23a02162ce4f1bed074e60f8c1d18461bfc95c812113ba4c1c4208bd326ae30646108a91164e2b7c44988bd119a232c0e98c2917d63fe460d9517290e0f2c7288a5f14ba0b149ef899d142a33344888d78a64b230c418530b91b2352a984c65f01862cf26bec23b17720ccc5dc8b5f182e35f46f38238a5d71954af452e998522fac5e983cb2d8e2d7c93e8b7f06ce132c77995b89ca339445a852d1a24e393c5a852cd8e5e590a87ed0fd23c54b060e08ca0a57320f498352ad8b2a38748ac5257a4f227d2925c5d71fc9491646a88d918fa476c5ff5241906e20d439988de8cbb22cc2e1865c8157041408380930155442e46593c68f331bfc3cc94d30fb5117e473845f120941c665e8e2682c3061400740b7816e05842c44faba4aa463a720c36f1a5d33f63e8869717fe4fe4893487d80f201ec20148299f56494a37cc73919fa30a42fa883710522ec467e8c29251e2f3439c85f5106223345ff83271192224c05e8c3b0df20dc45b980cf108221f267ec57b27ee20a6ad296f118511be6465910a8997025cb63873925564ac410391cf030207642018a7f0576132c37c46c5aabe319462f8fad1811074e46588bd1836196461440578e5e1cd402b883d013317f42da809918be302462d8b6718ba2f042448e41019e29aa04cc5f126ae17f441d88190b2230a492086c480af17c49ab85fd0d2e20a41b385b5060620ec0e991cf0466) (ReplayFast.packedGroup 6 0x20f414e881902ca2fcc05f8c090cf24c1c4208bdb01521f4462e840b18ca5ac445294150ef6299447e82571196313404996c716ce1ac42e78b8706ce3bcc26581f284af02a414e881902ca2fcc2058c65114a02fc6048679260e1f4412b954b0bf64424b0a83672bc1095e14e8819081631940b280bf181219e4983884101261cb4b638f811ff656142da81f3a61a270a049c29d1032313405487d108165ac4983884117b631740b28bf318ca1dec52e8a150476267452f8e1b14ca50544528b3715de2a8462d9357187e448c346918912be250c6bc860f11ca139427180930e9e04b47c3890f0faa07cc15341679efa270a0b2c29d10324c1c41e840b18ca0a7440c8679260e02fc604816718b6233442080a918ba3c448758ddf0dfa17ec2f58c4d2c36228c54894a90186554a05fc29d103219e4983884117b602a43e884b308b6586c2dc81651126095c5f983630762102c63288a326ae313461f866921d6377ca49805716ce2e1c39f8c25178246348e382f907d24a84222915f0d7e02fc43780152299095e0b2930701520a7440c88a50c7d059614e881902ca102c6324165853a20640b29357187d04ce1c0837f012a04cc49b893911d6095c4784165853a2064983884102ca5054054845b2c3616e471a84b30c0a19a47ac8a9318b6297c52e8a6314ca25044ce8a151cc641bc14a8c4d0d1a44a214ac8fd053a206433c9307108250545f98bdb01521f444659719170e340c9c68295071229ec20a8bc10682442c5b34295a60e232c14e881910822f6c59b8aef154202a43e8883d18ba3fdc8c4823b290e1d6443786210c1e35e409681291f0e599c0f282a682cb0a7422d961b0b72206433c930710822f6c05487d106c60ec44669357187e19a47ac8c5b052a377c5c381650bfa20f45b38ff7184a1ff45e080c3238e339417c83e9041a4a848a684450d7e21ba0b2c29d10322e1c98384070152586c2dc8e3509662bbc626860101ee0594230c83d18b9116e2598679260e02a43e8829d1032102c632845b223a233462688a30d8a11846e2445b853a20642058c650b2219e4983884101521f4440e8bf3282a22942e58c4d1aae232c4f78d87106a38cc37e8bc1064a0d9c5b38b87271a116c41f8c3f0cde19b40e8883d05a9074602088a5166e2bbc52f8a6512ae25dc47e869d0452499453b81d103d6252222dc29d103219e498385cb189a232c7198b670b22355c41a8367170e01041928d87178227bc37e80a9081631945f988a5108250545ed8b3715de2a8440e90551c42297c52e8a6503d6079c4ab897711fa1a746d480cb14ee074406180c7128e376c41e890f11c630fc62e84e308b611fc48e45cb81520a7440c840b18ca2fcc452930710822f6c2ae85cb1a52371641f8c3e9afb3dfc82a4d299a8a19643118f7e8d8b1a5c9ab91230d1a1b12658cb9f1ede197c4228bb0984b033c19989d51bce3e72548ce310f8d29ae70e8e2682cb157439185b90f8e297c5308a63128239fc731859b1f261abc0a5816493bb179c99240b5816a40aa141c2830b55262e39192d092bf188c32c931712be1832324c2f70c9112fe25f8be8922322ec72e480f96f22dec5c186552e9d1fce2448a6a8ef722945a840a9853a20640548c5e8c13297c225c92b020d059e1b1928282bf4fec5fc91c120a902a614e8819101e31849838679107e23243048c4d01521ccc755961b1efa057c7898b6682bf16dc40c880f18c22324ac28bc110822f6c41f8c3f01ee08e48268f4f1282564441e809714be31949a28e1281530a7440c8679260e203c630883f0c121a346268841119230242e581671d6202a441d85ed18ca448c5b3844b19f20d8c1d8857d10de0bec17c815f254e193c00a805f03b515f61d88dd70fe659dc17d444b97e65054453965481530a7440c880f18c24c1c46486791d622e1c0b38609189a30242e5883f0d1a21045ed8c3f166e2bbc550881d2c3618047be80f706d225c404b86fd18b6542c73a848913ae276c694899d1976183c30689430dca04b4097853103da243c7e1891f089602a42be4167853a20643048c4d260e19e44078c611192059c4648de518b62f044208bdb107e30fc7588ddf17e6541c4bb8a5f1ca618fe41d8c648c130a7440c93070cf2203c630884117b620fc61f88c90d2e00b462d883b107a3ac46329345224230246808a37185e355c0b394c7197644744bc950687ef11f4a89429d990a001a0e2c905206e242c4c583a1070204b40e2423b8ec2096c3a741c591ca242c7c8890f131609741d0837e81274624370860f0c1a35e4096812f0a5e1394049416b919e3b2cb2b886f0ada4382049c74f0ec21e6a003d3070cf230940038093184620ec09141218c12478a049c77b01262fac0038c25257230843c888a502d6298473f81c50e5e30740908ee716fd0716983816b14ca23f45308e7f14be25dc0498beb114a309495c8c210f2221c400381c513de306c60e8679024221049748c010c7e1c543ed41d38e46449a0e2c679182e4c1c0b58a6511fa298c7318a611cfe297c4bb809317d6229461292b918421e44438800715222c9c56f8841038a232c60d865f25d230047d4863f1c6a052c357818f1e5215620e2c9712b0a2d7c5a08bb882d7024c5f588a5257230843c88b512cf22f4a049c093182e309495c8c210816)))) (q (q (q (ReplayFast.packedGroup 6 0xe24050844b090e30ecad08e9e88972e245b48bf5189e31bc02083411f9e065c2258994890f12248748dfe833b010c788883f01ce1ccc39387350dfa23246058c0117d23e2cb7c83511b0e2acc2f8883b107a1a346038f6b182a30340f188a72501042e5c186691725010e4af848701ce1cd4399804b0216067489b8042890f257c407810b1e22039c3998735119230746008b7f17722fac2438c171c661fda243c4892a26121a4afc10b012623247c2480f82163c4407387271192307c7c28f1101ce1c9c60f873318b6042c39a804b033a44dca45419d9cca042e788883f01ce1ccc393819d0216302c5e18c1f16d2103441d8bf518de203c618895f0b8e3822407c10b01ce1c9c464819d1e22307c41e8c67107631bc2068bf5178621045ee883f18821cd45c48b6906661ccc6058c5b0bc220d451c8c4f0cb2175c72988a7032e297c52e8a6114c603a44bb899d0502398cbb980cb12863722085c19d108220fc07387330e4e1cd437e8093107620f4206900502162ed45db8a3516ae2f345e28bbf16221e84453919127be32cc23e85e11b3d042e0ce8093081a039c393883b107a210439987350dfa042c0a88b7d182a5674606410b833a024c41d8841081a401407387270e661cd437e810b2dc232cc572848919ce2d4ca898b58881b2324073873306c60ec466c8ad51bbd042e073872711920674049883d1076210441f87330e6a1bf42f0880f106a367c8028325147211f408591b92cba32d4582419d9e52039c393948b01263ca4b1680e71e521cd448880e70e663ca40ce80e70e661c9c2068f4f16aa3dbeb6b8b9e9e9f206c794cf1101ce1ccc3938735170e302462d8c1d17822d9c20696d7185d3c462bd809295eb0c7418d8f1115e93c4e07882b91e23005410943b38d7e0eca75ec6471a653ade75e800e8c9f44bc60c405b80be016c32794ea8c9346342be86491d7d3abe3218dd320da482485f4de99bd2428c03d85490a76017c3bf949a9d3f30c49408c329ccb232471980429b933efc0448b3a9473039c39986431472374a582cb7b1716229c9ef410b92f225dc65d8a5f24262c140858b831ca62dea6cfc5ab0b5e40f40c192350b1532ce5f68bbb170230c45ea8eb512f232ec713883b107a54f256ac5811d6d203e4648f8501ce1ccc39385e11d2a1032021c0e70e4e1cd437e883b101e2e945c38bc117e6316c632804308c1203e0738727291620ec407881b01ce1cd45d88b75172a2e641e8962f1969203e073872710761cd437e89791976206c5d8949d107a480a1e6c9e11741067640d8b9a81cf232441d883f108220cc41883250b6a024c2f085f10bf23dac0738d6d23523ac44e18d9f2c5a3dac80289c3033a206c6e4419d94be29944bb88fd1f722a4497a40e7907e20ec4648831012617842f88f6b0bf217d42da8833064a20f4420882119660d441b189c315aa0f3461d95a117da2eec8aa88f5033a298c73180e6879b0f349878b64879b37141e6880e9b8b2f9c5b990db17fd0f3680283cd176a2d5c5db8bb3032e229c7328e2f14c62f0c731819d0d550f361e68bcf16b2394c67d8238879b309453a8ac316162d745ad871d2b96394c52f8a6314ca255c4bb89411cc623f418592650ce241bc7df83cc95ab3dac56a8c3c996720fc41d88c91062024c2f085f11ed617e42da8833108232cc1ab8d9f1b8a206c5c38bdb185e2f046128b669b8b2dd45cf8b95172e30945aa4d9f90764c72659c8c91062024c2fc85f10bea17842da8833108220fc41d8cb31d3e3192659c373060632cc5d294151b3e3e8c6e24cb39ed6206c5ba8b13159629f45d08b9f17462e5c5cc959f16aa2e6ca70842900821c7452f8a5d14c60b0416389b9128226747318e5f0ce6250c7df8cb29d3f20ec98d4e8187b632da72ecbc517be2e2c6128b6a9c6301e403b87ce9c272fbc1e58bd69b8b31346178dc517e537264388ba1173e567c5494dc5914e36b26cfcc4d17b62adc73c8bf2813f027c0384d578be2024a694c5f501252a46b5a881b173e2e646d78b5481cf5684a3b403b81ce00ea53bcbc517ee31447298c4294e30f6c0a9495f986219a46204949a17230fa4a3cb7510362e1a49cc6692bd124de2f5872d0942416c2a5917a923b22948e1455388aa328a0e8c5af0e86340c6048d3d123a318c465883518ca317c23e8d9f0b5a194c0e88dd30c8648242c392e52145074660494c103a2361c74f41d196ce2fcc1a08041059a2f041b994b707a20bac52f8977137212f4065855303a124765b38bf30682010462f8c65123a024c5f98341059a333c329884b17b650541c894d7082924766328bf318be0b3462e96b128ea205c5138a23174a255c68d8229102a078c60e8ce5199e194ca5b415ba48e01740ad91f29223206c5ba48fb80ee587a3eac31d1b1a05d43df46c597161d8c5c343b39d960ecc8fd46b194e24682346c53322e2339233cc66920a918fe6078c0d28fa450a304cec50806172e36480790ae5087e0cb84291a8a087c304450b8c8653221bdc2cd032e1e3c01787d7144a28bc50a88fd0e9e0dec93e445ba28a1bca214c3cb1a8a3e8c83e440b91f6478a14ec197065e43f214ac6551221095e8928a2903a507ce1e2897912ee39fc4ca8dc91af61d7cbab41658d56142c3534093812610a205fc3b10153234c4374093a60e) (ReplayFast.packedGroup 6 0x31045c48b6917ea313c1668428a1bf171caf450db8cb2310285fcb850cb22e0a84dcb650cb22d8a846d24516e5420e6418be5179630e45c88c2516e1416e222905b087d2446636965b1c3e24423fbc7f717a12b36566808b00e141b63cb8c571872304c90a95dc9e17424c1618f0a88d7164434b865508d64cba82dc2ad25413ee62378456816302c40494bb9917a59ca235c845188902c6a2785f90172162c7dc846b209a02c45dc4c9ba15601825dcc0b906d217e458a90ed17720764038846f016e0182058c5f9002a005c05891af0a3a326a826c04b226e3ec67d88e32a07b02e48c9446b88d63ee42fc835d106e3e2c62f873f1a42232c24b9578a05703948624e899d1243b27dcd33b18f6513c2ff8fb91aa64bea7dcc5ff123111ae235902b11963482235d36918a6024c5d596c71f7230d4732923b0096311462f846b226d40ae62f902b06d255e2815d0090125407e2868092a01317e441a4fed8bf2024a7dccfb9126f1cb449b4fb98bda513c48c91970096024c7d8c3690bda46bc07186c38d8638f27d5c621203d3ea61ae85ed1f8a327c7d58acd1f513eae2f68c9f09523f140c296229f534a5c2d48ede9f2f02f47454f9384a21cfa7bfcf2911aa1cfa7a7c0b922053d2e2fa92408c3b1b744229345107e18749c34eaf9d5e313a794c0930be2094466fc73519bd3abe8048c5892c71cd41b690f911ae0b7c2fa908d00f6201a30ec845040a20fc27845778bc25964273906689e34e64277c8132689139e2f0929e84a30814049883f108a4e2c3c18eaf04a21bf439c806b2aae0554690934706ce4d3ca03921d1b96288c68d84f1213649dc329918f29e600221facf0109ce37aa1ddd38b0776501c90e8efd1e3a31a2128c83f2e2a20fc1289346877731dc1dd8c7c84a320fc10280931e52094499f83f5107256142fc85f50aed0fd6128933f108a20fc0498f291d161e0c10288df1a4a5bc491d85771b9e076417d909124aa160c059807109de5a349a883f51e9637ec9dc457780921e0c89981d924aa3d3ca32858d12c601c403084ef2d1a3d2c2bb884d0c3a187a7a7c58305f53ca604985f1106d3abe422889327364c442f8955706da01ac41c4251907e4d1c0498251107e1e0caab806b0be23492128c83f04a24d1a745c5e11f9a10de41b836d11bd094621b883f108a08140aa87830126094493b881318be319462d8f712de23022278c65f292d10de41f8845273608143c1938b0126320c63a8c6318f631b437f843703824d1c1b3825126524cd439c92812106521a21bc83f040a21143c180930af6181421b8251268d139e329847d252110de63d8c6318da1bfc63a8c8302aa4e2c994927709661f1c52f8a5d1406386c50a86db29b2139a128c367108a1784692937500d60eb47d54205812620fc422872f1cca3abc2da85e10bea17c402493710a56322c1b391ed27161e0c9cd88df040a10b421b825109e20e8c9a78e8b18ea318c63d8c5718262f2c5f287910aba1c5476c4e8b90263134617930d21bd13c674581d900e20bec92a80bb0b06018427885772d1910de42284371d5a08b417c442d9ad610b495841a3a726068a541c72f06b62a0a225c44b16ae2e5419d8bb49d7f2efc7d88bba9d5f20fc74fd197268d39962fc8371220d24de49b8df295072a0c6b5828b03bd37a6222843d02ee45926e4cbff18b22e4c7cb8c1499cf2f7c5ec8be1179e2de45e887912286393c0e94cb3a28650aa64cc35b220d2ee61b38c98960b129c37943bb982a57f463742f782ba0a4417b83ba95ab0dc424f4ab38d5e39544ea4a079176281a51cc7972d3d28d636e8b9916ea2ec480a803f87a200fa4afc81718ad2446a3f8c6c91932ea45cc8bab123a2e92358c6b102ee491a407c80f16b65bf45aa480f901e0cf419d8b7a901f2e641a08b748d63491c0ad81a88c9f5724613464998f62ff45b88c5723c6304a2becc4d18a21d6c629444bab12560c5cc440d8cb23c020cec4e324d1039e61a8b61185a1b5c5c0405b907a31c44518c508087039c393805b291a20fc02188c9033a342c04985e10be220ec7b580e7107a3e1402d87332df21c9c37e83b310362d9c617934523210ece5aa8b9f2a76464202dc043033a0d5c4648d0b107e039c39a918d081a0ec42be886f1b9e0ecc02d8b1919ca48a40878648833b010c788883f01ce1ccc39387350dfa23240ce85911076400c225884106a2361cab585b50bc2179c6878ebf18022dfc5f58bd316be306cab0864f03820f2c0208341032e4e3c43d444b81ce1cccb7c80e70e4e523442088c900860674801883b1e22039c39987270e6a3bd42f0883520ce0c9486280c301d603b441e8de925223abc358865308951ac662e8ba517b62d9c5f98c4d18ca0e2c1e588a72b31112e48886b108951fde5ac85d717b11ac6b7b85d72ac5112e98d8835064a5bdc020956310362e64acf94e1032e297c4958104833b21040ce844b17b6550c46480431e222f4c7c58b5901ce1c9c5ee8bd5107e1bf46c385f1107620f47b58be729324642225c093033a20fc22583cd033a112c0738727291a20ec0738727033a112c93a88c900863e2c37e931d0cd220f4b7b9191268a206ca9d468d90362d52225c8c900863e2c41f80e70e4e1cd437e83511b0e2acc2da85f1107620f43468f6b03c61ac40dc8dcf05fa)) (q (ReplayFast.packedGroup 6 0x48845d98fa917aa16fc8da4e6197b2198c2ae84b3114621c43e884630e5e39947cb8b590fee2f540cb91b51cc119963329600a3471c542ae8cd125061f943cf890f23d143762fe89189f5b188c32c8fac85cf099414b81bf05560b9a6e1c1891c7d00fe3cb88a5007d1a0e2fc868292df3c0452f89411c36167c4b78dc29d8b189c5ee4e559caa494a72dc8c12351118e2318bdb1c8320ecb3d4cd5820a041c06180a1218a162a5eec6551cb6494a529c8b31176294a57ec83b17c929be66a8bda94cf2bf47628af493d70d6c9ba446397b63354a428be508c6271641f8bd689b33d045ac446397ba52145f28be717c21e5c5ed86ff08c616d47208bd90cb213644518877119a342c41e8a5f14c22f7c70d8e7f0eb6468c6e595e317a113665f38bdd290a2f942318e4117b219645f0879717b61bfca408a8516362b4c5e78a6f13d6297c52e8a611c36267473f93851fc611f486e84d916f25914a9582cd299a299c3b6875b0fc62f542aa869f2c0e183430784e9138a014c0938002a1bb2f9c5e78a6f17b252145f28be10f2e2f6c37f8b590b862f5405e952b0eb620f45ef446397ce52145f2846317b23906a4090dd119617c44188835107a2f3c5378be129022f747208371017a1ce41ad8bd50cd2484286ec5f117b6446caa1446397ce2f74a428be517c21e5c5ed86ff29021964451887714be298470d8e7f08c6233441e8bdf0eb6372c5e885f51a16578c8d1446397ce19645ee8be10f2e228c43b8a5f1c3625dca428be529022f6c5e790dd16b2118c05e8bd52e7a2d049478bb2a1bb2f6c5f08bdd290a2f945f386590f2e228c43b8a5f1c36298473f8a631cc643743148bcf270a11f437f8fe3128252045428b1b15a613645bc96452a560b34a66907b14ce1db43f18bd51ec6241c54796072c0543765e78bdd17ce1e5c37f88a31fc62a1458d8ad30d561a9c0cb8195031e15545ac8cd109b21f745bc876d299a3d8a720cbcf17be1e3c5ed875b16f244e4af28351176517fe2ff8e4094a7294c5f24f158bf220da66ac0432cf513665ee8bcf17ce29bc9878bd719aa2f6402189eb14be386c5f0879717b64e14700847d03c6136405e93a689b333541b88bdd2e7a01142ff873909b2437403d92a499ab2f3c5ee958f17c233545f38a6f0f2e52145f2910b11963b8c8898f1514be386cb9e4cd586e23352987d21b107e5b4290dd23b26ad3fa62b980790a7a51ca01fc339007d27ae32c91ec8c6b243c4f586349abb5b8c5f346bd8bd636ac0238ffb1c5a1cb425082830d7a47aa231cbe10f2e29bc5bc8717059a101c5428ad310ee297c5308a6314ca386c73f8e6311fa5334a9587e3032649f43b6964080230b7c2b78737002220243ba87811bae357413481a50a963fa422082bb08c53b6e1ea8edaa3df1e7c1e98878a39b194c32f8fc717a9376e33291cc94df101cb1a921b114a294e0218be08d731c5c1668d7b029247bc48791e91d3919d62ee8ddb0cea18e4a3486b88f5f294c52689771a3632a45378310889f11f422743d791d6239c48983d70f5d07160e29301990220ec9a041c5838a024a8c5c4a10bca462a0e2c1c52e594bee0c192b6838b0714974d73918e50716438874525d230dc0e2866925cd4ba637e8c79190e358474996b92d4507160e28bc90dfa31e46308c870e425dd41a693e2838b31e495f81c525cf4dcc62341c59bee297450a899d13062994630887106f21d14302884f10a20f6c3c88ab115fe2d1c66691a504b609746bc84e109c6182c40d862107022eb40a794ef033a07145b780cd03160032968c3592ee94b1e3ae87910cb20b161628dca8a7715cc29d867b0b554afe5f192b990824d02953c47d2547194c2d5529798ae157463d479ba9961e6a2acc8bb0ab14a0e45d960887670ecc5d3421f914e087a074c30301d147be45d91ee85b3229416c448ba266122a934c8a72bfd41b68368c829f5b228c7d644cba51e132a548c3791521451645d963e8d3b565434e4f938b2245124acc5b712b12ace2e18ab29473229451c4429914e10a26bec8a71af918feb37863e853b22ec14e42579176095a59ec65f16791b7e45d86de99571c24655465d9d9e19727c4c8b91f11351602194e28e1f3e4c9b940398e1e00e24b9c8a71a89004e2ea801283a722ec0e9413f8b8625ca059c643274101c6059807081d703ac0384091812201c200bc017027d04ee00b813a81e7005c0794015802a04ea077c01501dd03c600a80f08d3b2e245b48c0b18d21a745fa510f8682443a36fc3410dbd49165b68b5b16a63e845ac52299892315c32a8c38a37b46f462549a584d626928decc45188230f460287972379485632a855d22521abc3139192a40731146258c41180a3dc461551fb98f6320c6368c4918262dc461c91f38b8e3d628f6c8771ff24eea84dc0b116d938965ae8b65213638928e1d6bb190547065e18b8917ea29ec5ee44b1ac9a12c460d519398ae2ff40cb8b70a3132314685517b9b96382c5f44fef9b962b6c7f75171a0422ff28aacc07180a2d745db8be90c4e0a562e18294a28b5174a2b859b1bfe033c5ae42a385462faa899cae516b62dec1998bb4a1af435c5dd512f97b22efc5f88b652bd230b286bcc3918622f545c090d717d9449e5fa8bed16b62dec5da935317d144163348bbb07a22fb287ecc6917ba) (ReplayFast.packedGroup 6 0x2d640b98723078222f44628be5179e0b3487b840a8783047c2318aa717a2025c5f080ad119a575a056cbe717660ccc3918bd90aba118c36e8a8515a62f3c8028ecf24fa198c0568994835b17c42828834823f0f9408f85831b0e2f6c0d68dcf10c259ea0d6c46306a20f9408f858317b6361c4498aa7012e465cb668b791a92038422c8be102e60f04149806b17ae14140d68e4117cd0f061f2811f0b06361c449846306a22a9c04b91972d9a2de46a485850176038422c8be102e6018458c81db0a3e11bc18d869b00d6221c5eb8be7035a232c31a884e835b2d645e88bd90fee157432c8fe50a4a3f5208fc46306a22a9c070804907ca025c17d82fd0522047c2f0869b15561cbcb8c92b11ad610b453f411f86a20bf417d8291154e465c0ed80190d36356c23a40e186a22a9c73285f91f1602e481e90ef0096047c14890ab1c7a03840308439035a232c1e043e587ca17e464b43e588c60d445538bd1012e2f84181817316362b4c5ac88590b6a17c42f08bd917aa271434d858d014201c452c820716f22bf46bb80c32416058c1f28be71d7220ec32a8be5115e23fc7ea43e58082228c32f8fd513ea27c44958d1b236a040c6d682a506820f9257ec463040e2de41078351012e2f840b983c306322bf41fd83eb17ce2f3c9fd8dad1bde478a57ec46306a2025c5f0963d2e4212945eb84570caa13cc5ed8bdf0dae1d6c5e7809907da2f9a52cc351063633940c0920a8d370d44106869a938b118c1a88aa717a2025c5f085f117b215742f08bd50b6a05cc2c082fb05fa0e24148925522da2f5c5f28655115e1a9c4f98a4f21ee216a42ccd8717b6161c42f967a84cb555c916884f03ae09940df469b8636339427bc18101e105ce0b98f1117a617c427b91390a0a361a31ac5f11a921cb48c7907721e2361c4618351218201c423a915b041a145c18d8ce522a2100c15992b70ead15562f88ce10d7913de0b984f70a0b232caeb44f79766118c7888bd302e617c46708621221220c441a8bd10dfa1cbc1928b792272413488d8b5907322f5497a85c70893161c22c80410c8a162486980a10a9e3f6408143998be2446c8c7864521a60bb628b853a82e705cc5f0804317ca118c01e96ce82e72f641768be7089205cc3188625073113665f38bd908c61cbc7328f9709b111263198629073327145f242ed97b221145eb862715f9068e3918e9c82e73c445e9846302e62f3c1768be5119a068c182c5f51f01068e0b98bcf1e222f4c1768be5119a3e145ac8bd9107e2f5c32c8621107a2f7c0d18b7911461f445428b1b17a25b343fb855d00820c147f284bd08b211248c78bd501321f1c3ad876114c6398c28243058f222f5c32c88a314b226d2176c173179e1f445ec8f1117a61884428862717ae0c1417685f906de13dc2c3430590a23c445e98463291e2a9a176cb591e222f4c5ec862717ae068c5bc8173179e1f445428b1b15a62f44b6687f707322ecc17683330082157445186211d4e463c05084591fca26d44df89bb1a3624c42e989f7020e040c34d83e110ee21ec3ce830521020b24114439997a23c445e98bd90c4e2f5c42887d10c420d5c1cc85e1231e13de41b806b096b21243c1439997b2189c5eb82ed97aa0e643ae8098834705cc5e788710fa22f647888bd308c60db43978d6f1cca3e5c5538a8700922f943138bd705da10b410381a285db118c397836d154e39945438be510e21f447cb8bd50fee2f645d992f505da1e441ccc84917bd0bb632f89d9149505ce43887d117b23c445e98463080e05cc5e8872d0bea20c446f82ed16b20e645bc928f1f2e3d045d9439997b22d643e88463042e011c1478bd51d9e0e645d943cf9e1a165a1ccc463154e0d4489c42ed88c63c445e98aa7064a101c45188711cca5b1c1ae8b79172e2ecc80282cd05da0e642aa879d1c32298473f87e30e2e2f6a1ccc4631e222f4c7328b79059a21444518a8516362b4c1cc841b082a1a6c1ca8905194607ac7104399932a26444bb8d1b1b42394c0f5863485db118c6bd899512ee36841e781e319b62f520b9c40717b2228c7888bd308c612cc2ae8663096a05cc732804b05da0e6433285bf1cc22f547d48fb1176658bc074439991462a1458d8ad323462f6a176c4b317b21f442318f1117a605cc73296cd096a45143c88bdf11462de4166840710e227f447e83991f1620f446f4173896a3c445e9866317b215742598407114621c43e8846316b201243fb819702e61cbc7cb8bd50cbe3b3c3578bb313e20d6c68d97010f8e460c5ef41738aba12cc45187d1150a2c6c5698b792d9a451474e80410f3e0bb44fe89bf0cca12f48d181731e4d0bb61a08041059a065c49885d311fa041c8ed8a7304fe0bb442c808e896b3c445e9866317b2157425988a30fa218842318a8516362b4c5138a2d145e26e473188fd1cc219946688ce716b2065c35786530cb2197c5eb8bd50bc2463c27b929108b2465c23e96cd0969339e2598bd91e222f4c2318e650bf2012c1cc835d239a1abc5ed81891c7a550a1ccc4631e222f4c7328b79080e21c45d99005209a0cb45cb8ce7073220f45f24e618966101c5ec88a310e23c445e984630fee1a842df8e6517aa2de40258fa91f620b345d990052c5e106a331cbd91cc22f6c5bc879d0cc612cc2318715228a1b5c5118b591a36))) (q (q (ReplayFast.packedGroup 6 0x2b843d88efb10165c7c5f28f5b07a221e453288fd012e00b4192836902f6215c81780fa90b32144405971f17ca3d6c5708a6f1df6216444988d711aa46fc821817b12e203ec0cb832f151658a47298a6511fa215c20b4a8b95c22144405971f0126216446a817b11ae46fc5378efb17ca3d6c4b880fb1d9e043c19781972086224c42b8417109a03a24b8c85110165c7c0498ae10e4e3c541b48bd690b321445378ae110165c7c39387590ffe153c68c800510b22a2c570885110165c7c393897124c12a2e4288efb02f62b84405971f0e4e2f947ad80fb15160ac49838cf91f9a46fc7679276951703ec55e885110165c7c1828a8a957b05ec42883e70bae2af44269628957b2b84428880b2e3e1c9c5f28f5b169a27d44a0881d04722af42104d199a3221640bd4d1990a22b84405971f0e4e2f947ad8afd05624c1c67c89711f9a46fc07d958724ed29be570885110165c7c39388c1108e001457e82b12e0a25c407d8ae110a2202cb8f872717ca2bf41588cf90a5629bc0878ce79f9a024a42ccae110a2202cb8f81ad005a21642104c9786321bea644c67b0cfe003a610c0c301ca3f2407d4be590a22b84405971f14fe2f5e40b82b097a71c34ba84b97a12235941a98d41011603b4075800f094611bc6ca4b2990023cdc3e74afd85d6498255ecfcd021d2aae62d876318cd2a2e40e8420950b010c9a34a7f86a2025a537c0f700863d6c1b9802d02f6561c8df4a539c3e26c2520cae10e4e33e4930415795c2055c39388fe82af024c4e280fb18b62b8442890c10be23d6c87c86c502ae44741b1810f22025b5c1f3415790a2290477d89c515c217c487c80470d8a01548608f5b01f6316c46b8c5d0eb2294c08796d707ce1ccc2b781571ad215243ff4a5383de17c47e6924320ce1bf48628fb50186296a520cae10be243e4362885121823d6c4e280fb18b64a1c945932507ce5b5c617867d23d6419c79890a31443190475349c590422144b8f89c506d249824e2c8512e3e024c5708abd10a2402478a95b31126230446b86fd0e6a3bec9bf804b02764d1a47fc11f08422b840168859903a0ac22b2c5190ae105ee0bd8c4c84db164432f817b2619015602a934082f71d8c628410f98661d8c617405584da05ec02a8325271657541d188d7012e4f447c59357013a159442c810f1aea213c1f6853290b3027470a884e8acb56d49d1426da4c209b2210cc210ec630721f3cc0d0ec630221d6c8d71f1909b69a38b9102f601549c5826d1eb60cd4b8f95d507474134049426da71601540bd8c6304da4d021c3c3e907d6003a136c8d71f1648aa0bdc055064a4e2c0bd8c6317222ff41a1832d06725c7c7ad8baf2b66012c09d922a82f70154192938b0d8a204c5f98343065a0ce4b8f8f5b056256cc02592ff027702e42fc8f8b21562354881405582f61b1407d8341237e04ec7ad817b01f61b1419e82b1068e5c7c192938b0eb2235c68a93d11f1a1bf439985b5055214cc6bb81e30186015458c838716521d8c2f08c6718662a2c606405580be0eb402a826c870f05ec36280fb068e5c7c9c5833d02763d6c46b8d150e6630241928f8d18b60ac43ac82a91aee030c29981e327a216d437e8b19165217845458c2e8563594c5d242a987d20fac00783e707da235c7c682a927a105ee09d8f5b064a4e2c3ac8b9116e20cf41a08347175e2ff4b8f809711ae361c0bd83ed25760fac1f382a984da0aa46e7913126ba2ca421085650b02160c64485228553076c58c8ce501e217849ab884e84db235c04b805f075a0b749ae8dc103ae1efc8d090c11d1905ee5b88b9106822ff49c583472e3e235c19e8baf064a05ec1d6917e82f704ec7ad8b9116e20d1cb8f833d175e35dc061853303c64e2c1a08bfd11ae56143998c131b0e16d437e8325012e31b458c91cf0bc22a2c61c413b82762e441998b7082771b1419980fb96d61d8c5b3409d87460aa41a583e71bf60c6c00a8387056206f413680fa802b02740bd8014813b02740bd813a8fef177425485aa8cdf0b6c8fe46638a3a11d231accc7063517a62f48c9e8a4b1eac68c45058cde0f5443d44d9834e236c5204463919644221f2c35d15350f063968e431f010c061ab8a20850717ac7fd84a111b20a0c023836d220d00160028092835b17c4670411f8be2358a002d13908c6047c00281739cca02b6b63904c800b575c2318005005a2f840568363179e0d9c5bc811f107620f45f3900517be24745ed4005815a0d8c5e78367232a0c9408f8bb3000a29bc5f0400596b22f640cb8a5316f205cc23187d1059a06b45ea828f17a25b343fb804123c627d44fe892b12ae23f408280051c2106b676782951ab902b65ac811f176605cc2318097154e2f845e881ad17b21fdc1e08835093e17845bc8bd525ea0c045e780ad052a5b8a180c463154e2f4424f8b790082047c5d98333106a17845ea8bdb17b2025c1f2884517ae08e44ef8931102604140818be5031202841d8905b06010f965e88be117b215740b98be7114644d432f95d713e220f468d8e0c8783118c5538bd1012e2f840d68bd90aba1fdc5ac811f176605cc44983c116f21cbc8cb85e117aa0f945f384d9226a197c5e789f513e223344a08d1b17ca3d7c8ec8a4a87cb05cc231884522fa2f5c14a8bce8783118c55381ad0fee2f645e8809717c2) (ReplayFast.packedGroup 6 0x2d547b78b7483c322440f086b092df204c63a48b1884220ec40d91fe8843108441d8c6288434984423883b18c6355c88d8bf30842317c458896f118620d41b38b871b0e2f04b4a8b67000a07841c88b2114d2265462d8977221236bc358867d185d10864618d57106a0d9c5c38d8717825a545b3911b19c2448462d8c092dae30bc210809292df20ec63188c31aae20d41b38b87264a1bf46c38bc12236210c02a896f1122211c3c68005131a317c6708c5b20e2541a4c6cb8717e64e344588b2110d21f724b7c83b18c6230c6ab883506ce2e1c6c38bc12d2a2d9c88d8bf3264a194c33e8c2f108e00144e18daf0b8e25dc60489950e662c8462f48ff8eba00ba47dd4a716aa0ccc5ca415b918620d4992873f2cea056c923836d0351231e2f390a890ab1cbc6fc48539c1620e672791588fdb2e9469a8d251a9258523bbc72711ae0d5c47d83ed1aaa0c6c57a8213112203c43f68e90884317c4761928b035a23544238d3f0cfa0ff494884ad2a7e10040ba88c70fd61b3a1f3c4592cc505ee46a85f11071043e40b8b9a80ab2144405971f12de01541f38ae110a2202cb8f873310a61ddc77d928b0842173c2de817b13ba043a3bbc85110165c7c0ab91bf15c221547ad9043065e2634210877711aa05ec0cb885702ae46fc44d88ff13362af24c6c85110a6202cb8f805507ce2b842e785bd02f6490c087485580aa0f9c570885110165c7c39988530b6a2712429c05507ce2b84428880b2e3e1ccc40a84210bea2714428880b2e3e2b8402a83e7102a10849458efb0eee23540bd8157237e065c42988550cb258a42fa8733106e0c9444d8f5b109a001407490e290ab01541f3885110165c7c2fa8ae102f6055c8df928b1df6226c4c688550d5526360ab91bf113601541f38ae110a2202cb8f873310b227c468d94b31a922f5a429c85110165c7c570805507ce2054210928b0eee23540bd8157237e3bec0878ecf1eb61ccc2fa89c48eef2144405971f15c201541f385f51b9919ae33580cd0b351d8e1b28f4e8d8b0f5479246818cf648122bbc67f206101564288055268104ee1a790ec80ab498409d810f01f62b8494f84b30276043c42882a92c52015442980930aee216431086271d4e463c0bd8f31218a46148f54577957a21642598d010d8a214402a8f5b055258a409d810f02ae46fc47f898d0ec62bbc59b96891df6211c00290b11d6a0e44a898977254e3eba02ac57700aa498230ec05d0ada147486945778276043c07dc5e10125015642882a92c5204ec08784b302ae46fc42c8ae106a2361c94f88931182235436280550096340477d817b22ae196431380fb032e175c3bb42a98276043c2598157237e2164570875910a221149ab8efb0bc218740bd82a90aee162c362805501422bf4930868101f6065c2eb8041020e24ac4ca8f7317cb21340024afd90b24d5c09d810f055212cc57085771a02055c42888451df62aae409968885531d64570813b021e21649ab861d10a2211477d8157237e226c1548aab208613c443c4aaba6ae17843ac806b138b2144b8b461d9a6a0ac603595568553297c154892b0276043c42c93570bc221142598157237e21440bd89eb0d8a0154158902b218a03ec2eb8c20856321440ab813b021e21149ab85e114be0aa44f580550d8a05ec49591bf0b16028440b82b10d0203ec0cb85d71a250aa69ab813b021e2b84136815710a2211477d90431eb6386c4bb88ff0276043c9ab85e10d8a01540f792131a560c3a136c4e7047904ee0ab91bf11fe2144244813b1eb60aa4b1488451df6410c1368a5f1c36484c3628f2902f63b3c30e80fb2ab62712136c157237e21444228efb11364d5c3ac895d10f605ec13695570be201ac41842a990a204ec7ad88ff05521b14b6b896f81f6214e40989c485530aa40bd885102763d6c47f848915c2563c07d8ed71282297c4298efb2c324982429c157237e410c44d8a928553214409d8f5b11fe12240ab91bf15c216fc4598aab0052205c4ed8941056232ec52f921311ea1b14b0c8efa827723fc2598157237e2b8442882a9102e0ac41a8885302f622cc4b796291d8a065c40a80fb084204ec24b804a92df2144429817b1556055c8df88b3102e0ac41a882a911fe12244228efb12de2af64098c5c9557197c32a8d2290a7205c1588ae111aa355c6c3426d95c2214446088d504da3bea154cae10b7e16e42e3817b084203ec46a8f8a82af4984049885110165c7c570836302ae0f9c2fa913c82af2b84428880b2e3e024c545810f09661a0c07d85c710a2202cb8f836302ae214c42c8aab13b6250465d8a5f0552564477d84f110ed0aa6570885110165c7c04984b30d0623fc545810f09120d8c3ac86fd0e6a1b9436281e303de3d6c15485328d07235c7c586830e6a4132555cae110a2202cb8f80931516043c0ab8dff11fd2a2e2f08e9494833f8478f415781262144405971f1482055c0bd4a4190a2202cb8f8a411df62b8446b88590eb2196432f9629021e3f747558fcd0bc201ac537ce9520cd2906428880b2e3e2114b148093148205ec32a8afd021e0ac42f0861a94832144405971f02af204c0ab497191b60b7c2b791fc91ff2aac42ccae110a2202cb8f872710b21ec477d89711132226c0bd88ff237d25c6428880b2e3e25c452091be92e3498442c878d10a2)) (q (ReplayFast.packedGroup 6 0x28160888c570a1a2dc45c88b4b16062ad424a89dd18721784a4849dd8bae19540a59052935314345b8811118ae318c4a0881b175e186c2f08c3912de08e45e549118da2458445489111352204c80f8b66935334844d480de92df0d8c462896e935326a407b81110126204c9309169189a186c31385e1185e3df471189f512822a3c3f780c31c2926a608885b50bae186ca58496f87da385434d88910306482caa8493591b217c46ef931a918f17c488d48a99152044446393b511520444488c8132d61231e08888c392de5ac2454c8a911632af463a48a99a424d1c3d786d10e5e1bf43ca815502df05bc3fbcb910d33204c5c3416fa73a4e2c02587ed156a2d2c6248c6318262ff440c855d0346309c5138a2d145e1fac4ab89b91cc623f4b648b7123b6192493e8699039618a4312816f20151fb641694c3059a1fb4b36840b22c11fb602580930fd70da42fc90ab1e9d1f362eb86de87530ea463747af9a421b3c3d794890d9d1ebe3c78abc8da31b446904285822246241ab83ed118a17ac4488af5063a01ec14246d18e5a1b3c55e872d0d9e1e3ca4446cf98da31ec3c78c748d6717c415888368cfb4f74636467b977e31648038ca88c7315743918b251fca2dca2d4c55d169915363c891a489eb0ec482d82f889930e9c45444ad8a0a243c1f190ba82630674309860d026219b449a43bb9a060eea200c6550cbe2ce21d3c8512622044498143999416483a131cfe5097a116423e8ad104c6162a187c83f2de50ba624485c71ebd0b9e4209004857b157492b921484cf2ddc5db81d3176909962ae8ab2842b32f465a420b973221c45d588a50991006e100801a83a300540e888cb268d074617685e7041647ac2d7867f03a201f491a8a2083a3082c8f5867f002a231c0e8821484c701645969434842b0bb42f3918f21e2482436892e50a75082e7e6820b0bce4292105c5e7106a3f3400a82ed0416114423990a322b60174972851721a610c443793468417179c00a858703a3190c9a3401585da179c08880151f9a20d41cc8d8706ce190491686430e7e01f485184a70dde162c03882f5283e099203ec5e723d616bc33f8027a46a54fc23a858a802b179c32282ed009200548f585af0cf619fc35992cb001e43c491a83511a92009c39f820f1582056c37d4027840641d4156824703b20754030846f01d5005646588930bce446c088847d004e352441b8d25064a005403e884b0222179c6a488cb1a4a224c88d82eb0fda204cb57407dabee0014802854d12225bcc90e8d21072203a476a91c0802b179c0138837233612a400a918f21e211d417a80710a2e46c48b540158bce466c6928d03106e0c946a488cb1126191488d82ed0222188431c86b30c8248b46678475018600542c582f305ea01c491b840104c600148028265109e078c1738759269e5bcc69096932bee0c3c3d78979271235cc60991df1721009e46585e70c8a0bb4024811110560744965858b2aae161c667922d002a009c2bb807d0e7e1fdc25386ef001e082c03883f304c901f6a1c94f9040607fc9de4027aaae190427a85e70c8a333c00a80c3245a232c088882b1126446c024923700f201dc200820b0e7e5a4c25683a703b200640028215048e099c3e6802700fa1d5a133d5f7269e501cb79832f152e3e72105d22d1196044425386ef00e2098c13241d18dfa232c44985e722360bb408884592146114402f86410a2e147c87882b100e219f4329867b0cfe16a4256800f2c7a1cbc37586ef05d2082c42582671b8e4e2c15e81c10786074436d89ff140a346c2e9887b022230548468b9283a307445c3420b87fe082c427467d8bce191488d8ccf249a4432176c5e705da2464ad48093235e4b5c359864121464a42176c5e7268e232c41a80931196179c6e98643022e1b44176918e89932e645d38b952c5e28d2210c1ef14710786619952122b9044621088131186078426488b12d2a2b846ab911b0f8200b441d8847000a20d41b383251b0e04446098b9117fa30e45e58b710082171c4d4454980c248b436385170b0d132645888c31aae20d41b393251b0e446c570811108421cfc021884715f90aee5fe8bcb18da2e448388eb482b70aeca0041118cfa355c2d6815b13ba1cb44618d5703c21fac41a867d14d220ec8f584c90d9e0444872911d268d056e4618d5703c227743f5867d02b61f0c3e08d3d26da003a0adc8c31aae07844ee87eb0cfa47ac2a4815b14d3210c3e447eb8cfa1ee43db87eb001e1b3c0ba85ac83c3355c46188471162446cb4a8d8714d22f5c33e889123d607841fe85ad005a55025ebc42117ae230c6ab88b11b0e20ec6c74bd79162355c88d842117ae204c41d8bfc97af34645eb8c21907630e25ebc8b12d2a34644618847000a355c6c38a6922361084992883506ce2f5c610802d03c2194c41d8d239826437c5b84d1990261082610c73f008654ca5ebc6dd0e7e010c57ec8132a2929a645888c31aae20d41b38325264a361cb4a911b108e001421091210e5a29a4409884310762ff46368b9118f62f2c1e28afc95c322c421088c3108e355c88d8d87264a1bf441a836722421cb44098ae095fb458c4bc8cbb274a20ec63a4ae1907631b45c88c7b1796210cb2d81ef18ea47944bc4a699186355c33e889123d616b4264818121c927165ca86b19736) (ReplayFast.packedGroup 6 0x173c1158553186a2a5c63d883f144219a484d81c3178e033c2cd89df12fa01a43688c53119620cc287c3251f3a143a368c22b0aa630d454b8c7b2136070c5e3806922a64d7c8758ff48aa721c41158a9718f601a44f79007107e28842a996a10c4619642e7850f2136057c875935e8aa708ac54b8c7b107e28844388069280e27bc80386590b9e070c5e38c710f4e1ea484d80b116862ab457d8fcd1abe3e5c44988cd064a011c1b98ff529760a3c4208a5f14c62994b59800512ee398c47e8fbf13a6032c2a945cf84562a5c63d909b0162501c43880690b6a5b4c80385cf0bae170cb508c0f186a3e5c023828e838721c40e18a7684b3559c4b941c384562a5c63d883f144221c4a0380690da2474480386591a2e3fd455e8c710f4e1ea484d8b43155a2bec4208d49000a16d42f085f5079625cc0af8c352d66297c53286290c4a332c4a08a3901860324837890f19464aac67288e711ca2e340f18259038606da368c06904562a5c63d8d17107e2884438909b2d421b4442095851a92001446585b5200e188c32c815e8da321c43689012957b08ac4388069112656149b49012952f08ac99d4a399db633ec3394a359baa3842502c72305921dc46e8422b8f2208ac63a88131fed08ae3c8940710e201a43c6883f04563fd404991d1200e28148a78a3510aa01a43c8883f04563fd404991d110e2401c502914f146a288432c8a390bea352453bd01314d3206cb584a398f223fd4b198ff6946b21c453b8bc5292a299476788fd186649f47cb8b8a940b21c403480931e2a0da4809881b1fed08ae3c8887100d243ac809822b0da32074b50422b80d2233468a8871280e20c42da8a8706de35bc41f91d11f9a3dac51a8c3280d31b441158871012601a47fa88cd1f0a25448a7909a92a308aca0380930da201a47fa88cd1f0a20fc510872d2d6621c4b58872f12a21e445028c330cd2171c5348357218228e2534cc33119a3e1451ac8411cb92816368822b00d23fd40498871140a5ac24a8c22b01261b440348ff510e25ac44a88a058bc2268c51a49518456501c39696b310e21b4441f8a21012601a47fa872f171a2544b5888cd1f0a28141ab8a39889228d2502cc350456501c39696b310e21b4441f8a21012601a47fa872f171a254480385d70cb22f1c612850e92a343040e88841178e30d4002891f8cd2039e2e38c2480d3024c368883f04562884a03872d2d6621c4b58872f140a1e4484d8b8d00d2232c2f881d1108230d400286690b8e30945e3881b1b0e404a034c22b280e1cbc5028791171a426c1a0872d2d66010443880b1080e024c368883f14425ac480393f90cb2175c0cb806929762f1c52f8a631d9e24ac73180e7020e3eac3554069845628143c8909b10e2401c0cb94070e5a5acc2eb86d1107e288432c840727f21cbc5c6834100822d0c5568afb0f4e1ea4049857b147230d453480cd121e247c034895b1ae6255c4978e63132e12b40c98fbf14e602ac1ca88e480d308ac50287a90f222bec3d38b4321361b4441f8a21280e1cbc5c6872d2d6601041a085d7032e29a4066806912a2032406183030cb221c455696b10dba1bf40d984ad25c6071c40d82271bc2404a256c9f514be12b2534d0ad157528e61158a050f22426ca03872d2d6621c480385d70e5e2e3402080930da220fc51096b10dfa28d42f081970682101c43888411b0e0d440028c9d12e60be49608a5e940b08ac63888a5280e024c368883f144221c4b58872d140a314446585f103a220d461983250cd22104002881b20aa404c52f83691b0e25dc5b58e811789281611594070e5e101c04986d1107e1cb443896b100961a5c50287eb146b206c80944ad8cb2175c45382c7095a064c7e04a21988a1e446214a0598861964b6548c3a136311462988c3186925be73f81a2926b02f40494911a13631146298c351756230e5e395db04711f565d08b55172a1f4e11c8de7196d08ae115883b0da11e2e066800c8c73316c62e878f18bd08ae36896b1045618e495e88cb0be2361c98d4639845631dc63e83a92d621d6c3968c150e5e2e4c02586d1107e312c37e90070aba2064614863916e6175c24a8c3b1a1e34345ff8dc9059a102c51386210f15125632a84948c7317e468687eb2635125663e8b9301ee1b5c5ff88cd06ae4c6c224c7d509ea0fac3df422b98ee31f41d496b10eb61cb460a872f17261b4441f8c4b0dfa2f3424a88930fa6112480393f9103230a44548f8518762dcc2df8041066608e44ed8e7f1ae626ec31c86d9045511262248092892b5ac424a92bd08931b444658bcd18fa0ea4b58872d182a1cbc5c986fd0be2074449a86430b2630ec40d9013209a2dcc2e380cf0891125663b8c7d07525ac43968c150e5e2e4c3ca87930da220fc6258b4f15722c1c37e90070aba206461488a91ed630ec2df881b202641345b995d313b6250473f89f5092a2772454c75b2636178460a855d1726012c7d88b731b3e01042eb847d097a26e451389a31b911b4636888452d6222a440993b491531b4442288c28da31b4445847af8b8e2aea368c8a90f5e1cbc36886fd0f1a24446248c6318f62e4460993b50f261e540888c57252e2064613850d16e201042eb89a913ea289c50287d3141630e499b896f17960ccc11c89db1ae626ec11586d91fc9282e2f0861b266d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31645848c150bea43645d88841134600145b98c5918fa1c2c63b837b97fe4fe41a08c650eb60dea13ec6f9017a305461d8f6b237507ce41f8c4b18b230a463b8c7d038607cc37e872f0e5a3054632855d0eb609f44668f850736289c3ef82bf07524c6a1e7c0cd019232921d4c8cd06c60ec421e844502ee457c0d5439b985223347c28b7318b2250440d8bb106c6268c2248d0f04722f3213ecc5918fa07cc3968c150aba3194397804b17261bf441f8c4b169e2ae45838c7703864fe467e881b144a28b45d88a151cc621043f58ccd234a00145b9825b04ba138c1d489dd187507ce41f81c303e64fe45ff8c5918fa09f437c8f971cca30540248c3b1ed62dcc2ae819715662f341ad82af90aa35ac157970084fb316463e8b9304fa1cec5b9839b182a17d46a4931c87370e6c5ff43a997fe316463e828f182a0e6e3918cfd06271fb4516427d97262ffc62c8c7d04fa357c98e88412b5246548028b73051e49f460a87ed133109f662c8c3b1ed64c7442080ad04f9070e0e1816902224cf403441f3a1d64c72034c1690222070c641806923a2024a0b4c1f3038605a461d8c2103e605a493742e396620d6c774416fade2024a0b4c16f05c605a41d481c301260c1499e88c529850b8e171816f02d20ea4b63926085c70c4c171884502de143c1cd882d102630fc5b3829517810e6e9ac816e85c705bc203885102d20ea446f82e2862705bc203885102d20ea40e180690626237c182958527ed0c4e0b483a900d20e6c1fc83fb001e496c1898aa701250e6e1d481690f1a01a40b786f30dea475466b849b041a00ec6bb926085c70c14049416f82d20ea40e1839b02de0b8c41d8093154e0e761a8933885c7070c1cd816f05c60ea40b48aa706a229da1cdc8452bdd05be0b7883b02d207cc1d481c300d2401c7b596b110362ec487596c7108209f65b985c31b8905be2878c750f2607cc9148c490386320c03483a902d24e2c0b78305118a318c5e5881b17fa0c144498aa7064a17d46318b4b16062ad462b8baf2d8e5bc48ca8b7123262e447bc8239052a2acc16689d713be18a4312854f140225f447e839d09ba107413e94f482df31245e58c570c564ecc5d796c71a9a2dc414a8bfc82d307cc24a883b24ee01a424a883b073605a4473933882d301a41cd8169102e239c5d1416987360ea40b4816f0126205c732904d173505be3c6850f07520c1c24a884502d201a441d96f307360f3c0b78092879f16fc32a8627224a27d44a083ce8737143c1838495108a05a40f9883b273a0e6c132cc5718262f2c9148b71232609921cdc495108a037c2878307092a05a441d939d108a45549ac85bf0caa0e6c5a289f4873b033c1978684873716fc90a416f9cca413440b8ba082d3024c24a8845060e07cc1d4850f00d21e3439d885510764e740b78c07181a2fa456d8a8d16462d746018b7d180a304c3ca85c3032e0b341a086550eba189c35589f313fa293c4ce88fd10b6183c306907d073a0e6c0b4819c82df125441d8155060e1e3403483a9092a20ec9ce873b10aa21140f9850f0aba05bc3318b6b16a62d845b18b710b7e48543ae896f13ed05be287830716f61c8c5fb8795092a21140b793468cc7175c287855d0f1a01a41d48855108a07cc45d81970cc62e045c186550d5e27d44a08845170619541e746638a1e175c2ae83a900d21e3402083410cc51fb61a080410e46065c2eb855d125e33fc73181071fca478c367c0a11b49198e39186f311521bd224ac30703e6070c0348c15200e30ec33187ed0d9e1cec5b98abd2b0a237c41f8c4b092a3192454c47d03c62a5a39dc35d1e291b3e0e18c150fda2e4c0258663060e4fe45ff8bcd0d9e2dcc3f58a688d9f0cb42878723059a401c0f981c3187616fc2ae81970082033c3678105107e24b46418e7f0e7637423f6c6630386305480381f30a1e157418393f917fe0ea43c68e6516e6065c42a8bcd04a21b3e61d8f6b1565198e0e182e28aa70dbc78a4307838601a4183840b0aa62ec487593868aa73534814440b98ca35345d2430783860bac40d902918c907ce0e1806903e6024c7e688c5119a4d3a14ecbf7181a31448f18b6a83e701a42a9809300d23f3457e81f3110a333a0f9cafd075201a43c68b05108e001437a81e320ba22a4088939d108a22b428786cf0f261e5419280c3062e198ca25820106e607cc14e8bfd17e22fa45bd875d0e461fb214ec30717222e0c5be8b8516ee0e4431383c505390c1e166830717962ef49ff8bbf176e189c391840a860f0b341e2830712ee26547b3927d18ad07ce5b28b0b16b629d45618b5d16ae2d4ca2482cd0e4607cc18346638bc20ea4034878d160a417475386630b152bf645483a900d21e3457080931be60742570c8df19cd22a636783a90a1e070c034878d13de37cc570835106ce20ec8038c151a9e5ac445482e295c320ec55ec1c314d329a45d84a97897a341470848ad80d2070c1b485ed115a1b4498e48b1902e2dd2368c8bd10611b3e45881c3107631da1d4c50f03860ea4368883b0d9d239e1b48f1501251b4640986388b9f0d9c2a9cd5f012511e632a84788a1f070c63e883b1a4108ae0618125013d070e03488710456426c54b8c7b107e28840e18bc70b9e154c61a80cf0cd2166c4ef897d0da25a848e890071d9e3fd42878a868da3) (q (ReplayFast.packedGroup 6 0x441a68ccb4f1a1e2d1c10e917d161d33fe6878b4702222ccc10e8b0f19fe45f458f4cff9a1e2d1c6e388b31b4925c616f8cfe802325c4008877f1a6533fe1b59200998b2ccc32a94529613195432f8fd6945f02e458a81d925350cfe1d8935a843b2cdc67f809300c601940278067009a014410e8b3b1ac62d2c0218b430e160cfc59981110be22d3c3cb8b092152231c58b8b1303de28bc66286e29613358c5a5833f1666010c5a18111169e2c7c6e38d18867f358c5a5804316860cfc6958fd6867f1a5c19f8b2300c601940278067009a014410e8b3b1ac62d2c0218b430e16085c04280871a7e34f45858b09165617844d18b1f1b8e1fb451687e31aa320f40e14d3d809617e43f5904d119a361a0bcc5f91f8e38fc0bc96fa867f358c5a5833f10762d3a19fc33f1666358c5a58043168634ae4518d19966e018c032804f00ce0134028821d1676358c5a5804316861e5c38590951446346c5138e1b1c02389c0f18b171a7a3cd4299433f9ac62d2c0218b4300ce01940318051009a013c08885fb169e599c19f8b131082268c41e954b163e2aa4802891c867f17ec6b18b4b119620d4192821d009e0144031806500ce0134b338b3b00862d0c38581cd107a0cfa54dc797073528be0318065009e019c0268051043a2cec042808106525d7a4b7c46d0b0d0876027805100c60194033804d2cce33fc695804f00a2018c0328067009a599c51781c1043a0cfc38b8b430086346219fc04f00ce0144032804d00c62aa404280871ffe255c51388131696010c5a181c30eb61f7a10ec04f00ce0144032804d00c634ac5549667145e070410b8085010e0c9410e86fd0e4e1cb45a181c316461d6c6a887df1626289c4ab881310322d2c593883f165e0cfc41a90090be22c2c5a48333163e112458b433f810a224c45e88cb169e2ccc110c659290d0876192804f00a2018c0328067009a599c419883711260cfc2da8b33043a256c731945310262d2c41f88bd165e19645a7421d864a013c028806300ca019c026966712de1c5c10e8b430442025c589496f945e07040428081044a078c19288370b6a20cc449804f00a2018c0328067009a599c10b8081010e1bdc37a969b08fa1e346de84bd16462a9c54d8b0b067a0ccc1a08b13162e25bc58f4dbd810a021c4dc8a2710261f8c6d2cb4b00862d0a19fc33f11b22c7a517ca2f1a7d354640d8b369a2b20545934b059166226c5824a2f9a1e2d1c68a82fd06d228ba68acd15145f2c2c6ab8d0f168e37146958043108219dc5a18b1b163e36f41a08a2f11fa53546d28d509b8b37145a18b31169619dc58f8dc7914a22ec5824677876219da6e2c0430e4e00b467c8b4b166622cc58f4dbd809e019c0288065009a018c55487d10386021404387e10eb62cda6d2c3890762571458f4d698b6a2ccc5a794530cbe03ec5954d6380ce01940318051009a013c4099666867f0c941a088370bfa2c2a110c1cd010a0204110822506720cfc19e871d163e2d1c58595d51645357640b8b129ab7205c5a54d51878a35426abc04f00a2018c0328067009a3464b334d55964616d42f894e69aa3373c58b4d3f809e0144031806500ce0134b338d3d90362c4a695c04f00a2018c0328067009a34acb334d3590322c9a695c83d1a33204c5a54d158172024a687c04f00a2018c0328067009a2034b334d05894e1bec2d592fb0b5d33fe4068b4699fb31147918c3499f731247918c3899af320c9cc9740997b07cc9a14cb780c248b46de4ca5919620ca63bc8491e5102de1b880b921da46bc91d858b016e37b2091c1231897237cb8c4c2988b2163a610caff156232925ebcc3d115e31125b6cc4f115e31a25a2c2eb11f62ddc1958b5296730cac7334b31915e225c582cb4f02222cca57ec84515cd2b460c980c90f352af623680ea95733a4c683818301dd2a5ea80809e94ef1dec66191da94df21dc416887894d353343d683d31da528ae93b89490cd2452a503c1552246204c13549fd876213d417c87bf00ee4a824b7c387238d239e2fd8a2a915b236488448a9988a1964629483996da2fe45e38daf186920b688295c68f2b2e345b68bc7184a30d23c9c51915d11be607895508d0b1fb44ad46638cc653122ffc8930bfe3f74331c04327f1043608690c48bff224c7ee94c48ae71cfc6af453f832e0d04082450f830648d48bc449b8bc23a5c53740278bc24a442d78183004d07ce0f98c7d00864d3a222c56d088907ce63287d103e6204c41e8c82892b075c0df44458c82434a20ec2eb102e528a1cdc8390fc50dee46a912084fb01ec03b869483e74d3c632931b03e6232c7888c290be224647888c2903e617c44658d87223621043218c7d2da620d41b38d510c8a161c23190d30a2e15cc851847500f614fc00c913a83e73c449a78c59185231f40e1883f03e631bc13e837b17261be405e8c1518763dac384954486f731bc41f8c5918fa070c385837b18763dac1cd954518290e6e63b81c30bfe31f45ff93f918ca17e43ad881b2bca2ec45e68d531b0d0dee2fc8c7d27da0dec632881b1762354c719437b97fe31bc38582170bf2316460a804b140e2f348158fc71c7e2b4487d427d985207cc63781c318fa20fc5b9827d0736343c98e8c6f18fa2e4c3858c5918ee21044d1837b00090e6e0e18c7d107e2dcc13e8b931896) (ReplayFast.packedGroup 6 0x2b8c019859f13b635cc58980930dd22bcc01a80311e322b3c2e88aeb218217c456b8c9906762b1c380c7231c21174601b806d15c600cc2cf89db13762c4c259844a8b332c4c259806d15c600cc01b884502222b9c5758b0f0b7e16644ed89bb08973e0c194c71515dd073657e8b0680db1ba45798035006200cc01b8aef0e023fec56d806d1586073456b8329158e1c741a0844b15be174423284bb137e24c42e9853f1c222bac6718afa8897073456b806d15860ca456383410dd22bcc3808ffb15b62bbc38e8035006217846f28afb03a238443428aea865307340368ac30dd22bcc3808ffb15b600d401880332e321cbc3498acb1f9a2b3c2258adf0ba2029c8a041cd8dd22bcc3808d6f15de2b1c52087011bbe2b2c0e68acf06ae356457f41cd8dd22bcc3808ffb15b62bbc38e806d15860cf484b8953195a00d4019830c80db1ba457987011ff62b6c5778035006200cc7d485ed1c662b3c56581cd158e0ca403641cd8e5e562a036c71d039a01b2380cb050e0220fc57347018dd22bcc380893715b51c0658288cd15ae22f4583804315f61c045758aef0dd22bcc01a80310e2a296c5618fa9259a2b3c563832d1ca6330c7084a5b960a22f4583870115d619644668ad700862bec57786d710322b1c05e8ade9483178440c8ade85071cb4b5682828e03232c58246e996161c043748ae3006a00cc0498fcd1ab21bf419294cb1422174c4be830d159e0d441ad8acb212e2b1a51bca5b0dc91c063808b0a8fc3205c581470195de29043808b0715de00d440987971c022c0c65d88cd1082298456b877b15a51c0657788bd146d1ba63f086e9160e1c0458488c115aa2bea584c7010dd22c1c3f08aef0dfe1c0c3828afb15b62b1c758928b15962bfe40e8ade8e031c043f046e98fc21ba4380c70115fd1ba601b8b0915ce00cc33485a113b632ec3748b1395f6010c58247e196122b9c01a8033006e1f8457f8b0f21d21682587c6690caa07cc0888aea96171f8457f47018e022bba584c83f160b2c0c4098aee95ab1bfc5774aa9902e2b2a374c035006e1e5c3744a9b8cbe2a1e01980370b41290657d8043146f204c581495f914621da3f0c80d15dd1eee10392b1069a331a316ccb117450a5639b91aa843b31140218c46810f414461c40859cca024a041d1971ea9020640b8b5480cf170c78c406598ae31245fe8bcb16e20a5461c406392be2e8a028cbf11dee314a027d1ff2de24872026cd57009a20fc597404d812618b4595808300c601940278067009a01440408b3b1a1e2d1c10e8b0f010e2c2c0428b4f022222f459996dd0b862c8c72a8cc4810b343c5a380431686018c032804f00ce01340288081010a2cea043cd0f168e010c5a1806300ca013c033804d00a2020459d8087169e021604286ff166d021e6878b47012617e410e8b0f117a4442042c62d1656020c0318065009e019c026805101022cec0428087153518b66ab821d161e343c5a3806700ca018c028804d009e02f469a96668107343c5a3821d161e020c5a580431686371c58f836d0c5a2d3c4518b330f762cac2f38d2e8f77018c032804f00ce013402880811676343c5a380831696010c5a18dc7163e18b45a788a3166620f4554821d161e3f8459187090f2e20fc59788930cd228dc7f38b272dd62c2a316c08310762d2a041cd0f168e08745878b0516622c7c5a1836d0e6a020c59988992b222d3a041cd0f168e08745878b05163e2cc45a1873506da05ec04940819a1e2d1c10e8b0f0e5e02044498c8b010618b45a58b0516622c7c5208b428c5b020444987bb1a1e2d1c10e8b0f008635bc5a188a5163d020e04087bb10e208745878d0f168e1cbc599866311320db45438b4a81031eec438821d161e343c5a3872f01062cac3168b131a4a14ac2da8b4301022ccc6b48b090fc227c41e18d1b256237dc58b8b3f07b6212c58d40819a1e2d1c10e8b0f0c5a2c4c2958b430e5e34940408b4b010a019c032806300a20134043804f0bf62c8cb3387690e2a3554a3887e48107343c5a3821d161e1cbc0418b330bce3494589862d8102356a041c081169608745878d0f168e1cbc0418b1f06da357c68a408381022d2c10e8b0f1a1e2d1c39780831a4a3572041c4070d2e2d2c3dd88711a1e2d1c10e8b0f0bc2048c6ae40818f7608745878d0f168e1cbc042806700ca018c0288083009a013c0218b4301023294543910716662c7c2da862d164e210458d83cb0fc22cac7798693259a599c5918b171616119438a832f217a446420d47e18106021c5848f2f1b5918b658f8b330f7621c410e8b0f1a1e2d1c3978e651f2e2a9c5858b2b00923b3c1578b1681031eec10e8b0f1a1e2d1c39780850102020c192836706e20db41ad8b1316162c7c58b83d1083626544958977168218b459581e313de02f466d8b33164e5934b2747bb843a2c3c6878b470e5e020c0438b4f02222ccc67f87bb169622f456a883316160d6c0498b171f9a2cac5848ab28f772d3c6878b470fc25c143dd47e19a1e2d1c10e8b0f06ce35723ddcb431fae343c5a38b4f02222ccc31387bb0126346458f8b4f19fe343c5a3811116663f5c10e8b0f0e5e39946af8b0b165611e442a8b168f7733fc6878b4702222ccc10e8b0f010a019c032806300a20134043804f0f1a1eec554875d0fc228b473194e50b6a))) (q (q (ReplayFast.packedGroup 6 0x27fe026900c8f3701343cd42cf809a0b3a4f7c031009a334209ac03102691ab6018804d0d5923e601888f8936f00c40268f8687c700c402683e2811f0134047491f80620134747491380620134657490f809a00c4866490b8062013484049078062013481b4905809a00c47c8419980620662478c0311ec523be01888ee91d700c447548e38062238a473c031009a328a472c031009a244a439c04d0062243a001c031009a000a3fcc04d11e11f86026890a80a7013402947a3809a241a380c04d12091ba602688e48d7701347e1464f806201346bc461d809a32e22e8c293233116f66368c3918264e645b885b9819e1aea2dbcecf16a91666199869888032fc42008bec8a833874aad44fb8e2216521fdc5b50b7646bc56241cdae3a3f2c5c34123839a4d040e685b71126048c0eb8ecb107a0fec0dc8019107e16642de84fb0b72210443790e105ee15b42918dd308ed13ee27d85410f661bea2dec729231516661fd81cd0246075c0ea85990e8205ac2dcd29d0125166609181d7096a024a1fdc093039a0fec2cc85b790764ad22ccc89307f620fc09181d7245a07340dc8019107621046c084b50b8a132c3bf886f05e2166427bc31f09ee0c6a2ccd71b0a36311c61b8bc917c62dbc49c8c808a37228496244cba45a3c1c91744bb8976161a25ad22d0bde3c3a1fdd341039b048c44981d70372075400c811103e60fec0e6931106f6340402584cb0a36510c25a946b0b3244dc8b8889b17de2fd45ad912717d219a443991908b33510c680911f113631b45c88c13010e309c0f785b9090d146e44985e7106a0bd4049922d21e1132e9ab93b72aae17c425dc61d08e912d66728533278e13da0e6c11103e6224c0218841107e001425d9671096a1cfcb37958d2b0a3d14b459127114a073225ac8930bf63b2c41e804321ba20d417884b489773b2c41e80431c6608942f389ef05e21cfc25ac86f1dba55ec3c343fb824604440f9889303ae0754016910921ba4c44b378841107a3b2c002883f07f6179c41a82f110de3b743c3851b21a50feeb38869b2d1607344528bef16f6247c5ad41cda1362e3448f8c44824706e445586630246117c9ce83fb039a5b7a22fc8ab1076198a225d09b186a4bac629440fa3f2301a1fdc663273a31b40e6c727136d048e018804d1156198c42281d5038206c436e8847108620ec00283fb0676048c5fe8c4917222ad4631965b18ea07341e2870503de0cb44ba89790576260c6b982810f4a1e8c111840f07020dfc0978129025a1d24651845f0db50fee4558663112606e46c38fed01f60f06672853307f603c219dcbbf176a22ec4598bc700862f2a194cc4f2a5a31aa0e6c1cd11550c069aa831a839b27fc65688930372075433181cd1076596c672835106363e2c1fd8d5901e10736331883b0399089641988350bd61cfa0e6c7f90c9d048ea6188b326b1029e68d8cad1b3246e2036cc8718f231ac5c78c8117921e5c0f783db2449019e7068659144100de38f8dca806b36049a04033875604ea018cb0b006223b40368ae3006600dc01a8b07108a2b9c58785a0806b00d4575803111da01b454d8ae2806b1ba4579822515b61cb42fd96d3160900c63748af3044a2b6c396806d15c600c4019892702462b5c01a8fe111ce17ec08f8f9f158e2b2c1808adf1586529c05385bd020500d60918ad70dd22bcc1128adb0e5a00d46a688c515960c1457f403582462b5c3748af3044a2b6c396803515960d8c6a58aa700ce2b7a01ac12315ae00d4049406782462b5c4668815160500d60368ae315d62c1c32f86e915e6089456d872d006a00dc1828f2d0bea154c46683c11586019c5674123924e089456d806d15c61ba457980350066048c567832915d60cec56196c715960c9c186897b12ee251452f81cd0b6e2b7c182844b12ba2c1a225c8bd0fc1073601980370b3e2a3c32f81cc867700c40198197065e170c08243298246254c3748af3044a2b6c3968035006217ecb698b03102e2b2cb63802d1b562b9457d8ac71c221c5c57741238dd22bcc1128adb0e5a048c2fd96d31a922aa4581412386522b7c20389270dd22bcc1128adb0e5a01b4571803100662bac2db833b15965b1c1a88ac30a7e2b1c17181231082132a19dc32915be249c1128adb0dd22bcc0198a9f07ca2b0a194c9270dd22bcc1128adb0e5a01b4571803100664a3c2fa873b158e35245618acb06522bac2e1853e8653089456d86e915e6118c3f0422580da2b8c3748af3006a00c40498b13067616fc2e38aeb158642bc1948e6515ae2b1c166844b12a638441128339065a0704565903d159d112e0368ae30676171c56180930b7e2bac8578ad70b322c1c01a8cad089619a4573923b15962c34567910b1609112e476806d150e2b8a19dc06d15c616645838b13012612cc3748af3006600dc19d8ac31cca2b1c391844b15d6197c8308f8288972c145898599160e0cec5618093215e2b5c452806d15c600cc8858841107e40146658ae6867716645838b130fa2024c0368ae3006200cc01b833b0cd2197c5738aeb2aae362422c80a1065212ec4df893102060c94359883f09690ca61948b12867701b45718b13096600cc01b859f13b635cc4dd833b159617442258aea8ba32c4c04986e915e600d401888c70be22b5c8cb8ac706821c0219dc03700da) (ReplayFast.packedGroup 6 0x1d640498c4d02822f048c6935b01760a4c3be806118ba5ac457f8df71812298473f803682832034931883b18ca317c44e80930bc62d9c4108337028221ec5288a5f18b636d45854141901a20ec63283db10822f6a009c83b101a2fcc0a08c5f116e004c5e08b0f24c6024c38f85e316ce0d141d08759154229b463283d111ea388452f8a5d14c629944bb8db5142a398c47e830b0196031c2b085dd0c8a1df462e96b109ca138c3a782a1036a2b7a2b0c8b716ce0d146268add032e59244134141901a004c5e08b0f24c6024c38f85e316ce2fcc1a283a1154229b4408880b1042375c3ba929d1076050462e8c4d15ba52fc63284e1032e15841e883792462105c20d808f84f2023a009cb0f101a498c049871f0bc62d9c1d0883b18ca004c3ba929d18ba313456e88410ac1004e4068bf31076319445092631042004c8708c5f18ca1d6441e87872d6221dc1498a6128c239fc5834013901a317c45b809324c6147ca5c8012961f203493180930e3e178c1d08a6d0c0a2c3c41d8653012616448918afb21e2161c2bb85ab2412114436484c122b52c3e5368653101a024c38f92630bc616441d08605107621748918afb21e216b43658175246d1c7e5368605101a208438f894916111c7e420871e9617209c16987208e3f208438f8b0990764d0a583cb870e42382a38fc871101a2f6c61783a10eb22a849318a6d012620f44328c5d09ca138c4c48b670b921c7c05d8dd718be5ac444e8df70ffa297450a874f13db09744d7c25f079d1c7e4069263074221944c48b67107a31745ed80930b1a1c7c17f851f05261e1c4d784b5189a15848c683f1178230945c349af9812456c7fe801908a2316c8a6872b1c91262604980b929de163417f93af0e0f456c31bc2930032076a1d0d26314da18144068093108220ec632863712921c1c62683a1113e02e4a778c090e3e0d941a78361039a366464a8d1d1f111c7e406883b18ca20f462e926305f633641c4872481a31ba4482838504ba097c43980d111c51c1e5368605101a20ec6328637129230bc41e8c5d09c2138c272926310822f6c5508093017e36045f9872516ce172445090550712115452f850b135e25046da8c5f1e46493c38f8707092518de406883b18ca20f462e92631082024c2f18b67074202fc2ee8bf3282a161c45083450c6e194c2d5847d08a2262446780b3097526264108c5f12c2450c9ef8a5f18b636d46538e87181118de4068bf3068a20ec63288a10d2e29b441e8c5d09c2138c5ed8aa110162084049857b20aa297c52e8a611b6a267473f872507120e341c784550a16014c4e48c5f2d6227b44b086371d0e183c2af812d13de1f8a4b0c6fd2e5a462c6434725901a2f6c5f988a120aa29744ce8983282a2a84536872512c10e864068b6714da20f462e84e109c620ec632926310822f6c55086051022202c626912315ba227c2b08407076221bc4688c5f2d6237dc52e8983133a28544a1823b0ff224144c483a10fb30e04392c37f0c16193a2b0c89f14da1384271880d17b62a845f99415068a065c4b98a5f14ba298c5328db51306398c47e88270d561abc20b841b0c160e3422a87d9070a25944e4825d05a21c942b04b058bee163a581c821128236d454788270186321c95587208027317c62688210bc62d9c56e8197068a2bfc604972d147e004a57fc47120d52bf60cb83451b663a1a4b0cbdb17e650541c0896120a929b6536883f04912bee89185dd185d11a628084688eab070c3aa45c996ce172461747558eaa31ca561c31f063a078c5614af3a3ea027a577cc55186e4c5432a8845188d2bae2ac813095cf28546668c6084eb26dc482887f14ba260c1c2419b8fa2315467681c51e02297c70d8e3b08fa298473f8a5d142a26743c88871188e12cc63092f30eb615346668fe30f32521c272827515ce066c2d585df0125066e43887d125e621045f18c5519da07149408f0114ba28543c88c61199a06d4623854d09ca1d6c52f8e1b14c239fc3cc8e4b133a2ac4575864f0c42066c40d94ef17592bae61b8ab116de2b141e78f8e929f253c4724ae78ca63154558883f1082311c3458be30b2212444d789430e0104768fa811c926706540c789330dd12b965f98ecf1899197661e865d17dd2b8e3cb8df11fa9258e6208c3d180a1a0c2df84890e062d8c7af8efd13b61e3465d896324262e0a56fc8eb11c92b6e81a8c3095af206c62d4397872e5c4a561c3c3158509de5cf8b9b2dae2d5209ac27702692b5647186e895a7317c0218c6295a321cc374403f98b62fcc5c3803f17490ba65c0810b16ea2d4c5be8f331bce0ba2565cacb172105ee39a836702f52b3eb6b8c08959730e4b6d8c12953f2e0454f8b8317122e345a991f316f92b1e6058c3118822da406785c70ff92b0ea1086e2955338dc43b48f798da021c33e8ea911ee5d0254fcb8d112e2e42026c04d18412a6e0268ad0826301347ba4031809a00c409843cf806201341e744ad809a00c425649dd806201344ee43d7806201341eb419d809a00c40ce4a87806201348d146b9809a00c435c4455809a1152051c04d0145296e02691e882cb00c40b241338062013409941c9809a00c40e4401d809a00c400e41f9806201340fc40c18062013406041cf809a073a520c04d00625cd22acc031009a1562510c04d25d9)) (q (ReplayFast.packedGroup 6 0x1e1e049858922da21b40ec82fe8e27024c275ce93094213aa2b1c093055e1bf43e88d610e26321c74984eb9a0e060c8a442af90a21bf40498043108247448758005055e3f3405e85e11abe56a444988bd1a063d946a4832503e61af41e589fb01d20f845698c4d0ac62e1a1f0c3e10e2e2afa1f0cb8d0e0a31a2157c6fd21d6024c8e8804307c213ac2fa85f9218e340c0248367191622f40f9877d0f0e1c546298bf9186a31a476782af178d1e1e6038be91806302c76782af176d1df65ae8715213513ae1f08841000a1bf4875809323a2010c36888371a4a35240f983691eca1df4275901721351df65c08717186913ae2758c5308d6170c3ca44eb8e2e3e9c7678b7687c31bf4875809323a221445698c2f07c21b4441b8d251a9231941b4901708172b945e043e18dfa43ac5f9809323a231344288ad31176210400280430b6a17d42fc8c091a062d9c2ae8c8b032e22f4632865f1e5e4152016c6fd012600b44099341268e1df45e082a906ce5bc46458d251abe3c5460485b50be249dc5b383e11dee58645728c6487c3204c62688932682205c62f855d0992102c32f8e3513aa2acc4a0818d13ea297c7de8b4d0f8e0f84275899f11cd1326449880b11be211456c42a990261df45e09341268e2e1c3c3836306d22d9c1548c5f1a0613243858c5b0d7a49dc408884502222b644054811a4ee13244098c5f17e62f049a08c65168225dc4ca8a5f164252dc002884d12910aa6409934726821e1c1b48b6706c62fcc1928b870efa2f0437e8093007a316c68081ef06f64a2c6268c650cc60f446d08dbf12ee13c44ca884b1da100f6409836916ce0d8c5f99195170e2f04049803d035a3134459880b185e3f342f088c118ca0aa47498d070ca6060c7b48d9317ca1a42154c81301260d8c1b48b67007a06b45f98c4d1166202c6178fcd1182319419285e107a2350c52781971812175c1548c3f224639a2154c03d17e62124154884d27122f6a405cc4d17e62b9423c81f3108a30fa3c3c6fd012620dc2fa8d01012e340a3bed341268e1bf404983511a92357c2fa92770efa340453f8d028efb204c04986fd1a9217d4604873b00922d9c2f885b52b0a224c1a8877518be1c2462d842d055d1dd64098c4d0a563bdcb0c8c5b17e631940cb8e2f1d8a50544268c3e8d5b065c7a386ab09fe149c2eb87010d591c96601872318691c7e5b48c411786189c23c45cd8b9a301a383cbe90e462fe22eacc07170a1c8c62945cd8e22313a2b0ce531c3e3682016c01318fe00b42b08c6c89f720c446a84fa8ac3024c9a38c630dfe1c0c3828d2118262e442fa929e805b004c63f8093268e318c01685f518261c7438a8b910a563482016d3470dfa465c6a488371ef20da41b18d21005a13ee761809a84cb1644132440984024e4a18bc317013d004e405880d0026318a1fcc52f0a4e12f21f8c9210f450e861fc89e2866b304c61c8ea909f6102448442a1936e0e12033c6050cb2019c43b4165972625cc5bc4141939a1ed48ea800e812b138411d864f00ff182c0684037a9c22ec2009ca6d0c0a203441080930026190c19a8f7d028200dc52f8560806f20ec4068335185e29b430280930026190c7be85cd1282165c22689770282317c0b28c4d006e2fcc45c916d04e6498c32590e10c422a8463283a1107a29745318c5d133a398c270860f21e6170404a8c090312065403f86e902762e1c47192651781059640680930026190c626803717e622e419a85cd14da18147be8c2f24c618845b382a1068a11e44fa8bc102822c0c62f40378126004c321880d066a173453686051efa31348b6827324c6192c3108aa1104200dc62f88b507e22d9c41d816518c90fc6049801324c6192c870934a866b203404980130c8631348b682730c9618849318a6d0c0a20840a08c5f0e0e175441d8c650e3e02e496f92db231a3024b968b8717820cd41f8471f901a313462f88b51542498c410809316ce2b740b2c16521222e1c3908db882cb28ec5228d1b1cc60a940c981648bab190c2ea4707901a050404980130c8645b4931864b21c218845368605066e175641d9122866f20345f98c5f10420cdc2b0c3a116110fc645a8e390baa28fa1d0c80d189a317c45a8df708c10cde4068c4d116a024c9318a5d14c62674731860f1c720a840928c090172240423682ff03ae2a5a150cc4d16ce2b747144141901a00dc5f980930026190c626883b18ca227c536860522461f448b682730c422a84405883d108231745ed84e10e4a41541c78a5d0dd2014c4ce8a15143e183c3278773025a0f8c3a74037901a024c0098643189a498c41d8c65113e29b430291230fa245b4139864b21c22a8416e88d1107a210462e909126962f6c27184e1170e2d9c56e8de9068e0d2c5e08d1f14be297453189771b6a26747318d391cde250c0f588f88027498c536860501260e8438f8013006e1dfc6eb80bb0b124e0c1f8858d0bbe1c1a01bc80d24c620ec63280930bc62d9c62f889d028200dc2da882515ba176c2c48587107a302428f8841096a11b4848829300e20cfc55c94a88283024c2c8865322462bec46985870d8e147c29d84c10b5500de40692631076319462f889d0126178c5b38821006e177441e858712c2317428f8df72122297c5c38db51b7100de40692631076319462f889d0762) (ReplayFast.packedGroup 6 0xda41b191971a9200f427d46d390262d9c4088b8684cb024c2f092770bf217c42fa826510262b645b3880b17811a8604985e124ee17e42f885f50b6a21146a6826502cf204c0b3468d91622e42337c1f3273621da2dbcbab10362b4a2b4c3cd2e9a087c11c868c8ac730bc5f68b81123a30ca235c46b186913062ae91e71b95118652f8a6112ee39fc6e5883888b72d845f68e0318050e5e5d28bab17322d545ba8b9b1742196436b439596ce087c0678af0855f228c76c4281a266314c603972516ca2fc45c28041146908ae5e08bb5178e2d5c5bb8ebf0dae2eda10fcc3f12962f020a2c145173107160628b6e828b2e542db8b9e82672eaca2888c2811f00141e58e79248900c63838b7a805b00b442886fd0026024c04793e5008647440998ad3189a2e940a28d03170e353c2fa870b0da220c441b8c5b03e6224c46683251eca4e340e280f7156e00c449b8c2e80630f444288ad31542197c4ae8dbb1c42297c52e8a6501a603540f381eb1282267447e8e4720ae0e5c20d84150b2e0e54350883f187e00c423041c58086051437e80931a0617d441888cd1eca1b440f98133174a47446268b67107e30fc12c88410009051604986fd23a204cc626885115a602f493a814518121c242ae8c5b1cca10245b3804915062f04b538c4d17e62b9445d819703e62acc4228f7c828b024c8e885f52c7657ecb6e86d117822d9c4668ae503e504ce04986fd23a2010c40d8bab17461c5438b8b9b16ea17d4b1d95fb017a1b4490b8b9516aa49d40f98ecf1731023e0168013055e33a401682af0026023c6308ab1012621c40a28bfb02662e3c390871d18220714310863d22da190c623827318aa52fc577821f10822f8c82a8a5d14c629944ce8e6311fa250c11593d516dd08aebb986ac843f023c009802d055e024c0e28643028a45b4099872118f219346eb863d09be31845c7871d1822051c87086fd0e0a31ac5fd858521ea0becaa681d715de3154310884110be2f8c404854f098235f4868845a838b00b404984df00260abc099872118f231845c7871d1822051c870870518d605145fd8871011e30dc55886fd038a087c41f850b1082311c62a94bf15de20f45f1897329de0fec6398a5d14c229945b78a39133a0a0447e89432ee6067210fc0930f02375c05d82ff16323c3c26186f6838b0abc6308b8f0e3a30443908c79012607146eb80bb0b190716049883f0a1621046238c5517c653bc2c683fb16de02841a0821e828f192c3bf847129a104ce009802d055e05145fd808f18c2137c04981c507120eac87083b9076e2f8c27e864b045604cc0a3972d08e217bc2b490d310d6148a0a3c01316de00b4049864b186e1bf426f877f107e12d42b68c471822171429186690e0611bc7048c6b1792081c7cc413380262dbc5fd83cb10e230dc5588c55297e2bbc56281971b5a28e452f8a5d14c625044c18e630b2e0e04355844d0c16051c099422b812602e45fd83cb0c9621c461b8d8107f6163462a94bf15de11bc6d68a5f14ba2c544a0898303aa166c1158380838b004c01682af028a2fec0478c61012607140fb8013186e00b437e8b6f0ac630442e2870318d61eec5e48e090cd220fc62345638026137c04985630bde31547678bc9069a50e417d916d0176160c6eb94d100c1158e04985630a1631547678bc9069a50e48b68f0e8ac7024c3c08dd722da02ec2c441c5855e21c495a81c483ef02e49d74145805a0abc009808f107e311c41e8093055e05141d88c370c0a19a40fb8b8f0e4231e49a585610c8653ac25a456196de024c4208be311a20ec461b8ac5184a2f248c6834b017613ae6eb886f22da0b746f441f781260abc0a28871186e1bf40578b6f03ee224c46888d3190e1d5456287bb1f1e033c5e441f786be02bc1d882af012601cc64384b713a200440bb87be80e70ec4039414587623184b968c1111a21c743818b8f18d601ce84880730c9621ba047c013005a0abc63086fd0126158c63c883b26860514608871d0e062e3c635808f107e20f46238c7309c613840fb83b105a60b7c848957d10dd07de04989cd1c0e003c0b1884117c620fc62392db16de20ec9a18ab117f61eec5e481f718aa190c2ee919b097507de19783cb032e229c4b98a5f14ca25dc47e841b082e3c5c22a88e6811f00b404992db00262dbc608883b15620bac42886fd1126233c4688c5519ea2bb45fd81970f762f24813832f11ea297c5318a6512ee398c47e80cb06121aac04485070836105c14d814f11ce11540474145805a0abc04980130ac620ec9a18c610da61bf40a28b8f0e0a13ac6354145812600b40098c790dfa1c4c63581450bbe190c2b7929d119e19bc78741458026024c96d8b6f0bbe31e462a8cf5028a20f463987a103ee2bfc78790e10f0221ba0fbc09310822f8c41e8c73107e311c62a883b15621884325916d10c6247c848866f13e22feca5f854f1e8d05160098c790126177c3c380bb1bae4b6c5b788d117f6065c4498ab1028a41ac57f884108da43840308be3107a20fc038827305b6076414b8d45287231cc62381b104a60c944cd87a109ca138c270838f04e90516009809325b62dbc63c88d117f6065c449883b1562188431e916d10da311c13981d928c22f24813832f1a8623d42b0899d14c629940fb860f1cc623f43568145082d)))) (q (q (q (ReplayFast.packedGroup 6 0x211c42581f31556470a281d65b102642c2280c0930bc216bc013850f0b5513a62eb8fe5136a26ec68d89f7169a2692040c08116e105e601680930af605e45448b5b17d22fdc5f78bf10082175c32c84e10aba37dc52f8a5d1372267450a8f27128608ec02989aa82f300b400980930af61dec1668a6114ca39fc47e8e0b0fc6415c49e893b02f23ecc62841798a061dec52e8a1513060f2c166823b0e960dfc1c7805322ea2a742148a988007024c2f0802d0026000c4288043107a20fc420883b017a34340e881c3000a07cc02593f902f200541a88d8710be21848c782f908b207041fc8aad213608745c68bf918e2314c60784290082175c0cb83410582328425643f9800a0fe46068b7d18122fa4a3e891c87f30fe45b28bf114ee2e121fcc3f516a642fc5c58b8316f6175c6fb8def05950fd62ae898b16b62fcc5fb85d71fca1d6ca388b24802b251ca5896f92e96262c2db4003812617849a383511a92361c58980ed07ea348400a83f91826000ca9a873f09d22214443808b20ea4bda274c0930bc2361c44984df03e6237c8488b970786109476a9479267e11f47dc80708007024c2f09347162603945b88c570bae318c6908d87112600b434987f709ba2ff48c481f300064e2c0e18c751b96289c51189b91a362acc9674003812617840169347162603945b88c631b0e224c69086930fee13745fe918918ae175c94b85910e8a212c4248005189209ac0018a5f14c626e47318fe51faa11643108586800707cc3fb86dd0bae34849a38351005a19bc849912b10f614c447380030786267c4d985331fa208344dd955113ee111c7df84e887f34d1c04983f5002a34842f08b1301ca361c4498d49005a204c5b38c09189a175c2ae89510d261fdc10d8041231207cc587884b1092001461f9123169a27d44f989f713e226e44ce8e7f1a360fe47f289432072281489585012ccd2c3e2ae885918ba070c6e58a27144626e468d84bd15674a9c6fb4951902630246908c4d0aba224c9a3802d2a6a2a6c4218887271614cc0f189509537204c6268c09005a07cc559884915350fd604985e1268e2c4c0618d8711263524016872716162a2c27388c12a6a1fdc02581f302f22c3c4098b67181231345f980410bae0d0429f892d124e24ac65d8d1b132a0fd47b98c5d10960012589c5ad19ca35dc2d7818523912c3e04985e116e2304c62b8bfd232601042eb834119aa00b4049892d124e32ec68d83f518ea212c424800512e63122167ce1b1cfe38048e982cf20312c2e2f888d51b0d2c2644c8b078cbe38bc81984869607289c5118e1b1a360fd257dcb7118da304c61c922923212bc66368c13187248a42434acf8b6a024c60195390ffa3a824a8c9511c9a1b8a55fc071236e482a28ec51d2146009a55bcea7231e0284a6790c49567204c626912315b22b8a54dcc0918ba1c3c9638c3e952f024c7968a512a6a2d9c567927694a329440494a6d81262dc45fe8c6d1e5a304cb6b8c3914a32a2c9a34a3f9a4254d49c5960b1c4d28d640b8627240e1e145cc4a0186d23c5423884d31935082e0f9803fae9a082c40d803e93f7194c948932e93c7010c05e96f129492746002941507964d8a4e4c6f919c926b62eb845a92c3170c7c9494b96d2313c0218a6314ca398c47e927d171202f4b788c312662170c1724921a91a245e10a93a4921f301432a8c06920317d42da8c2d185640745f68c031176372c51482ca91f328a46e548c398b630bc7be8e75181122de4ce8942916b4fe400281f3038622d465d8a6110ee21e43bd8e130cb22fc245ac1f327f243f400280930bc2070c37086e308fa078c2d585af0ca6060c0618ff90d22297c43e89770a665494802913326fe57b448e8556916310a462846f98a6629640c086f890db5bc42fa80431aa64a4a435c02d1ed6525c52f8e1b269a15645308e7f1fc6297450a899d130625045018a63237a50c488b87dd1b961f6c27284e312865d643a786e913de193c601825f11c604b434f8095204a2432297c55d21e64a546188c33152a14942974857a136303c2eb93268f4b19ac54d4559a8be30b2133c267178d14be0ca818f0ab113fe27084e5005a04b44db8129033a1e94ae142cf85360b3a248c0b922da21b43ca444d871e04a48208416859715747284127889a14bc73f87970fba392c3ed82cb09fe157c4e389c9135a21cc3808491024e062c1ea80cd122d20963cb88528d0f1a1c902481180be33222b4cc0917e622ec53d886903a50fc69a3883d038649842db9347107e024c4668f850ad2250452f83cd0caa257c41d81f281570fc405547ed83aa4e023cac36525b11e1e03885888e430d2c5fd426f80be20f413740e783e649dc00280e710262dc460993350b8e420a073cb67170e2f04604930d01cd1c4e5b28b5b1176426a115c22b177d086e4098c0917e62e1c5b3809303a2086a293d31102224e7226ec09318ae4a5c3f68a2d12b63a7436a91da89933484449809310262d9c5c38bf304321af40e88c09043731343f6855d145a266474e88572e8508664098bc116ce49dc36981110991019693b8c6316e22f2c5fe8b9100ca04440f98087043501965b88bcb019e2ff46248ab5005a315c03292292326170c11c86291566275c4ef854f0a4e2804498897d09ba14fc186890f08b2086452d86da8e0f) (ReplayFast.packedGroup 6 0x10c32188cb211e161c804811725ca427a03fc00302f201fc41f927680ff024c03f800302f230b461584f10b7a010c41e8841186a070c002877b17da231c93a45bd800605e493b44f180fe000c0bc8c2d17762d8452f897724ee024c2f88a95008620f442088cb23a230d46198005106a138c27283db064a0c2418580cb018e1874618872f24ea446c2b1417980fe000c04985bd0cee1a340bc8043107a210433881c3000a301c60283db0be2232c334883511020c9452f82a192ee3a020bcc68d0cee16f4438800301264d1c0bc82a10be2446c3d78a5f14de13c442590050fde204c92c47af819e25dc4a08b4117d21ebc5f747ef812617c488d89491386171c60442a18b7a01fc150468d8cee16f403f8003107e2124426934702f21a34150c2a118ad1a3600280930be2446c2788ee314be25dc7408f29226513c604985f110e2070c67084f08cef16f403f800316ba5a4c338c093008620f441f8841038600141ed867114ea2d945b58b630be2232c8e884e309ca19a441a8881064a297c4bb8f9d0612288406a80d316d21cbc5a981e703d62b7a338c841000a010c41e81c3107e004c2e386711c121a34334821c8ce3210400283db008620f40e1883f012619c433b85f1211e0284ba5810b8b8e033c4388d2f064a0db4740897b125e251408189d50082042a33bc87117463dac9ec467190820014021883d038620fc01680930ce2231c46683a906c619dc875823f13f919c62e38bef0ce219a48c88bf48d1b2d0470f877a8ce3024c5f88bef0be219a48cb8c2516f516f603f802d01262d5c5db8bbf0be257dc021883d107e21048e88bc703862ef4002866923222f0c397974d2c4e446c5bb82d9176901fe34685bd16ae2edc2e195f71502197c021883d107e21045e38bc503862ef400288a31c6a138427287c70ffa29745318983133a28547318943047601fc71145bd8d1a197c34b80030b7a2d742e189d51282297c3388043107a5a92338c5bd0d1a1a5c1508c128b7b1a3432f869710e2000c01685bf0ce24d1c0bc82a116e212ac4ea83631282297c4d88877000a212c2de8097038519c62df865f005a010c41e883f1082070c00283db1102297c52e8a6114c6250450a8e7f1cc62754338866128b629d484d8b6309c21574451823b02962bac357468d800649d40018c0317762a5434b8871005a004c049857b05d61a3461c8043107a20fc4208c351866070c7b58c2b000a157445184e11bee0abc52e875b0ec2267449e894300a51a36001926e85430a84409830795ca5a4a150c81300064d1c15083068a1f25847c985bf16b90c1e4098d212d2649dc0aa930d181215742e387ef128227d452f8b4d149630fc424830685430d8c77b8097152e1fda0bcc1791026226444d8c4d012617c488d8bf282f3224c04981790be2446c4188bfd0a4e1c9c39a902082f3224c438939b18ae198c75888a719f22e443938a6c800705e49a3817912761a342878003012617840168851107a20fc420883b038600140f9894703a252c4b7c974d0b6e50341e688fb0aba0f6c45184e109ca0abc6df8d430eb61d843a581e713062a8415048b587b6245a140d011218909be67b88e482f324ec346850f0006024c2f0850103a211f40bc8d59112609bc0f9828113461fdcafb9693243a0554690802d01260bd425ec3330082175c25e89b51372346c6568a2709ba0014425938b03861f6a26ecd1f1fa63e7217acd21252e15749ac428184de07cc04981791ab2224c001868d0a0211f428781d1127600b446f8c9d107a20fc420885f05f2070c771918f0382297c22c89b907f2426c5c68c53181e175c484426f812605e46ac8893116a143c0e8893b0d1a000c2f0802d1076186c3fb8d21099209ba0bcc0930a1e074449d868d005a0d8c0bc883b0fee3484293821b04df304c6318b7109ba2ff20bcc3630126143c0e8893b0d1a000c2f0802d27f205e4690821b013505e60f983630126143c0e8893b000620f4420900502f231345f88c53170a099e48e8c5082f300b4001850f0d1a24ec04981d1064a0d8c0f993f9107a070c4208005200a3b8c5308e7f0502078c5318e6314ba285452f8977107e214428088b50952129c2f082671f3a030c2d686530d2201dc75689b305ea01c40df825304de11d42c3862102f2426c60785d702bd05e614e8ccd02f22e1a140cdbf04ce0a0245ac0030d1a140423e80930a1e074449d802d0e7e357c7e6832506c6224c281883d107e210441d88b5280524ee346850f0006024c2f0802d017a24ec8cb83671a4a14040e895351ab211f444989b31e62161c3108a051086211c30d938b038600143708a09141e293c731864910264e245f94a058126178434680031276465c2808d2513663cc42c3862106ce356444980bd2a6a143c0e88d2105d607cc02793752d26055454d909115c618ec13549b381261784753851d0b1524ee11e80928d1b143c04985e105da1a3405e8707816e4d1a346c50f01620bb40018093209a4d1c4a394b12df220f4420883b27da070c00281f30bfe262cba5441d8d1a001420e8b95202a2e9c71383db1da5143e00180930086143cb2c8531a09a4d1a287c0430126143c27393468a1f010c52880030126178489993470a0211f428190850e4e1c1a281c7f72bee00b4a9a81ef0dca28444be83090a06)) (q (ReplayFast.packedGroup 6 0x149c15e44698006024c0bc85f9020a1a6c1a8807f03e6137c6a68e151b0a156437783af1f72554215ecc57005a004c049857b2d920af440f89a108d10fe603f81f31086070c42281111076211c0028179012617e417a8155102605e42da8c5f00fe07cc42181c3107604444228003005a4e2c2de42f58b6a00b40098093151a2d74603890f18262df46068ea1181e189c457875d123e27c451186ab032641940c68fee820b01fc0f9883b243a01fc0f9883b2bee0fe417a8363012605e42fc85b500fe07cc4238005108620ec0888845000600b40aa87f72d260ccc02080cf2dae54d41d681c31a424e2c2de8ab52452312463a89d513ae276c4ef899d142a39fc498874f1b960414351864e8b7b204c4578f7d15b21302278c4f118d116563f9859489e3313c6208c6716da189c32a84498eba13021fcc07f03e620ec001927685eb024c0bc85f900fe07cc423883b02222114001816684f72edc5ae8c03180e561c5f4417980fe07cc42388431076044442280030126186c0bc84f104f6059e0aa9277243a16fc0b3848a84f7024c278929f232e070c29396ef2a6a055493b921d271632aa0bcc07f03e6210c41d8111108a000c01680931a92361c4608883038605e442a849715f62544b49417986a201fc0f98d87110e0c7429988431182070c4498d490c3620ec08880030126012c3f5802d09be1cfc0aa92771a4248743fb938b2d260834377855d0b7e45ecaa88457144e116493c407f800600b426f809310e201fc0bc835104f629fc349844905ea20f441f88410386038434d8aaf014201c452c86ef08ae11642c1846f106a343487088931196373c7b581c110ee0fe452f8c532136303c61a8b8d17f224ac2df8dd885eb09ec224807f0d26012c0bc8a7f06a2000c26f8093243a0bd42f890a9106a10e434d8aaf00e2296437784570b0a11bc29785bd063a482c66985ca8b7b01fc0bc83510126000c13d86930096112490e82f50be242a441a84390d362abc297807109be2964377845708de16141078a7f0a4e1fdc690927710e200b41e18609109a212c0e1968f2716204c61f885317e514be904817702ea0c7221cc6c3235d0bd693b835110e2024c0aa865f05ea17e47c5813b0fd610e471e42f5a4ee05542df8a7f05ea4e6c34987f706a200b426f80930d365a4c557804100e229640f186ef08ae11642c1846f1fca20d44da89bf1376237c47685d313ee4d742cd86af038203e4113444980fe09ec349817914fe0d44438800301261cec6a495850d3617c422488df0ab2109418e80c315464e8c2da802d09be024c2c0858300e214bc22b9277243a5a4c3fb847d0b360bd4020905e8ab31a6c3498a7f06a2137c049940526b6160c038845714b2129410794af2576003c95081750875112603f81792b0a224c0498d490be216d4001827b0e761a6c53f835110e2137c41e883f21d621840e18f6b05f621dc2c1807114be298c22b89411cc611f467e859708b630b213dc07f02f221c4001802d012609ec39d8d492b0a16d42f888930892010c41e883f108243ac0e18f6b000a3fe49938a5f14c6386c731934d0b4a548c3ad886a889301fc0bc827b2b0a224c0498d490be216d4001802d089114be329861f1ed5112693b81552a6a2c1c90e427b80fe05e41a88003005a024c13d84490a5e1cd493b81552a6a197c90e92270b7e25042438a5f03c614cc67283c310f6224c80486f88a5f14bc424870e8a5f112413d8003005a21c49cd927702aa3484a9a921d11ee1e5c77e444984f601fc0bc83510006024c2f890a9161620d429383f11a4254d43cb8871005a024c93b873f2a6a487447b8a2b145e4644b3643f190923dfa13dc07f02f20d44049827b0be234b213dc17900fe024c13d84971a7909ee0018871107e3dac4208005008620f40e1807f02f20d440168013012608fc3318ff914be298c4a08e1b1cc615642d288570796252c37181e319ca296427b80c3289624544308d870b6a2b3c6ff845a847f010c1a8833f119a0ea411f844882f301fc9a3827b02f20fc402180930be2232c41a835b0e7d0fc613d9347008620f40e18841107e01fc4388003005a3dac766881b07e234342da88c287e3206c00288710cc62c747fc417984f64d1c4208005008620f40e1883f02f201fc4388003005a024c8e88d171ed63b343318ff914be29845318a651c3639fc73188fd0ab21694ade88570a5e39e4add860b16c509ee03f86932df2251c03f9347107a20fc42083f1008621440bc800310e23dac0e1802d002652c42db9275281a0f342df895f1146157404c84e30ffa298c1cd875b04f623cc73182c313ba2d9a1f8c0050086070c42880930be242a464c974b0b6e251c4e888c90ef63e8c82b4179a68e024c03f8f8b112617e44288043107a210468688cb0386001400a809300fe3e2c449883d0086070c0018871119620fc7b5887714be386c058802d0c3901fe4388003012601fc0bc85bd008620f441f81c30cee4fe433883f114dd19c62fc904d235e124448c43f194be386c33883f08cef23347c243f18b7a2104002883d0086070c03f80b110a205e400194b124ea0fc445180148ce301fc2de8043016220f4001802d01261876732934d10364d922dec17900fe024c9a384f18bf202dc826417980fe024c08b9347145e413208bc0930bf2) (ReplayFast.packedGroup 6 0x2ac427086e909ca0e1409684ff136e06741f18c6b054e07c439587bb179106de009800300ca101c4558c5510e20de43a28ab1012615ec623884f09c61394270865912e6214452e8a651306267450a8943031a0e341c5845500a6259449e82d1053e0a6c12e82750e9e1b540db418d8026000c55887d881a3000c9b940658006004c9738003080e22ac0098c551562138c27284e10cb225cc52e8a651306267447e894300ca2dbc0688171031a096c1c6837e831b1ba443983e304ba0a9c0f2827482e3000c20388ab00263154049818f025a106c20c8427064a0e248768bac81a319644b98a5d133a250c4c18a6509c21394271801300062ac404982c1058e06740c7812d001a109c30780d1175a18842f18c3680cb000c0098c550cb225cc52e899d1286299447e898309c2139420388ab156210a40cb9773058e0674374812d001a0e14062825f11c5000e0098093000617d40328043107a20fc420883b000a07cc03f81052de206343318171043a314c84d8aad171a31c45fc88a9032e25cc1a084290796113452f8a6505820b1c0ce89770f1600340658c3501862c4c5e341718006019441e8841000a20ec0f9807f039e05c45fb41cf80ca20ec0f98841000a0f2c1834171839e019441d8003012620f4420800503e601fc0c686630bea010c41f81050566070c0168b5b17de2a245f98bf109ca13843ad865902e23c2c43b948707be297416488b70339063604985f5107a2104002883b03e601fc02181050566190c8e882bd099a161a0b8c75b151207cc3318bf110f23c2c32c8a5d14c22994a43899d142a39fc1648943199a1f6c3d188f104be23ac0c6812d018a05c2183c1cf0126000c2fa8065107a2104002883b03e601fc021883f020a0acc0e1802d114a1dec1668a611cfe1f8c2a782bd060e24745b38c3f08523132183cc4311622daa15ec8cb0c860a1e32290d2839f000c0498065107a20fc420883b03e60414b7882eb000a01fc02181c3096600b42bd8b8717062e2c5bd8a790eb61394270877b0796297c52e8a031306285411d8ccd04be26dc1c0838f039e014c36d89ab08cd0416002807f0086070c42880932e9616dc4e8877b14be29944bb88fd050e251c9478104850f415c4644105ae9a024c2fa80bd2bf22a4203fc04310a2024c2fa8d0d119a268c6978f812dba5d342db940d064a251c1ed892080cb024c00185f5005a4d1cb7887f700ca1cb439995351a4201fc30d88c703e61e5c0828a07050e19bc53595f6820b21244268104850f024c00180650e66348439695350bea4d1c03f861b03e61e5c1b18f61118e377cb78802d140e19bc52f8e1b0dc61b840f1847d08664d2c9ad8047050e1e4c328428799ca14cc0c080930bea3c3c2c393cd03ae2af2082c093109e1e0c0048619287501fe00180650e661cb404993472de200b42938105108a04444218847038600140bc835100fe53bc8778811247905e69c582bd1a4101fe0828847108605e400180650e66149c3968093268e5bc42fa8835110e0a1c787923d05f22c64299807f2dd10a1e049800300ca1ccc08288432716070c08888450a4e1cb4a9a93472de217d401688110b0e1624236807103ae0be41c48287037e078c3718a111c3623f4513974310265ca2082c179000601943998527012634843969535268e5bc43fb85f5005a07ccb7982b32d260d0421095f706a2490425a805f020a078c4e442b3812643bc48c80b906d23274352929a82f3024c00193470bea0acc0bc969306d23a2466042b38006019439985270126348439693472de217d40168843108e1a1c0e1938b000a0acc15ed5f72dd2204c4c642b39b0e2c4c1d088851dfe14ca0bcc00300ca1ccc29380931a421cb4a9a93472de21fdc2fa802d09be07ccb798341084257dc1a88b13248203b425a8681001e017c08281e30a66056c1f982b30cea213c2e88756820b1e5c3718a111976174c530910f16a207048ce800480cb000c04993472de217d44188d49106e0c941b4919506c6019449b850308fa16bc2d584db1ed222140c186b70d2248d430c8ea680cb024c00193470bea20dc1b1919506d20c9441888931a925bc403f84fb1a42019442288492d5d01fe93b95f70126204c10c837b25160c1c0f9400380fe07cc41d934700fe07cc4238843107604444228003005a024c0bc85b50bf20414b0c8155243a34849c581c30b7a2bec349872f2e32224c350410580fe07cc41d800324ee04141a8809302f217e42da807f03e620ec0888845000600b415e8097118256143bb8155243a5a4ca9a82f515e2078c67283c1157e2aba17ac81315b22fcc61f88b3032e2f7215ec09302f217e403f81f3108e0014421883b02222114001802d03860af491483f905ea149c20083910892195423581971706310c16683410eba1f5a224cc51187a2e14629875d0c0e1e1217ac07f03e620ec001884502220af49148843108e00140bc80930bf2070c17a81050b6a00b470a84690186165427843f996c619545b242bd80fe07cc42281111076210c423800502f2024c2fc81c305ea16d40168449057a2dc45b18b6516d60fe484d4559915e1302224cb91171a2e145c18b8b07f322bc3138448857b00b403f81f31086070c42281111076211c0028179012617e417a85b51cea0bac1fc8c6d18f6312463a84e508d2))) (q (q (ReplayFast.packedGroup 6 0x207c49f88ef0ff2241c12f81290709066e00680130006036441f8c47107632040328c3713d2297450a811d0f221ff427284e310822f8c5b78ab1005a1d6c6668f0b135d064e0098003005a019461b883f188e20ec640811d021231ac2598093012a190c00687d1256a02fc19f87430526411c0ed411d8b6a0254001801300ca30dc0068093023a036441f88411076190c8478c4717c632042c3866918c24f943ad8d8116de171425a846d076e01c40eb82f9064a063c5e4951b067e2e3c86a8bfa831f0f6c9eb8e80823b00343e887450006004c3aa9300812b000c04a93408153250c82c8192812b0034001801318aa33b40328aef186e2ac4016883f108220ec6238be31902138c27284e10f2227a452e8a611306267450a8ae71cfe250c11d874b0c9e241404a87db0d3e332a032c01300060194608800d005a024c9a08c6127ca210441d875b17c632043c880a90bba190c6c08587023a1dec5fd80bf22b6147c00c84512122453419f8d9e823b024c009802d000600340328c11268231843ad80a90bba190c2c3845927ca360441d87d114be280c36d81c1023a4ad405f833f22b611446cf411d801a004c0018c61268220ec640879114ba285466682530eb600b40498065182202a42ee86430b0e116452f8a030db607045308e7f27ca19146c08dd30fb61f742a782bf22a2063c28f811d017e194c935418f8126177432185870c8a3604870806108ea0a5c228885d1b3e0cfc869411d801a000c009883b19021e4452e8a15199a094c3ad802d08b2297c50186db0382386c049864310822f8c3e887450a3e11bc05f807117f606fc86a81e3171e08040fe40a9907632043c887d118aa04e467a82c480db34cc054406580da024c2ef800d000600b4009934118c24f94032883f108220ec3ad8c6b17c632047498d0709421cc43c886530306030c5c790d517f64b7c023811d096a190c87880bf246a0a4c19f411d8ca62f8c6408731171e43545fd87d118aa2c04348895f0df614f452f81e309ae280c4bb84590db60c440e0833f179101b6001801301264d0441f883b00ca31ac7498d0723165ae47dd40658006004c9a0883b190220fc006809300ca190c67a819a80cb1b74032800d0006004c9a0883b19021e444208be3107e311c630875b27ca024c2ef84b30fa22ac40168aff29de41ac787858921c22dbc236886f00e2224c0eb806d17f623841e5877b0d2e4f7c5308a6308fa4a8c093406da1c221bc449884117c620ec848833f017e33d40364065801a000c0099341107632043c8884117c64f9404985df0fa21d14016886310ca1e248358f0f08da0a4c144807105f206fc19281e303fa284465d897d14c234e43bd8721179100360098003012631e4032811d036631ac2ef800d17f600b426f934127ca210441d88d1028e0ec496f818f17c63204848818d10de2e3c67a916d01fe0b745e4834b1bd106ce8078e931a0e1ca43d9921e831f1e044318f0e823b01940098003001a2fec63c809301b24f941d8811d031b4a74285411d8026000c0068bfb27ca024c06c83b1269631e4468806509be0634039818f0c9645b443182dd2b4637a41a581b3036e367c2c0938303ae04720dbcf950dd63baa08ec457036e54c408e92d30f6a1bea0dbd1651d762bca0d9c0930c9615fc8518d9e831f0ec4468809329d621bc3bf8dd701764e0c2c6936703b50636009800301b233d40068bfb27ca0ec441d8c8110822f8c63c88d1005a024c635818d10de1dfc6eb909101762e3c8c680ff17910636468864b22da218c84882dd0e82568a07fd37d14e10366001934080cb004c001800d17f601945f180d901fd04262448a3281ff000c0098c3718f2024c9a093e5107e20ec468821d076232049a586690b8a03fc848864b0efe21ba07fc01300064f94049934107624d2c5b7883b190230dc5c78561184a190c2858bc929d61dfc8d6936f03b60cfa06cc003002630dc0068bfb18f2137c049934127ca20fc41d821d028e0ec46409091269619a45c78561096a1e04285406580064ae2006c01300064afc0098003001a0f2c980402b832e0d0429f80d9020d003600980032602000c9b9800d10e20de42038013000631e43a28093188e213c4678065031a26144c1892b12ae25dc4dc894114ba042482a8881005636049f2402b8026000c63c874510e20de4427818f171e1e8463587a90f1a024c32188cf188e13842718697080e00b45b7834101fe30dc0d98c110b8a01043398f2307c611f44e386fb005631840f186d9044d06ce8c387290ade09f495940ff8026000c5b78c6b0126190c4678407005a137c2ee8dd31dda161c0508c1108b2010407f80c30b5a16bc33f847d2412422c25c40ff86823e7407f84130316253c0d941098c86194c3348c370bba374c2d686cb021205d4904418f8006004c049878d0f4231ac395868f0dea2f240f18b0d1a722eb41978d8116dd0636009800315620e041bf8171825204b4068c25d04b60672032c0930c86000c00983890716142c5d687810efe375c94e8989096a132c05d8c3716de171400c82ff0cd238240ed947917910036009800318f22ac462a8065171e034462381b709ca138432c897314be29745328e1b1306267447e8943031a0e341c587a3175a073c12e825f033a23ac0c7800d02e207120e7c0130006) (ReplayFast.packedGroup 6 0xfe614c8c630e6a2e441f7823518da211c0028bfd1182304c44783a11796544c40d847d175e16ac2d985151c6620bc077c0ef2a7e554211ac8c102221c9c3d89705139a1bd469d8807046a360a1f7c29911820fe463687271bca27341ec87b107de168c44843f9853223047ee86dd260a17847e6849b23120b2e28e827c8533318c14c86dd059623141fc922b084335647e6836d0e7d0fe61fc8c63053231ec609871502222dc442292291872073c8c842cb908a04441fc852717fa31ec6098c630e2a315c5b885d7252e066c0e7841f0fb628945168a151cc60b2c4219726883f210c9c54299883e31b40498c7b18260fe463187150222315c5b885d7252e21140cd829917fa149c4218c7503864e2c3ed8a25145a285473182cb23490a6614c884318e90a665b8917d17220104462811118ae21140cd86250c5231ec6318715252e2ad43a2875b03860a646668a17142a26e44d48a250f821f0c21087df001e30e416482c308990a66631875b16e245f45c88041118a044462b8845033618943148715156a000c8d28a17142a26e44d48a250f821f0c21087df001e30e41648299089b058c72f8ad0883f31ec631884318ea070c20f8a190893000c8d2441f98da210c0e18c750126044462b8c1307f22dc42eb929718f621140cd89db13ce27dc32488c522fa107c3e087c307de10849148c390d5208e40c48bcb06ae396421fd0a7087d10863e18fcd0d121bac948441f98da45f46318111108a066c55a88471352001450b8ccd234a097c12d84e109ca26dc50592290c1d104e5c88baf27b60cf411343f987f2407c5fe43f987f231b44218c1318f61c2408892970386044462b8c7b11764e2c3ed8a25142a000cb9343f98222101c9828e6500961fac9a343f3902e2dd451a8ba287bf134c2c7432188d6314a171c391108e001208ac72f11820d6ca7f820719320b8cb808049022a21544448320879b1c9c295803d807a025a1e0cc4f06b230c21bcc0032d550d6632f865503e621140cd423b86b24ccc0f9402b80825dcc11d802a86b30d649ac4361a4724e221acc84503361954937432faaca0d5c81695cd0eee0c6c18e87c91e250ca64068c08860f45ec6e58b7c858f0d84b9942c5980e5cec62742bd9fb622a43cb90da8567128c77742a7901a172214fcbe911423052140c0a1185109d63268dd6849f0d649e0831e816b20346264045808a0d9405a8762847724944724201849a0a2c127419b8336037a0fed54721c5037e61f882103fa064c61e83cd0126231c10081f301be2e0c61f8bef1c26247413a8c42843b078c1ab9266840330fc420914a832730fc410819303fb08748a54193987e064c8a541e581c241320c9d437183207cc06f8b83187e20840c988cd107a310c3ad83cd1bbe178475080991855064e4208192838b0b343428b48832707cc7098bef01be2e0c61f891d107a310a08ec6c51f4635ea07dc0fb083d037eb098c3f01be2d8cb758193023a30f20c9c0df16c607c439a8c451cca31041b881e5187e064c0f993ab102630ac05e8c488327037c5b18c3f2dd622f48a540df987e07f406f96dd180a071462083cd06ce3ac46ac8c45185608040f9823b0326070c13ac83d2295064e622869719562f5c0c9423b987e1da40c941cf9086070a0e2c0df2e320f3206fc0f713c22e841b396f10092037c0e2852b0e5e4ac42168d6b055a5c020e2cc3f18820714615823b229507160e78c3e81bf27845d096f101ee071431080df04ea30ac13ed18f05023a9a13acc3f13c22e841b381e501be31043818bbd03fa175cb788893038a2a6411d8c490c6218cc13a88c52c322fbc622819725f215743b489f5144e3a146e8960513dd09d62c88697187e07cc7b5865d12c6480a11dc821043a22f410081f281bf2ef44f08ba106ce07f43978d5f1856037c6248841117a233400281f31ace2fba100c1fd187e4eac60281e5251e0db45de8ecf17dd07f661f8c3d023a17c441a8367079907c61b88f14838b07141e641e5904230147508ef0838b50dc60c8c3f038a073e05e914a838b30fc0e28043229507160e28c3f023a311461581c5286e3064b788c05187a16fc2ae80df1892210445e88cd000a07cc7b58d7d17dd0716a1b8c192de230141b38c3f1ab2127c41a8eb1185631042f88c45187a4eac0f9819b81be064e41d8c48823b232c8a540dda072393c84940d99c36577204ac55d00cb5bb4913403580f601dc06e4013865255dc0218c68801b1e5c38492ac8007004c001800d25d100b61998cb4801b000c0498095001a00d4001801327c90036001801327ca004c001802d00ca30dc06c883f188e20ec640811d033630440848c6b03262e3c006879110821f4404981c5112601cc95a41c59902311c61b8f050ffa030c955419b8026000c0c98b8f0126025406c86431076210441f811d00ca00343e885ef0b0e16249f2846d08e201c425a90e12122075ca3092b51e09064e00680030026036441d8c810f22019461b883f188e19a44208be3012602543218b6f023a30945e48193182217bc2c3858918c24f94236847100e21d6c86a936f17f5064e001801327ca004c00180d9107632045b7811d00ca30dc4208be3107e311c3348c251792085c006879109c2139427188511562024c2bd82eb032627a43fe8a5d0192260c50a823b0336)) (q (ReplayFast.packedGroup 6 0x64e0179335025631ec0438c63042e064c46f83052d91064e01793351872320c41081930eaa212410e42c394a63e7210ec12b104200bc6418c39266a064c3aa8c7b0f3a1e7c3c68217010e2dc462b85c318c62ad406f868b043a2f2c1ab8aa718264a5c1618cfb151e11f40618e05268e4e7ca578071059313cc27693c885871c5c4ed89411cfe27d44ee876d20fd087661c802f042e021c5b88c570b864cd4181884b210507b63fe80de8327021c5b881931796033c62b85c313b200bc43b8c82832731ec6318717010e2dc462b802f190604ac55a8357154e304c94b819310ee31ec631871718ae298473f8dcb10924e2a0c9c5c301be45641cd8e3514c60b241618e6313b904ae63d808716e2318c0178c83156a31b433e86ff043a037c1678b910256064c61c920f0732297c0f681ef03d2386c5e594d92c0e43041e78c570b861ff20c9c12b18c6064c4639336832700bc6418193243a17d40958087059e011c5c8821d18c631ec63686ff0cfa315c4d28a5f1c363c847138e0108fa2f2c0f18ceb0b56342c07693470d2214f42198ac915d224549b780ea83270b3c5c8802f043a31b463d808716e2320c25991fb03a2315c94b8a07032504ae167821d010e00bc09584b323f61cfc2f081d111be20c2095c2cf172200bc6318c8318da08745fe8a6918f60b3406f86ff0cfa021c5b88ab5065e3c8483d8315187228ac907839b104a5364b038a650a120f3c3fe85c30abe271c43988e30256062c8ee432f990631b45348c7b059a1bfc33e8cbb1c36298451389a51116141477387e310e61dac84c4315805e320c90e85f5010e2dc41678b9117fa0d0463d82cd043a037c6318c6d0dfe19f455a847d0b56194c43b8a6114ca39fc47e8ee70fc61db49c5876b0a52212c0029413085205242af805313950b3ea8e82cf043a021c01791fb0bc207444f5809a859f085c017821d01be318c63d8c6d0dfe19f40438b7119062ad4203836d046a304c8fd81d118ae4a5c50389a515c6297c53086290c4a0b3a11ac5f51de108760178235243a17d418a821d2dba1ce421b421da68e212418a8c57005e320c11a921d0bea318c63d8c6d0dfe021c197809b043a4f4a197c7830bea3524035884d0b0e18640044315805e320caab829910921e0c03586b3023e0e74a0b423598c631ec63686ff005e19f40438b71096608d40aa81d12aae30e422c85c7066a0c5211ac4b318da00bc34b82350bc20cbc14c873f1c890cbe01784b318da1a5c11a808716e2175c63d855d18c61bfc33e827d0c76009c23e90e700820c565c8829990920942043c5f9010e0a6438342ed9f8a327c329847d29f621da14cc02f010e3994b75889303e21cd437e95fb19060bb41f888f6810f021c99c42858a8e0c7c0c28d96810f0c54636802f05320a147c5889306ba17e4641923b017240f455781d703722cd467285331872021c06183c324b2297c4a085a11d523d2c500922d0b1d0c5614c82851f160d7439d85f9005e1cb4393804b11be10e49a34299850a1cec14c872d268e4b540f24299850a430462b85f927a21cec37e8f8b06ba00bc6418c6d0cfa4d1c91d80b921da09ac55784331aea2b0a142cb9118c600bc6418bcb053231b40f78285215e3e1462b889311ae31ec7008cbb14c2269491d9336850b0a64142802f19064ce48268733282d0a660569346850b318c78a8369266d08d68368c7a8327064c39184e907ce2b8a10ec02f109621341358af7043a4d22017c843046a34a401788372e2a0a640178831118a3b0c9c58c7b18c631b414293391a92585a14cc23505325b1c99c4299853223145fe88c118f60a14017823502224ce435e80932de217d46a4884728590a660178235022221141828ffb0c56309c61c831516e20a645e5958527950c567f8823485330a14017811118ae21140cd8479103a2ff46a68bae850b224c01782351a5220c2017c2350e66210c9c5872d18da1ce45c88c7b005e2f2c63a93a505322822017c2350e5a1ccc39c802f118a0d5cab28225050a210c1f688c502220cba109c1b9042500be42182350e66149c5fe872d18da31ec39c8b9118ea4e2c0178a25053328540018d9c846b044462b884518260a644608235245230e42df83ef17220c5437e872718c631b4a17848713be078c0f7893110362f2c5d78d871b0a33945fe80c305762dc42fc922a862b0fbc5c8811118ae304c11a8c390b7e21140cd9229053223044188833064a0c547bb902d16e218048c9804107b231b4a178ea90e22275c4ed89df133a26ec49880031212041c367860c87b340b446081110f620f648ea8d83094a1f9a18ac299118220c47f6823518722f2c14c88c110660c941f7811118ae304c2df884503362dc42458239019e0c544ef87b10dea25f478143ef908e0014422823518720444914829911821cd46b68e5b10662ff45e583711a450c5611a8299118231b441996c106de2b2c5e542bb808214fa11ac299062a1ee434487b7001e1e341f78235108e223400283f70dfa1cd415d80ed199e35dc9e743f785322304673431585322304673829907de211c46083f7111e0fe41fe93051ab20c5466743f785321cd45c883ef046a31b4423800517fa230460988910d12119c5e583f70899119e9a3900306a235dc6ac90451d19113614c8c631182206c5d78e330a01) (ReplayFast.packedGroup 6 0x44441f80df107a045c0f988cb0086446c985911d06c616d437e8c09185e31740ef810900ae0cfc0958c5a83bf16d408b811103e62f045b38c2f1292309402b8b868217042c0e2c8c7012504ae27a869b0d7e453405f410b822220fc0f98005022e010c04981d10c8617c4860858901425be440d8b55173e042c5ca4127907e0014ba5811101be5574465883d0086070c08b8b5b022207cc0e885f117da20d46c38669064a063c5da4105805e232c02184630bf65b4c41a8739020a43741b7910b0162010c088820a820b00bc41e81272a96503408881f30e8a552c4208104824f17ec08881f3024e268c0958841000a0f6cba6412b8086118c2fd81112da61ce44658835064a049c4d1883d291a1bf40f9812b18e22e345e382151f6904ae2fd8127134620f4a0685fb2da61ce409389a3128e118c2fd88cb106a0c944d1948d0256245c5e0412b8bf6268cb1684630bf6232c41a832513462482093c11108c6232c2fd8835064a5b4c39c86fd107e037c25981f30d2e010c420883d000a40140e1812b03c2049c329814d038a316c5c48c69123a319a0e2d005029a07146389527171a56745e341c5a00a1dec4528a5f295225dc70d8a492a4a11f448e85b10186155a0a6cbf717f22ed45fa891716f5049e4408a5f14ba29845318a0312ee386c50a95292a4a049caf68bf4824f39fc45294a92c6258dc2a6875b123a445c0938b52825719a44408a5f14ba25dc70d8a15206a54a4a9294c70207000c2a640a38506237c7fd402f805e024a043c79f03d636fa017c02f0146040c04385f51e5a1ccc27d402f814604ac0818087182605342f0827d013613ec39a8c13029a021c0518103025609f404d802f1721026e2f088d709361474418402f81462f2c0958c6d03de021c5b883331826053413e85e1005e320c5fe809b1b4219044bc807d197618ba0a6c0a3179604ac636808716e230e40a696d7172105360518103010e00bc77b873509f617c425540a38206028c62b8b0b268d028e081808716e2028c2da85d7038a304a051c697025631b40178103010e2dc46318c83156a053444994c523524f44b608f2d06ae2e442f086fd18263aa461c9335008225a449389b51b6248cc0ef89db1976533437281e303d213dc1e780a3175e339452c955083bf165c61c414d829a30e40ef85e10621077e0a68c390bc21a5c017810327a227ac5c88bfd010e2dc4609804103be194c1359291199e030c29f892d197611f40958c6d18c62e44382802f1092335a0efc08716e2040c0a68c390bc24f445fe8697005e27ac5c88341232604ac6368c8304023c0443d81df18e9080652f8a631256398c7848ab683bf040c2f093d1005e0c54641414d98c604ac636802f0206021c5b88c83156a164432f82810bea304c75487031ce205345fe8ef706ae2e440208969124e26d46d88e0f14be36b41e1831d0186167c4ed8cbb0dca078c0518533175d05360958c6d18c60a042fa8c130e0600bc641865f1ce2164475480870092040c5b88ab5029a2e4439a81df03c60cba0efc35b0b2213dc100824d03be339429983c326110cbe0958c6d18c60a042fa8c130e0600bc641865f090d05360cb87030cbe0d04020896913e2254c49389b50a0e0aec0838db1019203340a686bb1226089a140c02f190604ac636810327a20a044f88d1b2b8236b463a83159096504a140c08716e2040c9e88bfd0d2e00bc4f58b91068204ac6368c630e0a464c641865f0b221aac310831118263aa40208969124e26d4083828112110c4608181c58e665c5a0c9c3e30dd104ae081812b179629fc9a3412b82061c9c181812b19f24ce2095c103035a1c9c043802f09f617842554103805e040c9cd821d2621040e017812b0206064c3978e8b126e07420c9c1030bc204ac043802f008e064c14781d1038a026a147c28f1d2638b439686b6838b2ff463d8f79172217840438b7118c600bc60981d118ae237c0e28d8727b5064e081812b06220d5c6af8193255e1bbc18d4193805e021c095810306220a2c1ab8d5f0bc2342c5b880470326304c0e88c570bae4a5c63d8f7918c616ac2d78183062a5d94075832f001e1a4410786171a0a5b62197cb91008251147a881e308b2366c209431587d2325c197838685170d5c023819303a2178458980ed0f7e0c542d5828b07d2325c95d832f8f7a4602145c5e101da0c542d5925106ae357c6858ac12eca003c0758f5108de4d741d780610516114a18ad2af200214ca188c1030256021c023819303a2315c609929718f63de45c885e116e200bc6418bcb268e0d8c077847d097903be2d585af030603ba0c9c8ad051d040e0c98103043b231c9a3410398f608747bc8b91005e320c61c812b010e2dc46318ab510422ff41a08315268e1a6c1a88aaf154e02840388c1314b201042e381e31c22254c4ad89571a3646d44978a271db647bc081810710e6030c0c88a5b063a5ca41e183110ea90c5610e802f2d5e30e4425802f23862f2c5fe808716e200146d7897714be0c464249258843b064c2f88e9f0255064e0178c83187204ac0438b7118ae170c0c98b910e5e08746b7836d046a012420482cf1796033c18881ed909621340e181ec86232f2c397802f19060014a0e89b1167a297c23e897723660c42167c36d0e5e10b4541421d810e00bc46f91a70955))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7cc1d681c3263221340cd84bd26b200ba25ec659089a3e6a25cc841005e02740f680931096025442381f3298a0f340e188df060a12f425c84bf909a066a25ecc5118a62fc45c285d50eba0f4479c8e0a89732104423802f013a53141e681f310961964a5d844d14b9124e5a982391701081611d8f49185907b641081ed108e10b20f6c84b0126124c102819b108200bc8cb85f10bc208ec29581c30e5e322c44985b51cca027404a887110ee29742268c2d16ca033c0f644abad4e118a251c1ad03a1009e2f084670b1611d4228802689371a9c355855d097d124e4208462891730cc61a8c2f17da300c45d845b0eb61c5447c424d91b2093223cc817005d11de290898e88d71484289875688d320f49a344678bc245e204ec84d0139118e930802e88a700bcb4992770eea487204ec84701390bd62da81552d2649dca9a82f52439027604e843b908200ba217c02f00860f845698c5b0e162e1a0b4c175035502760b4809d24c105a621d81f302d2066c42593590cb2066c0f98851085e113452e84ef10ed11364ce84398c4e0cd215dc5bf0bae2d8207dc1f30336565422686590c4e214446f8f8b085e525c5318e6301f60a7463840fb90a207cc217819b2b2a113432c949714be386c46f8f8b1bd611f421c85e101f616bc06182ba887321440f9842f033656542268659292e297c70d8deb14c239fc54f868b0b4a23fc21c444d90a210bc6298bf118a2313c5c2875d11fe20945818c2c8577297c495881717322dd45aa8b9b0bae0aea0b4d26105de10ec42881f301260d4453f8aa72632027446f88351f163564b8c85b50476212c0b4844d018635dc1e192f110fd11360cd913f0ffa30b45f68c2f1702300c36b8c34887721440f9819b012620842f890c1102610ec64c81ad0a4e2fcc1778b8718be497c1a88aa720c60744617885310961d5221dc0932182205c40985f110a207cc0cd8ba517e6316c5858d4911364bbc62f86fd08762e1c17788251c1649dc581884b18b910ee5d28b0b18be316c0f9928f009e28bc0e88b6723e649da177c84b00a9008e5f58b7f1846306c60086df16bd0086010802305dd10e623e9321252230d221bd3f907a25c3c9244433800a2f8a213c3c5120640fc213442d83e63202209c4e509c22b52204c16516f50a5e16d829684f309e438091ca87fb27bc3ee43f98a0e1ba21c2c13b012506563b5876d032a24cc52d8385036a238a137c26f09250fde1ed875906f10fd61a581fb1a8210ec07687be87e30d2c18d43ef81863b7a1f3c9bd06110f662ed8d12874325bc3c3439d91b61de4036426991b609a469986470ada1dfc3668435100909a646d8269073a375c3fa88e8873b15b446d91f700da1fec288426991b60a0c43782691bad092616f835f0879066e0cd8249188d0e6e7498d0721e219fc91a409d9096027219dcd710f0d011605785f7008a53ba0f4cc6f108a310204ad5f703d2024c9c88bcb00ae010c5e380950bc217d419d4095a7222f2c04a89a32e9902569c88bcb00862f1c02b8bbf10e20e6c58888a3108202521cdd391107e2f2a1ccc09b04f902565da8bcd012a2ddc1cd8b57176640149958ee086771f445df8bbb012a2ddc5db883d178a589c04c41e990762f3204ac095073a0cec5db81e901250cee9c88bcb107a2f0438a839907423afc1cd8b57177e2eec2e1833b0aba02549c88bcb2d4e2ed40cb86af13ee39fc3e881c32c4e372a1d0d5f7017a58e219dc399012a224c6b7833a873b2f1c021852b2c95025604a8bbf07334e4402b41e9ade25d3204ad5f707362d5cb1c80bd1776170c34b8ebf00862f1c5e181e9176a0e64ba681972de202545db41e9ac7202f45dd8043178e0e6c1b6883d046a07a21cdd74d01260e6c056904d10da57da1cdc09317820e6c2fc91af0922363a1cdc0930bf22464ba64399976a0cec02b811111362f321aeca4d130e0cd6001860c865f128c276432b9b0222aa18ad4ab2ed903d62b3856d11b6537c1d784b702ee06946cb80f48623205c02b42e380061d3216cc6550b810a0e7758eca85030b7ca6e426badae316a126c5fd1ef508ae02f95b0843f087c6174215a41a1a22105c7c10f86003c37890c884034a64344820107421f04095420186a21a4c6bb916f0a6504ae1d084a9192e16ca093c2e32985045e0f980a328cd04165f894c520a9016602c85870125016601788351062015c0218459107620f442081f327f2070c0828005022e01645f88be917f25d2c37e836707ea2dea08bd19f08ed01660178841107e066c08b8059005e2104002883b03e6015c0218c5304b2426a08bc02f10820014021883d0386015c41d93f903e6028441a832500b2314c84d8bab181e175c0cb8b5106ce297c5c6892b1a2501660178043107a041441d8005106a045c43782f300b239f208bc1f3079600bc02181c310621bf441a80570eb2147c8ad90a300b2361c1b38d9f04560b642b18b851d9e2d4a082c15d1dba21ba02bc02f0086232c082811700ae101c04986430be2161c2c480df9bba145c7f44057805e210401781050086015c0e8809280af00bc0828005024e042c02b8111107e037c08b81f302562e945b38c09185e2f041958e81019e171c6c541e9978a2d5c5db8fe71785077e5cf8c33186a2eec5c08c31168a22d2095c02f020a049c860809280af) (ReplayFast.packedGroup 6 0x14c4021804f01d20c0c13e86212d261f44027800507b605c45f88be916f6175c38881ef005a01046df897912f61eb43d58d731cc6089c1148ddb026905c6021802f009e0014871815482a317c466f409b9086026c0278005108a066c088830302a207140e181e116fa30345468c07181e02f401788af0c4e1d7418688c517d20f141c8938914aa293450c89811b3a1d3c0b88380861b17846ac8fcd22260d9c136c10d0a3a419a0f0c1c503c2231421041e1838a17840f080bd177104362f08589231e043413e41e1838a0444422819b005e149ca6181e126b1087624189b683c300bc313802f0386013c002938b2712087452b870911fa078210ec04f000a4e2452a8a571cfe23f46e581e1a1c6426a0e2c5e100863b0c39a87f682a320ec93b409b8222026c329884302a223140e2823b03f907160f785e1199e4a447e68593018611f437e830d043a25e40e1903a82a3210c04d865303de085c0888303009e00140f085e1038a333c948802f018611f410e81c32b2a1b9c5088e1b12fa289ca93976102a23b04a92421d83de085c46085931a0228da0f0c2170606013c0028bed04760f14196802f0086078204dc843013607f641d802e838b085c02188bd0e7e3f3204dc09b02224d6204dc04f000a49bc10e81fd01361c440e2421d8bc2085c181821d061e2304136881716b641345cc430f8e7e2834a61421d809e0014422819b1d6a11344ba409b809e001407b833303fa026a0e2c5e117d2186c087409b860609f40e281c30136530a0e2c5e103de1b8c508897d061a030c86290670c36530a0bdc4db1101013e027884108f102b65f6840117ee2fd45fc8b5b1fce2fa204ec36d1a5d013e1878057043a530c0bd830f00ae205408881f3009e02b4425809d012a07145cf8ba9174e2e742f8811f242e1bf45ba81ef250219a425f417b861e04440f98057015a02740278893112e05ec12681c5174e2eac8908ef7138905ee187811103e6015c44b8893102a0874056809d009e2fe45cc8beb224205ec86e96e0861f0874056809d009e02541dd8043005e2054187889307322fb45fa8b990cc62fac758928b209a2dec5f496d716b50e66187804f0776010c017823b102a02b4425809d012a0e644238e9519f207ccacd85b50dfa1ccc44c92d5185a313c7578b650b72301a1ccc3bb1dee0c3c021802f102a02b404e804f012a4dac5d38b9d16ea14349458276861f0eec021802f102a02b404e804f012a0c3c77b88d707322e9c5ce8b751e5a3e1413b4399808600bc02780ad1096211c67c86fd0e660ef2187c21d061e08745f880ad17ea013c5f683bb008600bc11d819b09460e645f444a3808600bc40a821d17d62fc40568bf510962fdc94581f30f4212f21ddc21d009e02b4425809d09460eec5fc840117ee2fd45cc8bf1108200bc40a875d17d65834b78830f2bda13b40cd43bb9082211c251884b23fe0eec258825103350eee0498363077620dc04e80ad009e00bc11d884b108e1bf469381c303e6525c52f8e1b0d824e5c1dd8a611cfe250404a92d5008e13c402a84b10f065a4c3ed819b00d6170c77c8f5e89e302b439f43bb805e2054423804f015a212c78d815524ee17d41dd411982321efa10ec21d080e13bc423866289df044402b889b03e513b62268a08843b087442084e0887700bc177c83b085908760568c5b0126208410e842d022221140cd804f05de010c945802f047630bc6268c09073311344eb925285df024c410821d085a0444422819b080e20ec017804f0476212c0e1809d012a31746178055189a2b6462f844d1956202c5048c0916ce4e942fa95f9170d087621d82ef04390aa638f8c30843b027404a83d110e202b44258c5d268a0de2027c0ad10960274027821d0086211c01781f309de0e6427682a926fd0e66049821d11ae0e62277c21d008600bc40a84ef09da3072277c21d008600bc42381f31136224c1cc8bf309db0874274c04309c3204c0174399843a3aac056809d04db3f741cc421d843a09b4420852684db10ec10e884b0386013c056809d012a21444098bf318be2e1c62d870b147d0876420802f102a3c6c10e88472736211c25884be809f212c04985e1017a013c1368251033613841b68e99273612c2270c093017a013c136884b04a2066c01783a7108e12c642581c3005e07cc25e815484db09b4049404f817a00bc2f08cdf03a212cc40b804e804712c4017862b102a008c60f44db94ba13364ce83348973340cb7c944f1b9652c2251c847094502b60568841268d128e420939a875b498402b41ed929230bc7a48b66815b212c420802f00aa12fc056884b1082024c1d688c7035a149c08881f3013a025425c94bb14c239fc01784a314be25dca6181ed1682426a0f6c09d012a0eb408881f3109607b4420802f012606b446381c30a4e12e4a5d8a611cfe530c1e880ad1a06382c1bc8b8a815b210404983ad118e06b404e81ed015a00bc2aa8219060912e630283ad022207cc04988c7035a02740f680ad0dba212c32986690972298473f84a30aaa421c4a4882d18662e0448e8c348947210404983ad118e06b4293884b038607b42518bed170230d43928e0a8947024c25183ac897302741d6811103e6210404988c7035a149c42581c303da02b40238a6f051e07421d6c841005e212c25c884706c6)) (q (ReplayFast.packedGroup 6 0x3f6c166877b14be29845328e1b1cfe23f452496910fc6106c0a48a5b0a52062c4394339801a010c03e85eb2481099e00694b10126003404b8c53189a013c0028bf1061e07cc1e58083170a356446f883d04cd0c3e006830d9076055215ecaaf157e4682158c83b0a4d045600194f68107003408a808283d3003405e85e126e9045604980bd02a9020e0068083020b010c0aa4083801a020c9ac81fc8107020c027800503e600345f883cb0cc64dec52f8e1b1fb6041408a819b26ae4a3c16241158106013c00281f3001a2fc41e5866326f6297c70d810518a6313c61681a301ee47cc603928f1eae4bf466580c319ca078c7008c4c820b020c0068c2d034603dc0278c8d042225dc52f810503e6198c9bd4105834603dc027800d185a08444bd8945012a07f440a8817040a306c5d196f1180d020e0068c2d034603dc5f88a9d009e00143978105108a066c4218c51010622f436881152e3216d404a8c8d04222e8c89780cf12ea25ec1c5847b103a199c4c1894518360dfc1c096dd04be04bc60390cb07ad020e006802f047604140d180f7009e045489785b5010504561ad8115093d04160068c2d034603dc027800503e607a4017823b020a297c4bb881704222e8c53f8c4a83d3003461681f3009e00145f883cb0cc6068c07b804318a620f441f8cb30336297c4bb821106b632642da89c11995068e0068b650562021400682bd03d22d9415895fb00862fc40278005189e068c0f9866307963f6c9bd8a5f1c360b1215ec2b1126a07a2158c09303d200345b282251a7a5b1c436427fa0ae1e5c7d1877a844b0034a5841e983d200ba10ec73b0bf2003402787eb017240f40258915247e0f7a0f4c00d26b1068e0068b65117a068c0f2d6eb0125068e45e80430dba003494994b082db1b5c62d402380fa00340118663029e149a011c35100fa5654006804f000a008c5c68bf90542426c60781970bae01040d181f307963f3c1c48dcf0382328452f8b5123da59ac42482bc80470d44025800d22ae01f40b6802317d204d403e81f30ae62fac9ab8fad033505b61a8804b001a455c09a804f000a05b45be8b530aba175c0cb81a303e61e5c5a88a631cc61abc32990bf26ae00246af41a3809600348ab835100fa008e422814f0ae6008a0b6c04b001a455c09a807d2b2a013c002882102862d7453a816d085a053c01781cf1042013c002816d085a21140cd82cd2032289c5128e1b133a41ec02780050aba189c1b080030ede1dc4370821d0c2505b63cb898a829f0d4445e822482870b340278005104249f453983cb072210ea09ac07d00960034027800517ea313c5c48c692aee302c2ae82cd026a07941588ba722ae050c5b489f5144e0d0493e81970bae05b4539977303460f241e5827f09f20b940a781e90cae2cea158c00d2aee2e246278bf5009e00141c583391f6e3cac6e18b6883cb2654a46814392ae24ac09a8c0b171200346278bf500fa012c8ab835116d21a741a081970bae01040a14135904204d42168c5b02a3204c0fe413597122fd404a832d009e0014a41807d18d20b340069577189e04d482b907d174e2da439f95a8826b013c4c880e91a364d5c729819a80fb024c021953500862a1403e81351ab223040f9804f005e0544409941482a307cc025800d1d46013c002802f02a221240d6c813035907860968382835b2fcc6268b8716ce448c6c94151809e0014006935910262fcc5c38b67272a317209aca850b2200341a88095013604d203ec043005e164400688930cc65b7c6ac809b012a0d4440b8b9911662e8a006c04f0222015c4288815001a224c277852717d606b40a8837b0be2205c5fa8b7b17d220d45cc832506d20d4404a9005196a5b844bc827d19761904909847d00f900360068092821b12244aa400d809e001402b811103e617c400681ad11aa05444188835064a0eb45858369012a4014086817112ee297c77086530012204c4a44171809e001404a91631f3a3faca2c400d82e200341d6805710a25bc40e89276801b05c463b804f000a015c428811103e617c40b883ad232e5bccb78921d033607142e3909b1026003462d41c587962a4c52f894110a248748f0948882e3015ca6181c5061a05c468181d1009e001402b8851022207cc1e581e10562066c0f2934706a2038434d8aaf00e229640f1926f1526297c3fb921d2d26255c8ef41e58562066c02780050222015c0f9830d038a07841e5817103a2214404a926f102e2a4c90c8a5f03ca1ebcb4942b18222015c0b881d10be221444248783102e0ac435992191a920da4369430d80ae530c0b8805710a21fdc02780570be20c9441b873f10a20cb41a08095268e0384b4941718be2015c428804f075a05c4b798699065a0d0404a9693207a04ec05c923f052228042c742a1a1360d045c6417180ae214408881f302e22a9cb79804f000a34840f0c39107961a6440982cd18b61054977941882e305c40e2d33b00ad05c6088804f075a0d4404a8369000a015c42881f3038a49bc40987f702e22fca0e2c04f000a0eb41a8809500ae214408881f301d25bcc590869882e3204c5908b6705422652086c8d51ab2054492181ad00ae2144181810d0c824984826807d08fa54d4428804f000a204c3fb921d2a262fca09ac043060604d42989132826b198c02181f30606) (ReplayFast.packedGroup 6 0x189c4148ec517f2065c84d4173805e00340b9804f000a00940f981bb06ce4dd4b7992770b6a0714424819a82e705cc0128d591f9a0d9c03e873e82e700bc0af8025001a224c42188df02e608040f4807c840300bc4498843001a237c0af81bb02e64dd40e3c5b508a506ee0af81ad9092045608a802e82e307cc0279005226605c20b9c1f3009e0094006832506ce0d4403e9005047605c6b2f817082bf210c0af4167817217e41b48f15001a1fac02784d321da0bf491f858e82bf013c0f9800d0cc6020c0af921b033619640b38d9914be250441e817283475bac24887e882e7020c0f980252436066c32c95fb06d200340179375102a17b42fc945482cf003424b809282bf057c41e821d0125057e1b4883d02be56cc1d1415f804a003446f92928063013c002825303760dfc1c482f8804b00c401280431aa10166041819b0cb25934006804f000a21dc5318e6300b2188c712849b02bd01660b38c22804b009401880430106013c002805901622fe484d8aad0d7a065c60785d7012602f41508b8d008220fc0cd883d18e220ec0f984290cb20b04256815f12561884850405980b2024a0b3cbeb1802262c5bf40e181a228a424d4059806220f402780050062016445e81f31126009405e804300ce1af46818083001a20fc0cd865901a2289c51189b91a360efc5bd8be910be15748c7845924962d6a068cd03060e04dc2ae87e3271a1d6cb654059804a00c405e8043009e019c35e8d030bc22144041800d000a20fc41e8d87033602540138059107618840f986630cb232a45308a631cfe398c183849b053a1d6c09b85d716cd00960188821004a0bba01ec74f01a21d32012c04f004a00c401e8b8101c22d84033809281c32fb40418043186a013c00282cd0852026641f819a807b024c0189719117a07cc8cb85b500860094041804f00ce5bc401e883f1ed900f65f68083186a22ec027800508b627c468d8d1f077e02543c6885480630094017926f013200f401886fd0e5e012c00680e122ae059a070c0310e5e1bf401e8099001a038446f8e3302cf149c017821b1a4104560f9804f000a00340d640e1813200c4397804b007a149c01788150106003402788450336189c07087eb016230743b482a281c300bc422819b00621cbc37e803d0a4e0264070811504362fe2070c0310e5e024c2f086fd007a00bc2648834806303842e7803081c356a401e800d06a256146af820111bd00c6ad4803d01c221140cd80931f9a357c08a8099007a00c4264802e822b44cc049802f0106189c04a8527009e00141c88003022a438c5a98b2113a504560278005132a264c4bb899d1b523f4c30640e1801a2b8201ec02f0a561c9c53f803c81335b1c39680990d7a099c7154099ad8e00bc40a8025182e5bc4553830504220d4410c402581260844012859110920034422866303e6020c0278251107e4e2c0e188df27fa0c145308d031cfe0c1c690402584220264012804f00ce16440068843107a237cb8c830501cd0266012804f00ce00340028693108620f40f981ad005d0096027802500cf03840b94025810600942da85c3232e2d6c5b58b530422426c0d18b66804b066c2c88083001a013c002882100ce1a4c1a88a7f0d362a9c55781c3014201c42238a5903c600945ad871321362d4c5ae898b04ae10b431381fc804b070c041802517e62e1c62f8c090626074a012cd030386020c1ac800d009e001404c9633032e00941508b8d155a303c0208107125a249c6b989bb11da089c1148e5f151e071c16083ce804b065c3ad88bb060e289c5128a2d1406250450a8e63004a2a3c76489ed19990266041882116f62fdc5fc8be90eb6530c04c843a80cf066c04183590b22013c00280951386059c2958067038604520b3c04f01060d642c889c3012a066c0028167154e099c0e1811516b62dac112909a822b08e4af489d717ee04545fc4167809e020c1ac859113860034132804302cd099604a819b01060d642c881c304ca2754a2d849316b6068c84d42658336020c1ac8591009e001441089df128225f44fa8a5f1072257c216883b005e149c313849a844b068c5a9422387221d74313835d10b50846133809683471f4445d875b03863b9c082c1151449019e5b58b5b009e001404a819b010600344109719232e14acb7888930386112c5ae877d0eb611841328067117a10b2041c00d009e00145f881a301ee020c5c28223020a314c1878c2d044a0d4404a821112ee2654590802f1076088c1128351012a00340828c53009e00145f88083170a068c07b830f185a08444bb8995164200bc52f8c8d03e6198c41e8cb2861f0894006830f061a198a187c82106c20c3c216436184460d4404a8361005e00340278c8d020a314c0418b8517e220f4628891d18990d860278005001a020c5c28bf1020a314c16681a3068220547b380e918350416006810484cf010c01783510799088e0068223020a314a111c267001a0c3c33181f3009e00145f883cb044621ec19cc23b250a00ba111c083001a3e9c5f88b85009e001418781f3059a31341338c2d0796198c0d1834101ee297c532895712ee23f440d8211082a2e8c1c489151b9e070411181e319ca296427b944a84cf013c002800d17e20c3c0f983cb0cc6068c0418b8506822a746268267189e1c14534833918a6))) (q (q (ReplayFast.packedGroup 6 0x170c0cb802517562dd400a8ba70e160034ab98a7d06b2203c0278005108a066c0548ba5015a26544cc89571282386c7318cf30cd600a42cd8507091a03243cd86bb001502b61668083009e0014539839103f9023e041805906b2004c00a808f015a251a047c02501060034027800503e6198c7fc8fa3011d02b602c8013101e0054012884503365bd49b480831176013c002838b06b2004c0cb85c3015a11ec4b580a9132a26644ab8941102e398ca468cf3005210bc283848d0b3603240e486bb221d01660099274802b0454027800500b207cc0068663004a004c04193471a06214405b80b124ea0d644a389d1002a5d2cb7c9089059a21ec3ce855d0b7e29f45d28a6114c639fc73187e5029619943b58a86816f004c05b9346822b01640128013001a0f9418288df016f214493a804f000a07cc0068663004a004c0418359128e27442db974b211221ec9958b5480b3004c02c96ff0609016602c88430dfa20ec05b40e981c203a45b040b7804a070c0278005108a066c009800d005e0fcc46e40598026020c39d80b7117a210c02c968101c316fc08a40b78e76210c41885b510760162056c8bb1f6d016601281c3108a066c0098083001a00bc46e85270476189c0704055801a198c0f98013009e00bc002808313d64a3c2f0881717322e9c5cd8b9f079638ba012c043004700bc930801380260094011809310da059a011c093002600343f585f90096068c05b401382be020c006804f000a01540118367002601640e18251033602b404980bd1abe00bc293841f0dfa530c313938914aa39fc50c82e32861049e509803c815b07a404940598026008c27380928027008c02a800d0026016402181c7253d0166009815f004a02b402781f30046049c98b8a631cc6298473f8a5f1c36250402a8083001a070c2d282510336024c09a8c0b16ba303c6048c03243a04dc86387990b86016209ac2bb0916478417241278106003411d8f6d01f720fc01740ad8026008c02a815f004a020c006884503365864056883b005e08ec313844d13e628947a681970d56170c074c5d71805029e0e18083001a300c6178c33186a240403ed7091b950166027800506b239cc4f1848916ba2a346068c09032e02a400191a51436287450a8e630f16289428383fc8027008c02a815f004a020c00688931d62322c0e18527081e1c4c37e80ad002622ec61a83212321008e02a802501060164017802300fa029c42280e901f6049c1548bf4824f0034041802500aa0164017802300fa03a404a80a7108a066c3138093047606b404d40fb91665b82074c02500aa008c03e8059005e029c42288c1001a0bd46c340a7804a0154680802502be015402c802f004601f400683bc80470164017815f004a020c006804f000a070c2938093004607cc46f80a701f617846ac8d87064a02548028dbf029a03a40f790e316a503ee053800d00b2008c46f8025009e00bc0af8055012605cc1a880fb2b0a299c00440a7804607cc02a815f004a0034027813518d251b4996402380aa00940068023026a0f040b6402380b200bc04188450336189c01280550126149c053835100462fe484d8c0f032e175c5ee85731869008e02c802f0106189c2938055004a56540af81c3001a049c0a18023132e266473f8e63060e1d7414e4143815a300c5c087cd16c1049e02c802f0106189c29380550b220d640e28829022b170c5ae40a7805e020c422819b0c4e149c006804f000a025404d859106b209ec41496ee80b320ec0278115012a44cc0af883f0336015401280432b2a070c041800d03e6198c80294030cb236fc0a6805921fa05c405381ef04fa27c45a98b7d0c42478a08ac83f00860094006804f024e224c45e81f321fa20fc0cd8127117a224c08a8055004a010caca8178824f015401280430e7e561208ac15f0086070c41f8055004a003408a8d870c02053c0f9866300b104560218893117a01640f94055804a01545b4816f004a316ca9a80251712057c6338bf5010600340218013038631a40a1963080ab01540cd8f11022901560af8025001a013c4229357107e07cc33196f1005e3d2c02a832506a20254802821101d2430c3d08378822b057c041800d022a05bc04985f51b0e352444986fd0e6605e445e802f2716189c093885b14ae23f4409974282f3057c0e183510c0a0094041800d009e07cc32c91ed14be386c37186e103c611f4672853310fa0604348929101e20af20a1c869028504560b78605004a057c041821b16f62dfc5c38b8b022a2e341f088bb02f21d6c04188bb02be070c04a804f000a0f14410837905dd05e60af81c3004a013c0bc800484371814049821b022b010c94581148437000c04a802502be070c10e821b1c4e1c2c690421d82be009402780051412284450a897d2a4a54a4a8f9506843721440218069085e389a0afc15f01250866b868bf28423020c006804f005e08ec0b9884503364a2c31385272dde435c0d6c1ad13ca0cd20d6c0950106013c002897712822b6c24982391d6a2d6a0b9c00d0476198c0b8415f82be05ccb788843107a06b20b9c83d02e508063cb91ed14be298c06c8e63135a2d820b9c00d02e6210c3314173908605ca0b6c08317ea2e246058c6902da2da20e2c0830c4e003411d81bb181e2d745f48b7d093641cc0a141bb8106) (ReplayFast.packedGroup 6 0x2d74067800d0336211441f81f327360f6c4ec887a801b002c77b836d046a303c0278005151e250452f800d03e6228c4d8400d80160db411a81511811002e006802500160ac4331400b803e00545f6802116b6002c04a80cf002600342008b99009e00144108b39007e10b2010c015003e2fb40128bf900262e640328083001a00840f98663102e00bcafd8be90b7e008c5f5883f00b23d640cd4023801602540418015003e2fb40278005001a008433181f31362298c731802517f201940098b9914ba57ec5f4855d080216fc357814b1306297c4a0900501ee2a242ad86611c6a04c40cc839304aa0dfa010c01f00ca008c45e96eb2ab9007e0328015001602544108029085a008400f80f706e200dc0178815182e399411a806f813630c200fc021010600940098015009e0014005800d104200a42168845026622ec0cd801f071602541e2806516c255a479f81971332109c40b8e63005e22f4b6e80e91806048422d40218016025400f8327009e00141c5808712da00844a089770106004c4108029085a0f1403283591e660c24042806f16d2143c0fa873913fe16d43688080810b01940428821005210b4421804f000a002c04a83c5003e021c4bb884503363ccc0418359004a004c00a800d026622ec5b5822303f9021e4108029085a013c041801f000a21140128013002a002c0068133117602541e2899520965bd4037c821005210b400f8817005e22f40f28064806f00545b0801500ca22f4b75961a8053007c40d800b012a020c01293fb003e0c9c027800507160f140328217002a00346178c5f261a2a8457289b1058638845b38a5f14ba299406a80d31282260c47e837f014a06d4afd8c090b7e07e43cb80d8803f004c014801f174900a6009806f1749007e0058095002600545cf800d0c5a00945d5957300ca085c041804f2b1257ec5cd855d0e2a16fc01481f3006e4eac52f8a6114c62e9c4dc8e7f1cc639943578b9d0822119473b876d003d00a600980652bf62e6c00a802880df004c00a8b9f001602540278005078a0194041882100de10b442287d52bf62e6c014c819173a39940148ba680df002c04a8013002a2e7c006862d004a2eacab98a7d009e00141e2806501060514a708e21058657ec52f8a5d14c2298c0698b9b1282260c73f8e630aba4eac87987150b7e41bc0a586af174e39945ce862312b239dc0ca8a4080cb0054009804f001602540128083001a001401f81f30cc6401405b9275128e5d2c058835913620cb4166808721122984532811d14fa2e9473f88fd0e2e29ec0a4838d11e201bc35c405580aa05445d24055902e07f200ac09300265d2c0098055047a004c5d28015173600945d5800d2ae6002c04a804f000a0f14041962f16ea0b34409802f00ca35ec0a4883f033620f40278005002600945d58a7d0106070c5d4962b024e074a032c00b012a0094041804f000a20844ca8997132225dc73f8d1b03a6137403240558026023c02a8946811f00949b4800b012a0c9c027800507160f1400a80250106208445d8fa1132a26444bb8d1b103613742b48065839e10b200ac015007f004c81440158016009400981f3002a01943969261007e16da032c013001607cc00a8093004a357c1b980b1126e00fa00ac093004a003439c8f9680173c440098ef50016019400a821504164a44667812b112212a425380ed01d63cec8008301105653fa00ac015014d01960328015011e029e009948c811f004c231800b004a3ea43498047051e003433181f30026020c0278005107e20f40e1819b0cb20e5c0688a231a360efcaba4065804a004ca274055802608f200ac01301264d1c00580bd10a2178441d800b004a004c041800d009e00140f986630b6e5d2c4a389d10f2e09fc43c8ba514ca0bb4af8400b812600940098083001a002c9478693011e00545cc8b9f175618b45cd85bf0e12157401481f3202a036493440298106004c0128bab0aba2e7c2df800d0c5a55cc5cc8845033606ec032802f032e22f4b758b54802b00940098083002a0e9cbb38025002616da00ac08f00164a3c0128013010600340278005104200540588bf9213654646078c35064203a4014842d108a066c0dd85b680530f2c7d24015809e0014047800b0d264a3c01280130106003400a96eb03e21bf401481f311be20fc0cd8f6d1ff2297c53089411c3639fc677805524a65be202ac79717da300c61795bb0a4a3f8c0968129150d00a6005801500525baa00ac08f00164a3c009808301d2015400a80a724ea5be42ae806510360862053c00b06b620cc37e8835108a4a3c0128083001a0d647be884324fe029a02ac08f00161a4c94780550132013c00281f3004a020c32c820116ba09645f4408f80161a4c0098ba700161a4c56b4059804a020c006804f000a5bac7328bf5154a0f046188c0b18b615742df801503e6237c1e58ff91afa20fc5308a63033639fc73189550c4a18a43328485150d005645e84788017002c7c58015005322f40114015802a002c7c5802911260094058873b0bf200340f988df009e0014012800d07964dec5308e7f14ba267452f8e1b00061bf4009808324ea251ca468359059a42243cb87dd14fa2e947f1960720f61d643b680592e56066a02cc9b70c2900a6009974a8017004cba580b700b2020c009808f16aa)) (q (ReplayFast.packedGroup 6 0x2c2558a85289e002c011832524e252c40118325001a12cc6818021002a002c2ae8463107e20f446686771a5e066c074894711f620ec0f98f6b005a1abc0c4802907862b0401a402980420034259800b0cee03a42ae883d064a34bc41f819b03e600b435781c30052188447d8303119a101c027800510fe297453089831cfe372c3ac962b10de0cf41c483810a5a44fa01ac43f088500b60e1800d13ee27c473f8d1b1b964564b15833d203900a625980e90aba1a9c26089f12c56346c19e915916c1008e2318023128e17e42f885b5001a12cc6818021009e001441f883d0336070c00194b124ea50342ae83590052206c5b380a9005a1d843af883b03e61ff471a80dd019a599a016d731001900a60068ba52ae201f2012cde910dd008e4a3800d0966002c0278023268e20f4085881b001a12cc0e195711752041425c4023804611a462e4023801a12cc6818745038649845508021185e0034005802f00ae20fc33b8d0d189a066c5b380950aba087c02089db12820e5473f89bb13ea07ac8e98e5f13b9008600a800d0966002c02780050b22178474b81d124c200bc41e80bd119a19dc6868d2f0386340c04a8325107607cc1ed80231a8621e450a8a5f000652c42db8947281a26e48d2855d00423fca011c00b0bc249840178015107607cc00684b31d2e0744a5888a3289d00862eb85e1001a01041314015a6e2024c4108023085a20ec01795590042005434b8821004610b4005850d005e00940168029012a3bdc00684b3102e1ac2016c015115e4fa2012c19b002a00bc31380210d2e08ec006800b1042008c216850d004a00a4aac93e9105249ca014c00b205a396c3bb40259042008c2168021001a12cc04a806f004202540cd8015005e189c34b823b00162084011842d0a1a0034259850f1282205c4fa9669225209dc9f48ef716e9008e0108015001a013c0028023012a0f6c012802f102e22645cf8e2f174d00960278005004602541ed80210336005432c8697001a12cc0058851008620f433b891100d203a42ae88a312be2b1c52f8f590e12250461982af0eb607b2011c19b002a19644388021001a12cc0059347008620f468b86fd0046228c42b402380164d1c68b86fd001a12cc00a869710e2010c010883d1d9a066c32c949714be386c40d934c8043002c2f080211a1a118a010c0150d2e00840f985e10016013c01186770aa63e142ff802f0dfa235c40b9217083900862f0800d0966002c462850d23123f341659066802b3c4400a8021183617840058025004634340314025801619dc03140238bc20034259906704fa161401340218126179c00588d9001a12cc6ac8f851f9a430413640159e22066c006800b002a52c408881f306222e7c5ce824d0cd2047c37e83b2803f313c00684b30016101c2e6870900a22e1200acf1103360034259800b009e001400a811103e60c445cf8b9d174e093433490c10be22d5404a92170b8e0f6c61282e8802b2e8c41e8478801b0034049401380160d5c18e81691cb10036005800d00263cb42fa801f03e6005401080250046231c1b189a325be4e6c6af80470dfa00a401a803f0a6635dc01b81e301da50a494889fb26462124016403f804a002c96f80470bea377c1c38425240a127429e940519d62ba4564936f289500de005879706c6357c37e85331aee078c07694292522194c91140358046002c2fa89a31e5a0084a9a402d8d2201ec29e821315d24d72014c00b00463cb401085f5134600bca4481f3009e001404a83db00163cb42fa80231346231c96f9693005e4e6c01280290d321e5c0f783331b7d00a60f9804f000a02541ed800b1e5a008c1b18d5f0dfa17d44d188c725be5a4c9cd8025171a07bc016897912ee32ec52f86e5022e11f44fd402380464d1a012c00b06da08d2011c00b03e6013c002883d00fd008600588ad1ff6233405140158016005400f81f30bea002c79692771346013c0058005107a19dc686809d03bd007e2fa800b0c360152009c00d1806002cb7c85e113464872006c00b001a004c6038057118e043a009c00b002600561828aa7119a523a009c5f50016004c1b18015022252c200ac00b1e5a17d40098357009e0d8c04a836f06da0c9400281f3002a015ca50889726750056027800503e60f6c6298c4f170a055448b883d18a1004e00588351a5e23640aa400d8b22002c34b800d06ae004c79685f5154e34346859189112607cc00f819b0042005405840218b221a5c00f819b001617d46868357046a2a9c8c48d0b11264d1c0f9802f1e5a59b415e85c309ee06e40de935d1b9e017c212831d018603c43fe87f1038611ac787401f801617d46868357009e08d45538d0b268e20dc91d8009057a00d457a84f7037210946e74015805e12f43cb95348027002c0068697243a19dc68b823f2df100362c8800b001a19dc90e800b0aa619dc01785f90e72498489b80b909a6162a006c0950016013c0028821001a004c2fa8015107e268c6978325003e0f6c177401f833602543ea87d32de900562fa800b1e5a0254a48802f0d2e013c00281f327365a4c06785990585004e04a800d009e00141ac882116fa03845ae80cf0666004c0cd8a8f184a275c216883b089a00ba009c04f000a211441f81f3005e2264161400d809e00141ac869700163bdc1b6823501c2) (ReplayFast.packedGroup 6 0xb4463883d02aa009c0cd800b012600b441e802f002a210c0f98029118e008425e402d80260054018971900620054049804f0026019c00f800d096600b407480290386009c0cd80091a0600d4017938b0c4e15646904035802a024c027801300ce00a400588c706c627f41d44031805a00a40e180270336002c44988cd118a00bc25e81f2805b002c00a8093118e314400f8c2d009e004c0338b650052314c0e1800d096601246268031012a1a6c01682cf1add00c600685c700121124b3f89d4805b009c00a8093009e004c033801f0052002c1b1869b007e4e7c4278071118a38541f69299241605d401a4027802a024c00480290016231c422883f03e64e6c017802718a621240e1887714c239fc409802c804f009c014883f1a41009e005883f005e211400684b303e6004c00f8029004e00c442481c302ae1a4c6178d031e3900c601380150126013c014800b107e231c422939b03e6002400280951a3e298473f8849005b002c41f802f0052005404988c7108a4e6c00684b303e6004c128885915f1009e41f84e08027003400580150126231c0098c4f005231a42ae804f000a316c38a8027005e20f433b883b007e070c63381f3012a1d6c15740278026522200fc00b002a024c2f089a3005e004ca44800b002a024c2f0861b03e60d8c6ac88931346357c0048029001a12cc027800500ce465c1458095004e03bc1ed8d1f01761bac25386ef14ba01c44c18031037e075c0308477003e213c23590790ead007e04980150bc20034259800b06c6013c033861b0052465c1458027017603bc25380711abe1bbc0f98005012a0f6c0048d591126347c52e8983006206fc0eb806108ee4954a1d40098052024c005801506c6013c0028653003e00b42f08d591abe4a44667861b1346224c0f98659033648ec0049197094e1bbc14588492aa202540e1878307b632a40358a5d231e260c92a8031092900b600580150126231c11d81fd0059007e00580150126231c1b18821006e10b4462883b1ab2007a01bc09310e200b400a800b118e17844d18154805b002c00a8093118e0ce200fc23b005d004e014800d09661b7400982170e7e003400987110dba00a400580150126231c1b18d4d1a9643ac6af81f3112600bc11d801f005a3f6c554402d801a007c00580150126231c875802f06c6357c11d8d4d0dba20dc2da8d4b112607cc00987110052013c7b8802d14be2c24a33402d801a007c244800b002a024c1b18d5f106e16d46a681f300261c440148941213a33f442481c2803f002c00a8093118e43ac01783631abe08ec6a688370b6a352c44981f30026003400f80410e2200a40278005186a2a5461687970aba21dc06e8a5f14c2298c4dc8e7f1cc648cc832890a803f00b4014800b002a024c4638363001a426c00f81f316ca00dc017804b1ee2407441b4037803e07cc01686dd001620fc46680370086066a025c029001a12cc00982170dba1cfa016c013042e1b740148093001a12cc005873f0aa5004e00580150126231c1b1800d0966004c016901d1bbe268c41b92772d2602e407184670096090c1d782c6805b004c00f81f30052426c00580150126231c006802d033620fc91d802f1ee22d92016c6dd0026007c01681f30052426c00580150126231c00680431126233473d85bf02a9010e00f81f30052426c00580150126231c0068f851bbe2d942da88a31eb1007e00680292136002c00a8093118e0d8c422819b118a143430d883b1ab22d9480e802f047622bc3138828802703dc36e800b002a024c4638363001a12cc00f8043118a353404d8d59012a2e046c283ed046e49440094043803e03dc36e8029001600540498363001a12cc0f9803724ee357c39f800b002a024c36e801f01ee07cc01b8029118e4e6c017802d001a055414c819b0c4e2b8c69040378052002c00a8093118e0d8c00684b3009e001441e88cd21d60ea401f8d590dfa0afc04a8c35185a0f6c2ae88a3281100b600580150126231c1b1802d107e23346ac8f6a805b194c00580150126231c1b1804f005e08ec6af8009140d007e07b800b002a024c4638363001a013c00285910b8e122401681f3003e0f0c1ed80950a660c740f180c30b3a250452f803f005e08ec014800b002a024c463939b03e6003473d8c53006e1c0c243403f8016005404988c7047e43aa01bc0292c3a00ba016c00d0b8e002c00a8093118e164441d802f047637fc4eb88450336267421c800b002a024c463830c803f00342e385910dba00a400580150126231c0168c53003e00dc8f98e7b033608ec07d403790e200a400580150126231c006939b00b620fc084819a805b21c4014800b002a024c463800d06b2489c71789412736016c52f81528053002c00a8363012e010ca9a800b01260054545804324ee00a400580151d2a16d467c86fd0126231c021802f151608ec1b18097001a12cc34188d71d6200b404a82bd09ee078c243402d801a002c04980151516231c02184b30d06235c758804f0606039a014c00b002a0d8c04b8093001a12cc34188d71d6233e454588c70eee025401484e916ce09ac5c340298016024c00684b3002a1a0c54588c719f2235c7588777012a0d8c04b806e802b024c00a8821268e498402180570b6e52c445182ee804708145b24021907a210c9cd4015802a)))) (q (q (q (ReplayFast.packedGroup 6 0x14bc36691f1024105261db82f102921cac58c84f703b50526bba816a828300c40a88007029234da093c5dd0366161c2bb800f0f6a05041079049258612ec85181271d8d053603d85670f6620143ff828d0e560b82036c06d0125050e253845680db0534018405380623c44003814d1e22001c018875902a6014c211850b010d014e01881530342069446d8f11000e050c8c38043009e1d64043883b00da53ac4378269085a02642b684350f6a1524404802d0b6a17740294155821200da0a9c14300621d641ce808682a32064014414fa8361514291414d8c86021a0a1c03100f21d6404388db029e32241f482d71aca0534036886f0ada20249bc814300420c6c2f2843122ed053e41d809911b6053c1c3812103423634056414f8ace152c14180bf0159053635a88670881052e2b3854b0ffd050e16b82b9100901e604980310eb2021c09a850b00f204a64208433013220ec216850b00960154094813d8b6a17742f98037127200ba094c643119e162405680b901df03ec8704031806200a202fc60d20b21aaa01dc03b0645014e01b86fd021100d60298a1f0ee500c678881350286001c04388d10eb2013c09e803500f221bc8b682dd0c422104219809900ca10b43b3876500b2015c40d803126960094192834b00960f6c0bd83db05ba23443ac878d025220044ba805f07cd00d60438135000e050c09e8759006a01e61d880ac806b10b4016884108660194468804f10de19348b6864b05ba052c03c80771c6233c459490b30dfa15c49d6873709aa162c02d80ff009603bc01a8b2d03b9052e468886f22da0b74326802d029601ec79b86fd029a053c0d58dc10159053e9a580ac829b210421980650096459c07f8441087a016c1b581aa82972344437916d05ba1934310802d108210cc04c80650296012c26d8a7082970e1c9704143810e050c04c4149817202b20a3c04f005a00142a095c08287021c0038143028b2104219414380b204f42168055028e04f4216805900ae013c3b28767028604a64ce86590f4e1ea43a381290c521c04473812d0c29050e0a2808710be28544ce8983027a10b402a83cb00b21964058804f0ece1d943ad805710fe297c53288fd00061d4c306825d0c5218543f0837d12ce02b40a1804329de00bc7e78197068256fa0a2c04f027a04d404387591082019404c814510de1884266814882531e9c3d487470c2204b40948ad0829310b402a8433028e01620a2c42d00aa2104219809900ca02c402c838910ce02b48708145028f29744b9414587961d9c3b28057130622dc3748147028a21fa0a3c74903c20f8a0a2ca6511fa297c3b380570eca0f2c45b87e112ce28543ad8145008653bc0a3802f09be3f3c0cb87530682106412e82d0828b260c0a1c7650ece1c041bf83810e96097412f812d136e239c22e847f123504f641d8086827304d496e839f0caa007c31c8c5d18b62d9cb0387610ebe123c3d241378bbe162209ac04f008a1d6c0144133899a27ca098c3c9025a0e02097c33100960cb402d40e581ca327c1428fc48257083431a4127966a0adc0fd405f8e52017a067c067019d04863028694823f181434840178c0a005a08ec6050279045e302868a822b18f40cd4111858212b206fc47301bd017e02f81b681bb03744e140cf819e51da087c069228d02160428f3c81a303446bf4001800227b2085c8b915f90416041867a81f7017422240f18a7615e2077c3551d6d03a62f78cb681cf0d1c1ec40e380020f3a070c731033d00d61a594ae8023234c0084015802a00d206ec5c9005103663258afe81ab0a7c02140d389662f4a068d52f0865033e9548036819b2b7401440bd803e203498f4005800a408a05bc005065502c600288aa815b00149f340a7800a1c6a052c00515dd028e0029446813b00141fd404d800a013204dc005256901d60028074812f0014b964095800a1712047c0052461021e002971e810b00149894083800a04e2040c005276101fe002837480fb0014936406f800a2252035c0051b6d01a60028aec80cf00145624065800a33d2031c00506ed016e0028b8e80b3001462a4057800a2ac202ac00517f5014600288e0809f0014639404b800a2f22022c00518f1010e0028c10807f00143014037800a30da01ac0050b7500c60028bac805f00145b7402d800a31aa014c00518c1009e00287428047001439e4021800a1d0200fc005190d00560028ac5008a2252009c005251a2f24bb88bfa801b00149a0400b800a2ac45f18c73025e04a42094009ae360016410802d000a210c2164005804202540058093005a20f40178015009e004c033801f001200a4463800d000a21c41ed939b10f6297c4a080230062008404a80290016024c016883d002a231c438939b0012013c00283db10f6298c7318a5f128200bc013819b001a189c11c8e23213500c601080950052002c049802d107a0054463887127360024027800507b621ec5318e63005e009c0cd801300ce007c00684b3185a30d407485a8804300b441e801f24ee009c0cd802d107a00bc01886270012008426689d680430054049804f0026019c00f800d096600c407480210f1a1a6c0058363005a1a4c4638aaf00e2009c421868b03e6066c0148f23157611f406182c9295d00c60168093002a002c463883d02a9008604980150016) (ReplayFast.packedGroup 6 0x12c02a80570026034c01b80a51d9e25740178a5f14ba25dc4a0899d142a210404c809d29de10cc3308597008636844a1803d08fa45cc0a340d381a60164027804b00aa0f4400380570026178c01781971082026403284331b32297c52e8a6314ca25dc50a8e6311fa0c2c065841701860e341c785ad007a16d41f183f881a70164027804b00aa0f44438800700ae004c329887b14be29745328977133a285447e8841013210cc08b85e3005e065c0658fcf08360e341c78f17033a1d441be861481170c7483a80ed001e022c19d80710b06169c6ca405d8dfa5dd4069401580ba1fb42c6846f01d62b3404f817d0239004e00a8013021902c61e58cca802702c4325812300260c9481e80b9027604d40ea858d08de4f0404f8159023608c41274135802a00241a1880d170d04be2388b048247360400a8123068a3252091c0f90029043664a834501f320345b340b1802a004c19290e102760bec17c80bb00c2076418a401580260c9402a801501620244017834100b6052c086883b00260c9402a801501620244017834100b6052c02e80e901f203dc17e86431126026c04c856d0efe03ec29785dd0b061b340a985430a4503e6321889310de20ec6eb809a81ef02c432181230676177401b8043012200bc41e802907560bdc2c6851f1076026c216809902920014334802d0e064642048c643207a04ec2f981230676438200ac013064a005406180f9207a04ec148809101af2c6418f409181f202e4009813b207a0a448b683b921c200cc07b801501860c0c175821703aa0d242c6897f08de248c048809f01ae058c08e809881f301540098325005e0d0402d814b01f20436870806101760bea07cc32500260154017834100b6052c8b680f905f6053c1d5810c81f30174192801300aa00bc1a0805b029645b400a80c3255603e417c883d025e036407480a5026a2104437883b063a0c7c028887d040608cc116856b238904d602e883d009e00b46eb801f107601143c78ac3085904be420802f021b20ec086843281f3004c02a802f0682016c0a5916d002a030c192886501f2160c4e7833a81fb0f2c1bc40f9875610cc02e832500260154017834100b600540a5916d01f203f441d842d021a0f2c06c803701d201640528dad14be29745318941142a398c357854f0a46137c01b80c3255600b4017814500e220f404c8447009e001c67980010ea1043602a8029085a0f2c09a842d0086004c02a801501860d0402d92ab005a03f40868098802b0154009812f002a016c1a0802f207a02e409d85f7052243848b68cdc802b0c940098055025e20ec216814b22da53bc0a780bb01d2018406c803700ce005404c414f85f6163423890e0825f20ec097414583fe13da097c029025e04d601b80990026010c02a8135017200bc024834100b6052c8b688410289052e1db951a828b015421684330796004c09a80b9005e0d0402d80bb064a051417c883d2a3602cc0ea804f000e018419d85dd00b219640a7806b063621f40ad92c3000a0de2035c1e3029601aa0a7d2ab063e00b40f1814b8e064a020a2c055002604d405c802f0682016c216832521c20bdc0a585870bba016432c814500e2053c955831f005a078c3819281107a013a0a7c05b085a03b40a7831b20ea078c035800f0e064a04159804e829f0c649fa8402828b07fc0a2808a8297160c237833b159a07fc0a2c31f048e06041568402826b0c9417e82fb05220eac87083b922da41a42c4858d005e11bc1a0805b0fda2b340759361023a027a097c42d00aa164404c801500de360404a401599960f2c0a24013864a004c09792db1b0204d400a80b7029e015402580370866052c1e2883b085a332c04c414b8026030c6c080b102960bba0a8c3b70f29053e649800882970c940098135025e360496d80b90012324c02580a511ea29744c1843305f605061c490e11dca192c092858d08de0bf40ea809e826b0eac876412f825e323c02a4127832227ba089cd4701310386219804f000e1d3402b803d00160e3c1c040db9cda16aa059d27b00e101b603684d8810f234421193c3080a21bc2b2842a80f3228c741405380a60a52036c8db1a660ed41d28dd71d7a15b49e1842b02c20e72029c9710e6e0b7c15c80db0f660382018c5df20d64b5c2508e93008e135c28c853d0ae9001e0038134804316d42ee8154800f1d64018807900a601b40038087016602b42b3807b119e21bc41d884121c20edc43e811304560b8401094b5029e2012089c56700f60d3418d831d024e2ca4a5a82330225049e1a68567046e08b40a58113a7021b3436381130a5d02ce3ac806d010e00c4467886f00f220ec00380530166003c3e780ad21c20edc2b688050ffe0b8412282371a62060418d40b380ee024c03c8031010e20ec0148007005a01b4029875901320504090812701661c0c0214141919e21bc2ee8dd30b0e05740a088bf01d215bc26296848283374c0ae85dd119e16bc2f480ef216d049e0188087107610b404c8007000a01b40168037024219a405980ad008651ec8c8802e800f021c03c806d00a600c43ac883b119e21bc0a68151000e210404c8127028202b487083b7096a15b407d814902a60bcc2c6846f277e055c1a6803b0455055e00787b5209100ee395807725120b8440286ed037e4d8401d415385fa)) (q (ReplayFast.packedGroup 6 0x400986430bde0e844208099054e018c01980a5014e0312031c0011082026400dd2c500fa19a440680dc802f20f441d806322da04543218001002e02e409d8151039a210405a801b00123e24194401ba00a28ec68d8d471979005e031916d022a190c3108001002601a400b83032a3607344138a451cc602d400d82d90109006e00d80b4810b210452388fd148a24bc51d8d1b039a01a405a8409010a30545ff8b7317ce176432d86570055021651e899d0cb20cd200dc80d0431005e031916d002e006617f81d70141005e009800100c6190c08a80690032005c8b68581108202740248d9f094e01c40eb807f0e56006a00cc097197a209c5218a3b1cfe346ca5d8659200e15f45df843710f1005e03186430c9a06bc034864b22da045431080010026045c06080cf010a161423a801901e6114405183ff002e061c3da80e101e21bcc37e80f90bb20022050c0a105fd038662c808917e1028e9f580a183b2028a042c00100c6190c01f858b0142210404240cf80d200f45218a3b148a32ec4768e6301c203c428780ce81e3195432c8c3a81c33abc1624085901a0212060ccbd01c20022031c83d107632f403180f101fa026442080010026030408040e78cb24c5a060c13b00d20174413805d027601a4522892f20360304004405d8dfa0734386834d0f76017460540c19476346c5218d731b6a04ec06080a128f20bfc0e080b512e610245ef8b5917a204445a440c1948a24bc51d8d1b01824c5c43d83c328fa4ac407340c19476346c2828a45125e290c4dd87d100d2194c32c912d0cda31445b28bd916a21e3475787a90d1e2e140878df50181040609d80690002004c04b88271476346c31f80090202044c32c8973282a503c03c8be082032f648038b5081e303f442080630276000400980331ba6177404b80bb0aee161c0d480f101631b2432992c50102040452f8db50161040682a8ff510ed03c628b80f081fb026442080630002004c07e92c5027602540808a5f1b6a041e413803d0dfa1eec0e64101a846034a073c3cb17b22de45ac819701cd03f6031813b012a02644208001002600cc076c097018b209c51d8d1b197a01d603a8bf717da27a45fc407580ea30cc61a91d717a901d63348a9320aa503c4f48be080c732f403a80c528f60254420900501320024000801301c2142c6eb877f0f0202ec26582fb0b1a0bfc2288063045e090437b803d1476346c6568ee3152654f456d40e1812e209c51d8d1b01c219a4a5d40e198662eec61a83d12285031603a80090002004c03788410132401406281f7039a209c06bca3b1a364b14069cd47152630b2062c03f011216245e68c5916e630ec5f380a1027d023e406937e80eb000400985e3011e374c2ee818d0b0e025c4208d9f08a211d428b9151246e194c03a80b1904e20345b385db1811023e00085e30012004c4208099197a022603480b5200a351c32c8a5f14ba298c047892b12ee2674731901b101a0cd45b38c09178208645ed862501123acc06584170836115414d88e6813b01a401e8a3b1a3632f402ad0051a8e3abc771403daea6209a000c83d0001002e1e594251b59001605c812e800320ec02a80070002190c02c803d22da0edc00280452a36029c02d82cd022a013c110842c800b0004321805900aa00f48b683b7027600bc0cb804f022a188441d842d0cb2002c2598005006e019c51c86ab00be27d44f884e509c6250468d8f23081a0a941374005802600f400086210c8604548b683b7005204eca8d805b00b201540178197107610b432c800b0fa209cc4208433036610b41e58659032e013c0038057005a00142068a6913365aac531838f1cc61ab2005c05900d204cc35540018016360402a8001013902960ea9460813b20ec2168755000e02740274001805e002c003804f007a0154009883b119e210404c842d08660f2c019838921c20edc432856d01f612d42da85dd008600dc54980b112aa297453284850902285447e8001082a1d3c15f8e6a8067142c3c08dd70efe02ec26582ff28f218da005c03d001640f405c8033069e04ec834829121c200dc097804300de00a42198059007a015441d842d028e026405880c32556035a005c00b1076001c0278055085a1d5404ec84101fa10ca035c6590131002e03584b3107610b43e8805900aa00bc0cb805700262104219809900ca0f2c005803700ce36b452f8a6314ca02a44a08e6311fa141c76486af1f9e09e420d400b80aa10b421983cb009e001c02b81b30bbe00b400293170b120e84787899b2d56297453180a1036209cc1c78983142a104c00580e1018a2432035c83b085a016402a802f002601ac1c483ab08663f3c4c88d1b12e60262035c069008600bc014806b006e00fc41d842d00b2051c02a8197007a004c4208099086602c44b985890186297c05092ab1256344c02d406b805220ec01e8069008610b402c8055005e065c0098841086601941e5809d014201ac02d80411a12041a035c0a1085a013c10b834d00d60c6c18f80b310fa056c06192c302023a6c98b409d808610b400394790b1a0bfc02d845903821c7468886da807b20f41778007009e012c02a83d1007a1d541bc403d8096015401e8841013210cc09e86451bae04a201ec04b00aa016401e8621022a394c32c84da807b016402780070052) (ReplayFast.packedGroup 6 0x1e4429c4015802a005e44e92c4802b32f441387911476346c009cfdf1461003e5f38bdf17662f5497a889d0f221ff2000c0010125002e0fd834f01c900260968192800b0be40ec8eca800302b441d800108be003c0058091112620f404d80d5013200cc87080fb0012013c2168029000a00b43818020800b003c005800108be026c01990e1001203dc048889301f615b443283b7000a02644208643107a05340a982f3069a16340b5846f277e00ec0ab40098002146c004400f8002003c41d809a801f000422f85ef0c86224c05b856f050d002e41d8001013602dc4208099000a002404a851b009610b40178433127200da002c001016e117c44985dd01de0632000c83b0012004c000800f21c2192c00580050bc600540378017003228ec4768d1b069e0eac04c80d70786006c078801d187641545ea401d951e030c18e401b98b20f2c5ec4019807a209c37e92d10399005e00783ab200a4384325800b000a00042f1801500de02e40098099197a034c52f8a5d128236d44c18827039a20341b28c4d185e2f045ed8a8f0186050200acd81001720ec00d800f21c2005406c83ab071200040098009101a32f45b38c4d185e002c5ed40158012003c00b801d013220f4009801b00d20004870864b020e2914497901b148e23f47318a3b1a3628f44c18db50b220c0c1d5838900320f0c0118b7317ce305462c8197026200c40158165069a022c00a40318aa2195c3574023878601d4a3e940f07964ac45ec8b5901a2044420440199476291c68d88fd082e00649648b72803b006c0348017001e438432584fd07560e240008013007e0cec0d88099006a28ec68d88ed00a21d1400e8be917fe2d6c5f88bcf17da100406983dd073e364483780e2803b28ec4768d1b147a267403480230062015402383cb003a14d47918bd480a328ec4768d1b00a22ffc5f88bed01a602741cf83c307dd014651d88ed1a3606c403480230062014402acbe7182a30ec62c83c70caa4b741cf906f090a038a028c3c3008e02741e588751dbe395c5ea4035807a209c10686fd2725008e51d8a471a3623f401880d32592105a00dc00f07720edc0748017001e438432583ab07120004009801b107a233c04c877f0ada03ec2da85dd006a28ec5238d1b11fa51340118050806b43842b6877f0132233c01e8827029205340e6834d02a5008e20a8417057e062440488050d9a152c0908e31030a060c6d3401b801e0eac0008023289a006a018cb6116b219e45b9401d87aa0f4c1e588e717aa267c55d80c90039008e00790e10c96025c00b83b90756000400985dd107a161c2bb8517035202c200dc00f21c2025c27e83890002004c04a8827147629145238d1b125e23f480d8099003600c401a802300a32ffc5498bec804710540118416806b209c51d8d1b0a6e32f2018cb6115262dca011c18b024d006e63e8a931869005e41d80168033351c05a4017907a003c8708001002e006400b800f075640141c4800100260264070802300360224004402380d2209c07c8a3b1a36351c60a810b17fd006e60a871918c9006606c807c802f003c1d590e10002006400b88cf013203ec2ee801a80330ee41db80e8802f003c870864b002e374c2ee858710c2037a00bc00f075600040098099012a03b2007c83d1076005c000800f017204ec2fb802303ee023400c8621022a45b40eb858b08da0b9c01895011a0e32f492e808e80634b1403b80d28033003ca778016801f005c0078023006204548b680350bbe162c23682ff0032075c0758ceb0b5a027c24e817f023d00c60078017026e005c007803100460004009809910820bec2c4858d09861344236807d28f24b1402880751a3a0212028cdfd1ea61bdc3c68317024a011c52e899d000620349868614808f456443b8659185900c6011805110de3b742c682ff08e22532011c6430bde1622007c0170002004c05d803501b20184007805f022a161402a951b008e008c0d980851476346c42080751979008e2ef80310046413a02ac05f022a188400b800f017600d406c80610002004c03182750366210442f8071010a28ec68d8cad00aa46e2038c1b303b21cdc16d82971652200415a807080ef29744ce880d066a196462640718bbe01c4138849900f601dc91a811f0b61018e00b80bb01b201840008cbd016a196419b40318bbe1284018873101b5017e00b800f017600d406c80610bbe00040098841074202640eb80632a36017c0d980851476346c03a92c4810b4974413807f901a033203ac0e72822314202fc7cb00be128470240638176003c00b803520d6036403085df0742075c04c8001157201fc02f8dd70e6e0b6c14b81bd04c2092c26784c7100642d42d5405f80a232f405a886f0cb20a2405e81e3037d003e05d8017006a036403085df0c860e840eb884100be15dc340800f041209840df405f831a004c00080170c864b142ef83a10736401400f94072cd6297450a8003101a31745e08c5b197e1d4c0f18253037d00d60318841010a019c000801310a201d43e88099000620340048cbd15422d9c6268c5d261a30bc5ed94151472002c0cb80a91b5a0e3402f8a5d0c4a2854374803507c61d3204ed31701a6518c2004075997a026403a8a5f1b6a209c37e80a70f76007a042c063000201f64068cbd16ce102c6174063802e))) (q (q (ReplayFast.packedGroup 5 0xca005c001000a0d4c0054017834e01b4140400b815a000416f88d107624d2c848877f0049001600782ef002e003c002802d0052002c01b804500021e5c049883d009e000c056854d07620cfca8d9091142e28640ea916d1c36298419d955b0f8e010c2f78058802f003c177800f000a00b441e804f0052002c01b800f008a012c04c8669108210cc0098a70800b003c177800f0052001441e804f00b2002c01b80450f8e004e52e8a150205001600280ac8017004c056883b000223441d8835f049212dc420915f02ee375c17d886f05f2076476587bf023202bc00580868027024c007883d009e004c02c80ad107610b4032801d00520114021809700f1004e05680930bba005a002c00106be0ec41698005017d003e41d8cbd2ede000405683b100260e1441e8013000202b41a5833f0762003c041801b014e20340668b6718ba2e1c1a388271476346c6fb9143261a0f0c1fa831b003f0aac950401b907a004c00080ad067e4634007808303aa20345508c4d019a5ac462e801f0f8a006c9868c2f1bee297c52e8a630006250470d8a151cc61d3409c8098803700041d8918d0036024a00fd2b12556433c10383eb2896129437d9445241615140a180930b0616aa00dc34b212202cc5cb846f070e3d4419740138026000405683b126963212009c00f0026029c7ae8841107a203404180cd13f20b52009cc85001e01fc04c88410036003c056801d107a5dbc009880d14be4c345e08b67185e25047a1401d80020364848401b907a025c0078083003620349f088268037003c0418a3b1a362104706806b020a2f62007ccbd001e006c04980ad0c8600041d88019067e0d2c09d80bf1ec20a4c07480948037003c0008093101a02b4411883d0c865ac462e8bc1108202fc1fb8bda802f190c00080bf08ee4242007c00f0125004e44e8e0d0cd230cc5ea889d0f22004a007c00f002e02b400cc5dd1ba6190c00080bf067e02ec23b894c802f02b40078099000220f44698643017e0cfc14984b500ba005c00c92c5113a20346178c091eb2316a00ccc7d18e230d4607810918d1005e000834b067e01cc013812b03b5003e0568643001e17740008841107a178c05f84772122029c7ae976f002a005c0408827258a006451d9407222a2f1200ac5dd0c86000405f84770b0e0e6c23a84a71b3d003e0568001107a005400f809911a6190c42083b1017e4d2c3ac976f001e0c947ae943905f6424405984b52b6e147c22b84af278610f415f8ea5113a203462e8cbd101a42e4a434015815a0264000883d11a621041d880732696029c7ae800faede003c00a89a68033209c962880d1476) (ReplayFast.packedGroup 4 0x1964002805b0016012c0498001015a0ec442084332696000c0338069003e06cc07f802c8007000405683b10126002c025800500b62104219934b00220c94001802f07b6016432c80570af60bac87f8037003e03fc01681b300860074004801b2881007600083b111a209cc0e5825b22da1d444378a171bae280c05d8da30db5006e020800307b6007432c8057001224a44ba8a5d003634e47ce80cb11020cd40f181eb03ce031c3c689e7009a1bec22e844e8013000c32c899d142a0cd44a1861505c61894004401f8e0a1c7401681b3008500763d384e31bc64fbc3a640178126000405683b100160014007883b108200449a58325002e32f200dc6290c4a1a8c0554017816a227c32c8c91101a2e1c62e8bdb019a2d9c01c8d1f184a316c52f8c2f036636d40e688268017000400580ad0696024c008c001076223449a58f6109d5002e41d800f0052001402c80450002020c21680ad07620cfc41e8755009e004c3e38879006e0f0c1fa801f07e10016002883b19790016002800110e2002c00d8011002e0124056800111a20ec425b824922be03d40d08dd70856459a00bc00111a2005a00dc00b10e20014056800111a20ec41af84b70492457c42081771bae021c00082df11a21cdc70b80531a660092005c093000a002c05680010762)) (q (ReplayFast.packedGroup 2 0x245c0168015006e19a40c7400980020ec432180bf2696001400c833f06960a4c00440078006001c056400b800602b40078007800e024a004d14d163213da003c00107620014321850b29d6375c3bf80bb099618dc17f4003907a20ec04c8017009e00a40038059085a196400180450106004c6fb400380b2) (ReplayFast.packedGroup 1 0x1a00040018005015a0ec441e80990016016c0278007008a20ec216875501264d2c420802f0866002402583db0666)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223197 : (runProg 6 (evenMask 217) (s2223197,get4 s2223197 0) p2223197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1602 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h58 h114 h123 h125
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223197 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2907,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z928,Z3776,Z928,Z928⟩,⟨Z1583,Z4102,Z1583,Z1583⟩,Z2271⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3237 u59 59) u61 61),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1079,Z3909,Z1079,Z1079⟩,⟨Z1748,Z4166,Z1748,Z1748⟩,Z2419⟩,⟨⟨Z550,Z3353,Z550,Z550⟩,⟨(R Z1321 u122 122),Z3974,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1912 6),Z2649⟩,⟨⟨(R u71 Z729 71),Z3589,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R (R Z1451 u25 25) u61 61),Z4038,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2156,Z2794⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3052,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z972,Z3823,Z972,Z972⟩,⟨Z1615,Z4118,Z1615,Z1615⟩,Z2329⟩,⟨⟨Z421,Z3271,Z421,Z421⟩,⟨(R u7 Z1122 7),(R Z3925 u114 114),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1780,Z2448⟩,⟨⟨Z578,Z3415,Z578,Z578⟩,⟨(R Z1373 u123 123),Z3990,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1951 70),Z2665⟩,⟨⟨Z775,Z3625,Z775,Z775⟩,⟨Z1507,Z4054,Z1507,Z1507⟩,(R (R Z2196 u41 41) u59 59),Z2817⟩⟩,⟨⟨⟨Z161,(R u125 (R u121 Z3138 121) 125),Z161,Z161⟩,⟨Z992,Z3861,Z992,Z992⟩,⟨Z1637,Z4134,Z1637,Z1637⟩,Z2366⟩,⟨⟨Z472,Z3295,Z472,Z472⟩,⟨Z1168,Z3942,Z1168,Z1168⟩,Z1826,Z2476⟩,⟨⟨Z633,Z3469,Z633,Z633⟩,⟨Z1392,Z4006,Z1392,Z1392⟩,(R u71 Z1997 71),(R Z2697 u114 114)⟩,⟨⟨Z845,Z3661,Z845,Z845⟩,⟨Z1531,(R Z4070 u114 114),Z1531,Z1531⟩,Z2229,Z2849⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u125 Z3188 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1031,Z3884,Z1031,Z1031⟩,⟨Z1704,(R Z4150 u114 114),Z1704,Z1704⟩,Z2389⟩,⟨⟨Z506,Z3315,Z506,Z506⟩,⟨Z1210,Z3958,Z1210,Z1210⟩,Z1860,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u70 Z679 70),Z3543,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1413,Z4022,Z1413,Z1413⟩,Z2034,Z2757⟩,⟨⟨(R Z897 u114 114),Z3733,(R Z897 u114 114),(R Z897 u114 114)⟩,⟨Z1552,Z4086,Z1552,Z1552⟩,Z2252,Z2883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2911,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,Z3786,Z935,Z935⟩,⟨Z1589,(R Z4106 u114 114),Z1589,Z1589⟩,Z2280⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3246,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1093 70),Z3913,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1754,Z2427⟩,⟨⟨Z554,Z3376,Z554,Z554⟩,⟨(R (R Z1344 u25 25) u59 59),Z3978,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u6 Z1921 6),Z2653⟩,⟨⟨Z739,Z3602,Z739,Z739⟩,⟨Z1481,Z4042,Z1481,Z1481⟩,(R (R Z2166 u105 105) u122 122),Z2803⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3095,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z976,Z3829,Z976,Z976⟩,⟨Z1619,Z4122,Z1619,Z1619⟩,Z2333⟩,⟨⟨Z442,Z3275,Z442,Z442⟩,⟨(R u71 Z1139 71),Z3929,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1789,Z2457⟩,⟨⟨Z590,Z3433,Z590,Z590⟩,⟨Z1377,Z3994,Z1377,Z1377⟩,(R u7 Z1965 7),Z2679⟩,⟨⟨Z786,Z3637,Z786,Z786⟩,⟨Z1513,Z4058,Z1513,Z1513⟩,Z2214,Z2821⟩⟩,⟨⟨⟨Z189,(R u125 (R u121 Z3148 121) 125),Z189,Z189⟩,⟨Z999,Z3866,Z999,Z999⟩,⟨(R u1 Z1644 1),Z4138,(R u1 Z1644 1),(R u1 Z1644 1)⟩,Z2371⟩,⟨⟨Z478,Z3301,Z478,Z478⟩,⟨Z1176,Z3946,Z1176,Z1176⟩,Z1831,Z2483⟩,⟨⟨(R u6 Z647 6),Z3489,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1399,Z4010,Z1399,Z1399⟩,(R u71 Z2003 71),Z2704⟩,⟨⟨Z856,Z3690,Z856,Z856⟩,⟨Z1537,Z4074,Z1537,Z1537⟩,Z2233,Z2855⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3198,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1043,Z3896,Z1043,Z1043⟩,⟨Z1718,Z4154,Z1718,Z1718⟩,Z2394⟩,⟨⟨Z513,Z3320,Z513,Z513⟩,⟨Z1215,Z3962,Z1215,Z1215⟩,(R Z1875 u5 5),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u7 Z700 7),Z3563,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1417,Z4026,Z1417,Z1417⟩,Z2048,Z2764⟩,⟨⟨Z902,Z3739,Z902,Z902⟩,⟨Z1565,Z4090,Z1565,Z1565⟩,Z2256,Z2890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u58 (R u57 Z2950 57) 58),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z945,Z3792,Z945,Z945⟩,⟨Z1604,Z4110,Z1604,Z1604⟩,(R Z2300 u61 61)⟩,⟨⟨Z368,(R Z3262 u123 123),Z368,Z368⟩,⟨(R u70 Z1100 70),Z3917,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1768,Z2432⟩,⟨⟨Z559,Z3384,Z559,Z559⟩,⟨(R (R Z1348 u25 25) u59 59),Z3982,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u70 Z1938 70),Z2657⟩,⟨⟨Z751,Z3614,Z751,Z751⟩,⟨Z1485,Z4046,Z1485,Z1485⟩,Z2170,Z2808⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3099 u122 122) u123 123),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z980,Z3843,Z980,Z980⟩,⟨Z1625,Z4126,Z1625,Z1625⟩,Z2343⟩,⟨⟨Z451,Z3279,Z451,Z451⟩,⟨(R u71 Z1148 71),Z3933,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1798,Z2461⟩,⟨⟨(R Z601 u5 5),Z3439,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1382,Z3998,Z1382,Z1382⟩,(R u7 Z1974 7),Z2683⟩,⟨⟨Z792,Z3645,Z792,Z792⟩,⟨Z1520,Z4062,Z1520,Z1520⟩,(R Z2221 u123 123),Z2837⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3158,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1003,Z3875,Z1003,Z1003⟩,⟨(R u65 Z1670 65),Z4142,(R u65 Z1670 65),(R u65 Z1670 65)⟩,Z2379⟩,⟨⟨Z487,Z3305,Z487,Z487⟩,⟨Z1186,Z3950,Z1186,Z1186⟩,Z1839,Z2487⟩,⟨⟨(R u70 Z661 70),Z3505,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1405,Z4014,Z1405,Z1405⟩,Z2016,(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z870,Z3710,Z870,Z870⟩,⟨Z1541,Z4078,Z1541,Z1541⟩,Z2238,Z2859⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3211,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1056 u69 69),Z3901,(R Z1056 u69 69),(R Z1056 u69 69)⟩,⟨Z1730,Z4158,Z1730,Z1730⟩,Z2399⟩,⟨⟨Z522,Z3327,Z522,Z522⟩,⟨Z1306,(R Z3966 u114 114),Z1306,Z1306⟩,Z1889,Z2639⟩,⟨⟨Z709,Z3569,Z709,Z709⟩,⟨Z1421,Z4030,Z1421,Z1421⟩,Z2059,Z2768⟩,⟨⟨Z909,Z3758,Z909,Z909⟩,⟨Z1570,Z4094,Z1570,Z1570⟩,Z2261,Z2897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u58 (R u57 Z2954 57) 58),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z954,Z3806,Z954,Z954⟩,⟨Z1611,Z4114,Z1611,Z1611⟩,(R u125 Z2305 125)⟩,⟨⟨(R u65 Z396 65),Z3267,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1113 7),Z3921,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1774,Z2436⟩,⟨⟨Z566,Z3390,Z566,Z566⟩,⟨Z1365,Z3986,Z1365,Z1365⟩,(R u70 Z1946 70),Z2661⟩,⟨⟨Z760,Z3618,Z760,Z760⟩,⟨Z1494,Z4050,Z1494,Z1494⟩,(R Z2192 u41 41),Z2812⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3104 u122 122),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z985,Z3854,Z985,Z985⟩,⟨Z1629,Z4130,Z1629,Z1629⟩,Z2356⟩,⟨⟨Z463,Z3283,Z463,Z463⟩,⟨(R u71 Z1155 71),Z3937,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1822,Z2467⟩,⟨⟨(R Z627 u69 69),Z3446,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1386,(R Z4002 u114 114),Z1386,Z1386⟩,(R u71 Z1988 71),Z2693⟩,⟨⟨(R u65 Z821 65),Z3654,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1526,Z4066,Z1526,Z1526⟩,Z2225,Z2841⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3178,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1011,Z3880,Z1011,Z1011⟩,⟨Z1693,Z4146,Z1693,Z1693⟩,Z2385⟩,⟨⟨Z500,Z3309,Z500,Z500⟩,⟨Z1200,Z3954,Z1200,Z1200⟩,Z1849,(R u58 Z2561 58)⟩,⟨⟨(R u70 Z673 70),Z3512,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1409,Z4018,Z1409,Z1409⟩,Z2023,Z2753⟩,⟨⟨Z882,Z3719,Z882,Z882⟩,⟨Z1546,Z4082,Z1546,Z1546⟩,Z2242,Z2878⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z3233 u59 59) u61 61),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1071 6),Z3905,(R u6 Z1071 6),(R u6 Z1071 6)⟩,⟨(R Z1744 u114 114),Z4162,(R Z1744 u114 114),(R Z1744 u114 114)⟩,Z2412⟩,⟨⟨Z533,Z3335,Z533,Z533⟩,⟨(R (R Z1317 u89 89) u122 122),Z3970,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R Z1902 u69 69),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z721 71),Z3577,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1428,Z4034,Z1428,Z1428⟩,Z2063,Z2783⟩,⟨⟨Z921,Z3762,Z921,Z921⟩,⟨Z1578,Z4098,Z1578,Z1578⟩,Z2265,Z2903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2908,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z929,Z3778,Z929,Z929⟩,⟨Z1584,Z4103,Z1584,Z1584⟩,Z2274⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u125 Z3239 125),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1086 70),Z3910,(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨Z1749,Z4167,Z1749,Z1749⟩,Z2420⟩,⟨⟨Z551,Z3372,Z551,Z551⟩,⟨Z1322,Z3975,Z1322,Z1322⟩,(R u6 Z1915 6),Z2650⟩,⟨⟨(R u71 Z730 71),Z3591,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1452 u61 61),Z4039,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2158,(R Z2800 u114 114)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u58 Z3064 58),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z973,Z3826,Z973,Z973⟩,⟨Z1616,Z4119,Z1616,Z1616⟩,Z2330⟩,⟨⟨Z424,Z3272,Z424,Z424⟩,⟨(R u7 Z1127 7),(R Z3926 u114 114),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1783,Z2451⟩,⟨⟨Z579,Z3422,Z579,Z579⟩,⟨(R (R Z1374 u89 89) u123 123),Z3991,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z1952,Z2666⟩,⟨⟨Z777,Z3627,Z777,Z777⟩,⟨Z1508,Z4055,Z1508,Z1508⟩,Z2201,Z2818⟩⟩,⟨⟨⟨Z162,(R u125 (R u121 Z3142 121) 125),Z162,Z162⟩,⟨Z993,Z3862,Z993,Z993⟩,⟨Z1638,Z4135,Z1638,Z1638⟩,Z2367⟩,⟨⟨Z474,Z3296,Z474,Z474⟩,⟨Z1170,Z3943,Z1170,Z1170⟩,Z1827,Z2477⟩,⟨⟨(R u6 Z635 6),Z3472,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1393,Z4007,Z1393,Z1393⟩,(R u71 Z1999 71),(R Z2699 u114 114)⟩,⟨⟨Z846,Z3663,Z846,Z846⟩,⟨Z1534,Z4071,Z1534,Z1534⟩,Z2230,Z2850⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u125 Z3192 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1035,Z3885,Z1035,Z1035⟩,⟨Z1705,(R Z4151 u114 114),Z1705,Z1705⟩,Z2390⟩,⟨⟨Z507,Z3317,Z507,Z507⟩,⟨Z1212,Z3959,Z1212,Z1212⟩,Z1866,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z686,Z3545,Z686,Z686⟩,⟨Z1414,Z4023,Z1414,Z1414⟩,Z2035,Z2758⟩,⟨⟨Z898,Z3735,Z898,Z898⟩,⟨Z1553,Z4087,Z1553,Z1553⟩,Z2253,Z2884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u58 (R u57 Z2947 57) 58),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z937,Z3787,Z937,Z937⟩,⟨Z1590,Z4107,Z1590,Z1590⟩,Z2285⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3247,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1095 70),Z3914,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1757,Z2429⟩,⟨⟨Z555,Z3378,Z555,Z555⟩,⟨(R (R Z1345 u25 25) u59 59),Z3979,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u6 Z1923 6),Z2654⟩,⟨⟨Z745,Z3603,Z745,Z745⟩,⟨Z1482,Z4043,Z1482,Z1482⟩,(R (R Z2167 u105 105) u122 122),(R Z2804 u114 114)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3096,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z977,Z3830,Z977,Z977⟩,⟨Z1620,Z4123,Z1620,Z1620⟩,Z2335⟩,⟨⟨Z446,Z3276,Z446,Z446⟩,⟨(R u71 Z1142 71),Z3930,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1794,Z2458⟩,⟨⟨Z593,Z3434,Z593,Z593⟩,⟨Z1378,Z3995,Z1378,Z1378⟩,(R u7 Z1967 7),Z2680⟩,⟨⟨Z787,Z3641,Z787,Z787⟩,⟨Z1514,Z4059,Z1514,Z1514⟩,(R (R Z2217 u105 105) u123 123),Z2823⟩⟩,⟨⟨⟨Z190,(R u125 (R u121 Z3149 121) 125),Z190,Z190⟩,⟨Z1000,Z3868,Z1000,Z1000⟩,⟨(R u1 Z1647 1),Z4139,(R u1 Z1647 1),(R u1 Z1647 1)⟩,Z2372⟩,⟨⟨Z480,Z3302,Z480,Z480⟩,⟨Z1178,Z3947,Z1178,Z1178⟩,Z1834,Z2484⟩,⟨⟨(R u6 Z648 6),Z3491,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1402,Z4011,Z1402,Z1402⟩,(R u71 Z2004 71),Z2710⟩,⟨⟨Z858,Z3696,Z858,Z858⟩,⟨Z1538,Z4075,Z1538,Z1538⟩,Z2234,Z2856⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3199,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1051 u69 69),Z3897,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1720,Z4155,Z1720,Z1720⟩,Z2395⟩,⟨⟨Z516,Z3321,Z516,Z516⟩,⟨Z1269,Z3963,Z1269,Z1269⟩,(R Z1876 u5 5),Z2626⟩,⟨⟨(R u7 Z703 7),Z3564,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1418,Z4027,Z1418,Z1418⟩,Z2049,Z2765⟩,⟨⟨Z903,Z3742,Z903,Z903⟩,⟨Z1566,Z4091,Z1566,Z1566⟩,Z2257,Z2891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u58 (R u57 Z2951 57) 58),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z947,Z3801,Z947,Z947⟩,⟨Z1607,Z4111,Z1607,Z1607⟩,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨(R u1 Z370 1),Z3264,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1102 70),Z3918,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1769,Z2433⟩,⟨⟨Z560,Z3385,Z560,Z560⟩,⟨Z1353,Z3983,Z1353,Z1353⟩,(R u70 Z1940 70),Z2658⟩,⟨⟨Z752,Z3615,Z752,Z752⟩,⟨Z1486,Z4047,Z1486,Z1486⟩,Z2177,Z2809⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3100 u122 122) u123 123),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z981,Z3847,Z981,Z981⟩,⟨Z1626,Z4127,Z1626,Z1626⟩,Z2345⟩,⟨⟨Z457,Z3280,Z457,Z457⟩,⟨(R u71 Z1150 71),Z3934,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1799,Z2464⟩,⟨⟨(R Z602 u5 5),Z3441,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1383,Z3999,Z1383,Z1383⟩,(R u7 Z1976 7),Z2690⟩,⟨⟨(R u1 Z795 1),Z3651,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1522,Z4063,Z1522,Z1522⟩,(R (R Z2222 u105 105) u123 123),Z2838⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u58 Z3169 58),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1004,Z3876,Z1004,Z1004⟩,⟨(R u65 Z1673 65),Z4143,(R u65 Z1673 65),(R u65 Z1673 65)⟩,Z2382⟩,⟨⟨Z490,Z3306,Z490,Z490⟩,⟨Z1187,Z3951,Z1187,Z1187⟩,Z1841,(R u58 Z2552 58)⟩,⟨⟨(R u70 Z664 70),Z3508,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1406,Z4015,Z1406,Z1406⟩,Z2017,(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z872,Z3713,Z872,Z872⟩,⟨Z1543,Z4079,Z1543,Z1543⟩,Z2239,Z2868⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3220,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1057,Z3902,Z1057,Z1057⟩,⟨Z1741,Z4159,Z1741,Z1741⟩,Z2401⟩,⟨⟨Z524,Z3328,Z524,Z524⟩,⟨Z1307,Z3967,Z1307,Z1307⟩,Z1890,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z714 71),Z3572,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1422,Z4031,Z1422,Z1422⟩,Z2060,Z2779⟩,⟨⟨Z911,Z3759,Z911,Z911⟩,⟨Z1571,(R Z4095 u114 114),Z1571,Z1571⟩,Z2262,Z2898⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u58 (R u57 Z2955 57) 58),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z957,Z3808,Z957,Z957⟩,⟨Z1612,Z4115,Z1612,Z1612⟩,(R u125 Z2310 125)⟩,⟨⟨(R u65 Z399 65),Z3268,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1116 7),Z3922,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1775,Z2439⟩,⟨⟨Z574,Z3405,Z574,Z574⟩,⟨(R (R Z1370 u89 89) u123 123),Z3987,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1947 70),Z2662⟩,⟨⟨Z768,Z3619,Z768,Z768⟩,⟨Z1496,Z4051,Z1496,Z1496⟩,(R (R Z2193 u41 41) u59 59),Z2813⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u125 (R u121 Z3132 121) 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z986,Z3858,Z986,Z986⟩,⟨Z1634,Z4131,Z1634,Z1634⟩,Z2360⟩,⟨⟨Z466,Z3284,Z466,Z466⟩,⟨(R u71 Z1156 71),Z3938,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1823,Z2468⟩,⟨⟨(R Z628 u69 69),Z3462,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1387,Z4003,Z1387,Z1387⟩,(R u71 Z1991 71),(R Z2694 u114 114)⟩,⟨⟨(R u65 Z824 65),Z3656,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1528,Z4067,Z1528,Z1528⟩,Z2226,Z2843⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3182 u61 61),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1013,Z3881,Z1013,Z1013⟩,⟨Z1695,(R Z4147 u114 114),Z1695,Z1695⟩,Z2386⟩,⟨⟨Z501,Z3310,Z501,Z501⟩,⟨Z1202,Z3955,Z1202,Z1202⟩,Z1850,(R Z2564 u49 49)⟩,⟨⟨(R u70 Z674 70),Z3514,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1410,Z4019,Z1410,Z1410⟩,Z2025,Z2754⟩,⟨⟨(R Z894 u114 114),Z3721,(R Z894 u114 114),(R Z894 u114 114)⟩,⟨Z1547,(R Z4083 u114 114),Z1547,Z1547⟩,Z2243,Z2880⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z3234 u59 59) u61 61),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1073 6),Z3906,(R u6 Z1073 6),(R u6 Z1073 6)⟩,⟨(R Z1745 u114 114),Z4163,(R Z1745 u114 114),(R Z1745 u114 114)⟩,Z2413⟩,⟨⟨Z534,Z3337,Z534,Z534⟩,⟨(R (R Z1318 u89 89) u122 122),Z3971,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R Z1904 u69 69),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z723 71),Z3578,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1430,Z4035,Z1430,Z1430⟩,Z2117,Z2787⟩,⟨⟨Z924,Z3763,Z924,Z924⟩,⟨Z1579,Z4099,Z1579,Z1579⟩,Z2266,Z2904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2909,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z931,Z3783,Z931,Z931⟩,⟨Z1586,Z4104,Z1586,Z1586⟩,Z2276⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u125 Z3240 125),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1089 70),Z3911,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1751,Z2421⟩,⟨⟨Z552,Z3373,Z552,Z552⟩,⟨Z1339,Z3976,Z1339,Z1339⟩,(R u6 Z1918 6),Z2651⟩,⟨⟨(R u71 Z732 71),Z3593,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R (R Z1454 u25 25) u61 61),Z4040,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2161,(R Z2801 u114 114)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u58 Z3066 58),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z974,Z3827,Z974,Z974⟩,⟨Z1617,Z4120,Z1617,Z1617⟩,Z2331⟩,⟨⟨Z434,Z3273,Z434,Z434⟩,⟨(R u7 Z1130 7),Z3927,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1784,Z2455⟩,⟨⟨Z580,Z3425,Z580,Z580⟩,⟨Z1375,Z3992,Z1375,Z1375⟩,Z1958,Z2667⟩,⟨⟨Z781,Z3632,Z781,Z781⟩,⟨Z1511,(R Z4056 u114 114),Z1511,Z1511⟩,Z2203,Z2819⟩⟩,⟨⟨⟨Z187,(R u125 (R u121 Z3143 121) 125),Z187,Z187⟩,⟨Z995,Z3863,Z995,Z995⟩,⟨Z1639,Z4136,Z1639,Z1639⟩,Z2368⟩,⟨⟨Z475,Z3297,Z475,Z475⟩,⟨Z1172,Z3944,Z1172,Z1172⟩,Z1828,Z2479⟩,⟨⟨(R u6 Z641 6),Z3486,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1394,Z4008,Z1394,Z1394⟩,(R u71 Z2000 71),Z2700⟩,⟨⟨Z847,Z3670,Z847,Z847⟩,⟨Z1535,Z4072,Z1535,Z1535⟩,Z2231,Z2853⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u125 Z3193 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1037,Z3886,Z1037,Z1037⟩,⟨Z1707,(R Z4152 u114 114),Z1707,Z1707⟩,Z2392⟩,⟨⟨Z510,Z3318,Z510,Z510⟩,⟨Z1213,Z3960,Z1213,Z1213⟩,Z1869,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u7 Z691 7),Z3546,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1415,Z4024,Z1415,Z1415⟩,Z2040,Z2759⟩,⟨⟨Z899,Z3737,Z899,Z899⟩,⟨Z1555,Z4088,Z1555,Z1555⟩,Z2254,Z2885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u58 (R u57 Z2948 57) 58),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z939,Z3789,Z939,Z939⟩,⟨Z1595,Z4108,Z1595,Z1595⟩,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u125 Z3252 125),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1097 70),Z3915,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1760,Z2430⟩,⟨⟨Z556,Z3380,Z556,Z556⟩,⟨(R (R Z1346 u25 25) u59 59),Z3980,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u6 Z1925 6),Z2655⟩,⟨⟨Z746,Z3610,Z746,Z746⟩,⟨Z1483,Z4044,Z1483,Z1483⟩,(R (R Z2168 u105 105) u122 122),Z2806⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3097,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z978,Z3831,Z978,Z978⟩,⟨Z1622,Z4124,Z1622,Z1622⟩,Z2340⟩,⟨⟨Z447,Z3277,Z447,Z447⟩,⟨(R u71 Z1144 71),Z3931,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1795,Z2459⟩,⟨⟨Z596,Z3436,Z596,Z596⟩,⟨Z1380,Z3996,Z1380,Z1380⟩,(R u7 Z1968 7),Z2681⟩,⟨⟨Z789,Z3642,Z789,Z789⟩,⟨Z1518,Z4060,Z1518,Z1518⟩,(R (R Z2219 u105 105) u123 123),Z2824⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u125 (R u121 Z3150 121) 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1001,Z3873,Z1001,Z1001⟩,⟨(R u1 Z1653 1),(R Z4140 u114 114),(R u1 Z1653 1),(R u1 Z1653 1)⟩,Z2374⟩,⟨⟨Z481,Z3303,Z481,Z481⟩,⟨Z1181,Z3948,Z1181,Z1181⟩,Z1837,Z2485⟩,⟨⟨(R u6 Z651 6),Z3500,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1403,Z4012,Z1403,Z1403⟩,Z2005,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z860,Z3707,Z860,Z860⟩,⟨Z1539,Z4076,Z1539,Z1539⟩,Z2235,Z2857⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3200,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1053 u69 69),Z3899,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨Z1721,Z4156,Z1721,Z1721⟩,Z2396⟩,⟨⟨Z519,Z3322,Z519,Z519⟩,⟨Z1286,Z3964,Z1286,Z1286⟩,Z1879,Z2627⟩,⟨⟨(R u7 Z704 7),Z3566,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1419,Z4028,Z1419,Z1419⟩,Z2051,Z2766⟩,⟨⟨Z905,Z3749,Z905,Z905⟩,⟨Z1567,Z4092,Z1567,Z1567⟩,Z2259,Z2892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u58 (R u57 Z2952 57) 58),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z950,Z3803,Z950,Z950⟩,⟨Z1609,Z4112,Z1609,Z1609⟩,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨(R u1 Z379 1),Z3265,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1103 70),Z3919,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1772,Z2434⟩,⟨⟨Z562,Z3386,Z562,Z562⟩,⟨Z1354,Z3984,Z1354,Z1354⟩,(R u70 Z1941 70),Z2659⟩,⟨⟨Z755,Z3616,Z755,Z755⟩,⟨Z1492,Z4048,Z1492,Z1492⟩,Z2188,Z2810⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3101 u122 122) u123 123),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z982,Z3848,Z982,Z982⟩,⟨Z1627,Z4128,Z1627,Z1627⟩,Z2354⟩,⟨⟨Z459,Z3281,Z459,Z459⟩,⟨(R u71 Z1152 71),Z3935,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1820,Z2465⟩,⟨⟨Z610,Z3443,Z610,Z610⟩,⟨Z1384,Z4000,Z1384,Z1384⟩,(R u7 Z1977 7),Z2691⟩,⟨⟨(R u1 Z804 1),Z3652,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1523,Z4064,Z1523,Z1523⟩,Z2223,Z2839⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u58 Z3175 58),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1006,Z3877,Z1006,Z1006⟩,⟨(R u65 Z1679 65),Z4144,(R u65 Z1679 65),(R u65 Z1679 65)⟩,Z2383⟩,⟨⟨Z493,Z3307,Z493,Z493⟩,⟨Z1194,Z3952,Z1194,Z1194⟩,Z1842,(R u58 Z2559 58)⟩,⟨⟨(R u70 Z667 70),Z3509,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1407,Z4016,Z1407,Z1407⟩,Z2019,Z2730⟩,⟨⟨Z873,Z3716,Z873,Z873⟩,⟨Z1544,Z4080,Z1544,Z1544⟩,Z2240,Z2872⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3231,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1060 6),Z3903,(R u6 Z1060 6),(R u6 Z1060 6)⟩,⟨(R Z1742 u114 114),Z4160,(R Z1742 u114 114),(R Z1742 u114 114)⟩,Z2409⟩,⟨⟨Z526,Z3331,Z526,Z526⟩,⟨Z1309,Z3968,Z1309,Z1309⟩,(R Z1900 u69 69),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 Z717 71),Z3574,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1423,Z4032,Z1423,Z1423⟩,Z2061,Z2781⟩,⟨⟨Z913,Z3760,Z913,Z913⟩,⟨Z1572,Z4096,Z1572,Z1572⟩,Z2263,Z2901⟩⟩⟩,⟨⟨⟨⟨Z35,(R u58 (R u57 Z2956 57) 58),Z35,Z35⟩,⟨Z960,Z3809,Z960,Z960⟩,⟨Z1613,(R Z4116 u114 114),Z1613,Z1613⟩,(R u125 Z2316 125)⟩,⟨⟨(R u65 Z405 65),Z3269,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1118 7),Z3923,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1777,Z2444⟩,⟨⟨Z575,Z3408,Z575,Z575⟩,⟨(R (R Z1371 u89 89) u123 123),Z3988,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u70 Z1949 70),Z2663⟩,⟨⟨Z769,Z3620,Z769,Z769⟩,⟨Z1497,Z4052,Z1497,Z1497⟩,(R (R Z2194 u41 41) u59 59),Z2814⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u125 (R u121 Z3136 121) 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z987,Z3859,Z987,Z987⟩,⟨Z1635,Z4132,Z1635,Z1635⟩,Z2361⟩,⟨⟨Z468,Z3291,Z468,Z468⟩,⟨Z1158,Z3940,Z1158,Z1158⟩,Z1824,Z2469⟩,⟨⟨(R Z630 u69 69),Z3465,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1389,Z4004,Z1389,Z1389⟩,(R u71 Z1993 71),(R Z2695 u114 114)⟩,⟨⟨(R u65 Z830 65),Z3658,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1529,Z4068,Z1529,Z1529⟩,Z2227,Z2844⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u125 Z3186 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1019,Z3882,Z1019,Z1019⟩,⟨Z1696,(R Z4148 u114 114),Z1696,Z1696⟩,Z2387⟩,⟨⟨Z503,Z3313,Z503,Z503⟩,⟨Z1204,Z3956,Z1204,Z1204⟩,Z1851,Z2594⟩,⟨⟨(R u70 Z676 70),Z3515,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1411,Z4020,Z1411,Z1411⟩,Z2028,Z2755⟩,⟨⟨(R Z895 u114 114),Z3722,(R Z895 u114 114),(R Z895 u114 114)⟩,⟨Z1549,Z4084,Z1549,Z1549⟩,Z2250,Z2881⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3235 u61 61),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1074 6),Z3907,(R u6 Z1074 6),(R u6 Z1074 6)⟩,⟨Z1746,Z4164,Z1746,Z1746⟩,Z2414⟩,⟨⟨Z537,Z3339,Z537,Z537⟩,⟨(R (R Z1319 u89 89) u122 122),Z3972,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1905,Z2647⟩,⟨⟨(R u71 Z726 71),Z3579,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1436,Z4036,Z1436,Z1436⟩,(R Z2139 u41 41),Z2788⟩,⟨⟨Z925,Z3764,Z925,Z925⟩,⟨Z1581,Z4100,Z1581,Z1581⟩,Z2268,Z2905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2910,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z933,Z3784,Z933,Z933⟩,⟨Z1587,Z4105,Z1587,Z1587⟩,Z2278⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u125 Z3241 125),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1091 70),Z3912,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1752,Z2425⟩,⟨⟨Z553,Z3375,Z553,Z553⟩,⟨(R Z1343 u25 25),Z3977,(R Z1343 u25 25),(R Z1343 u25 25)⟩,(R u6 Z1920 6),Z2652⟩,⟨⟨Z735,Z3596,Z735,Z735⟩,⟨(R Z1475 u89 89),(R Z4041 u114 114),(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R (R Z2164 u105 105) u122 122),(R Z2802 u114 114)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3077 u59 59),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z975,Z3828,Z975,Z975⟩,⟨Z1618,Z4121,Z1618,Z1618⟩,Z2332⟩,⟨⟨Z437,Z3274,Z437,Z437⟩,⟨Z1132,Z3928,Z1132,Z1132⟩,Z1786,Z2456⟩,⟨⟨Z584,Z3432,Z584,Z584⟩,⟨Z1376,Z3993,Z1376,Z1376⟩,(R u7 Z1962 7),Z2678⟩,⟨⟨Z784,Z3635,Z784,Z784⟩,⟨Z1512,Z4057,Z1512,Z1512⟩,Z2205,Z2820⟩⟩,⟨⟨⟨Z188,(R u125 (R u121 Z3144 121) 125),Z188,Z188⟩,⟨Z998,Z3864,Z998,Z998⟩,⟨Z1640,Z4137,Z1640,Z1640⟩,Z2369⟩,⟨⟨Z477,Z3298,Z477,Z477⟩,⟨Z1174,Z3945,Z1174,Z1174⟩,Z1829,Z2482⟩,⟨⟨(R u6 Z642 6),Z3488,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1395,Z4009,Z1395,Z1395⟩,(R u71 Z2002 71),Z2703⟩,⟨⟨Z849,Z3689,Z849,Z849⟩,⟨Z1536,Z4073,Z1536,Z1536⟩,Z2232,Z2854⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u125 Z3194 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1041,Z3895,Z1041,Z1041⟩,⟨Z1715,Z4153,Z1715,Z1715⟩,Z2393⟩,⟨⟨Z512,Z3319,Z512,Z512⟩,⟨Z1214,Z3961,Z1214,Z1214⟩,(R Z1874 u5 5),(R Z2619 u59 59)⟩,⟨⟨(R u7 Z694 7),Z3550,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1416,(R Z4025 u114 114),Z1416,Z1416⟩,Z2045,Z2760⟩,⟨⟨Z900,Z3738,Z900,Z900⟩,⟨Z1561,Z4089,Z1561,Z1561⟩,Z2255,Z2888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u58 (R u57 Z2949 57) 58),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z942,Z3791,Z942,Z942⟩,⟨Z1602,Z4109,Z1602,Z1602⟩,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u125 Z3253 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1099 70),Z3916,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1763,Z2431⟩,⟨⟨Z557,Z3382,Z557,Z557⟩,⟨(R Z1347 u59 59),Z3981,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1935 70),Z2656⟩,⟨⟨Z749,Z3613,Z749,Z749⟩,⟨Z1484,Z4045,Z1484,Z1484⟩,(R Z2169 u122 122),Z2807⟩⟩,⟨⟨⟨Z88,Z3098,Z88,Z88⟩,⟨Z979,Z3832,Z979,Z979⟩,⟨Z1623,(R Z4125 u114 114),Z1623,Z1623⟩,Z2341⟩,⟨⟨Z450,Z3278,Z450,Z450⟩,⟨(R u71 Z1146 71),Z3932,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1797,Z2460⟩,⟨⟨Z599,Z3437,Z599,Z599⟩,⟨Z1381,Z3997,Z1381,Z1381⟩,(R u7 Z1971 7),Z2682⟩,⟨⟨Z791,Z3644,Z791,Z791⟩,⟨Z1519,Z4061,Z1519,Z1519⟩,(R (R Z2220 u105 105) u123 123),Z2833⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u125 Z3155 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1002,Z3874,Z1002,Z1002⟩,⟨(R (R Z1661 u41 41) u49 49),Z4141,(R (R Z1661 u41 41) u49 49),(R (R Z1661 u41 41) u49 49)⟩,Z2377⟩,⟨⟨Z484,Z3304,Z484,Z484⟩,⟨Z1184,Z3949,Z1184,Z1184⟩,Z1838,Z2486⟩,⟨⟨(R u6 Z653 6),Z3501,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1404,Z4013,Z1404,Z1404⟩,Z2011,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z866,Z3708,Z866,Z866⟩,⟨Z1540,Z4077,Z1540,Z1540⟩,Z2236,Z2858⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z3210 u122 122),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1054 u69 69),Z3900,(R Z1054 u69 69),(R Z1054 u69 69)⟩,⟨Z1724,Z4157,Z1724,Z1724⟩,Z2398⟩,⟨⟨Z521,Z3323,Z521,Z521⟩,⟨(R Z1290 u25 25),(R Z3965 u114 114),(R Z1290 u25 25),(R Z1290 u25 25)⟩,Z1883,Z2630⟩,⟨⟨(R u7 Z706 7),Z3568,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1420,Z4029,Z1420,Z1420⟩,Z2054,Z2767⟩,⟨⟨Z907,Z3756,Z907,Z907⟩,⟨Z1569,Z4093,Z1569,Z1569⟩,Z2260,Z2894⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u58 (R u57 Z2953 57) 58),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z951,Z3805,Z951,Z951⟩,⟨Z1610,Z4113,Z1610,Z1610⟩,Z2304⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3266,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1105,Z3920,Z1105,Z1105⟩,Z1773,Z2435⟩,⟨⟨Z565,Z3388,Z565,Z565⟩,⟨Z1356,Z3985,Z1356,Z1356⟩,(R u70 Z1944 70),Z2660⟩,⟨⟨Z758,Z3617,Z758,Z758⟩,⟨Z1493,Z4049,Z1493,Z1493⟩,(R (R Z2191 u41 41) u59 59),Z2811⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3102 u122 122) u123 123),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z984,Z3849,Z984,Z984⟩,⟨Z1628,Z4129,Z1628,Z1628⟩,Z2355⟩,⟨⟨Z460,Z3282,Z460,Z460⟩,⟨(R u71 Z1153 71),Z3936,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1821,Z2466⟩,⟨⟨Z613,Z3445,Z613,Z613⟩,⟨Z1385,(R Z4001 u114 114),Z1385,Z1385⟩,(R u7 Z1978 7),Z2692⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3653,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1525,Z4065,Z1525,Z1525⟩,Z2224,Z2840⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u58 Z3176 58),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1009,Z3879,Z1009,Z1009⟩,⟨(R (R Z1687 u105 105) u113 113),Z4145,(R (R Z1687 u105 105) u113 113),(R (R Z1687 u105 105) u113 113)⟩,Z2384⟩,⟨⟨Z495,Z3308,Z495,Z495⟩,⟨Z1198,Z3953,Z1198,Z1198⟩,Z1847,Z2560⟩,⟨⟨(R u70 Z670 70),Z3510,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1408,Z4017,Z1408,Z1408⟩,Z2022,(R Z2749 u113 113)⟩,⟨⟨Z876,Z3718,Z876,Z876⟩,⟨Z1545,Z4081,Z1545,Z1545⟩,Z2241,Z2875⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z3232 u59 59) u61 61),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1069 6),Z3904,(R u6 Z1069 6),(R u6 Z1069 6)⟩,⟨(R Z1743 u114 114),Z4161,(R Z1743 u114 114),(R Z1743 u114 114)⟩,Z2410⟩,⟨⟨Z527,Z3333,Z527,Z527⟩,⟨Z1312,Z3969,Z1312,Z1312⟩,(R Z1901 u69 69),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z720 71),Z3575,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1426,Z4033,Z1426,Z1426⟩,Z2062,Z2782⟩,⟨⟨Z916,Z3761,Z916,Z916⟩,⟨Z1573,Z4097,Z1573,Z1573⟩,Z2264,Z2902⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u58 Z2972 58),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z970,Z3817,Z970,Z970⟩,⟨Z1614,Z4117,Z1614,Z1614⟩,(R Z2324 u105 105)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3270,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1120 7),Z3924,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1778,Z2446⟩,⟨⟨Z577,Z3412,Z577,Z577⟩,⟨(R (R Z1372 u89 89) u123 123),Z3989,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1950 70),Z2664⟩,⟨⟨Z771,Z3623,Z771,Z771⟩,⟨Z1506,Z4053,Z1506,Z1506⟩,(R Z2195 u59 59),Z2815⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u125 (R u121 Z3137 121) 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z990,Z3860,Z990,Z990⟩,⟨Z1636,(R Z4133 u114 114),Z1636,Z1636⟩,Z2362⟩,⟨⟨Z469,Z3293,Z469,Z469⟩,⟨Z1163,Z3941,Z1163,Z1163⟩,Z1825,Z2474⟩,⟨⟨(R Z631 u69 69),Z3467,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1390,Z4005,Z1390,Z1390⟩,(R u71 Z1994 71),(R Z2696 u114 114)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3660,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1530,Z4069,Z1530,Z1530⟩,Z2228,Z2845⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u125 Z3187 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1022,Z3883,Z1022,Z1022⟩,⟨Z1699,(R Z4149 u114 114),Z1699,Z1699⟩,Z2388⟩,⟨⟨Z504,Z3314,Z504,Z504⟩,⟨Z1207,Z3957,Z1207,Z1207⟩,Z1852,Z2613⟩,⟨⟨(R u70 Z677 70),Z3531,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1412,Z4021,Z1412,Z1412⟩,Z2033,Z2756⟩,⟨⟨(R Z896 u114 114),Z3724,(R Z896 u114 114),(R Z896 u114 114)⟩,⟨Z1550,Z4085,Z1550,Z1550⟩,Z2251,Z2882⟩⟩,⟨⟨⟨Z315,(R Z3236 u59 59),Z315,Z315⟩,⟨(R u6 Z1077 6),Z3908,(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨Z1747,Z4165,Z1747,Z1747⟩,Z2415⟩,⟨⟨Z548,Z3341,Z548,Z548⟩,⟨(R (R Z1320 u89 89) u122 122),Z3973,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u6 Z1909 6),Z2648⟩,⟨⟨(R u71 Z727 71),Z3581,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R (R Z1450 u25 25) u61 61),Z4037,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2154,Z2793⟩,⟨⟨Z926,Z3775,Z926,Z926⟩,⟨Z1582,Z4101,Z1582,Z1582⟩,Z2269,Z2906⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223197 ok2223197)
