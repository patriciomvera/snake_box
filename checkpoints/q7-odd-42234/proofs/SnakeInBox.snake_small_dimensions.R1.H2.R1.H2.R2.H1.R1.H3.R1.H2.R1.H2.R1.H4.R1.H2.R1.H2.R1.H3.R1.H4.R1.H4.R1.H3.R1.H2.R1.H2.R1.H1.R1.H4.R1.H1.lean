import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s1095575 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3416479) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8560118009301034123428) (lf 105565330604086) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 11953868503918561476612) (lf 8265145767599913156766)) (node (node (lf 1187977) (lf 3227973) (lf 1187977) (lf 1187977)) (node (lf 62126769446953) (lf 128657491050586) (lf 62126769446953) (lf 62126769446953)) (lf 120410282221763) (lf 16712016073)) (node (node (lf 7969822190145161576596) (lf 3539321) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416639145) (lf 51132995510293) (lf 140203907735783)) (node (node (lf 88521357631641) (lf 15435874311) (lf 88521357631641) (lf 88521357631641)) (lf 35738356244535) (lf 138003676373211) (lf 17114833147))) (node (node (node (lf 1122437) (lf 3211535) (lf 1122437) (lf 1122437)) (node (lf 129205167055019) (lf 119859250413626) (lf 129205167055019) (lf 129205167055019)) (lf 98531217821735768159698950) (lf 8302034753247350751392)) (node (node (lf 46731190542357) (lf 3359063) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550856883) (lf 131957099724906) (lf 12550856883) (lf 12550856883)) (lf 7315497029) (lf 138004616011979)) (node (node (lf 120407194820755) (lf 1089553) (lf 120407194820755) (lf 120407194820755)) (lf 136902151184553) (lf 1108007568621101254) (lf 62129856946225)) (node (node (lf 12013854883) (lf 12886089792) (lf 12013854883) (lf 12013854883)) (lf 140200686117051) (lf 68725718605909) (lf 16980598973))) (node (node (node (lf 110512261243017) (lf 3277089) (lf 110512261243017) (lf 110512261243017)) (node (lf 12684992683) (lf 136352327729216) (lf 12684992683) (lf 12684992683)) (lf 48933703852103) (lf 13208364209916567142438)) (node (node (lf 84023517438318590189256710) (lf 3490145) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103366039732372) (lf 7449747535) (lf 16175177963)) (node (node (lf 12684894365) (lf 14362001413) (lf 12684894365) (lf 12684894365)) (lf 105015911276699) (lf 66526426882073) (lf 2056439)) (node (node (lf 30239724216359) (lf 16912621692) (lf 30239724216359) (lf 30239724216359)) (lf 9371806279240076607646) (lf 1008927827197264028) (lf 140204310257855))) (node (node (node (lf 9961593105864873607174) (lf 3522871) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879702695) (lf 15435874388) (lf 11879702695) (lf 11879702695)) (lf 119310502109321) (lf 57731273269289)) (node (node (lf 13745439023113) (lf 3285391) (lf 13745439023113) (lf 13745439023113)) (lf 9076653869361651925142) (lf 53331750412361) (lf 69826572574827)) (node (node (lf 10671579287) (lf 1187847) (lf 10671579287) (lf 10671579287)) (lf 106115557187741) (lf 136903762043033) (lf 16577781943)) (node (node (lf 6715398561535624495238) (lf 139648178307096) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 12953559225) (lf 69825364451359) (lf 16712081633)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 8560118009301034107016) (lf 119858981978166) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 918844288368394372) (lf 53332555735073)) (node (node (lf 1204243) (lf 3375433) (lf 1204243) (lf 1204243)) (node (lf 106114751783081) (lf 139652607492186) (lf 106114751783081) (lf 106114751783081)) (lf 129207314800843) (lf 136905372803241)) (node (node (lf 1269787) (lf 3416479) (lf 1269787) (lf 1269787)) (lf 106115288719513) (lf 1761367) (lf 131407411994831)) (node (node (lf 8264866511433774596240) (lf 16107233392) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738356211759) (lf 122610245001371) (lf 17114816747))) (node (node (node (lf 73735) (lf 3326223) (lf 73735) (lf 73735)) (node (lf 1053944579064430763) (lf 131953878499386) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 127007486189767) (lf 15906414757)) (node (node (lf 10537345173) (lf 3490135) (lf 10537345173) (lf 10537345173)) (node (lf 12550824083) (lf 136355548954736) (lf 12550824083) (lf 12550824083)) (lf 15906480331) (lf 1126030764565946538)) (node (node (lf 981871590655615122) (lf 11274616837) (lf 981871590655615122) (lf 981871590655615122)) (lf 1531963) (lf 9076798002144061472918) (lf 13577312605488510992464)) (node (node (lf 1315075282931302404) (lf 14362484822) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 105015911309487) (lf 53332555767837) (lf 1139548160517701820))) (node (node (node (lf 9887797121271134814212) (lf 3375401) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 15906250925) (lf 117661166649416) (lf 15906250925) (lf 15906250925)) (lf 99135754527523827993837576) (lf 131407143297191)) (node (node (lf 118208171548823) (lf 3408231) (lf 118208171548823) (lf 118208171548823)) (lf 1396149973103861798) (lf 14027448523) (lf 15906726093)) (node (node (lf 14832607389) (lf 15033475168) (lf 14832607389) (lf 14832607389)) (lf 9224227824150620029082) (lf 66526426865737) (lf 1024121)) (node (node (lf 56628540137507) (lf 102264782405656) (lf 56628540137507) (lf 56628540137507)) (lf 35737953509409) (lf 1826911) (lf 17114833137))) (node (node (node (lf 1302663) (lf 3277117) (lf 1302663) (lf 1302663)) (node (lf 12819226795) (lf 16912449620) (lf 12819226795) (lf 12819226795)) (lf 8560226109437932765320) (lf 66527500509225)) (node (node (lf 48930482233353) (lf 3457393) (lf 48930482233353) (lf 48930482233353)) (lf 1515577) (lf 62128917192781) (lf 62129856897103)) (node (node (lf 14966579351) (lf 11275395112) (lf 14966579351) (lf 14966579351)) (lf 16980091067) (lf 136903761928345) (lf 8121032793)) (node (node (lf 8486322024707295297670) (lf 109962437656616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 7121298999747529801888) (lf 123710025195727) (lf 1144052860462170304)))) (node (node (node (node (lf 1597587) (lf 3227913) (lf 1597587) (lf 1597587)) (node (lf 58827831861283) (lf 131953610063926) (lf 58827831861283) (lf 58827831861283)) (lf 47834058006599) (lf 12986944728738600452128)) (node (node (lf 10403094675) (lf 3342667) (lf 10403094675) (lf 10403094675)) (node (lf 8855234388183685070992) (lf 136354475212896) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1053962173398221003) (lf 61030211084363)) (node (node (lf 10404224882845128286226) (lf 3408255) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614297241) (lf 1540279456911376406) (lf 140203773452495)) (node (node (lf 1335331) (lf 16912539772) (lf 1335331) (lf 1335331)) (lf 69823216705591) (lf 9224371956933029609626) (lf 16846250171))) (node (node (node (lf 1122439) (lf 3408153) (lf 1122439) (lf 1122439)) (node (lf 3288703019) (lf 109964048269376) (lf 3288703019) (lf 3288703019)) (lf 127008023044291) (lf 15839297700)) (node (node (lf 30238247673875) (lf 3440987) (lf 30238247673875) (lf 30238247673875)) (node (lf 12685041813) (lf 139654620758136) (lf 12685041813) (lf 12685041813)) (lf 14832738501) (lf 1941613)) (node (node (lf 4093878299) (lf 12482723845) (lf 4093878299) (lf 4093878299)) (lf 1414164371881811994) (lf 48934106603593) (lf 13577312604388730732592)) (node (node (lf 11611218085) (lf 15435874321) (lf 11611218085) (lf 11611218085)) (lf 140200551866527) (lf 123709890977997) (lf 210015244501054))) (node (node (node (lf 1286277) (lf 3522857) (lf 1286277) (lf 1286277)) (node (lf 8707709976289488486564) (lf 128656283091016) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 119310502125765) (lf 1108013067185733798)) (node (node (lf 118209782145171) (lf 3539303) (lf 118209782145171) (lf 118209782145171)) (lf 105015777091735) (lf 13893198023) (lf 16980517101)) (node (node (lf 2214846487) (lf 16107044869) (lf 2214846487) (lf 2214846487)) (lf 1548349) (lf 53332287234073) (lf 17114800375)) (node (node (lf 127004935774371) (lf 117657945423896) (lf 127004935774371) (lf 127004935774371)) (lf 11806208975238511067168) (lf 53332690034719) (lf 17114800353))) (node (node (node (lf 1695903) (lf 3375425) (lf 1695903) (lf 1695903)) (node (lf 16040583343) (lf 126458199326806) (lf 16040583343) (lf 16040583343)) (lf 1663051) (lf 15638257833)) (node (node (lf 84628054252200188107194376) (lf 3342709) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 31339772715033) (lf 123709085556937) (lf 69826438324327)) (node (node (lf 35736342749209) (lf 12886007872) (lf 35736342749209) (lf 35736342749209)) (lf 12953559197) (lf 1117015867454455960) (lf 16712130745)) (node (node (lf 89462576903014139050622984) (lf 123156577386536) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1450199766641705027) (lf 123710025162911) (lf 1135043461647171776)))) (node (node (node (node (lf 73733) (lf 3260685) (lf 73733) (lf 73733)) (node (lf 102815948431523) (lf 105565599039546) (lf 102815948431523) (lf 102815948431523)) (lf 56630151012419) (lf 15101321433)) (node (node (lf 12013756563) (lf 3391829) (lf 12013756563) (lf 12013756563)) (node (lf 1499315) (lf 131956831289446) (lf 1499315) (lf 1499315)) (lf 7315497035) (lf 1630363545496281130)) (node (node (lf 102814874558611) (lf 3539327) (lf 102814874558611) (lf 102814874558611)) (lf 12416524441) (lf 135804653084887) (lf 8855513644349823500462)) (node (node (lf 11208532131) (lf 11275477032) (lf 11208532131) (lf 11208532131)) (lf 96114251527134608856825886) (lf 53332555817045) (lf 8389500989))) (node (node (node (lf 1122313) (lf 3522841) (lf 1122313) (lf 1122313)) (node (lf 7315234853) (lf 123158187999296) (lf 7315234853) (lf 7315234853)) (lf 8486466157489704943750) (lf 61029808136231)) (node (node (lf 47832447000599) (lf 3375457) (lf 47832447000599) (lf 47832447000599)) (lf 12684927125) (lf 1695823) (lf 68727060930637)) (node (node (lf 10537361557) (lf 13422362629) (lf 10537361557) (lf 10537361557)) (lf 105016045559963) (lf 66526963769431) (lf 16175177905)) (node (node (lf 1368103) (lf 16107315312) (lf 1368103) (lf 1368103)) (lf 9371810785588751548590) (lf 139103053766813) (lf 17114783935))) (node (node (node (lf 1679517) (lf 3408183) (lf 1679517) (lf 1679517)) (node (lf 3154468903) (lf 139651399532616) (lf 3154468903) (lf 3154468903)) (lf 119310502125705) (lf 62129454243913)) (node (node (lf 7896026205551489900678) (lf 3506539) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 105015642742935) (lf 16040714439) (lf 16980484269)) (node (node (lf 10805829787) (lf 16912449541) (lf 10805829787) (lf 10805829787)) (lf 11658900734477227884572) (lf 136904298930391) (lf 17114783975)) (node (node (lf 100617059360931) (lf 128653061865496) (lf 100617059360931) (lf 100617059360931)) (lf 12953575613) (lf 69825498701903) (lf 16980582593))) (node (node (node (lf 139273) (lf 3506497) (lf 139273) (lf 139273)) (node (lf 62125695688745) (lf 138552827412566) (lf 62125695688745) (lf 62125695688745)) (lf 12175256455500821782594) (lf 136904835915945)) (node (node (lf 119307817394325) (lf 3424633) (lf 119307817394325) (lf 119307817394325)) (lf 66524816023593) (lf 8855446076609906966672) (lf 132507192090855)) (node (node (lf 53330676293661) (lf 14362001415) (lf 53330676293661) (lf 53330676293661)) (lf 16980091053) (lf 1558297154291458074) (lf 16712016057)) (node (node (lf 89464347826477860678565896) (lf 136350717116456) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 111063963566275) (lf 140202699612367) (lf 3219847))))) (node (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 8560081976655523119240) (lf 109963377180726) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13490495683) (lf 9371954918371161129118)) (node (node (lf 1319057) (lf 3342661) (lf 1319057) (lf 1319057)) (node (lf 91880723694654925561987088) (lf 131956025983066) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 129206375243971) (lf 16712016041)) (node (node (lf 7969822186296669536392) (lf 3187075) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12416639129) (lf 6241820693) (lf 132507192058063)) (node (node (lf 106113677893785) (lf 15436144742) (lf 106113677893785) (lf 106113677893785)) (lf 35738356244527) (lf 122610379350171) (lf 16980599019))) (node (node (node (lf 1220741) (lf 3244303) (lf 1220741) (lf 1220741)) (node (lf 129205167022243) (lf 123157785346106) (lf 129205167022243) (lf 129205167022243)) (lf 118210990497987) (lf 15906709701)) (node (node (lf 86321931657363) (lf 3408215) (lf 86321931657363) (lf 86321931657363)) (node (lf 12282388643) (lf 136355146301546) (lf 12282388643) (lf 12282388643)) (lf 14027432139) (lf 130307900137643)) (node (node (lf 120409073901723) (lf 1187973) (lf 120409073901723) (lf 120409073901723)) (lf 136902151184537) (lf 999917878962077846) (lf 62129856716849)) (node (node (lf 12013887651) (lf 13422960712) (lf 12013887651) (lf 12013887651)) (lf 106115691372719) (lf 51133398294557) (lf 16980484317))) (node (node (node (lf 6198790635083801870468) (lf 3391779) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15906218155) (lf 138551351017536) (lf 15906218155) (lf 15906218155)) (lf 48933703852041) (lf 1612349146650951718)) (node (node (lf 87421443301523) (lf 3514795) (lf 87421443301523) (lf 87421443301523)) (lf 103366442385556) (lf 5302214727) (lf 132507057873101)) (node (node (lf 14832378013) (lf 14362386518) (lf 14832378013) (lf 14832378013)) (lf 105015911211163) (lf 53332287332425) (lf 2023603)) (node (node (lf 56628003282983) (lf 17046839422) (lf 56628003282983) (lf 56628003282983)) (lf 1581121) (lf 1135030266232520860) (lf 140203773386943))) (node (node (node (lf 1302673) (lf 3391803) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 15704342612) (lf 12819243183) (lf 12819243183)) (lf 119311039013001) (lf 66528037642313)) (node (node (lf 31338296188951) (lf 3375473) (lf 31338296188951) (lf 31338296188951)) (lf 9076626847213796245654) (lf 62128917192783) (lf 62129856929871)) (node (node (lf 12819095707) (lf 1105937) (lf 12819095707) (lf 12819095707)) (lf 139101174472891) (lf 136904298930377) (lf 16577650871)) (node (node (lf 8486285992611741450374) (lf 100066832859176) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12953559217) (lf 69825364418639) (lf 16712081601)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 123157516910646) (lf 1400875) (lf 1400875)) (lf 1630279) (lf 53332287299617)) (node (node (lf 1812127763) (lf 3424585) (lf 1812127763) (lf 1812127763)) (node (lf 132503030849705) (lf 126458870415456) (lf 132503030849705) (lf 132503030849705)) (lf 129207314768067) (lf 136904835670185)) (node (node (lf 50031738724379) (lf 3506557) (lf 50031738724379) (lf 50031738724379)) (lf 136902151184567) (lf 52232775720983) (lf 131407411994799)) (node (node (lf 8265006124671624773776) (lf 16643981319) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738356211743) (lf 1126021967399051466) (lf 17114816731))) (node (node (node (lf 188423) (lf 3391763) (lf 188423) (lf 188423)) (node (lf 1053944578930204834) (lf 136351925076026) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 127008023060679) (lf 15839592644)) (node (node (lf 702645114753925252) (lf 3539287) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12416606373) (lf 138554572243056) (lf 12416606373) (lf 12416606373)) (lf 14027432133) (lf 1071986469458493610)) (node (node (lf 981886983952621714) (lf 11275378728) (lf 981886983952621714) (lf 981886983952621714)) (lf 34638710399003) (lf 1108007568553853078) (lf 13577312605488510992432)) (node (node (lf 11342749859) (lf 14630920282) (lf 11342749859) (lf 11342749859)) (lf 105015911309471) (lf 68725987057741) (lf 2089087))) (node (node (node (lf 1286289) (lf 3424553) (lf 1286289) (lf 1286289)) (node (lf 12684992677) (lf 119860189937736) (lf 12684992677) (lf 12684992677)) (lf 99135754527527676485877768) (lf 1108016365787996358)) (node (node (lf 118209782161559) (lf 3424615) (lf 118209782161559) (lf 118209782161559)) (lf 1396149973103861782) (lf 14027448519) (lf 15906726061)) (node (node (lf 8117414157133615939732) (lf 15435874309) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9224227824150619963546) (lf 48933972287513) (lf 991317)) (node (node (lf 56628540203047) (lf 105563317338136) (lf 56628540203047) (lf 56628540203047)) (lf 11806208975238779568176) (lf 53332690034775) (lf 17114833121))) (node (node (node (lf 1433735) (lf 3309885) (lf 1433735) (lf 1433735)) (node (lf 16040452267) (lf 17046683732) (lf 16040452267) (lf 16040452267)) (lf 8560262138234951729288) (lf 16175145191)) (node (node (lf 84628054252200188107210772) (lf 3482023) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 35737953558569) (lf 62128917192777) (lf 62129856897071)) (node (node (lf 14966841503) (lf 12214919222) (lf 14966841503) (lf 14966841503)) (lf 139100906021037) (lf 1117015867454570696) (lf 1693419987324829752)) (node (node (lf 1384489) (lf 11274977320) (lf 1384489) (lf 1384489)) (lf 1597507) (lf 140202833862875) (lf 1144052860462039232)))) (node (node (node (node (lf 1597603) (lf 3178765) (lf 1597603) (lf 1597603)) (node (lf 10994520702001000833058) (lf 136351656640566) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56630151028807) (lf 12986944728738332016672)) (node (node (lf 12013707411) (lf 3211601) (lf 12013707411) (lf 12013707411)) (node (lf 8855301943827497320592) (lf 138553498501216) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1053962173263995074) (lf 61030211084331)) (node (node (lf 87421711769747) (lf 3441023) (lf 87421711769747) (lf 87421711769747)) (lf 12953526441) (lf 12617996333166656798742) (lf 140203773452463)) (node (node (lf 2617548835) (lf 17046683655) (lf 2617548835) (lf 2617548835)) (lf 69823216705583) (lf 1126020867820175514) (lf 16846119099))) (node (node (node (lf 1237127) (lf 3424537) (lf 1237127) (lf 1237127)) (node (lf 4094009387) (lf 12885590080) (lf 4094009387) (lf 4094009387)) (lf 127008023109831) (lf 129757942939812)) (node (node (lf 47830433718291) (lf 3490139) (lf 47830433718291) (lf 47830433718291)) (node (lf 12013838485) (lf 139654889193596) (lf 12013838485) (lf 12013838485)) (lf 15906480325) (lf 68727060930667)) (node (node (lf 4093911069) (lf 12483338298) (lf 4093911069) (lf 4093911069)) (lf 1414163272302936090) (lf 66526426882133) (lf 16175194349)) (node (node (lf 11611218085) (lf 15436226662) (lf 11611218085) (lf 11611218085)) (lf 140200551833775) (lf 139103322218715) (lf 1720444884026638398))) (node (node (node (lf 1417349) (lf 3309867) (lf 1417349) (lf 1417349)) (node (lf 1433647) (lf 131954818023496) (lf 1433647) (lf 1433647)) (lf 128106595147973) (lf 1108016365720617126)) (node (node (lf 118209782210711) (lf 3359083) (lf 118209782210711) (lf 118209782210711)) (lf 135802505339063) (lf 14966972619) (lf 16175177933)) (node (node (lf 4228128799) (lf 16107217008) (lf 4228128799) (lf 4228128799)) (lf 35738222026797) (lf 66526963769369) (lf 16712130791)) (node (node (lf 100617059377319) (lf 119856968712216) (lf 100617059377319) (lf 100617059377319)) (lf 11806208974138999439392) (lf 53332690001999) (lf 17114800321))) (node (node (node (lf 1695919) (lf 3408193) (lf 1695919) (lf 1695919)) (node (lf 8781505959783715651750) (lf 128657222615126) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 58829979623499) (lf 136905372803303)) (node (node (lf 119307280507017) (lf 3252619) (lf 119307280507017) (lf 119307280507017)) (lf 66524279136297) (lf 132506252353737) (lf 61030076833871)) (node (node (lf 53328528793625) (lf 13422878792) (lf 53328528793625) (lf 53328528793625)) (lf 16980123837) (lf 1794139) (lf 136905775456473)) (node (node (lf 89464347826477860678582308) (lf 126455112319016) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 13356277955) (lf 122610245099727) (lf 3162371)))) (node (node (node (node (lf 172037) (lf 3293453) (lf 172037) (lf 172037)) (node (lf 129205167038635) (lf 109963645616186) (lf 129205167038635) (lf 129205167038635)) (lf 56630687883331) (lf 15101321425)) (node (node (lf 801725406134829203) (lf 3424597) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 1532083) (lf 136354877866086) (lf 1532083) (lf 1532083)) (lf 5436448837) (lf 13355938164705535279146)) (node (node (lf 120407060603027) (lf 1105925) (lf 120407060603027) (lf 120407060603027)) (lf 16711622825) (lf 122610110881943) (lf 9372026984762365821102)) (node (node (lf 11476967587) (lf 12215001142) (lf 11476967587) (lf 11476967587)) (lf 106115691405495) (lf 53332555817037) (lf 1711436585126035516))) (node (node (node (lf 40134926082057) (lf 3244315) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315365933) (lf 126456722931776) (lf 7315365933) (lf 7315365933)) (lf 1646665) (lf 1612349146718330950)) (node (node (lf 30238650327059) (lf 3408225) (lf 30238650327059) (lf 30238650327059)) (lf 103366442500260) (lf 5436465227) (lf 68727060930605)) (node (node (lf 12684861595) (lf 13422862408) (lf 12684861595) (lf 12684861595)) (lf 103916399648939) (lf 53332287348761) (lf 16175145169)) (node (node (lf 25841275035683) (lf 16643981329) (lf 25841275035683) (lf 25841275035683)) (lf 9371810785588751548574) (lf 139103322218701) (lf 17114718431))) (node (node (node (lf 1679533) (lf 3424567) (lf 1679533) (lf 1679533)) (node (lf 7449468967) (lf 14362001492) (lf 7449468967) (lf 7449468967)) (lf 128106595147913) (lf 62129454243881)) (node (node (lf 7896026205551422750854) (lf 3178861) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 135802505322663) (lf 16040845519) (lf 9298240007368015970476)) (node (node (lf 10805829783) (lf 16912523388) (lf 10805829783) (lf 10805829783)) (lf 11658900736126696652828) (lf 123709622509721) (lf 17114783959)) (node (node (lf 127005338427555) (lf 131951596797976) (lf 127005338427555) (lf 127005338427555)) (lf 12953575609) (lf 69825498701855) (lf 16980517089))) (node (node (node (lf 270353) (lf 3522881) (lf 270353) (lf 270353)) (node (lf 62126769446959) (lf 139652339056726) (lf 62126769446959) (lf 62126769446959)) (lf 113813212455107) (lf 16712081641)) (node (node (lf 119307280490633) (lf 3449251) (lf 119307280490633) (lf 119307280490633)) (lf 66524816023577) (lf 8855446076609906933904) (lf 140203907735787)) (node (node (lf 53330676293657) (lf 14362402902) (lf 53330676293657) (lf 53330676293657)) (lf 16980091037) (lf 1558296054712582170) (lf 16711884985)) (node (node (lf 128104447402121) (lf 138549740404776) (lf 128104447402121) (lf 128104447402121)) (lf 1613893) (lf 140202699612319) (lf 3227907))))) (node (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 8560118005452542083208) (lf 12214501430) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13758931139) (lf 9371954918370892693662)) (node (node (lf 1450129) (lf 3227975) (lf 1450129) (lf 1450129)) (node (lf 97318524526761) (lf 136354072559706) (lf 97318524526761) (lf 97318524526761)) (lf 129207314784459) (lf 15638012073)) (node (node (lf 7969822190145161576584) (lf 3219847) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16711622839) (lf 5704818709) (lf 132507192058031)) (node (node (lf 123705863938201) (lf 15704580202) (lf 123705863938201) (lf 123705863938201)) (lf 35738356244511) (lf 121510733373595) (lf 16980599003))) (node (node (node (lf 1351813) (lf 3260687) (lf 1351813) (lf 1351813)) (node (lf 837765199746654370) (lf 126456320278586) (lf 837765199746654370) (lf 837765199746654370)) (lf 127007083520195) (lf 15906709669)) (node (node (lf 10268876947) (lf 3424599) (lf 10268876947) (lf 10268876947)) (node (lf 12282388627) (lf 138554169589866) (lf 12282388627) (lf 12282388627)) (lf 13758980293) (lf 131407411765419)) (node (node (lf 120409073868947) (lf 10200743941) (lf 120409073868947) (lf 120409073868947)) (lf 136901614182553) (lf 1108007568621101206) (lf 62129722695761)) (node (node (lf 801734203301724323) (lf 688145) (lf 801734203301724323) (lf 801734203301724323)) (lf 106115691372703) (lf 53332555767885) (lf 16980484285))) (node (node (node (lf 7379382255801213173892) (lf 3227941) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879686309) (lf 139650862661696) (lf 11879686309) (lf 11879686309)) (lf 99135754527527676485877828) (lf 131407277777095)) (node (node (lf 100615582834835) (lf 3539297) (lf 100615582834835) (lf 100615582834835)) (lf 1499191) (lf 7449731143) (lf 132507057873069)) (node (node (lf 12684861589) (lf 14630821978) (lf 12684861589) (lf 12684861589)) (lf 7010609527555859234970) (lf 66526963769429) (lf 2056371)) (node (node (lf 56628540153895) (lf 92369177608216) (lf 56628540153895) (lf 56628540153895)) (lf 35738356260913) (lf 1135028616763637916) (lf 9408965512754617893054))) (node (node (node (lf 1433745) (lf 3506491) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 16107044948) (lf 16040468655) (lf 16040468655)) (lf 8560262142083443769540) (lf 66528037642281)) (node (node (lf 48930482233367) (lf 3408241) (lf 48930482233367) (lf 48930482233367)) (lf 9076653869361651826838) (lf 53331750395977) (lf 62129856929839)) (node (node (lf 14966579355) (lf 1187975) (lf 14966579355) (lf 14966579355)) (lf 12685107373) (lf 123709622395033) (lf 9372063017957162926262)) (node (node (lf 8486322021408760414342) (lf 102265856147496) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 12953559201) (lf 69825364418591) (lf 16711950529)))) (node (node (node (node (lf 1597575) (lf 3178761) (lf 1597575) (lf 1597575)) (node (lf 58827831877675) (lf 126456051843126) (lf 58827831877675) (lf 58827831877675)) (lf 43435608825923) (lf 12986944728738600517712)) (node (node (lf 1234000593027235859) (lf 3457353) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 106114751766697) (lf 128657893703776) (lf 106114751766697) (lf 106114751766697)) (lf 981897982156300482) (lf 9150666052579047833768)) (node (node (lf 50031738740763) (lf 3359103) (lf 50031738740763) (lf 50031738740763)) (lf 101717107875993) (lf 1540282755513507910) (lf 140203773485263)) (node (node (lf 8265006124671624741008) (lf 16644104312) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 69823350956087) (lf 999920078253801626) (lf 17114816699))) (node (node (node (lf 319495) (lf 3227927) (lf 319495) (lf 319495)) (node (lf 1053944579064422562) (lf 138550948364346) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 118211393151171) (lf 15839592612)) (node (node (lf 1237015) (lf 3359067) (lf 1237015) (lf 1237015)) (node (lf 12416606357) (lf 139654083887216) (lf 12416606357) (lf 12416606357)) (lf 14832771277) (lf 1126029664986939562)) (node (node (lf 1286173) (lf 12214255621) (lf 1286173) (lf 1286173)) (lf 33539064422427) (lf 1777753) (lf 13577312605488510795824)) (node (node (lf 11342749859) (lf 15033171985) (lf 11342749859) (lf 11342749859)) (lf 140200551866551) (lf 68725987057693) (lf 210015244632158))) (node (node (node (lf 1417361) (lf 3457321) (lf 1417361) (lf 1417361)) (node (lf 15906218149) (lf 123158724870216) (lf 15906218149) (lf 15906218149)) (lf 99135754527527676485861384) (lf 1108016365787996326)) (node (node (lf 100615985488019) (lf 3457383) (lf 100615985488019) (lf 100615985488019)) (lf 1396146674501730326) (lf 14966989007) (lf 139104127639757)) (node (node (lf 1302559) (lf 15436128358) (lf 1302559) (lf 1302559)) (lf 9224218816401005428890) (lf 66526426865689) (lf 1024085)) (node (node (lf 88858040197222780681601030) (lf 109961363914776) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 11806208975238779568160) (lf 53332690034767) (lf 17114833089))) (node (node (node (lf 1695879) (lf 3277119) (lf 1695879) (lf 1695879)) (node (lf 12819226791) (lf 119861129461846) (lf 12819226791) (lf 12819226791)) (lf 8560262142083443769480) (lf 16712016103)) (node (node (lf 84628054252196339615170568) (lf 3506545) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 35737953558553) (lf 101553310987325458780586000) (lf 69826572574799)) (node (node (lf 8191210140627843104918) (lf 12482723847) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021021) (lf 1008925627905540248) (lf 16712130793)) (node (node (lf 26940786663433) (lf 117659019165736) (lf 26940786663433) (lf 26940786663433)) (lf 4765294659) (lf 123710025195679) (lf 1144052859925168320)))) (node (node (node (node (lf 873787397950718084) (lf 3195149) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 102816082665643) (lf 138550679928886) (lf 102816082665643) (lf 102816082665643)) (lf 56630687899719) (lf 12986944727638820388896)) (node (node (lf 10403111059) (lf 3342673) (lf 10403111059) (lf 10403111059)) (node (lf 8855301943827497287824) (lf 139653010145376) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1679437) (lf 59930564976683)) (node (node (lf 102815008792731) (lf 3473791) (lf 102815008792731) (lf 102815008792731)) (lf 12953526425) (lf 1540282755446259734) (lf 9372026984762366017742)) (node (node (lf 2886000675) (lf 17046757502) (lf 2886000675) (lf 2886000675)) (lf 69823216705567) (lf 1126021967331803290) (lf 9372081034554964132026))) (node (node (node (lf 1368199) (lf 3473689) (lf 1368199) (lf 1368199)) (node (lf 7315234859) (lf 117660629778496) (lf 7315234859) (lf 7315234859)) (lf 7896134315035445444742) (lf 1892455)) (node (node (lf 30238650343447) (lf 3342685) (lf 30238650343447) (lf 30238650343447)) (lf 12685090981) (lf 15906611405) (lf 62129722712141)) (node (node (lf 6241394717) (lf 12885426181) (lf 6241394717) (lf 6241394717)) (lf 1414164371814563866) (lf 48934106603545) (lf 16175194345)) (node (node (lf 1384613) (lf 15704662122) (lf 1384613) (lf 1384613)) (lf 140200551833759) (lf 123709890977949) (lf 17114783983))) (node (node (node (lf 1679493) (lf 3211569) (lf 1679493) (lf 1679493)) (node (lf 3288719399) (lf 136352864600136) (lf 3288719399) (lf 3288719399)) (lf 110514274869385) (lf 1908841)) (node (node (lf 6715326495144419672198) (lf 3391851) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107859607) (lf 16040714443) (lf 16175177901)) (node (node (lf 2080595991) (lf 16643981317) (lf 2080595991) (lf 2080595991)) (lf 35738222026781) (lf 66526426767385) (lf 16712130775)) (node (node (lf 127005338443943) (lf 123155503644696) (lf 127005338443943) (lf 127005338443943)) (lf 106115691421881) (lf 69825498701911) (lf 16980582641))) (node (node (node (lf 927837191354318982) (lf 3440961) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1450033) (lf 131955757547606) (lf 1450033) (lf 1450033)) (lf 58829979639883) (lf 132506789404873)) (node (node (lf 119309428007063) (lf 3375481) (lf 119309428007063) (lf 119309428007063)) (lf 66524279136281) (lf 8265082710607389065360) (lf 61030076833839)) (node (node (lf 53330676293663) (lf 688135) (lf 53330676293663) (lf 53330676293663)) (lf 139101174472877) (lf 51133398212635) (lf 136905775456441)) (node (node (lf 89464347826474012186542088) (lf 128654135607336) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 13624713411) (lf 140202699612375) (lf 3187075)))) (node (node (node (node (lf 303109) (lf 3326221) (lf 303109) (lf 303109)) (node (lf 102816082649251) (lf 12482936890) (lf 102816082649251) (lf 102816082649251)) (lf 56630687948871) (lf 15101321377)) (node (node (lf 1220629) (lf 3473749) (lf 1220629) (lf 1220629)) (node (lf 1466531) (lf 138553901154406) (lf 1466531) (lf 1466531)) (lf 7315529805) (lf 1630363545428901930)) (node (node (lf 120409073885339) (lf 1089543) (lf 120409073885339) (lf 120409073885339)) (lf 16711622809) (lf 119311441649815) (lf 9372026984762097385646)) (node (node (lf 12013838499) (lf 12482723857) (lf 12013838499) (lf 12013838499)) (lf 106115691405487) (lf 68725987057755) (lf 16980599021))) (node (node (node (lf 79790579942186610048679940) (lf 3522847) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11879686315) (lf 128655746220096) (lf 11879686315) (lf 11879686315)) (lf 44535120453701) (lf 1612349146718330918)) (node (node (lf 47832446984211) (lf 3440993) (lf 47832446984211) (lf 47832446984211)) (lf 103366442500244) (lf 5436465223) (lf 13429788191944845393964)) (node (node (lf 14832345243) (lf 688133) (lf 14832345243) (lf 14832345243)) (lf 103916399648923) (lf 66526426882121) (lf 16175145137)) (node (node (lf 30239321546787) (lf 16644186232) (lf 30239321546787) (lf 30239321546787)) (lf 9371810785588751483038) (lf 139103322218653) (lf 17114718399))) (node (node (node (lf 918828892453732484) (lf 3473719) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7449600047) (lf 14630469716) (lf 7449600047) (lf 7449600047)) (lf 128107132035269) (lf 66527500755017)) (node (node (lf 1253401) (lf 3309933) (lf 1253401) (lf 1253401)) (lf 7010591510958326464662) (lf 8781650092566125297862) (lf 1957999)) (node (node (lf 12819112095) (lf 17046683653) (lf 12819112095) (lf 12819112095)) (lf 12953559227) (lf 136903762043081) (lf 17114783927)) (node (node (lf 127005875298467) (lf 136349643374616) (lf 127005875298467) (lf 127005875298467)) (lf 12953575601) (lf 69825364451415) (lf 16980517057))) (node (node (node (lf 401425) (lf 3547567) (lf 401425) (lf 401425)) (node (lf 62125695672361) (lf 123159932829786) (lf 62125695672361) (lf 62125695672361)) (lf 120410416455883) (lf 16175145161)) (node (node (lf 6789122479188201341064) (lf 3473785) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279021593) (lf 8855446076609772716176) (lf 132507192090831)) (node (node (lf 87045020344130017658339344) (lf 14630838362) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 9298023808194401632412) (lf 1558297154224209946) (lf 136904835801273)) (node (node (lf 128104447385737) (lf 139649252048936) (lf 128104447385737) (lf 128104447385737)) (lf 46734143692867) (lf 140202699579599) (lf 3326211))))) (node (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 8560118009301034123400) (lf 117659958689846) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13758963909) (lf 1843297)) (node (node (lf 1712273) (lf 3342663) (lf 1712273) (lf 1712273)) (node (lf 106114751783085) (lf 138553095848026) (lf 106114751783085) (lf 106114751783085)) (lf 120410416439491) (lf 136905372803273)) (node (node (lf 7969822190145161560200) (lf 3391869) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288719529) (lf 12544200349672429617172) (lf 140203773485287)) (node (node (lf 123708011454617) (lf 16107044871) (lf 123708011454617) (lf 123708011454617)) (lf 69823350956091) (lf 138003676356811) (lf 16980598971))) (node (node (node (lf 1613957) (lf 3293455) (lf 1613957) (lf 1613957)) (node (lf 1053937981860438178) (lf 128655343566906) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 118211393167559) (lf 15637979301)) (node (node (lf 10537312403) (lf 3473751) (lf 10537312403) (lf 10537312403)) (node (lf 12550824099) (lf 139653681234026) (lf 12550824099) (lf 12550824099)) (lf 14832738507) (lf 1126030764565946570)) (node (node (lf 837756402579759250) (lf 10201636888) (lf 837756402579759250) (lf 837756402579759250)) (lf 9150449853405433495704) (lf 1108004270018969750) (lf 62129454063665)) (node (node (lf 1351717) (lf 1187924) (lf 1351717) (lf 1351717)) (lf 140200686117039) (lf 68725987057749) (lf 16980353213))) (node (node (node (lf 7379454313395251101828) (lf 3162407) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12685025453) (lf 13422461000) (lf 12685025453) (lf 12685025453)) (lf 99135164195684672269221896) (lf 135805726941351)) (node (node (lf 100615985504407) (lf 3359079) (lf 100615985504407) (lf 100615985504407)) (lf 34638441930775) (lf 7449862223) (lf 16980484331)) (node (node (lf 14832345237) (lf 15033171973) (lf 14832345237) (lf 14832345237)) (lf 9224227824150620029098) (lf 53332287332377) (lf 16779231410)) (node (node (lf 56628003266595) (lf 100065759117336) (lf 56628003266595) (lf 56628003266595)) (lf 35738356162593) (lf 1135030266232406172) (lf 17114833145))) (node (node (node (lf 1695889) (lf 3522875) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 16643981396) (lf 11745452199) (lf 11745452199)) (lf 7969930299079227113608) (lf 62129453998121)) (node (node (lf 48932092846103) (lf 3441009) (lf 48932092846103) (lf 48932092846103)) (lf 9076653868811560468630) (lf 62127843418185) (lf 69826572574823)) (node (node (lf 12819095703) (lf 10201653272) (lf 12819095703) (lf 12819095703)) (lf 12685107357) (lf 136904298930329) (lf 2039929)) (node (node (lf 8486322024707362447494) (lf 105564391079976) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 12953526449) (lf 123710025195735) (lf 1144052860462170336)))) (node (node (node (node (lf 1335443) (lf 3211529) (lf 1335443) (lf 1335443)) (node (lf 58827831894059) (lf 128655075131446) (lf 58827831894059) (lf 58827831894059)) (lf 56629748359235) (lf 12986944728738600517664)) (node (node (lf 10134659219) (lf 3490121) (lf 10134659219) (lf 10134659219)) (node (lf 7084346957107568115856) (lf 131956428636256) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1053955576194228418) (lf 1925227)) (node (node (lf 50031738707987) (lf 3383707) (lf 50031738707987) (lf 50031738707987)) (lf 136901614297257) (lf 1540282755513507862) (lf 140203773485231)) (node (node (lf 8265006124671490523280) (lf 16912449543) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 69823350956063) (lf 1126021967399051418) (lf 16846250203))) (node (node (node (lf 581639) (lf 3375385) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 139650460008506) (lf 1417261) (lf 1417261)) (lf 127007486173379) (lf 15570862244)) (node (node (lf 17044108140563) (lf 3391835) (lf 17044108140563) (lf 17044108140563)) (node (lf 12685041829) (lf 138555109113976) (lf 12685041829) (lf 12685041829)) (lf 15906513101) (lf 1126030764498567338)) (node (node (lf 2214830107) (lf 12214902838) (lf 2214830107) (lf 2214830107)) (lf 1414164371881812010) (lf 53332287348821) (lf 13577312605488242360368)) (node (node (lf 1351843) (lf 15033573472) (lf 1351843) (lf 1351843)) (lf 140200551866543) (lf 105181121517887267174711324) (lf 210015244632126))) (node (node (node (lf 1679505) (lf 3506473) (lf 1679505) (lf 1679505)) (node (lf 15906349229) (lf 126457259802696) (lf 15906349229) (lf 15906349229)) (lf 114912455614661) (lf 1071984270166769830)) (node (node (lf 118208171532435) (lf 3506535) (lf 118208171532435) (lf 118208171532435)) (lf 11437260579666835849238) (lf 16040730831) (lf 139104127639725)) (node (node (lf 2214846491) (lf 15704563818) (lf 2214846491) (lf 2214846491)) (lf 9224227823600260169882) (lf 66526963769417) (lf 204517485248596)) (node (node (lf 100616656707747) (lf 10201235480) (lf 100616656707747) (lf 100616656707747)) (lf 11806208975238779502624) (lf 69825498701915) (lf 17114800369))) (node (node (node (lf 1433759) (lf 3350935) (lf 1433759) (lf 1433759)) (node (lf 16040452263) (lf 123159664394326) (lf 16040452263) (lf 16040452263)) (lf 8560262142083443753096) (lf 15638257865)) (node (node (lf 84628054252200188107210760) (lf 3539313) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 66524816023607) (lf 132505178595529) (lf 69826572574767)) (node (node (lf 1318945) (lf 12483354682) (lf 1318945) (lf 1318945)) (lf 12953559213) (lf 1117015867454570648) (lf 16712130777)) (node (node (lf 31339370061833) (lf 119858042454056) (lf 31339370061833) (lf 31339370061833)) (lf 5033746499) (lf 140202833862871) (lf 1144050660901912768)))) (node (node (node (node (lf 1089541) (lf 3244301) (lf 1089541) (lf 1089541)) (node (lf 129204361732267) (lf 139650191573046) (lf 129204361732267) (lf 129204361732267)) (lf 47834057990211) (lf 15101321437)) (node (node (lf 12013723795) (lf 3375445) (lf 12013723795) (lf 12013723795)) (node (lf 8855301943827363070096) (lf 128658296356966) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 5436448843) (lf 1630363545496281162)) (node (node (lf 120407194837147) (lf 3506559) (lf 120407194837147) (lf 120407194837147)) (lf 16711688377) (lf 122610110881991) (lf 9372026984762366017710)) (node (node (lf 1306066984232058915) (lf 10201735192) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 69823216672799) (lf 1810525) (lf 2072701))) (node (node (node (lf 1630343) (lf 3490073) (lf 1630343) (lf 1630343)) (node (lf 7315267629) (lf 119859653066816) (lf 7315267629) (lf 7315267629)) (lf 8486430125394151096454) (lf 57731273252903)) (node (node (lf 47830836387863) (lf 3318163) (lf 47830836387863) (lf 47830836387863)) (lf 12416491669) (lf 8707854109071898132676) (lf 62129722712109)) (node (node (lf 10805813403) (lf 12885991488) (lf 10805813403) (lf 10805813403)) (lf 105016045559979) (lf 53332287348809) (lf 16175177961)) (node (node (lf 1417381) (lf 16107044881) (lf 1417381) (lf 1417381)) (lf 7084410014100092207262) (lf 139103053766861) (lf 17114783967))) (node (node (node (lf 1417373) (lf 3359031) (lf 1417373) (lf 1417373)) (node (lf 7449485359) (lf 138551887888456) (lf 7449485359) (lf 7449485359)) (lf 128107668906183) (lf 66528037642343)) (node (node (lf 7895918115861830975622) (lf 3457387) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015642841239) (lf 14966972615) (lf 16980484301)) (node (node (lf 86441664369572614550798358) (lf 16644087928) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723839311931) (lf 123709622509769) (lf 16712130743)) (node (node (lf 127005875314855) (lf 126454038577176) (lf 127005875314855) (lf 127005875314855)) (lf 106115691421857) (lf 53332690001951) (lf 16980582625))) (node (node (node (lf 1187857) (lf 3473729) (lf 1187857) (lf 1187857)) (node (lf 35737416622121) (lf 136353804124246) (lf 35737416622121) (lf 35737416622121)) (lf 58829979607107) (lf 136904835915977)) (node (node (lf 88520954912905) (lf 3408249) (lf 88520954912905) (lf 88520954912905)) (lf 35737953443865) (lf 8855378520966094717072) (lf 69826438291535)) (node (node (lf 53328528777241) (lf 1106004) (lf 53328528777241) (lf 53328528777241)) (lf 139101174472861) (lf 1558297154291458122) (lf 16712016089)) (node (node (lf 89464347826477860678582280) (lf 131952670539816) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 13624729795) (lf 122610245099679) (lf 3195139)))) (node (node (node (node (lf 565253) (lf 3162383) (lf 565253) (lf 565253)) (node (lf 129204361715875) (lf 117660227125306) (lf 129204361715875) (lf 129204361715875)) (lf 98531217785703672605851654) (lf 15101305049)) (node (node (lf 46730922074131) (lf 3539285) (lf 46730922074131) (lf 46730922074131)) (node (lf 1466515) (lf 139653412798566) (lf 1466515) (lf 1466515)) (lf 6241755205) (lf 131407546245323)) (node (node (lf 102815008776339) (lf 1187845) (lf 102815008776339) (lf 102815008776339)) (lf 106115288604825) (lf 122609976533143) (lf 1974385)) (node (node (lf 11476983971) (lf 12483436602) (lf 11476983971) (lf 11476983971)) (lf 106115691405471) (lf 53332555816989) (lf 16980599005))) (node (node (node (lf 79791760533807327459983364) (lf 3211553) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11611234469) (lf 131954281152576) (lf 11611234469) (lf 11611234469)) (lf 48933166964805) (lf 1612345848116068390)) (node (node (lf 47832447049751) (lf 3473761) (lf 47832447049751) (lf 47832447049751)) (lf 101167016476820) (lf 6376005711) (lf 13429788193594314162220)) (node (node (lf 10805813397) (lf 1089620) (lf 10805813397) (lf 10805813397)) (lf 105015911276715) (lf 48934106505241) (lf 8892402629997261095088)) (node (node (lf 56627600613411) (lf 16912449553) (lf 56627600613411) (lf 56627600613411)) (lf 9371810785588483047582) (lf 1135030266232520908) (lf 17114587327))) (node (node (node (lf 647215) (lf 3506487) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 15033172052) (lf 11879702699) (lf 11879702699)) (lf 128107668906181) (lf 66527500754985)) (node (node (lf 18143619768341) (lf 3342701) (lf 18143619768341) (lf 18143619768341)) (lf 9076653869361651925158) (lf 1712209) (lf 62129856929895)) (node (node (lf 14966595743) (lf 17046741118) (lf 14966595743) (lf 14966595743)) (lf 106115557187757) (lf 119311441666201) (lf 16577781975)) (node (node (lf 127005875364007) (lf 138548666662936) (lf 127005875364007) (lf 127005875364007)) (lf 12953575585) (lf 69825364451407) (lf 16980385985))) (node (node (node (lf 663569) (lf 3391811) (lf 663569) (lf 663569)) (node (lf 62126769446957) (lf 126458467762266) (lf 62126769446957) (lf 62126769446957)) (lf 129206509478091) (lf 16175145129)) (node (node (lf 7969714099905612644488) (lf 3506553) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12953526455) (lf 6241820741) (lf 132507192090799)) (node (node (lf 87046200935750735069642768) (lf 15033491552) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1564735) (lf 122610379350219) (lf 1121531562716496056)) (node (node (lf 6789194545579406164104) (lf 102266795671606) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 46734412161093) (lf 140202699579551) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p1095575 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d7c58c829906fe09b4447892905ee24d43f287d30fc60f644a3895d12a20aec5bf8199121a078c405867711122d82447c6550eae007c00c8b730cf224e4447894a95af231c48788889003039c05c80e5015a2004426cb55128d20064968b5900360064078882f1016243440089350fa625745ca8b7e9003006400d80f11066200c43a882f101624345af837f079a2dfc4ae87c7075a25641ab893081cf250407280ad01ce038c40085590aba251c49e893915ae24d4176884d172a24b256bc01f00361f643f18b68909b20042ac8947127a157449c8b7112ba0bb417b892d12522b5c426894a96e3007c00d87c70f9e2da64ac89510b4e13ac59fcb8d0a0d213644c89510faa213244cc01f003213ac32c8b3e90031d5400f801b16d224d43f287d9128e256449e85a70a0e226440088bb1692183a5b4c755123e246c17682f7125a24a45af8b1903a6149c29284d702d601d25abc3f3086d039e5ab80e5003e006c00c80e712ba1f443e3894712b205ec07888311002226449e85a70a0d039e073837f015a2cee1c68b5f1259201637b87ac81cf2d5c4a0875501ca02b400f801b0032039c2ac855d128e24f449c817b01e220c441988351002200c4028899117a223428385a712b21f544a884eb0c26111c2e48b3a81cf25043aa80e5003e006c00c80e712ba1f443e7894712a205ec0788833106a200c4028875111a0f441408929167a2dcc32a8b61927213ac22640e792820394056893d0eaa039c5a7c9470fae21363a689588a170c143bf40e7803600640bd80f1109a20ba072c0e50a16039a428c6d300b9039e0738b709097202442840e781ce2da449a452991f6212a073c529125a250407380ad172a2d3c5be895c96a305ac13683bc969f2c6418287550a5a1dfc32a81b9003a00645cf892903ea2124426c80b121a2d243d845299282039c07280ad0a520e345b045298eaa14b45a8895d0a521f443e7894b128e25442a8893916ea007400c8b4f038a21325a8c7550a5a007400c8b9f12522de44a387e112a20a041e8887110ea202c401890d10962d440fc866712712e7e29686831679223e5cf8415111e233a5cfc6550372075c345894b1272105431f4b9b8baa1ec4486880b11722e6a5cec6810efd2e6e30785a712792e6620a850c96cb0e6c5b24b6d85420eb45b64b7f8baa1ec2285c0b9125a02b429685410a7614fc28580e712aa251c49c8757172a1f943f087d1126a25444ae87b1121a202c4388b7f07a12e5e215864a972b0dfc5af4b938f5a2e4659988b8971f09b403a4b8d913618545c5c80311792df65be8b5e898313043d64b898bce1492294c52d0a512da65b4893c96f723fc41bc8c3106d2dc65b8895496d315342a38b69128d2d864ae8b7112aa1f445bd4529927a151c2a58947127217bc294484d83ea0a044268b6107a12d463aa8b510f62252c2e48529885614a25c3c6f10c852e16489880310b60b225c1c857121e21c25c0c80311f12dfe1408b7496fb14b43ad87bf0a492dee4a38b798a8e24f25bbc8f911f621d25bac92916e71a2c59e4b718a9a24f2263c7b1098e1eba5b7c38d05912db63c6834896d70a841b1834896d31f944aa4b6786d20d225b2c2a105c12d563eb8b5496c721341e58b61900a21da5afc75705320c141704b5d900a21325adc6d900b9241e484890696b305ec5abc9350fb22d564ac8b538e9a24f256bc755061e2b5a595c3d905752c1e583890c95af075c33c82e3165610c456b4b518fc21ebc3738950969f196c3e78950969b1e142c74b4b8b9e1ec25a4c5c90a492d1e14c82ff05c12c9659281f4968b17dc295437586ea01725a1c29906020b8a5a0c90911312cfe373844d0f5e2ccc4444b3d86361dfa59dc40b0a552ce61898b37836a080259ac6e70ed61ebc47a8b33921e2432598c91b002e06d415d829f053a18bc2018014965f23e447d88e6965b17d42954b2b9236005c594c2a505460052592cb2510992c9e403884e911f1124403c807111d2c9640288fd0ed52c8e20e850d098e18ea590c8a511f6244a442c8f311092c7e37887ae963b255458dc74b12792c6614c8757060a0b8a58bc75f085615742934b15921e231a589c62f0c5a12cc36a805c962318bc31684b308112c3626c8b0c961f1d4c3a348d3921e234a586c27100e92c2e31e8b0983e6231c583c90f10912c1619e858e960708541a54b01817e02f45674aff859218f457ec85d119b23ac4664afb82d6163a57cc1250b1d2bde05c82ca95eb07141644af38f6a1d1a578c7590e8d2bbe2db805c95db0a9c154801495d71aa4357824f09520172482c55f0a4d2056024817f102a241441f482190422ba602487f98ff22052573c6df0c791fce3f9800095cb122c3564ae3800201243f9890310252b8647a8adf921e215a56ec8c70c752b6e36786cd00b92b662fc858a95af1d0c5634ad587221eba569c42b0a412b4624383f8959f07240e587f7800201843fb890510412b3605282c0959720840304ac987ea1a9a563c1d70ca12b163a58a5e957f06d4020820495772aec55f81b514022b0e17c89e29583298432b8a64957f2aec17982ef036a279a55ecabd14de153c5244abd8a7214f45264abb85d20aea55bcab715732ae452d853914bd2ae62a2853314dd2ade5338a770a5e2a4255ac023012204e4093806300b9) (ReplayFast.packedGroup 6 0x2ca2626c06300960a84152812698971d7c008843101aa14aa624c92312ca2ebc3a34c478a1a18ec622c8cd114d310e61b887697cf14dc5f34bdd8dba2f72617cb810ed51716617804b009e1712620c29b187f1e443a34c3d8cda193261dc7570e8d30e648a872f186f23ac4744c35882a13ac2224c33853630c63b68746985f012c0278c0d137a1f5c2e04aed95da0892616cc090a1930ae3ad852098530a7c3a34c27836a19c43174c25870e1eba611c6e7082a308658e87ac983f02e41768bcf071a2f5c1654c1d85962c0416448239046018260dc66b0c55306605680fc982f19a43b54bf782f62fda60acb910c1d23e60bd860f11f21daa460c8c31181304e0088125178130463a887fe981f26f4606c74b134d302e0bd8bcf0c1e302645088b8980f1ca4602c90d1807243c4714c018e3a1a9a5ffc29b06912ff648388ba97f7020c04080cb17db0c440824bd98dbe18ea5eac4eb0a9e18325c5c0ad0a4d202e14c87468bdf013c0258bd5101617bc2fa85c090172f644d3880b13721d2c3ea89bc9017013c02586170b8216042bf8bd5135e270c5ec89a70b92165c5f6899b0ec6202c4d18b8b0ec6270c2e4855d17ea2fec4d948039196200c48987ac97f71b9c3d689131006232c3408087010211b43bf840b061e18ec32d899890172fa445c880b121a1eb437089b500ca013436386ad0e8e0a84151822497db270c4d385c917d92fe6336871c97db2e2c5f689b317ea268c5f488b9101624345b08bf78fb226825fac08701022fc621586770aba11b25f6c6e70f5a2434489880b100622e44658be913462fc43a589bd0eaa2fb45f9c55d0efd2fc637387ad121a202c45c8b8b063a0c5c4cb89a10a8e2fbe0bd860e97db1954345899917d7071431e4be98a862f9e275860c97cb0e345c28b6097c7244c42dc8fb10b52f864898bdf91f6232a5eec6e10d4e26d25edc04b1246032c06880aa97b32f54027804b0b8e179c2e24bd79152230c42f4bd5934e2f545c5c74b137923e65c588f897ab019c031804f0096185c30287c70b8d2f4e32a866d0cf626cc4dc81c517a30a040fb4bcf8172143a5e6c46d13452f2e140872a97931b843d64bc7867a049a5e2c3510f512f0e0ee86529783123c2ca4bbf870e2d2a596c75b165921ee48c83cd1013202443d4bbd8de218ea5ddc5d50f592ee62758730976f1bc431e4bb585fa1daa5d9c0b917630e041654baf853a0a7c00a485790ae243c4174bad92c2247c03b809f01422b8a5d5c7850b152ea60bc8821904201825d3c0b905992e9620a84eb0c7a2b7656b84448933243c56e44798d3a1a6424c847897471bc4223438b82ea0e2c1e84813863608223fac81300911fce3fa87f2974311a44d14b9f841a08442bc85770216043c23b847315c524163a080cb12090dde04b80d486eb0ddc1ba4b9b895e12ac3154b958e0a076c3264939886624e25c6c1170b192df6258840896f31d7c2188b790c9614ac382870301a601d25bcc0130862192c328870503c12dd632a8b4f804a2cee013862e96631e043c28ab10b9e2a12577c5950b1614ac04a85b9024d25462dc8aee928f0dcc15e44298852192a4a0c4030c5d2236475888c92731c0c32549358d6218aa496c1b90ca524a62e5860e9133102c329484d87222dfa223c38d0f5d0f260dc82e2858f21344aa844707921d5c49682c70ea225743a9894b0eaa25041748b4f127a1d344ac87d50fae1f644a88947126a2264175893912522cc40da87a50c59111e056893d0e9a25643ea87c70fae1f64340866d12a225744a389351272252c59d854311310f2617480e3124a02b400f80190efe14b42b485670ac224f449c894712821d344ac87d50f8e1f644a8895d126a13ac59d88990baa2dfc4a5890d1016222445c88e3089a111c309866708160f24494864b036a1b745b8862c909b21344aa4b718d621cb25b4c5d516c30e343d84b53882a17545bf8b1d9642143255fc8fb1149213658e80e3124a02b400f8019169e21343b785690ace1ddc49e8939128e1d344ac87d50f8e1f644a8895d126a13ac2ea8b3b0f62226448689131296202c401888910b611342238667081624a432881b903ae0b24496484d909a2c745a780e3124a02b455f893d0e9a25643ea87c70fb21a04336895112ba2d8449a4abf863a1dfc3ab87530ea224b44a5895d127a17543a689590faa1f644a889350dce0e343d68899121a244c49c880b1006212442d8b53059224a40dc8abe969f24f42978b4e9143243c4504b53803a006432d8b58963b038c492831d015a25042b087550efe2c745a989590faa1f1c3eb87d912a225744a389350d0219b45b0c9391296226459dc37f16752d6614081f8963b25043aa80e3124a0c742b0877f16a625643eb8947127a150c340893890db2094470886c911f06d433f862c9053195c260c4150c7512fe25f84c090031e1c3ffc29b0e8d1c8e14d835d0575038e0718b1c81cf01843ff882881cb1ecc1e887230c25038e07380b9125a0394056880101c6223a5aac4eb0c25223e4478b5f16320dfc5aa89350fca1f643e9894712b22e6c4ae4b5583720ba417b892903ae252c426837f0eee2d4c4ac87d50f8e25444ae86e70baa2dfc44c890d122624e4405880310e222e446586130c7a1c9c1e783511661223e3ab82e90efe195448d801f0032)) (q (ReplayFast.packedGroup 6 0x236415808c80c3209c0304819904a0182024c81d0091205e40b80488ffb206402440018ffa00023fdc7fb00010e66373839899171e446454bd385d62f4a5bcc00d16f12bbe3c28aee960300ac5804acf805a2b3a642cac515212bce3c08af2899700dc2654c4b801a312a414c6df10510ee615183b898930c946554b6b8ec23212184c30918912d9e14d8b6688431d8440541a98f0e2daa060c02b018105f603d817c82ff01ec0bf401d803a06a20e6c02d0399107e0178420880300bc20f401f803e1002276c07f09d900fe00c803e807b006401e4b058e8a2c12578c78915e12fce3408bf299bb0c5c3914bfb8ac22fea5abc03716ad2df60138b7c86ef00cc1bb44fb810e13ea21cc037087110d601b8434886f00dc21b40478062011a27ec08709f913d604384f489f3021c27c44f7810e13da055c02301550a460428290851f02141474295810a0a5214bc085052d0636041818c808700c4021418f8106063a022c031008906260418188961b00dc58640d58066035206bc03301ad036601980d883cf00d40f341e1806a078206dc03301b51026013840885270214149418b8106062a0f2c03503c907a601a81e883c700d40f14ae58f1e2b92486c4a51219336e341877e99b31b243164c778dc231da66bc4890b15335624487090d4d334e5e789ce91d70fcc32848d791d6235a668c1b90816194249cc75f12712e5e3af8b96999f2ccc5e44ccd8ebe1d1a46ac90911a9332e3f187dd197a299a664c553139d331e2038632998b1b2435384a50c551b160b283488d871b0c362805c9987086c1a3481f903e0182660c243044d32fe2588630997b1d24534425d889611341f6840084b7097412d82c899770e5c65cc5db0f61206e02488b7103532de2ee850c996b167452e4cb389d6301c5dd4c91807223a613a820890ab23a447588be8ff30c4c6484283850601243fc8854910323cc4404cb184420d1a657c40b0c9532b6602872a995701042b48104995302e44e74ca796422f3a652c6e714c1328e0e4863c90db1d0429243998dd21bac030886d0731328625486da993f1bc43d64c9d84460d1a5f9c75517e5326e3aa877e9933100c3154c978846148264ac5f50f8923ee3aa8c94914b23ec452850e98071ca4463cc03118d32563458bf299271f9452f4c91836a1c8a647c90711c93236203862a99170d3c1a3813b15d532261ae83e890a3018440f880c8dab1b544284c878f1e1aa2642c1d705bd232e47d88cb0c79320e1c8833099032b543d783bb870e28021dcc1dd05cd0b961dd806f07710b76172874305b931fe6038ad498fb02e429f851098f731643d74c798c82232c47d8c7792261eba63ac0ed01d605ec4f8803b1499132e21a84cb09b21cfa639c349068a1e44135822698e316ec2de805c98df174c30984bd0a1931b61f083d905bd31ae0b583bc98d313ac36f86590d661ca2626c2bf057605140554c49874a031c1704b3b944e0d5c51e4b1196762c42616c2eb17ef0e041644b8f806a2e3a5d0c67b0c652ca64c6807492cb059c29549238ea21d6c53b481f9206207a486c3f5091d17163e389c281bf037c63488610b8a31844d385b3135e14bc59489b30a12021c040896500ce165c62489a3082a226c4e18c4d0baa30b244dc7c718c1037e63087c70b2e21845948c610b8a16cc4d789a718d22fdc4dc852f0f0a01944918067009e270c38e85d50f461ddc6358913121a2e8447d890f07f62b24204889b114a22e428385690a1e183c06f899698d72ca44d98c6913721b9c2e28c610b6626bc5dd886097ef26e429789b3136a1b7c3e389c30baa1eb4486890f1172313430789a30ad22fdc4cb4c698faa3182633c2810e61314614c8c3a98931a04237846d080610e25d0c0870102244c48688fb121e229445c850d17ce102c5d04baf924625945d74b29965217143c787530bde1d1c624829b091631442ca4c6591f6226a626c9b9138617545f44b298cda2ca25e6c2a10e8d2ca64d389b51652317c43085c5010e02042cb85b3135e269c29787c70faa270c4dc86e10baa1eb4489890d11f6243c45288b90a1a2f9c2058bcc96532ca4025804f0c3e171a594c7d510c217143bb85b3135e14b44da875300ca019c4dc87c713861c6c2ea86e10c961eb455ac40b163921862e28c61135230344de88610ac21e143aa874712ca17bc55a852b00c60a641bb4ab5981a26f463085c50f0a26a43aa85ef0e8e2ad42ca8aed8536314255ac5c5135231843c28c0d137a1d54430855d00ca0134491896500ce013c1fb848f08122ad43d18aec956b15744b2806707ee10dc027848f0c8a1a7c3154861981a26f463087c7135217bc60689bd0eaa17144308c610f0a148455a8746906723ec4194ab5989a31945944861938617bc2e289a9181a26f463087550a4214943c280830102018c026892312ca013c4cd87d913420e343d187d510c22ad43a34c5998b2245255ac09706ee041c14d829d156a0054632c3f70b2921864dc89c3133602b417487790596218443e891918ca26cc37387ae98cb248c0278bf5086210243154c638e9a269a630c9a718bf1d344e04c5d8f16202a445c8fb1115316e43e886095db1d1c35386a90916068c5764c59919a18ea62bc0ad0a55315600880951781314e0da81fe98a3018c0258c4f8132049a594c92312ca) (ReplayFast.packedGroup 6 0x10e26dfc34904820d3a6dec35719e9084e12c8195042533065ff834d04d233026ddc1b50c5936e614086650e5d36de0da86cb0d920aec15f814500b936d64d7800b001222ba6d9c30505bd36c6463872a8e470c543914daf82c203526d6c6250c4e12da672c74519c93086005800d00651bb63ee8a3288231bb42088c209b571f9451946ef8f5a2f243738a9680ff01fc03e872e87270e4c37787ae96b71b5c5ad489589da012444a4d658ea619cc3bf488185ee35921f6c55107d9007e00f8881102d36a613e87309b4f0bdc0bd83d09b4b0e444814da3837e18f26d0c3871ac1367e20a84449b3b204440b4d9b901223126cbcd8b088932fe65f8d969b33069c6a64d978c6218b439a867d159210226b7c7831add206640c817e9b2b15a45ce4d938d7633e26c8c4a50b25363e31686310d02102262cc7571739201637b841318b220126c6c27d0d761caa676c07f19d9362e4508888883f00ec20f4d898cee2e5a4b1c56912c52fb6065856117d9107e6a0844b07fa107a6c3c7850d4e1e8c2c54ad38aba2b4a6c2c3870f61360e0228106908321042c54d818d8218aa6bfc431115935de2cf8d769afb14dc6bdc4eb17ce04d430944e789ce1ad43944d7985461d1a6bbc10b0af122660dc88989aeb059404d484182ca164a0bec17d103320644204d73907a21ca1f6c03b08960fb42264d718cde2e5a6b7c6c70f5135b669a8aca9ad71b1c3184d6983da19026b3c39507262b2a6b2c3871ac70d5c6b0c17b079932d62d38cb49abf050c0834d5d81961d8c1704d238016218a2d5c88d0889138600588ac81c716ac691401b907e2b2c0be84e10c25006600d801901c603b26adca05139e296c694c7570ac234a26acc5e3163a201225fc5d9097d355e2ea850e9aab2a3c3708a8c9aa733f42188b10970b2e143d74d51833e08925a4c0ad169120b65228381142d096e0ee84331a890306165825b105a03026a7c7631a5135361fd8630897f12fc3064d4b9336265c5fd89a89a931b9c51d4d478aba11ba6a2c00d001200d26a1c6cb0c61350601d844c916b19ac31645af809222d42d74d3f89a6243269ec1c517c934ee337862e9a731be43254d379056246269ac5a90b4a2ba2699c5a51a4534c63368a3a9a5f13ac2a8860c87db0fb420f4d2d89d61b84394443f93622604410443d887e10f43064d2b8376207a694c0cb0a49349e3b185209a4b070c0df87f68b37166c691c4e50c1934860b4860289eb2e6c27a4d1f85020f2a68ec0cb05c1346e140891a9a3307145db4d17954213ac5284d158cda19ec68184eb1531344e5cf832e9a231b9c5c98be89a1f069c3174d0d9a1a297c2988a4c9a1b14bc29b8a469a172c843d64d0990122462683c415188d341633d862c9a0719b43408a4e9a030e441654cff979e284267ec66d0ea6192a67dc2790e5d33e61ca839310412b8e0878ae299ef01fc03d8612935726ac006800900160e6a67ac281121d33ce41c88d3173e1a62416c82d1045000601784c3080200044434cf199e233cc53e85dd14dd33ce2e785d514d933c654a8a7b0b962a22598cb311521133626684d708d933be1c083570795322e1118c8a99db13a4271882099d733ac4f182fd138d33ae17a82f3138933a6135826f03491b0e36186a699cf01cc2698ce58d5e251411246758cea192a671c4d709a60fe2670c0370066149a66fc4cd09f532ae26b8438931b0eec4c64c13870e0e4450043bb8f6226241dd4b67931228445e48a0e966b1b7c34b499582ca049a4c8c06700c618124c6ca1916c227fa4c4c3910f612616275803b0895260e26d871d12ff01bc302497d804a008c15f497b80da01a430249778e6a1cdc3534973853a1d1a022c081008925c64b889e305da27124b8c2f705d6271a4b7c0d105c125ae1cd859d115d25a601280230585259e01b80350ca5258e33b877e92b70e0417583ca929f122c1fc49458d4e090c357491b82f60bdc1e9490f87020bac0e282c917060f2a484c2eb038a07dc014853b179d240e32b8b3491e71e4c609401592a60052478c943121d238649f8908918724dc48148b7925e23ca459c95b11e122be4a488e0915b255c46148a992be22da43fc94f116521f649d88ae90df249c4564867929a22a2431c92b10fd0ee6499887c8737251443741a98ec20ee203cc78716cd01d61cd81a8808f24844334031804200c200bc01710c50116010804680870084021403f80420112014c079005100f603c803c805300a401f403d805200f2006c00d00e9002e00580748013002403a401593120052487c97b002924264bb8014920725c400a48f392d60052478c991002923864bf80149187263400a48b7932a0052459c985002922be4b98014915b259c00a48a99306005243fc969002921f64b7801490df25f400a486792c60052035c06b002901a60348014806f00dc00a4035806a0052018c0310029218e48d801480db01b400a403380660052024c86f00910006437800080c322dc030481991c220623fec8e10ff91fee47987fa908b23cc422482d91e620b2408c8f31021211e481884687e324241f841979212065a046c9090119210e48488ae907b24244314839921e22b20abc87d02ad20ae43e8866904f21f441c4825918622ca40ec8c311511d3e478874e87e321fc1f841979086065a0abc83d02ad))) (q (q (ReplayFast.packedGroup 6 0x2afc40488bd12260392732c7850e8d395e72b89a69cc71d8c5e64e618bba2e6272fc71d190d390e3aa87571c853976188877e9b8709ec6e145e5815a2d7a05bc0b70bca143a72dc1250f26163a5acc03b05ee2d6272bce5718bd24d61fd893495db163c57687469cb302ac1604e578fae303a72ac48b0b152b1e3388ac69ca70e3457b4e51857e023c62647218d621c843d483510795393e092834c9c9b14f46834e498b92172c7244e4b82f63052724c58b1355391e09285929c8b0adc3164e43810602040318e41820e041404780da97572eac4d54e3f88da37042374c89810a020c6444e3d8d92101435384d907f138ee1b48e3985360d1a71bc9ff145e34645134e3585c600841704d73828e2df400880aa92b70e044ad8d73065d38be3c882230d59051615f82bb028a38ba719c29b05760d961b2836700b938c614e82bf057618b43178145096638be127805c9c5b1d043a18349069e0524120805c9c570c6c18e80429c53209448b4e2784e20f04038871a9c4b2cbc3954e23896a052402e4e218b1616343c98159026e049a70fc6b508e61a5a70ec1d50c99386e4cd800b0012003445b4e198ec21934325842503ba00da70bc7450e861f14295816701a924b61c88ad505921b744964dd19ba2163a437c99700160034004886e9c2b13a42d28dd89c2705e42d4860e9c23117c5be4dc384fe2082001c0031b8530860018c2096b7000c5ad4dcb8006372a6dbc0031b6d096e001825a9a8b000c6a24c8b8006322a035c00300d525ee001897a8d87000c3614069800601a2019c003006501b6001806c806b000c01a4ce18006338201bc003006d259e00189668dab000c36a4c71800631c2626c00318990dd6001837492a3000c4a84b1380062c4a02ec00300b92bae0018aea95b7000c56d45ef8e8a164c2f785949c1f1b7c6834e0d8bba1eb2705c4a50919382612382929c0f04ec0934d13907a210c6894e05845a0942701c23f044938060a380aa9bff1d1415e4dfd827a04a2629c31318a537ee3ac86529bf317542978c1e9bef1d7c3294ded87b601e26ecc5d50c1903ae05c80ea9ac317745e44b758b9614322d1cacb0b462ba20abc10d070a055a4abc95703c525f611286a892af09bc6f643c9815a0f224a9c5dd0a1d25360ba8820929302b41bf82e0927717743d849378b96143a497c58b0ab7136c35345018c9214aa028c2630525009639a87c48047032c2ad8b88804309b40f1400380a2255c00180210046009418282be87c3241c439400786020b7a002c3690581000e1f08937125e00840118007000a000c012850107020ee416083691bb1140649d8500927f14d45e7493b80420ba44be450187c224dc0108023000e001400180250a02216c43a89528a03001c00280030a02014445645019ac224bc16482cb015a0f8449b80210046001c0028003004a0afc18d831d10c621bc0e280b9129a23c458b893b16ea24fc28087d7124d140601d854b10f2230443a888b1066001c0028003129205ec078874d11661f5400a84eb1a82140430a4d6187c224dc0108023000e0014001802512a701444ab8953057e0b044a4831d06a23584437495387c224dc0108023000e00140018025057e0b0418d835110c60f2c14089529beb10540e286e718f137ce1408df189d61cba6f7c3af068d36766ce803c9bdb099c3544deb84420ebc1a74de98f061d1a6f3c2270699379637087ae9bc719e43bf4cbb95be22e265cc1e10ca52f9e32a862e872f0e5c5e2c0b505952d3e2e787b10af20dfc084834892d31ff443443d5857e0f54160495f98b60b32499c0bf0a1d24ae56f82cc87c300840118025057e0f84160492184ca0a421cac395197104ce1e88133079524763588bc48bc71b743d94027804e22b2208c5e30821243e2e58be6898f074c1d182dc8043001c00280030042107e45680538e962382028c74b127d009e3a488b280430a6c5a789690042014c02887d50fc60df2010c003000a001c5a789690042230c1b98dd880432d3c4b4829b00a601441e1837d00421f5c4a44021969e0f0c003800500060054013892b0d060082013c299125e2d3c4b4829b00a2014c1e1837d0f8e257c499838106a2009c49f85091242247417582810796243c43a887310e2253442d888b107a2ccc165833115aa131c65d8393015a022c0608823162e151c442893b16ea13ac20f4de18c96194438281e0969f1de45a7402180a600840128ddf840a082413082929bbb07140f949538fc2254a6edc7770c41009e0028003000e009c6ecc8b30e9a24fa6eac28112b5009e3eb8026873710545ec40558a6a307a013c027000e00140018025073601546ea88b29baf2e646048be89bab1e8c31849438f8e22ca02ac39b00a201543cb85c68737001c0028003127e0e6c493c74d11650e6e3ec82990f8e257c4a18949127e14bc49785d5126e307c493805100460084003800500060a6c18e898d1226245c55f88c10a1e02b407e816f1baa183c2cc839a9bab1d140c581591b9e163a6e9c70919c9374626985929b9f057c0c54dcd8baa26326e5c6cb0d9201726e4c511188a18fa6e3cad708950f1e0e280b9082a198401d8c7d114e22ac5ae882718b607dc07783c7059d362e20a853f007631f46c5844a9b8b106c20e87f69b870de41bd805c89e713cc2364dc187e6) (ReplayFast.packedGroup 6 0x21e3b18746810b1d8c73240818eae019e1888d9480cb1d7416f401b981e3a240428999003625241e482eb1335006e607801b1d11018e1c882c88037303c03287411292018c4898b8100ce2f7c55f801b1346037c1e480e50b3a266c4d980810aba15a44d4899704f22f3a040c9490792266c0428999038a006c4d18087010211b4205863e80cb252403189131702019c55f801b134630344de80e50b8a100c5d78e6d181a26f407289490792006c4d180df00c6244c5c08067157e021c04089a90872318c23689c10ad201922e2c01b1346037c043808108de11a42ae84388b3b03944d980850b3a2662072c9490792006c4d18bf50ea626a40728c631b2a2704032c065132d16764d3865b13721f5462f40678036268c32a86810ed626f2031cc0f0b3a006c4d189a700c626a40728e851b2a019c4cb40e593520c744cb89a700cf317c032c9a71336252472b89af0faa26e42e280b902f617540728d5680c7006c4d186810b3a266c72b89af010e0204032806300ce1d542ae846f08062ebc6308e650f8e26ac73589c29293006c4d18e57135e39e44de89a70a5e151c4d48997123f0c745f9459d8036268c2ce852d1cf226f444dc30518b117be3c087ee8b3b303c1e4c2990036268c72b89af01be02143ab8305134e26645f98d951352265c0bd83c9117a231455f88090e9a27043ea87c71372270c1408d571292369a24cc00f035e31321e4ce57135e0194031806704f2183c2d38599138239944d542799cae26bc2ea82791385013e2e7860e809b20cc29480ef079207d200dcc6100361f54607404b882a111424c88888037226c4e18e57135e26e427589a70a86006c6308e57135e019403180670f061e144da89ab0dc2247a00dc01b009e10ec20483f50022395c4d789a70a86226c4e1804d0b3a26e4275806500c6019c5ee891f1356318c4e0896100961d1c2f780df0eaa26442c545ef9136395c2ce87ee8097018c0258bc70bdd258672b87a901be1fba48fc5cf0b322e4c306489b981a226c4de48618ce236ea414c6631052105456e404d981e31b44da804d009e1b6c3588e57135e26e4275801b0876019403380df0f8e1c6c20483f319fa26cc32c891e8b3b269c5d68c0e8943173c2ce860c837f1ca4041cb2f0ed5006e6078e57135e006c31581bf137213ac026804f18da1b6c4da86b10106218425089b30cb21f1c48fc9b90dbe395c4d7806500c6019c4e1872911ca238c46a8b330d2e2f2423885c90b9e2eaa250c04d009e006c31581bf18da1b6c4dc86b10c5e069c04189a91cae26bc61387d91332268433382811772239c29481ed132e158418e8e4283db00ec17b81f88107006c72b89af009a013c04189b30c561ac40df8c6d137226d436d84eb181e309c4cc86670f8e26e472b89af13861b846038c888107006c72b89af0c561ac40df8c6d137226d403bc4eb0cb21b7c601839a8037395c4d78655010626a429b8c0d137a037c33d86830cda26e44cc89b3082a006c4e1875103da18c40d782790a1a006c4e1875100ca013445388a1119a0e6c03b8d4b136909e672b89af00ca018c03385c90b9626ac3c58aec83db395c4d789b909d6013402786b118da26d436d839b0fb22f7c4d088e718cd01de72b89af0a6e105427588890896238c00d89c3073626d43c486a90dba35a4397401b882a395c4d784eb0a6e258403b891f0baa1b9c24c88b911c622246bd86130e5e1ca4225844504f20a0413e84a1007607b45748641003623340a989150f65352e6208224991317545e44c6d8d8e318262ec75d05420eb416f4bfb8eba31725edc53717312f4e289899f96422dfa041c083137219ec60743ff85321d8c065830305c506fe3688c608107195460689bd0d0619b40df8875117a239c48989b313321d54032808313360ffc14c830517f63a1c0d781e31c6a0b7c5ed837f057a0d444cf8d1f1341267e14c8c6c8107395c4d789a70a8613ac04189971d120bc472b89af12c201dc48f828102f6319c397838b0c2a08ec37486eb1ad9020e3aa808301020c742b08107133e26841408c670e5e1ac436f86e70c6226d44e182b30f121d1a4cfc31d0fa6270c37387af15aa0dfc644899e837f30344de89a70cda1a0c4cc81bf07fe0bac4d08bad8fb2317a1ffc2e913321d5428480651336352c14c8bfb05ee3a1c4d081af03c638d45ed8c6d057906fe32a8c0d137a1a0c33685091116216c29488331cae26bc4d38543136626643aa84eb17a6266c6a58299060a2fec01d8d4107fe0ff474381a7035e07e40fa8e3504fa06fc0568bad01d93a1e14c8c4d1ca2003c71a4bd38d062664743899700762f4c744c9a10fb23182743c683133219b44d981c50106020418e8561020a02b41664d2d8cce34b2742ce57135e1d443ab87551386266c5b489a89d070d5c6ea4e8187ee162a042c683010a02044094e7f86320afa409c1b5102539f63ac878d0e8d257e4af88d09cf719b43a9877e9c87390c3bf496986d21ea21acc96906b139e672b89af0a8a269a73bc0ad1659392617c876a8873102c72b89af00ca018c03389a9087214341fb8e488b5b16b4141423b846e08ec1e94e75901e00a2739c5cf0f5939c614c8db29cdf1e1c7314d578a5e355a452c8a5122539b63aa87469cd7173c5b04e6987ee10da733c7ab0ece1fba072c38d1156)) (q (ReplayFast.packedGroup 6 0x2a645508f0f0de2311a791ca9514b229ac54f85a71bad3c865568a9910062a82787ca99082a294a0f3c75703ce069274cca9514d614bc53d42db834a079c16d874686c73c3c3c98e990bd20d8c78f4e999d323c7e7858f1d8e921d345334f1b94ca1d2c5544f1994ee175454843638f520d8c3f74f1785760b0418c80aa9e2b3c5478b89cf0a76297a78bc52f0a6a275278aca6f14b6151c4e84f138e9a296a74cc7931e2611f474c4f138f26164419c87a89e23280c5088a0f141a31a45054f0f854e1e4c786c7b90e8d3c2e5578f098e9629a2783c4ab08113c163a484e09e071d7c2934f01959e0b2277fc4b51d151b0e02e84850d85303e1b28c0e9dfb058404a80da9df7041c66d80449df315142998a950bce29ea72ac78f1ca93bde0da83130585070e0e186f50c793b5e0058ed6800b0a6c0024ef580ba0dbc75945398b9614e42864eeb8e0e3baa779c747053a0a7c01b4ef18c96194c33881e09ddf033c29541ad8ce206b458840838cc60be414080829ddb30dc4468729126a11126cec17902f636723f8c7c50f021fc2775c7890f89020e2a7808317713ba6338864c95c7042c5714d1f85f2347a773c9fb130b277c555898515253b9615180689dc7074c1734ed987660ed400645ff9db21a5a2fec3a50bfe17f2770c3b5019a0b9a76fc431006d3b060698ec08bfb0e942fe80089dbb15342a489cc9db719c43284ce399c6124276cc3fb08e20fe276bc009001a22a21d2c0d10a550e8e1d2827905320bfc1d18aed05c514062ff80d30a013b5636a873e9da7122c6a54bf597ea0d1a768c29906022daa767c17110413b362188433001200da765c00d0012002c4784eb185320c047584c958f163252764c5530cca3ae47524245840e0814122829295bb0a641808adc9d8b38040558059027e3b12763c37d00b205040a48ec589ee18825bdc2fd00761dac5bd80ec964b0bf401d8b249d8706bc15f4ec18e221c4c5764ebf808a15ac0814ebd808a041275dc1b7028a18c275ccb770ed53ade54f8c2713f92e4e1d6878d0f8918465c986109d6b0a7c14e88a885230984148465d8de21972759c0a905793ac60eb876105c51cf639e873704a10dbe1b8836f00b93abe2c7858b023a121402e4ead86220c3c0214cc38f220dac6614eab86020a640a24ea99d52272c17789c69d530bec17a8a009d4f1e1c3a348038de2200c5db4ea58502369a751c1ab05753a866d08d091cd5087e10f800a9d3f18043e24e9d8ca619343378434839f07740e7868c86c30d340b1812886bf0d841af805c9d3719bc2144e998f523a5e1b6836b00b93a5617581bd16dd320e488883d19053a4e1a18d249c472a442cc8a848037006c7114e2b803638aa716c01b1c59051600d81449c67006c7194e31803638c2001c01b0005308600d8c2096b7006c5ad4dcb8036372a6dbc01b1b6d096e00d825a9917006c64546c380361b0a005c01b0015002600d8008801b006c00646d580361b52638c01b18e12de600d8b7886eb006c1ba495180362542589c01b1625010e00d8042807f006c01f4b0d80362c3202ec01b00b92bae00d8aea95b7006c56d4dfd869a0d1c0b18dfc9d232a1c49d8ab29d1f172c5cc4e8d8f021e1454444e1803600342704e8b8f1e1a9a594c01b0bf217ec5944e89803606d46dd862f09660512742caad071a28fa73ccb15188939b650581c5151539a614081f70a5221d47414e57871a0b2a63dc6e70cb231ea1b2c01b06c9394e0a4837c9c9b093c12682c29c871e0c6624e3d80362b6c3544e3b8a4214ac2af80d49c07006c02e89510902162a691c01b001a348a6fdc01b00061b4464649bd80361d841718651137a19326f5c4d51bc71654596858b1b9b04f45974dc58e96284a362c16b0d8936be1c68391148633745164d978e8635ee328864b1ad309bc0f04d539b2e14426a8cbe10c79352e35686a704d608926a2c01b0016002400683b89a670e041778c1c9a4b09a41124ce98ea6378a673c8cf103a14dc2ea8b98988b0714330863e8a27105429f89a1188a144a66ac4d107ee123265fc0d105cd31b60d68ce898c71c4c3e24b2f82c22cba62cc16b18b13186335864c98bf19bc3264c5982c62d32607c11d069930360b3809a980f05d46764bf584161a625eec5590a412f1e04487f2975f129c2474bad8a5e172c3064bab8b2a162c09e8126971f015c2e34b2f812a049a576c01b00123082264ccb514be168453e44a38992128c27c4add83a60b7a4e1c01b0016003400488b293831f4454949bd82ce2c324dcc26f01cb006c07243c78a7e0f1a4dac3c31b9926a61768e5292df19b44d448f98aa623e238bc2a512dd1c5600d813900b9170e38a80730e2d16fe2df80590b850f1e17583c6936700bc6e249af8d8232fa016c02d1a4920a629e88288cbb1974726447b88f638f20bec07b02f926a66b88d52887f252c21f48f985f623e24d3c5431a6500061f780009347136c67349a18cb20e6a4cdc7911bd5258e3a9896292df1d8c4b749998f0e38ea4cbc78f19a9131e3838dfa80471d8c0114307860e131a4c8c2671aa1259e2688e6892c3066c7014949812a36ba2e2c01b0016002400688668b3b006c0058009001a230a214c4290873006c004800d0016259a1e4c9f903ae2a6a13cc01b171d03960058d4481bf29a45598d5714f1) (q (ReplayFast.packedGroup 6 0x30fa7c8c36305b61e3c0f38e5515f23e427c5c365058136463c786ab0686164a66bc78f0b15009e004802697f319ec5fc436385b61e3c7a781e706c605ac4d1800d06721a040b58fb286c70b6c3c78f4f03ce395419c84071ea60d8c7c880031add2dde5bb8d1e86c71e3c66b800886733de419c840886832ccc4c4433980b6352a16dc2db0f260d043d4833906d60db46c8805c8683079c31382db1f323e2c32a83410cf619b434186811ef20d8c1d38cdd077d3ed67b48db197c22c7a1d3c79307430a8461d43639c8e1e4c1d683a115b2167470d800d13861714691887f002a3da414086df0d6636c21a0c1e70c4e0b6c7cc87931f160e9c7828fb11efa107c0068593067204741a083629f670034004841e9f331e4c039826904c62434723859300d60ce408e84051f313ec600484d31c8d3dde1508793080a1d1c1698e329c8f1e4c7234f058f262be47be858a874f3e2c1d783a70bf22ca4006800900a50e9e1d787931f162be47be8ad91e090b6e7bb83a70f0a0b6a7d7cf850f62244c48a8bdf186e3eb4788874d14c6298468c89ea9f5b2a9450a8a9d1a3227ea7c2cf8515652cae29585210ac225221d3c3a71f162cac1e08073121a3ddc31383d907b63eae15d82c30e8a2af42c94e37944a38dc4f24b2b9eee189c5954fa98e3610e2595c29905fe2caa7d3c53d0a66291a7d0cfa114d53de625283f50811349e2928f791a4d3e3e597858c9eff3d1c17f84a51ef62af42c643a79eee079c1d387b91efd3e265478a8b151a282c7b489f09f030dbc1604f7f8f163e2c7bf85f9001a00247c789c29eef3e2c1bf8f8105ca0ef4039890d1f1217247bb87850f52164c1a8813b0212049c1528c311e761ec4488883d1f4a1d2c1988a1c9f4b0cc45154f9984a201727bbcf8b1f020ef4039890d05ca189c7bb874105a6164c55e8f7a9eef3e242e48f8106fe3ddc33d866d0d023e647d18a69156629e45558a57153a14c46114fa38e9a3e7a7d0ca590a6229ea7cfca6b148e299452d8a611f3b105463d4e0f954e29645568a7b1c1e2a7a7ccc5e70fd93dde7c08f890fd63dda65ec74b19793dde7c583bd04e209b40398f770ca60dfc32a8f9d1e1324947cc8f089f3b19f43f44f9b814e026a7ccc74912491fae2f387ea9f2f0a6472882e29f133e2c7c083bd00e624342c587851f1124965588aa314aa29dc54d8b1f082a2f845de401980322492773cee714ad3e5655386b315593e063df8f809f27298c52d8a05148e29844e7851314c93e464598f8f8e9a23827c6ca35146228ec4d08a3e9f1701c44868f449f131d043a28f8105ca0ef4039826d121a16347c4809505c61de478f4f89877a01cc486858d157a1d14313812702760b027c3c74d14393e163a68a6a9f031e2c7c0858f0b16058c4868f8380e60eda7c0c78b03ce1d747bfc7470b1e162c04c8f7d921a0fd40364f7b85320afa782cf0513853de6068842d006d3dde2298f749eb73d6c6c24f7587e610d27b9c09501ad3dc655286f115393dbe18c82bc9edb19e43a98cb89ed7150c5374f69838a2b9a7b3ca3305de28127b2c299128d3d8670387a8957b024455e4f5d80b2016c1be41e783ce3d743138f609ec7295c5528a9d14f22aac4ef851314293d8613c800b04d20a740d245138172144a7afc51708693d760b581630b1e16343c7890c9eb734244404f59854e09b410e81a49eaf0ebc1d8800a9eab2f8468c4f5382c6163a7a8c7b10f5e3cb43738f2e9e9f09c413486a89df33be45354f4d90123a927a5c9e31d4a271a7a2c16b02c6163279fc74503492af609c812690532af452a8a770a6e2a42361c4eb10510b664d088c718d1079e0f3807300e2004c31382d908fa363c3618f4b077939b63e58f1e8fcf1d3455746c38f163c7c22fc0030f510f5e73689f085b3189c0f3807300e2004c0078dd107820ef41518f3f08be19ec6c7830b00b2016c09386c30b9217cc2f484db1d1608a40d281b905b21f643408683008a19ec32a82bb1e520f5c2968f210fce1d34791ca63100629823f3cf2314f51b0e7a2859088bf079c03880731ba20f041de86270d86117c26d8e8b0fce101c7a5cf1f1e931e141ba87a89e8f0dbc79bc2ff05751f9e15180130812073c79b445f9e7e01c4009800f1e8a16440938059027604dc204845f08ba18843d487e69e8b01c4009800f0f1e16342e1812700b21024229845d09b93cfe151862700e6004c4cb866f03ba102479bc1a500b608a2361c07103ce01cc6e883c10546189c009800f06fe195433e866b0812016402d81271e7e16442e485f30bd2136c55b86c31e7608a43d881a5122606e455f8f37100629445cc8a729e7f01c40078059024e016c03983bd0fba0f04151878f0b1a08a42e481a503723cfc7a1cab3154a200c54e4f3f8f1e3cfc79b880315463d063a58a629e7f1d2455843d787ae041424c4dd18f162b6216dc3d90f51079e0398793054e079c6e883430c4e19fc33582da9e7b1de415d4f3b95623ce63a58a6a9e6f2a6c79ac74b14c10d8e039807105760b04055872306060efa0f3c2a70f2601cc1b18dd106862c3c313868303ce1d1a751c31b1d453ca652b8f2915553cce18d82ba9e632acc53c85d515253cbe54585d514e13cb65568a750baa2a3a795c41514e53ca65598a79154a2a4c54e8ce713413c9e53a8f25955a) (ReplayFast.packedGroup 6 0x3dcc02c800f043e01c438e500b8276313a802c78b1e3e1ea48069005201e04ec62787470f6e402a795ca9714a2345c7958444a01f1e2c2c785930bf22432806c78b1e3e1ea480687bb20123a2a806c78b1e3e1ea4805c58b201312940015007880e000a11bc72f046e1ca268dc9cf13d6346c51945418a6629dc533853513b914ce2998a5b0a82273a5d2c82914aa2a4454d8a77174a2aa2802c5fb00e21e2c486858aa007002408d821700b9367e5018a0b140e13ac6cf5001919a3112415c82b11a13ffe5018b991419367e5018d9f14193ff65308a5b14be2f6c5234cf7814e3e024d6ccf713593fee7bc83391ee6002a7facff514093fe624280029fef023c0194ff5870228ca7f9c5a71515087e3c78127043e136c2c84f738d4e09ac3564eeb9dd61b9c508898914513bae51289891419085e3878217190d3b961e0812100d130861528ee48c431d64775430d8b2218840ac812683a730840e982df05ce0c347b94ff189aa24327f7ca19071a27fa69bcd37065d3fb6293808f19c13fae10f8c869fd3058409082e7033e01a25ddca45146a2eec51c4fdd8b163f742c94fe7957a0b027f2ca79153a2e6452b4fe394e62a346198b7e9fc30b8416f803303b22bb27efc39114093f760b28abc9843002461080e505cd3f6e3b185269fb31d8c7714fd7952227742a38a669fab0e445094fd3945a0e4450a4fcd945a2a745528a150de22b527e0c1e5045609ca7bbca2d070e290a66bc6f1184930ce513838714790f06004812684c7009c3d78be104c5009e01386e70dc22a5a131c7af122a30dc3978a9914a6130453a402795321bc455040238046009c3c98c32804f008c3c9802709620f041fa83f306860b6c31384031e3e25442d9836b04c600347bb84fd1f823f3466b4f778782008c3c9834305b6189c0138f1f12a20dac13187dd0f923ddc1df426384d2098c1284de787520a846f34bf98b2a04f42e3434387ea1e4c3568f4f15920d0c2ca816b17f13f462d987ee9f9f1d7c2904fcd875e17e40064fcb84361ab27e4c4dd00193f1e1df82db82d60b6a7c5c5f518551fa614d8f8a8783009c01184b116fa189c33e83c10fd23f027e1c7931e9e086c64386ad09121c723f4c5b31c660f6c3f44fb595622a8c4fc8a9b15523ed45094fc1896238cc1ed87ee87830f04011441f8432107a3b2c21911590f063c983c085a317d416843c185363c32011c0270962189c011878f1e9e1d946c783c08f871e3c62847658f1e004c19b89a302d600321e0c0271c221f0c011878f1e9e189c2588b7d08a619bc33e8fb70eca16cc1e08f470fd13ede2bf8e8b09b61c723f5cbbb143d1d963c7862709622df470884530cde19f43f583c18782059c29187650f811fae7a387ee8f87008c3c78f4f004e1f0c19b87eb0ea2202c3a887c11f6d1f0e2bf87c31d151fae0138023066e1fac0114f098016014c27047eb8f1e1ee43a38973053e107a3e0c74712e60a7c034433f8eba202a19bc78f0022122c19b42d196fa38442298c2a8047189c01384b1004616047e0833f05a2185c0b5860518a21f02168c16b0b021d542f387eb12a2202c16847eb8eaa171c0a3814910160b0c18b82e4867f3f0419f84030026008c0b580270c4e12c47e187eb1e1225442d9860500e60ef4116837507ba0942784c37f0caa3c223f5c33f004605ac01386270be6003413482630fd625443d3825097232e445f447eb804e12c401185e70b8e05240a38fc10c4e0b0c1ed87ea9f873f0419f83f3004e008c31384b11f8605ac2c0842105ca1f041e0836f0c0a09a413182511f8b16d402e4fc382d61d7c2f98279001a09c43294fc18f7e008a19fc02302d6009c31384b116fa363c33e87bf1e3e25442d9833e85a30b941e0837507ba0b4219fc0030fde3d1c1ee83c105a309a412841e78e860a7414f8ce08047189c01384b1067e00441fa840303ce16543a287410f161e140118fc10cda1a0c1bf8fbb05a20b941828e871a523e767cf874d14ae29e454e8aab1f3a2aca7dfca631f7e29aa7e0c1e70b2a3ef63c28f1e87ab0b0415d83030155008e19f83f5004e00440f385950f0a1e2c3a0874508060fcc31384b10caa19fc335867b1f7a16d401182e505a30f541b780ab062a0aea011cfbd002600841bf8f09004614ac1688f969f7f2c7c5304fbd8b8e3eee0a3814905811f0603887c09f730c047bd4fb78fa60eda7d9caa514ae29e454e89a115553e661b78ef6867f189c01384b116fa363c33e833f1e3e25442d987ef06ea0f741ed8251057609a414e822c9ea71d2c50e4f4785323d1a299c54d0a66274219fc4b10f163d4c4a8833f0f9a3e627d8c74b11fa298c5328a6113d628144668f689f330b6c1db826904c63e460018250867f1e2c1d9875d067d3b2617d8ec89ea712c46c78f1e9b230c0c7bd4cd78f7a137219fc33f06c61d1a5fcc4db00191f0603983c086c70a8c152806c867f0b6c4868009066f079c2ca42db80e2058c486859483cf04f40b18126804f0b6c3c78363004e35bc1b5836d066e017425286ac804f0b6c3c78f4f06c6079c3e0816b1f62009c3408403083d009e3e0816b06c60b6c3c78f4f067e079c7bc8d9109b600345fc80268f830b6c3c78f4f0c4e0d8c0f38e5515f2335c7a988e100da12146c7874b09c10cfe1b182db1f221f0c3e08c87067e))))) (q (q (q (ReplayFast.packedGroup 6 0x3ffc503422384460d3a20fc04b05361e4c0118daf09622df41b286270d020d1c5ff82c1024a107c38a45198a32162a79ec77d0ace313277cc1230bda16326d7c04b00463be43c989690c4e3cf433d866d0d0233746d78f8f0fd93ec67208c4c9f1f1e4c6084f7f8e9a29826d7ccdd1c8e1e4c4b487d10b2238bc1d08f851ef639641c68daf0e9a28ca7bdcf85004e3e7c3d7874d12262f7c7d94e59940a1d3450a472385360d743918e589c5f1e4c717806d1ed73a2c7b9871c9e7b012c795c79312d23c7a77cc29b0f2612941b28627068e2ffc3f481250e2a086c10c8f7c92ff01cc4bf40538e8a014a708c309156536960ef82de843f3d7415d404b843e1e1402586810c4e363c5be8f7900b2014c3b68e649b3f009c6408913123220245db8a9913e628ec6ea8a0c976f222c5ef8f891e562ef45db8d9f1e1e29d26cfcbdf1116367c43181c5082a27b26a8ca2f153e2ab44fe8a4519ea285a600cf7718f5144e8128ab287cb28f45078a9719ea27d21dcc78f1ee624bc6004309945e2a7c55689fd148a36f450b421f80961a04336867b0c4e0ee40118d8f16fa087c6a887410e8a01643408f7916fa1a0c336867b0c4e19546d2831705760afc18487770fca3e1481283e50a2617245b38faf122624545ef8c371c6e0e4478845139f1e14921f2c7e51f0a409402283e5015602442c685c916ce3ebc2898915072230dc7884309862e408c1848e869b4b3d7479e4d5180b21a047bc8b7d0c4e35443408f7900a6189c18b8fdd057d0f9618b83e51c823fa4082430996be0c240568f7f0fca17247c28f291a1a3c9c78988a50ddd354602c8f5d00a63f7416043b98096354433683b89aa31f1c02543b980961f4c1dc4513943628942898a2890c729447b489e88773012c3c587510e8e1a0c33d83b88d4b1e2c2bf87c51fe21c3c352829504a1144e50f89c913fe144c51343b9867e30a414e88630772005445b88c310ce36f44594d0d9a1a29247b58a5a99933fcc54e42d185820aec18e80aa80a7164c4208c4e80971954313804b1c223c7c5be84530cde1a1433e805305a22aa45588a9b0dce27e451585b309621fbc7a38a13038a354456a42d18b6616e44a8878509620de43f78f4705a2079c7bd82bb05d20c54055808f0a4617cc2fb857f00123dcc6d285c91df22d9c4898bdf0e9633247c44da59f621daa168cf47156e3d4c3a58a6b14c229944f58da51409014e0258f1f16fa19f4342866f087616cc31383fb0caa1f341688ab700a6262c4dd8a2b15362aa44fc8a91148229dc8008bfb1425400614081c505d60e04616885d10be216c5ae88cd103a21d40fb838b1b4e00a4591863d101b2034375881e80a71f344a8859719063d4c802837917f6014c04e9000a00b3924186500191ee23d45a08adf0a0e29847fdc9eb185a2812029c05305813f665488a55156220a453b901316fe2c845cc4f7b83ce3e027b3c6e71849320e3a58a32986b30b4800885c985b07146164997953a29e45558a93186a295a495c29f1159014e14e829f00a50f064958896861b1d2c4f5404ba00a3c7c3c287a9009619ac4cb804b200a0c3478f87850f52401c01187df0ce219ac1a88627078228ac5518ab1155227e452086e105020e1c6128919101237541e58a1305d21d8414c82e11ef60b7c0e78ff687833d4c79c874b14c628cc53289eb070e1b8468f8d091849012e802830d1e3e1e143d49007004619547b38ffb15222ac45518a9b0de22954515878507f619547bc840914ce01642a1804b0cfe1f744fc8a4120323094489859310822f7c8058d19010a284a025ca9b0de2295451583510caa1a3455484eb009629dc2c9858b1082042459785c90be6402c1e08fd91792320c5094ffb95621e143ef90191ef216427b3d005061a3c7c3c287a91ece401c32a89970cfe1f7479c874b143a291c4f58a5f14660e1c17c854f185e3efa32eca351476197451845198a321d1a7b3d0051e3e1e143d490070fb61f7c34686271ef216447b3874b143a3fd47cf4f679fba3ee22c8c5e70b150c3678f87850f52401c01190090cd619c418689f915520dcc3c287a906a229041408a2b1ef216443568a130416256a186d0090ce219ac8028f1f0f0a1ea480380230caa0c344cbc3730fdd0c363c287a906a21f7c1864339870e347a186c9971ef2102419c85911ff61a9c02c84ab001e17b436e830d0a5a3ce4813874b1ece1daa813c8f512022ccc4048c8113ca28a450c89ff071a347a804d0051e3e1e143d49007201219fc10f4d499b0a35243d650098f0a1ea4803868d201225da812cfad17c23f3266bca8b1446335c51c502385321d8c68ecd1d1d0d408680c8ab08cbb175432e4c338f62408461942dd81ca2bb416e50218de2405a80fc52509ae10da5ddc6b30e552d9e5b38bbb144d3f5604e82c0985f30bc4894fb594563f547da501d944e2edc512482d905a28ba80cca2b2032249280dca2d1446169c50e5019870e290280bca25070e28ea7f4c1691fd140561c68a18a0273c645584fe982c216325ddcbc914511fae5dd8c250fd6288a09bc137189d24be3c78489125d0a1e14382509b4b0bcc6d245918ec2265c3c78f7906723fec35682a303523fa40b485908ab71e3c244855aa023175450f4d499a9228fa806c29906020aea10fc78f1ef2102419c86a70d5a) (ReplayFast.packedGroup 6 0xd7e3aa8bdc86771cd43c9862701ee0cf425880231e3e25442dc85b30fde0d7c4d3845308ba100c19d85c3129a0866201879311e608624d3c7931ef2102427e8fcb07e6170c2ca84dd024600324a6c4dd0b0a0a1210ccf090246086403447358cf61e4c31380f7067a12c433e8f7908120fcc2ca813d0246017478f836b0e761cd42bf873c8df727ac0e28a048b071bec564433b8f263f2c10d8585091208646df833b06951606528854f151915fe10a8fc8850f00dc0198522850b165410c8dbf05523df207bc0f70d020a1c2fb85f30bea179c07b8755050a0cf42c1857f0b02172425885970046195420486270cda1a0c0068f6b129a25443ec8b031016260c4d38a03953e27f45538a45142e28bc7b48afd1859269e4c1902b1226245c42d8bdf118209047c48be9132b27ac5308a05038a3c8a4c1c9f7153228440e28f20929b1a0c33686550b8e051c0a487ff10160b0c18b8f3c8ab72a4c2758a56850f03dc14387c70ab51b0e50d8a23143a375c512455b867a12c407b82870fa2171c0a481470bf617e4142857f0b0217241fd86550c4e19b43408d8f001a40f419f8d0d132e0b0c18e841f8e9a3e4a143c33d083e16cc4a88287002625fc14280f70962189c33686831f6e156c11687d9052a3e422adc33d083e160c0118078850f0cf42c1858100460a1a20fc28501ee0cf42bf85810b9212c4011866d0d02156c4c1897f0d4e2edc2044287809608646df82a912f50a1633d80f68483286c4f48a4f140630b451840f7848217d4011833d1e3e254420f8f8d129a16cc2dc84b107e60044313840301ee0a1400182870fdd0a1613582671bed03de313868d0fde0a141ba825104ce3bdc1898c53015603dc1f443e78e962992120c94d067a3c7c2d989510482107c1f985c90b2e0fec313840307ce17e42fd800d0d861d6438986530f4e099c81b46c3956e1b0c5488a6714ee2a6c5548dd714a91b0e3a58a6514c6291c52f8a5b0d8629821f3c33d1e3e16cc4a687ef0482253419e8f1f0b6625fc7b680230962107c00983f308062654116862712a216041ba8251051a0f9c34682bb08421d0c778499592a2160c2c08994929b09046428023067a16042c18f1f12a2107c6088f8d1606094c11785b30b92165c32a84030cd61f746cf8955131626ec5488a6715622a6c52a8a411866150c40289171182269c709894d0c1d367e3358f1f0fba19fc20f84030482008c19e85810b0625446088f8d160616cc2e486551b3e30cc489874b170227ac5238a5f1466153c7244d9f990a3ce2581c36b16053046642833d1e3e16cc4a88241083e160c2c08023182132163e48f1e99070a641ea4c11956e172432a84030cfe19ac3ee89951f4223d48109005190526561b58bfe8ab7185c19e44f78ec6202a120c41f00260cf42bf85810b92165c0118ac915ca156c81e86dd19923e3400685fb02be13dc6a58241047a25dc497cab70caa100c3f783e905d23cec3d68913122e2e04460876b190a183455484eb14a913de10d89511e3d08661538219069d0cf6011841f0022004c1fa8f2b125e0cf44ca858b0b1a3c143a287410f1619ec27b83f307ea00441fd86550c4e100c3368683080a3e147b08fe7022e3fa41688b4516be0d447948d0d1b3e3e1a27bc58b0e8a3c142c68e211bb6117425584f700e2189c7b0433d8f0a1ea42c9884118620cf47034995883e0fd44978f2b182226542fd900f0022381c1fa86270ef23eaa4cacc11207e172420f83f5125e3cac011904100e601bc4ca860507ea195431384030cda1a0c2028db31e7a0c148114f3d9f0a2d9c4898bdf1c6e304c7d74db3862e0dbc7d54995a0820fd400980110c4e100c34180450bce172432a866d1c1e01bc804891317be3ecc3f28e39132a1d143a08f3d1b6606e480e83871f453cf679e87790c3a3ec24cac5c30b26265402b822b052e09cc62881e4a08317246648f6d176e3e362f985f700192ede00986830cda078c5db8e718eae39c27b6c4db0e3533262f485ed001930463c98f2b1822332271ccf8d1479332671c841f07ea1e4c420903f125e3cac66480730c0a340e3aa87fe99930fd43c988410b92003426d85f30d060e845dbc3f300263db47c290091226245c460865517be3e241fd84031a1a2edc54c8d0314c233245f44e39883e0fd449780231e5640fc34183f50f2621042f4800d0fa2164c08e80130cda10141d085c303ca017410a8273048e38e281ac7530ffd0d7e1af903500b940fe33d8f2a925f1e3c497503d8f1e3dca7f3c36f1ec20b0415d8117062a02aa7b0ce071fcd3cae20f83f500223cac78f87850b2621047b0503b948e153c52f4fa1966622846198a5914f62a7c7d08b98974f28145d389ce986730cc3d65039882a14c4623503784c20942815c7b120562f247425035842a0a1a819ca13071a2902818c549149940be45e860ea05b0bbc17989e6a05728f45b08a0e925f21044978f730019383e7d08e0e987330e43d65029952e2a9c5288a73151a009c813cce70981397e670897a993b0a9c64e433b85520cec0358e5e84470a9c1115009804e1eb20e9c75d03a5401e507838d147932b6154874695af2f243708cac878f2a7c4fe8a5914f6285c52283c713c1265e4cb8ad71f653ea6035806d00d23ea2742ce851421400651d838d14193fce7898a789b5f)) (q (ReplayFast.packedGroup 6 0x16dc25b82e905ee05bc240863113ba1fbc0d782b90aca040406288ac86730cec78f8219171e0ce40da900d06f62d6c3184b8f85320bfc1b982bb0c4a2b860db89510f510ce619d82991e3e1954570891312322e0440483390dae1894042814505d20c0c2a0876a867307341b68f1f11b60d443a589eb14ca287419c8a3295c30db40e680270e9628746128a328d3723dc47e88d5186e1a5c5508a8d1a2e1ca219dc1cd004e0db478f82190caa0cec5548a2b1f6a2a8c50983910d0a2b5452a89251222235457086b116b631fc34b85b909d611c4220c59115210cee0e6802706da3c7c10c86550d361a1457086b116b61b5c2dc833b1f321f7c09c858f0b922d9c1f38915186e1d2c4d387288677009c19d891317be1d2c5308a65143a291c5028a331fea18ec63f82ef0882240a570c1b50c61236e7e887a88d370734013836d0caa1d2c50e8a0513d6298434d884797c22faa39dc2e9196233aa34dc02715aa3714502458194522b54508433b99020cea1b6c1cd1e3e2e3c35886c716b61b5c3128027023a16e41b6829b1c6601e4660834d06fe0f6c7ac820b0fde1cec00585e90b1a11c42c08a9b15462c7c32e869a8e7717b42c74581804e160448888d50d363d022c0c5812011197646b89148b0317245a641cd9e3e08643688b8f039a08d631881b7035e25446a58ff91add073678f87db0da22e3c3ee867d0cfe1954745874b14c2160474281cd0de2298a0e6c6550cfe19f43ee8ae1058a1f6c368871f0f2e0864727876b09ee18c40db89510f521cec00184951b5a11c40e689f505f228f20e6cc11122624445ef88d50c7a1a5c34e8235041e084435f88db108e073417c865d147130466198c2519ae175451a4ae193ca28646088e488b03388477a86f113ea283c51e8581205a30b4570876a9deb32044898bdf0df618f2745cf1f0da22e3c3ee867d0cfe195454d8a2b13f229045519019070e2c7c489885b185a13dc5094e8589ee20a2727c8f5166630946198a390baa13dc51a4e219c6e2f8419d4e0589162bcc72a8ddb8b2a04f46e54db397d627e26cfc6250d9205126a9c6250d92372c1b78cb181520b0a22bc52b08ae14924abc19f12ad314e53b853114cd304647e88cd1436289451386f1098213dc50f42198c4608625fcc7b10f5a3a143739000976f009c3d74ba584860d1a56cd03315610cf619e8ad8971f3c7c0118af90c612c0e1548e4e95f325a40db895095e7122c1fc8e8b09b23daa497c58f0b160474240805c90572a945ec8aaa8293049457c8dbf0692165439a8149094e171a3bec3151de9138600484e08dff1bfc1108c868e7b3d3c65847358b623f12391c9670a5515fe24486fd1d150f560db8630867b121c036423d890e0032116c05b171d03de81d85452061012e7dd83d4804b2ffc1a68269044d008e10c866d009603dc011878b04321d6478f87cd067a1e9c4a886210f8a3fc4388802518c6189c337867116fa0a540098e0502b30034091859480970cf478f85b3043215fc02583f30b721e1407b83f50b2a2cbc0088127045a2adc0ac806f00e2004c4a884b10b2e008c32a86270cd6108400187ef1fce1d0c77886dd0e362b9411e83e9125e0ba4809876b1e763d4c47a8b330e962b54502457f867a3c7c2d985b9043212c4313866b0cde10243f780110e450dd652c8a951be22ab2116c75f168908661ba857f0f8e0cf42bf8219009603dc1ba85b907ea1e142ca84b10cf61f643418011024e01bc14a801300e225443138f6b045a3e42352c7550a5515fe1ba821900960fd407b833d096215fc3c587d117f115fe1ba833d096219ec10c804b08060fcc31380f70afe1a943a28fbb0b8e1f947ce8f851eee1d34519838714391a9619e84b101ee189c10c804b07ea0fcc20183750cf615fc3418013002219542ca813d165e049c02e85c700e201bc7b581e3045a1f9414a825106a22c646a890251ef61d346098a1c8aff1d545ee85210b8e1df40a3814905850dd610c804b08060fcc1fa83eb002203dc19e859700460fec32a8f1f0f0a16e42d985950212049c038806f06ea378c3e68ab70f9215fc3e286dd0e323c6c572820b067e1a944aa89bb1536299c52a8a7714262a445d2841509d6375c6a985d316011a967a9874b14c2296c5238ff5098220ac19a457f86ea1d0c10c804b08060cf478f85b900221f2434686270f4e3c5a1bac2190096004419e8f1f0b720fd407b87850b2a049c03780710b66254420180130c4e12c41ba87ef067a3c7c10c804b0c4e004c1fa8951002216e407b87850b2a049c03789af0c4e08b425880030e7913f600183d486eb1e143ee83750d1a3dac1468e0488bb304c416433b944e28bc5128a19174627fa142c9ed14e22fac503421981ee0cf425887930676086434087d11ef21f1c5fc421986761cd43c98627067a008c78f89510f9a0dac27e86850432330c7e587430d490866011833d1e3e25443c980f7050a161419d84fd08063c7c39a879301ee008c2ca812504321d0c15387c500da01ac38c421988ba114c19e895106d61e4c07b84b100462bcc1a384dd042a086227ecf1f067a254419d85b30e6a1e4c07b84b100463de420484fd07e61654091829b06d62bcc2bf8346934f297c2758a4686771e4c31380f7067a12c419d86811b1e3de40088595027a25361b2829b05a1) (q (ReplayFast.packedGroup 6 0x20a63aa85591712201e290896703fd1f9e53186f114d508d642d8bdf04691cee5168a5713f6290c7d88a14846b130412041ff8b1637342ca40f386ae2f2c647879a812b025407987e714cd03ce04a823515463eac55481cd0caa1f2c3e68a9114821cec0f5868514aa07fc7f38a6708ae37ac38c89b904d6099407989510f4e1e8c0d9825088af150c2758a9b0dbe26ec4c5895514ee130420a88cf17be311c40388c111ce175c2e9844b0e5e139c11b8d9d04f635b430a41ff812a07347d582350f962a44554873b0d0a295427581eb0f9a290454d8aa30dbe28ac4dd89550f1619540ff845714ee20a426084151192233c5ef883d100e2304473844b0e52139c11b8d9d0d6218542cb858f0f5204241a88fa48e7702540e68fab046a19543c589f90f9a29045158aa315520cfc34d4723860638d234dca9b14263d9c57e8f6883ff29041bf83810fe21d74509410391a6238a07aca251452289c36f8136812b3c7c0e68fab046a1f2c3e6878b0caa040c36e8fe701ea1a345e08b4d0b161ed423884d5012a2adc0ff87a9130e1ac45ad862505321cec7a9876b11ee23d446a8adf0d2e283a0ffd00b0e8d02563c5858b169a381c04a8299130d04de51489e51796286207ac1cd0f163c7c7d582350f9608640818fe70dba1f3432a868501ee26dc5a6858b0f7a1ed40848abd08e2135438c89b904ca03cc2b58add036a03d480581370c623cac3588ea90d361daa07ac0f7202239fc754876b11fa233479e874b1fe903ce34281cd0f16162c4b38b4d0e463e2c597857101ea03cc09d81ff13b318943d449b7936e3c7a1dbc4d5091d040e78f81cd1f5608d43e682190f16115c5e08b4d0b16040c4ec83b70e861ee44c387a502760de40018631052e380c23e81af03ca08ac1398ee4930f1ea45ad8625130d0ede3c58b4d0f962ae43e686550f8a0dfc62c83b70e8e0a7414f900b189e01ac3d483eb0c4a1cec3b588fd11ea233456f8f53141e2c6c7c1ca991dfb28fc5088c2d13ed2c6e58d8f82941f2a5c51e8a0f185a27d264ac0131f8208f24eccf1f17822d340e68fab046a1f2c3c5858b0f9a1d747fc900f047a1d1c627836300b2123a081c1cd0f162f042c584711e3e2d347d582350f96115c3e68219192a06d408187f10e8618c45ad87a5130f04e416041038d0a086432a8fab039a1f3455c81090ad606d477e837f18b20edc55e9011053a0a7c805863100d6040c35883eb1d521dac47e88f511fe233456f88371e7a00644c389d9141d261e47a8adf11fa233434d9003130e3e0e3a58f8293b329cc57b89d8a02339fc1608ea906a21dac47b88fd107a23341988f3c9f732a340bd89d89e7b28945148a1b144e0e6c50f4c958f9a1f2c7fc8abd036a3ee25e0cf1f04320f564a886d907a9115e0e687cd0f161d6c64a8f3d08ae2d342c58abd0e4640445978c55129204ec04a87a912ce18947c580f50585115e0e68f3d0eb632543e685b70b7226dc3468457202231545e050118eb632543c582d785ae1d1a4dbc7a312a208640d98630812b1d6c22b8b2f012a016471d8423091d261e4db8987153228fc50886f31a65400e53886df14e93e0e5308a5b200629844ba89a514b630745024c5580e23e0a5e0c78b0eb6115c5e0855f18aa0352807c75d07661fc2801c41d17b13cf63ad8f3d19293fe63ae83b50fe1049e0388011090e049c2ca42359e3e1b1c0e6878b043208d2125c24b027601727f5c9510f4e06c48064b3b8606035a1f2cb3b07c93fa626c84d507f201b27f3c07100de1c626f5c78b09b237aa7e8c09518aa1654253858e9f9339541168dda9f8b08fc5724ddb891639546ed8c0c9f7b11c459a4f919f22321a7dacfeb200601aa77fc4851dfd2f063c584571f162cbc2118bc0851b0a341f44f679ece2a6a7d8c41518693ebe3c583b11a4601a27d5cc8503993e8e25385949f431bec1648a049f3b3d3c3548f9192c218c27c6c15102f93d9e6168a129ec31d6c64a4b938eba2e4a7acca25143e2e6450d4f3d8bea1e2c0b381630b2a1c8e3ad84570e450a9e1d782a700d53cee56f82ce9e471d0c15e410386323c8c0814f2b8632041c791c1fd05853c860a28f09858202a41934ef587623d5c006800911c13b76489885b135121ee43d8b1e9da71f7c5204553897a22522a6c5530a9a297a703c58f08ae02547034cd7a022335a75dc37f13313a2e26f872e9d0b0dbc1f441419556290c7b38a2c827f04fc0a082bc992f1d0c64b81e68e6f1cdc3d44e4f84d20d22710c4710b19371662d82ce868f08541a34db5801a36d246dc8db08bd36b672388e0991701b42474c0d8f1e004c7694149855205246068008981f0a6c607805c854f0a9c6454d238552052237bc6f7083a18ea1d4c3ab0752138203ec29b06ca304203dc07b00fa0f42675c0091a4530463c78349068e047410d805c971f1e3c4a88eae91b7121425b48ad9dba273c2aa8a4689032ccc804436d80b63aea19dceab1eba40320e6cfbd039a3cea19cc33b1159073610c8f1f06721b1c31881cd06da12041b988ad836e25446b744818d8e236c19dc24b0d8e06bc00184851a950ce678f833b171e0ce41b68a2b039a0cec013865514820e1c6128915123230dc40484810d0a13dc492448194822aa478f82190caa1a344fc82810e561cbc35884df11b60d4400183cb079e) (ReplayFast.packedGroup 6 0x244c52b885b157e143420d841d0042285439c87ec8043171c549873b153a29e45598a43145a3cc46c28913157e037c0568a690a5e3ddc5a98a57012a1d5c182829900ce2d7c58c84991d12008239cc9bf131e256402a8c2d183a277c4fd82e9036a01041048739111d1cee2e38a9d14f202543c587cf1e56265c5fd873a932f2a745558a570cb22a4c2758a6914f214bc04a81b51bb62a947d989970dbe2f7c1fd88e70c661ac43944fa5838a3e4642e8b5d03e53cae5558751152629a453c852f148628b45fd8a151e56204e1c0817b01720bb45d9885f10b620dc43a80ef1d4a0f4401c89fb04ea204a795cee513bd171e7bf8f2b0b8e1fb255ec7431d11171e79585c71a1a02547be8f911446287c51785d5157a2c847ac4f918b8e3cac3a68f879a1a297c52d8a3314d6291c1c38b529efb1e3c3608f7b8c5618b47bc8f3c9e571d343c585c7067e3caa7aac1af16213cae3c580951e561f3c6738ddb836a36ec58886cb1bb53cf67b989610d593cae16c87cf14c9171e04a85c70e9a287452f8a5b146629ac1c38b7f1226216c7958569063a1dfc3a187571d123fea795ca5f143a34540c283051e4b0a647444ee5863a36522e3cf8717f6171a763cced0c29313e62a87c48b8f1d443e7874d1d510b6e3c58973012a0b6c2e3824b053e313c02c8057027a1b6c763858a8b8f163c2ca822d094e171c72986db028e0af414f8ec79efa18aa16dc78b1fce1f140b182db0b1e165411684a70db618aa762c15d03193aa66478d151cff0c946ca4d159fea281451989cf05da34526b1cfc90f81345652f8a5b146628144e78d6319af2e0c5d94c59863a1dfa5d9c2ed176522063e88a6a861328cc7fa8309140913962ae89490a490afe4408a1c849712fc15e82bf1eba092a25fc091027202aa1cac9fd1a02278a12bc17b182621d445e89131b420f4425f8615072a32041a9835504ae1394410488194d229ac7fa89eb139e28cc7d08b8311010c261768d62830b29a453589eb14b6273c62c8a32812b02540c287c706110ede00883b70b290c2604a81850fae06143c280950d020c2413140d181a238d2320cc23082a175463d83871471098e34087d90cf61a0c10c865518a21db47038641140608d480089f3151628ec68a828104c508d60139029046a244c8158c8119ad381e3638af298a31e1462848db8f0a236a702c0271c092a3e3eb8a8e9c070bac5f24dbd8e9a2a720c2c1851b3b3dfc54e45e586fe17926adc7550b1e162c4b38b2a98fb09b40f443e595561b9c55943098eaa367211acbdf046a0a1210fc0270dbe2a9a0c2c09518fa0864340868306120f945168aab14d2295c0c28d5b14f23ecc2988415119e207428880ad043e1f4c39d4d9f827a313a10fc751060a0a643e98e35035e18c410f8144830b1a0c4fd868114ae1d4410c86550fa6290c1408bfb142a071461682eb10ba30dc5ae81f303ee069c01d863113be1ac46e58bb90309356e3c580950ea2367216cca6305b2291a1f2c30918fa0f9404a86830fa61d346734d2993e2282c6de8a3899cf323c50e43e597f60c2216cca5f05b2296a184c0950d06195418483e5156640941f28ab318fa2aac37380950d0627ec3408a5714d2367c3aa8655060a0a646948ab913be12640db803b0a9638d40688d5b152613ac70143e59b3e0c2404a86830d0231f432a8ce701eb3e143aa80271c0e1f945ee840b1c0a0f943598bd9119a2f7c48a88e7190203d21f2c3e5144d381e0138e051c0e3e1c35980270e9a28144d38c7e9c0f1d345314e05954227dc5088f550b01339e04a8d9f0eaa1a0c3408c7d060a0a646948ab9093206dc71a80d11ab6339c7c24d5b9a520a6418287550fca15646938ec71d8a0af2673c0950d02339c32a8c7d012a1a0434183091b3e009c6b682c50a121d3452f89eb1ab6269c01d85511c07371c20587550eee14826e3cdc70c75367e18480950d061a0463e86551b3e2aac5348a7914ae2acc5528fb31e5214c420a88cf103a144405687730fca1cea6cfc309012a1a0463e86551f0a32cc3a68f7b143a0e1c6d54cb39f0a19048148cb319cf1d345234cb38d66009c3a68a5f1966296a3b9cb1916be06e41bf8db115cd19066868a751e5a3c92184c0950d061a0410c8c7d0caa1f0c352877306122bcc5558a7914ae27ec5598a151b961b9c20a81c51fa619045e08ce713be06160c28a928d4b1e3c3aa88071c0a1f043a385611de60ddc3524309812a31f43e186830d0208643b98af30d96372c18487351caa061470183c71d6a0c5c6cf4d8b853a12620c2c31d0ace02a40c28efa861331f404a82190ee62bcc3128dcb0d921f0c34186810caa380c5568a7b14b227f454a8a17061213ac18b836f1b160b0c05489e09c0702543e186810eeb1d344db8f9e8ee702543e1878f0d061a0402282190e861dd43b98e0506da367c31881af1a9612242428e0300ba01bc035813f014e046c72080d901352bce3c7863115e606dc0d78d4b0912380c614806a9c071c747c84dcd97be130452d4dc59a1a28a453a8a5314222a3c1c88b5295731d541828ab89b3b1ddc4034d6d8e9a2992647ca6513d628146de8a3298fb19ec04a4c598baa3d6a5e0cc7d01720bc46e288aa8a7f14c429f89ce96370a641d18fe0900f201c2924abd9fc61bc43f54ab99a523a1a4dbcfdf1439)))) (q (q (ReplayFast.packedGroup 6 0x2b1e3c88c9c84471e441114ab985fe3d92513c4d71ebd0e963b183a492d31d845634829853a3b0a3fdc78712d11bd61fa8e0a8037093c00d41c795d21fd456581c70fe51bae363862c8aff175c0ba860e838f1bac0e3863c89cb1bd40e5863c887f175464f43758d8215fa07ac6c71ef5008607a80210517025413dc7850d8e0ce431640f5812a09ec07a8235863a144a07ac02118a203d413d882900421f5c3ec828b012a0dd40138235144a252c4c089b114c22a2c51d8a711532405c7978a97141a320429789131222245c55f883d1182355c2868e151c2602fc05e8b4d02120cc419a8353041e08441f1c817087e105c3fd42358516025401080f50fb21f5c13d8375004e0c7441484e5046a36543a18e891572288c50f89ff144e27942ea81c507c52ae664089131222216c46a8ab8846b025401080f505161f643eb827b06ea20a455e81b51e5608d255ec7850b163de43174ab9863a1e146ca87430b163a242388a0f166a264e3588c8d08bd1dd642d831d146628144cb8c2d148e27ac55e8d9489cb0c7451485811b8a244c2b4885b0efe2af477e4375863a29ec54f8a2f154e291454a8e99155a285c36f84e511ce19040da877514b2196420a84eb06ea32446e34775863a1dd2320ca9f1406196c4fe44e5863a216c5ef8c2d134227f43ba8a5884f720a4010878504f61d545a6880b09c909ee0108c5100421f5c14580f504f62f74517427b81ea20a401087d70fb20a2c22e827b1ea2244c48c8abf101225743208a3514de274455c8ea506a227b40da831b1325190607a828b00421f5c3ec845d04f63d444898abf12ba216c474891910123c5441480950c821f5c3ec8a011416271c75285d513c632a47ff4641957e216c3eb87d919fe275c3208cc699ff2ecc05c8d571471331e3ec89cb139a30b44e28ca9836a0c6c4c98c798f4a331c0014993858612fc5a6495d9e2a29d44ed8f2d19fd09ee78a8a7b14d625744c989e1148a2a545568a17014305ec5d982ed10be216c41b881d118221d40758bcf079a0f4428180a10bae0d4c13d8ec689cb1d542728d5a97bb3c545118a1f145227244ff8a270baa329c6444ab9946a29bc50389d105da3682474ca5b1466273c5d98a04905300843d18951012a1a960db862c8bff157459e45138eaa15843bf43e38cb6200a16dcaad1c0a2a62145c7d5004103d63e38020812f32a452d4021812a00843aa809717ba15643e887e508161dfc29287e105d202b4182831b01ea1e3c145882881eb384401380f51902244c42d8d011cb103d65128a19145227fc4f2838d038a196c63c409781ea0c5c07a80210eaa1dec04b87ed0f16201c145cc970e8d025e07a877b1c560c140108755012a1f3c04b82db145a290c5598fcd17c60a2a16dc0f50f9e0c6c18e830505d20afc7bf40978f1e3f2404b42bf8e9a0a1e15f8a5e833b295c289866113f5025e292878f0d821d1c3168097033a0a1a07ac0210eaa025464d8bf30ac200fc60e82db11d21f8c2ff8f8501ea2a745558a57154a1964352829907c61dcc55c80d10a3a00cc0db8fab194318ac65083f88d4b358c28940f59efe17fc07a874d14bd17fe010875511d21f8c16d8bf30f1e37347e48d5b16fa1a9207ac2db00421d5404a88e90fc6307464d856117e600fc2968f85004e03d414c83e31c6a3cac068851d006635b43a685fe9f573de4202836f00ba0af409c81470b1917fe4e78a4714c627ac4d386b318d2239c472888b11aa17fc6a043e3836a40341f1820881eb1f8c64d856117e600fc6b180f51e573cac330865913ed3cae529865b13d1358e60e81b50412081414481e891d30b6c0108755012a326c2b08bf3007e14b43f68f7d1ac628b454e8a9314862acc4ef8a571ee205ec612891310b60a2c14c8e89157223a44fd428b953a0a2c6edca15185a27ea6b1c09500422fcc16d87ed1efa326c2b0803f19a71d3443d4b47941630b44f848e9834e198417b803b009921ee50e8a6114be28cc4e78a6b14c61f9c1ab8387184a05ec43d891905ee20244f583cf06ef06d447442db8042025464d85610eaa1e2c3e987cf05b637346b18fc90e8e0ddc21bcef316590db621b8b2c804300843f2809500420c5c60e87d306da2d1c54e8a69152629e45558ab31e620f9429787ad1846244c52b8abf17be037c0568cd3142a1d5c14c8f2b16bd334e5348a930a5e2aac5e789df1b2a1d0c7448ddb13f52d1e04a802106da1d34033c3170fa630745308a5f14b629ac53285d50dce1eb44898abf17be265c5238cd31cb21d5c14c80671e2a143c0568b471e5738d472ec3d91c6306d48064cd399a636543a18e8913d6376e32d8bea99a7296c78a8cd29b9b1e3c4054c1d835e38c24cbc6e70cb237323bac1b51d1218bc2018eb48e7712c431543dd87ba081a1b6c7e300430254010836d145a2a7453c8a430fa22acc3f083e5184a244c42d8bdf0e7228543ab8305053212643bf824b0ac6187c2c7878f1f651ce65d98c2d13be27ec2b3831d0b8f2af459e436d804202543f085c70eae0c1414c84990efe092c2b1861f0b1a163c7bc878f06da328431545c780421f443f080950e9a3e143ba8a6119ce158c5b9831b15790a2e0da831b1c620824102828b03d112663ab85671cb9008604a85c7145a2a745348a9314f2290c297873b15663cc47bb8d8516a6) (ReplayFast.packedGroup 6 0x3a24201892a87c71f3478f4067807a28ac0338a411562073454d8a67070e3f643a68aaf0fde0cee36887850c5a378c5704055870e299c54d89bb12aa284c7b3805517b627e44ee82e9008207a60da8c1d03d10286363833904f608643184067807a299c55b8067155e1f245208bfb0141098e4a8858e81432a445548a7714562a6c4c589bb1426028432a8095043217245948253067627e43428a5519be0f5422b8aa30d8e236a050ca2b14260e0453b898b12aa09ec55183e313f2098c05089dc87c72a6c32d869a84c72a6c0f581b5063230740f4804114aa196422b41e98412081413081e8830b05ec1768bb310ae03aa033cf1d007b019c01e40df8bca1ec2033c06714c21f646de40678fb2019c051ce551439019e3ec87d30fc600842e4818500ce2a4c5598aab07ca1eb44898abf17be037c0568b5f163206e431e865b1cba27ea033c74d0fb2028c03341858fb21f4c3f180210b92061453c8a69152625644df8ab315560f9450a8fd30a5e1eb429b8d591226295c55f8bdf01be2f3c28680bf017a277c20d8acf189218f432d89fa830b3c4c3e987e30e9a1f6452f8a6b14ca2814033884d0d02244c4cb8a468147195434087c319663ca201ec0210b9200f44c08a8b14c2252c4d88a71144a28ec29780a3153206144bf8a9f18d61d341c38d85153a244c48b891910b62afc46088091aae143467b8e13015a2d7c50680bf017a204c4f982eb1d2a3754164835303820f8a0c2ca610e9a39a2051ca610faa36f201ec0210b9200f450f8a1d144606140518a2904c625fc5178c6b0dce2d7c0568d0b1aad098e50e87c71ca9061650f8a1d144614bc50c899d126200842e489ff014628a40c28a2f0dce0e343d98913157e2f7c6ab8bcf1eb214344e4841d0836312458089e50cb618f20c2c0a3145227fc50c8a1f004217243a881850f8e406a0c2ca23143a14bc3618c0b1dca2722051ca1d0faa395201ec0a304c600f40c2877598a21fb2131c0a3030a00f401085c90eea098c53d8a35140e2fe4489885b185a204c4f64263814600f401085c910a2098c54a8a39141627c41eb8e0284c7214401080a3030a00f43ba845d0b9214bc131827b10f619045fc85371ab2244c48b891910b62afc5ef88c1101209045078d570a1a26b405682c708362424465831d0ad23b9460e89e7014a02a44cf897a93cf3c8c080837b1b9d267e5ad8c989213279c6b68a00919725c45ed8f4a90f72ab477e8be317f121460518185007a1dd4409c31b004225fc13181b5183a07a41008293049236ea3bac1850fda00f63e3803c8b572f3c5eb8bb2807b00842fd85f90ea206142e4803d0e9a29e454989c3155614bc1d98add1ce22d7c4fd81b9015a196c28788a7119a2b9c6e68aa4807b1d3453c8a93137e263c52189c3155628542978253067627ec2d58fe514ae229c4558abf082a13ac32c888d18b622f4623844b0c262ecc374803d02ea21422d5ca9314f214bc555868b16e615a440989de8677196c1408c2d05d6217442f885b16ba233440e8875164624241c58850830b00843e787d512fe31ac0c28b5f015a1d3453c8a9315663ddc4cf80de830b17240c2833b18921d345598a43142a27ec1dd8be318590cee22e874d14f22a4c559853714ad061678a874d14f22acc5218a15183e277a051c0210b9228cc2d5897f14d6361448980a30faa29944cb8a4718d6098c0c28305053202047388b5f183a078c0da8e50830b216c3ba88e881471fb452f80210cf60cec7be86c106ea18ac3168dbb0c0a101c20181af036e06140b4815f00d2017418e85690146040219dc67b14d2297c46583050eae1dfc7c38d95030a21ec0da846106762e82465ca69146629ac2e48d851226216c68a8a05185a27ac6248f868b57385401085fb0bf2382c3a885c90f9e232c6e68a6514b6323c7548683036a343452389a71ffa18bc20a8659114e0fec2d548cb94ca28cc1ab875114be0b645318dfb1d521b7c1d98add1ce227ac68d81b90cb6232c43a4eaf8c3a3902751c6e70cb21302747c6c70dd625846434e698f8e2a7272ac74d1459382e004800d1c1531262b480410d161334302816902be312271ec009001a002c43e4e158f8e29a2705c00b11c1381636f8a62895f12bc27c4dfb81023aa212bc3c304ad05263c981489a4f1eac7a844fd853213f2068c00f01a12dee3b18d268aab15545bd4b258cd22c926f1c67d1bf524be3c9892e96570a7c5954d6d8cb63da2654c78b1ad9087e38f821e854b0a946544bc38ec22f0a5eec2a517b92f6e16580bf017a3c02484cbdb12112d4e3d5902a829304940a447eb8f561faa29bc53716a5375e3c78f6a9b8f0bac7344dc58a86375a6acc41d1ab1034615280d096370bfc58d404b8532012a012c29b00492dee3348b7a964b15545924da59b2a3bea67bc52f1c29330614d8cc086731e3c19c473d8f221cf20acc79302b12cae02c8cf68c8f1d5459545018c8e14020d6c013035936863c88eae9b2f004c6cb4bad8b322eb26b6c5f51bc526d619489b49ab714c45cc42a78e1e0a9a10fc635043d33fe3c88fca998f1d846d24c0f8f26303a19ec78b0679160e3c48582866f0cdc72a4cbf853a3a8a2fec75b0bf932a63ae8ee0993b14dc7474c638eb2318a648c7831c792f763b18cbe84b7077c12d445d86521172581c7931605)) (q (ReplayFast.packedGroup 6 0x52437fc75507af1e4c3ff43bb81a62bb21dcc5210a4a0ee42138bae85b70b6c523854713990b6e2a18551139d08ee37f8a5e826f24c43ba89e716e624c416d80430eea05244f380210bee17cc2e483bb1226245448b891910b62f7c61b88c11012247c62881370aba2fcc34082e90fda09ec11d8c13141e3e844848287081622cc5c3865b138a0f5c1cac54702f6184c39383d0850f11b423584ab09f108ee3738a1d1a8a288c50c8253047504de3ba89e7004217241dd891310b624c41208bf502920b6c48a8c37123220245ef875518a21b9c4b682e9191e0e5410c8b8b050e04dc3588af318d5323e4f3893105b600842e48775077624644048c510ef625b2635c74d204904de09b872909d634a454943958dce09045fa87550fda09ec7c48e37141e26045de89090502102c1ca4c51951628ec80b89f31d4a275a4b6c2db0292279c3ba8931004217241dd891310b6245461b8241122e23045ef86e712da1fb45c5c2190dce09045fa87551c0e1ddc7c48e37141e26045de89090502102c4b8839597160e524b6cbf5193614b43f6827b12da3e2448484eb0c2637cc0bd89c4923f3e0c51442db85b6247c0a442db92621dd44f382db16e7384455680a10c810b6e3ba89e7126200842e483bb1226216c1208915186e2f7c5fa804519be05242b082e50bee1d5418e87ed19361e1410c89731c0e0f5416d85c3004e3e2427587290e5e1ac413a87a908be0dec1bc84b7031632540838ff7020924c60a48755126215745b947b38596340480a43bb9dd60eec7f787b2864b0c9428949318eea24c4624c03f13c92a3651989cf05da28124f2c683063607a24b6ca8d147924c60a487550ac20e3e1928cda847724c44b689e51392196c1408bcb1d4a05ec2a385a90e5e08ec1c78cec987730ec58c4a1b943637cc4f24c438a362d0c61dc27916bd0916072824498230c442894bf59e562a644f98667149d169e4c18fad0b4e218a5d7c94916e316545d7858e951b2a347dc8d170c252bee1c688b293371ac43d28bf4916736c45de41b38b7225445be8b5b036618ca452cafb20022bec64f900690c72fa44318a4e8f8716e44a88b5b036618b21dcc5210a4a0fdc4a48594873f00cc01a82e2873b1e4c1dc899b0b250d2e1a58cfe82930e740a48a5b0fb21f0a1cec1490fc605243e98149062e1d9c01e829b06ba0af466e81b7035e1fe43ec8793073a009425f839f14c2297c5328a6313d60b64535865b0102175437d8802873f05243ec8767007a1fe466e81af036e0c5c14d835d057a0e743c98025024a12fc3a68a9d14d22a4c4ac8ab31e6226fc5558aa513f622cc2978c231ab2229432d83eb12562c04401439d86ba0a6c3c9847b1822017438a839f073a051c5b88ba193861d347054b718912164a452c8a5193d266e08e8dca8293052452d899b0f852c8e0da8f3293371d9c4cd803c86870d0c54f4afb804e1eca57cc3ab019a2d7a061c0a50186026a570c31b0d160912362c6d3191905263b3803d1f1e05221bac05900ae1b6a16cca6114ca0b6453441498ece00f44cd814915c219ec1ba86c4924f169c60546c585361e4c46386c5002606bc58980591f760d9c08e8c0f17fe08741df8071091e3d12362c8c70d8a22ba463c057036e2c4a457c3650f26017408e80248d8b1b4c31588af0da61b12457c4a5080a12c46d646ff8e9a2a4a362c62b094a10142588e47124d0dd63b383a700790d0e5228ab3155a2a9c50b89fd1f2a087c32d8d6d118e2f2a0a4c767007a266c14d879318762b8433d837510ae1b0437f862d035e06dc457807d06ca01741a183bf0d8a01a40538148915f101c24284050962391c46188af116e22a443e8867071a14da570c767007a279e4cd87ec93630c744ce447b8f261b242428f731bae0ee47db847b0b2a0494717499f8d060c6c744499d85360d9471982bd036e02a402e499b85361e4c1b487c70b0a31444cb87a30b6e16e44a88af905a238cc0928b030ef201e410a8fc70c65265e1b487930ff62d6c36b86d9023a303c03c8cc1043a2bec1df45858f261b1c57c8631004618b21a5c5850695260632c8df092f734340408f148c13165c1e583d106a218245b887a8929736fc11348db89d6236a150c75705420b7a495ca150102295a46dcdc30e5d232e52c8081142d21ee20d863a90af19ec6c0485190aa1ca2426c72b18860f4a409cdc310120f422d4c5a902ef05dc30742a98762204a153c2a7055204944cd48138246088c03785fb1f5e05662458158854f1e4c3878221054e122c35746c3875e3bd22e3c7e50b8e28743eb8e548bd70bac5b745c78fae36742f580210b921f846a48913157e2f7c2e38757060a019c36188131ab61f0a409c74d14ad1b0e52d8a651d46291a2e3c7e1004217242f58d491226216c2e386c30f871d3453c47398d0636ea361cd4912262afc42d8d5b0e9a39645218a570d021ce22e3ca6911d2339c18e85670d06171a2f5c0210bd63e12033c563173900f601e86c3156229dc54d8a6714562adc0338d59202607345488f1f0f0a1f741b9827b15522a8c8048c231226244452a885b157e2f7c46a8d570f860a6417f8ab9057606dc4a887a91fba1ac47de47c39536143420d89bb12aa284c1c88bcf1ada2c0416489dd13f20ba40208d628d87019c01e83e28d3706d4342862f183a) (q (ReplayFast.packedGroup 6 0x13441fb8b70868f0ebc1a342158f1608546f740eb82f60bb40754ad393ae271c7b489c482e705cc6764ad188aa080a24fc3b305cd126e24f849b0c19097e39f825f12c10aa615484e0929b1d744a64aa189ea1cfa170c30305c12a5e02280fc94a305d46e14a3d8eba35e2512c78b0f6e1ffa4ffc3191d1101de52a8a7715462a4455480771535040e0818728847b17d43ac878b00e610cc2e183a5047927d614e8e64860f0794486862b06ea0c1a4e5c623004527263ac878b00e2058c1da8b710b2a004c1fb8cb8937b1d643898e1c932b1e2c3ac87fe8d131d64344495f9526285453c89fb145a257c4ef498383fe123c5b88059165d25b62fc85fb1185257e66b8ea48b871c44627423d975608f42e18c8a929f3704143494d87661f124a5c5f90bf60032498c78b0ffd24be20a81c505e202e44af8c4491e70a7c58748f18e163872461c435044122a63a98ad29137075c18789bd16d521fe72c88e90e9a290c53c8bb313bd21f60f283f70441219e336807c8f27287c50e89ff127e27221cec39d1465049e2ca858b027a049a132c123076201bc3c9829b04c91db618e896287af0c6c1eb418b827e062a393c3af18c51bfe52f8d1b14c91a8e51889e91e9a2732344c711085e192a26dc50d140d135e26b84db0c950d3e2868a7484d7181476f822084cb252c1a7426184ca0984326426784ce09ac326445988b22992323cba714b516d63c981250b6a396a2e3ca69152614bc53c43238646258a2e1c4d509a22f0a2dacfa311e516c61108279161a19322d3c6970cba1eba2c4ca5b14be28cc5b48a04806b00d401b86508b0f10bc568451b801a002c01945139dbe191a23dc6510c9609bc38d44658e9a270a22cc6e114c50f766aa8a94869716dc74b89510b721e4c56d821b06950f5e3bf8459040d0e9e3c98747171e2c1436787a8868701f43c99034844319444dc864a83cb1354268864a8293193426c865080fb00843e881488043052403e85e7004101f60a485c702921f940a487e107ba0794110807d02921f5c23d837506860d9436d858704862c0a1a1c14900fa0e9c1ee81e504421f5c1a1819d0d020dfc2b184f1080e119420583d688f71a0428d43d7804e2edc4898bdf0e9a298437d86428443052423d83d70d961cd460782210d463be41df41e587ba0e9c3c9814900fa158c34087d70a26170c0ce851b0b1213c4203846f008607941a1458985360d945d286da8a3718b431581af036e101c45741e5804e1a043c981490ac626c418e805900b616c42788407183a0a5c183862b08ca07942c586b11956172466487ad04e6244448a820b11aa30dc2c4851b1efd162634c8aa08a371a6451e89f5083f196c5e5419d953a2acc5558a4313f62854552819d17c235b21eec14900fa158c44d43d78f263d3c7e183bf0e6a17b46d043a78536267a1ceca35140224fc4e54321838a0b763738b8480fb05243f0807c843b1e4c716858e842b396c10e8215125e01aa03ec1490b8e05243f2814900fa185c16e407d85ba17240a487d7074e1d0c3ab807d06420e740138bf9122624544cf8abf17be30dc5fa89831c720a141eb86b3179627cc4f58d5b13d10f5e5318a971ab629421ceca9f14b22ab432c8e0e80fb0e9c3ab874302920b742f6879308f60e742c4807d077e0d943ba43a782921f5c16e85c907ae0e9c620841f1ec50f5e0a482dd0bda159c1c78045074e0c7475742dd82921f9416e4307849a18ac254805c85bb0f5c3ab830702921f5c3c9851b05ba00440928d231cb616541df85b100e6123a16ec3d705ba004c0d7876d16210b761eb8757060e146c2d382dd07b9169e0a485b10b6a1cd42c3c1b712990b7678282dd125d0c8653c8a9d15662aac52b8a43154a0c8450a451b8f26052428983bf1e9e1b2c39a8da08a2711ec03e43dd90fe21f400a886711e2230c45488b70643105432c8afa860f05243c9812307ae163c2ca87351ef20b763b6824d8c5e0934315419d804e111a0acc06f00e205620a4c149033a17d4010c6ff00410866020840b050d067609b81490a2604dc3f18727033a052401085c9026e1d543ec82190b4e0c8466d85611891086609b81490e4e00842fb85f30eaa0c2c16e80d1163630ec28d851f10161dfc2c3821907f10b76185875519b61a0c2b0851b007e0c1c16e80e507b906760a48137033a144e18b8bf2833b04dc3f1878f02921d543a381370e4e00842fb85f3062e25cc14f851304322bcc6e5862506e20b0c0a38fdd091601ac0ce4513829204dc39380210fb21e3c3aa87470a260a7c4b983170be61dfc28b868900d6122c4a78dd7080a18a41b782c31ae63f72344c5f70be62e82289c3170eaa144c10c8d5315e5169e5fa8f852012244c48a891717be30dc4608f891f5a3c442d38994857f12d436d4033806e00cc295419d801a1ddc72f41378e4e00842e4813702921f544b686890cf624c411a819d151628ec54f89f313ae28947ad8a9c833b067417482bf1566279c5f1898c833b010c33d8bf319a606725a3ca23168e28e24f3ca2d1bb6290a498c78f0eaa19ec3608f7d0e8e18b42ae82ab17391a264b6813702921d543448b3d12620c6c2ae803f03d125b609b81490e4e00842fb85f312da0a6418287550cf6307464d851b1c6925b63aa868918862cf2498c68906491dd6727834c8e4f) (ReplayFast.packedGroup 6 0xe040dc81e103420664164885910b62d0443a83cb1d4a18241a889dd0582027405484a30a0d17e61408381020607640a686dd0dca1b8c1d98823159606e40f08811108a0b240c8885d10b630dc5ae887507963a9409985fb06a613a435a801d0e6207c43338028883b1d2c20e427d8d6e09f439544a396b6353221bc6710f8636ec21b858e883b1e2c4ca80530eb2170c55b81031c1628745198ff5140a0bbc20e876b0caa19944f58c270f8636ec486858d086f045c5ad441d94660bbc50e87c911fa23d44808c3715be202416481b914660bbc0a68a5f12ea24f43ac878b0e8e25cc14f88e107661b741f189eb0502347c0e08db9026625b21f1c67111d6309a1d9c7590206014c3f88ee913910ebe0bd89cc86db370c1e84217800a0aec04e8319042b03ac4e741d981fe1382081c053020601f40ec866d16d10766081805303b201f43c5806f0e260d0c3a88c6304da17e403989830a4a1ddc2d841d980e6040c03e871300a61e2c631826d0ea201bc1a1886683a71d3452141039e3e085c10a80530f92074c53b892300de01cc3c58103129a0ecc3878713137202545ee8bab03b2128c48683f7165a1484065857108d22b74021410383a6085c53b878b02061c3c7b086c71e9d040e10b821500a61f2455481d314ee248c548806f00e61e2c1f18103075e10da081ca9b012a2a8c039878b14aa1964275810313060db2081c6df00de01cc0088bab08e2243431586b102062cd21f1c06f0f16318c389826d0ca617e477943af80220eba10bc2171e3d0766039878b13060764035421787c6014c3e4841d0e4e025410b48db92a2117a393c78b00a61f2420e870f18c609a43638c86883b1074393878b09ed1c9e1f38f4100a601cc1f1841d12661c9c3e6874b11b5252e5118a0b070228e246dca61143a28cc7fa8ac1140a0bbc46d876a92671d6c3c5852d01ee3e2c29284231305236e47e88f5119a2b7c5ec82cb081639da393c41d0eb60f8c037807300a61e2c631871304da17e421bc983086d10760e9889887c7085478f43af884638ea0e9c1d31e3d0d1e2eb893284c70bbc56141d383a6142439382150e9600f210bc06f00e61e2c38786c71c86085c6068fb504c50ab614c82df16760b9a129c4e711b5074e12987c9042a28743938053012a297c0e985d314c225d44d2893d14ce142455b8ac114ca09ec53182ad0dbe0ecc1538a04855b29945338ac1143a014c5308975134a24f42848ab700de01cc3c58a630dbe0a9c502875d129a0a644dc82e705be0c0c7e880d6854f0bbc3b588fd11ea233456f887b1a650856029878b05360da410a834712a1074e0e982538f9a28ca0e9c1d30e4e29845338509156e094c029878b07861f245608a6513661d744a683b30dba1c3c5318c4715ba107420d82ad2009074e0e983e31465074e3938a610a122adc53383af0f922b0453282a714c61b7c623841b083a01bc039878b07860ab414d836917fe1dac80281d315751c9e284806f00e6014c3c5875918c61c9c389826d10cf17e474e45fb80f6370c5748353079517e600886530b8f0fdc5d540538bf217ec029894b0012002c01b85c700fa1d442fac66d0441171e0298b290bf617e407fc74b1c15014e2fa805301fe1f1c512895f10ce1d342e3495f80fa1d443878b8a90cf28943a6805301fe01f43a889e30f8e1f4c3e7870f054e17d42e48aab14f2290c5168a1513f60e04175828112be219c205850d1156316c40482c905960f440dc80ad02de19343b6831d0eee3af2433c75100fa17ec2fc88670441289602980ff00fa1d443878a251717077c61e4a2581fe01f402987d314661e2c3a887cf14ca278c4f58281054e28743e38a6906ae1c3c2fc85f5140a127c4ad820b0d5e122c67e8ee50869278e33c88f081ff0f8c07f8f1e9367296c56081c9143903fe3e48053054e17d407f803d0e9626ca4dec6c70dd6272c31849b380a60a9c2fa80ff007a2adc5308ac10b92094c2fa8a5b054e28745fd81c99466269449e8a051fea0bbc3b588f515be228416482cb039202f405f89b30a1903fe64280fe92db0d4c676405380a61f4c1f1805380a61f3c6428052893f28741bacd1514d109364e285ab13c5014e24f807d0e261d441a185fb0bf217d43c5866d171633f44b68f7510fa18ac12687c7161e0dd415f8052893f03fc2fa849f144a00f224fc5f5093e22663a58a5a893f03fc24f87b78e962b0224fcf4107ce1d2c2fa80ff156e17245198a610dbe311c20e841b055a40143b582ef140a1efc3db8adc855b269449e8ab711fa23d446688a115ce06e428780ad160228143ae8299093d03fe21e889914562aa452085f514ee2a443ac8ab70bf617e42e4878b171615ac52a84eb08421d1c50983810b56277415689f9008a0a0417580ff02de184c6cd83d0855b19c44de40ff853e036c07f82ad1c81226644c874b0eb217ec2fc878b14ca198c5c58a46913310f42fa8ab70e261d642fa85c90f161d2c52d8a33143a10845028ff505de1dac47a8adf11420b2444c850c971719bc1108b87884a3bca21ec29b1cf90d3e529843d069d2dce4d38a648737296c5328a47073629825b5ca8b14be29346ad8a6e96d301bc03987590b621882579caf30b292cbe0ea804104052c6e0db863283b31d741d981d905460b9a582c3b31dc52bee337824c95e7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cba11ec0331e7108b601987ef0c2e265a029c7ef006700cc3e88052843b053c0978818812b0a040e0881907a1014e73680338f16014c019807d06861d4404a86210e0e0cdc7798cfc83671d3424f40958f16014c019807d0f9e02543a883430cda0c1c3a3858b0b2a06cc6cf41d394d228745028a6513d60d5c74183e10f3506ce019807d0ea20254336830700a61e2c2c58595045a0afc08b873b00b9056600688c28207074c51940ff9f760b4204ac7c70065017e40e851080673c7c01982a90206014c07f828a80670aa402f875b00a61e2c0198deb1ec21f34156809505ae2cb204ac78b0f9a08f404a842709a210b42c589510f462df458d40338066017c081805309c208747b087c90e3205640698501165a06a41528d7e82b300cc029805f0eb61e2c08184e1043a3d843e48719055206cc5968521195203244a4890d02b106ce3ad878b024b10c4779403380663c7a075c66b0c9500ce019805f00a60cf41a38deb01d6014c02f8033067a0d1c3c58a3d00e21d6c081812515de17f423e848719150496029805f00660cf41a387cd047a02543c58a3d16f61d6c21384d1085a1474092858b06c606cc391423d80e21d6c219823d08fa2bba1a3c75b0f162f3219ec7cd0066017c02982a9055b37ac62a8f608553017c3ad8930854f28ec5278df313e509961fd850684a315344e7854513a904963ad878b0ae2201a019c0331e3d048e20e8aca8067014c081805f024600cc09280a084472d1c545420186320802092c0530206017c09180330eb604943c58621066e1f02091c05300be040c3ad8125043a048c78f421d8f16059c0b18af31659048e029810300be1d6c0928f610f921c640918ec10a022cb40d48bdd1dbd048e3a58122842f282c4a582ca8247040c02f8f6100a61d6c3e487190f161f3436e8123126604945028a3314ca0bbc10b8983165a102c322842b16e6291c331876b1dda23f210bc75b0f1610c46548b450a423fc4064816102b3163c2b88afb12a10496004851a80671d6c5c786cf04360dac5818ae5024a2b1c019412380be1d6c08180530f1616d428d812304ca004c5b841258eb60ec47ab800d006503fe310870702b1017e78f805f01fe049438380a0824b017c092810301fe05663c586c71f3a272c747412581fe017c0298621012a040c74740ff80be040c029878b01fe0494154870d091237442ca822d023a3bfc02e412582b2049427083b1042d03fe78f805f0e9603fa092c70d0249085e1a583a682b31d0c5c787b9198504962448dd1171e1e8c10d86aa81ff040c02980ff0e1a1b0c70581590246088c034834b1cb503fe0818053043a382c075c4891b0d017e02f8f1e80c31d741da8ed900120e7a02fc7cd01d6040c02f875d04a200f40298b930f923f9c1d6806081d7085c44c874b156e094402f80eb1e6a1e2c0298103012a03fc562875d14c628cc09287c506fe0a9c17c89eb1fd606d40d58abc854f1b7c4ba893d0cae1c7c3ae876b11fa23d44808c37119a2284404827f15ce0e6c0dc82a7035627ac1408db9038604cc67642a78bae05d428783d1015a0a045a189ea824b0a643c5812512a216e42db87a7036e13f41608091076d03fe38f875d0e321f141da80fe835706d463c900c824b13542c540eb8206017c3ae83ad04a21c7c0298b931fce01861b4899900f2047409282ad1906067c11f822680bf017c03087c915510186128805f007a284c520810300a61c7c153806105d20bb417589dd13f20a6c1b48f6f014a0aec0d881ab12a20cf2030c0530206094402f803d0e3e0a9c53b8a9b142629045518a91156e018441888c91ada27e414d836901d5084e36f827f09ca33b456587290d6a2ba2030c4b9007a2a6c5208a7715222adc46a829b06d2018445388ab119a209c6b689f901d706d400282bb013a0c6407589dc80c30da414d8a9b14822a441a380610cb627e40da80050576027418c89dd097e02e407580790a2220bc1bf86371e75018636f8329148226ec4c585730712217461b88cd04fe2b9c272887b01ce01844488853042611e21c4c36905361b7c520878b07122bdc16489dd038a27e40da831905750e2614d89bb131615cc1bf8389133201e44cd80e7041604943fd889108f225441f58764854f1c6410e84e080bf017c10bc74b03931f24532405f9e82094455b821711321d2c38f893d134a25d452f8a61143a28cc5028ac10dbe0a9c02f85d30391085e10b889884ff09fc35b872a842f1c7c12887b706d20a6c1288ab715761dac47e88ff119a20dc3a583690536297c5308a33140a2b9c37d81b5042d08763c5812307621f1410e85b70b1d09463e68250886f33b4397441d826617ea017c299005d0ece3728cfa84a309443c5842085c3075c774402f818e0b82015c02f005614444bc429587a204cc3728c0684a31f2478d878b00a6040c4ca87590b86076420e8a4114260944175843713f1094620e8aa3132a28ac5208a130702299c54889bb131625543c5805302061f243ac85c303b22adc21b829513f20a042fc84a311ce2394477885b107a20245fb82cb07960f440dc80ad06a205bc1d987bd02da042408b833516b6082c3d48951036e0942251c9f9050228ac251860909d629543378b870ca11826397872d0caa199c358862b14aa18b420381b711b5128e4fc82811426) (ReplayFast.packedGroup 6 0xa64066812116be026c7a280a70962017220ec7331b75106e33983f30c561b4411d43e78ea61f842858a0b0efe0c744ea8a6f0f9e2a5418b8a39071a0ba436e87af1226216c57b43e183ce22d449c81af056e00d41ef8221001210ac382826115410f7e0678d750a490f36326873f04c207821e0ca0b0b9e282206ac0d502d214821dbcc811fde1eba1dac0b90a7624da1d8cbed07be35721d3c1b700b90e6e3bb862a8713103c20987f682ef167c0bb43839c46299a1b5c4c9150e2a4c2cc8a6886c70b6c526854b13a90d2e22d8044868f2f2c6028c8083b716343a08b8d023610e40ed8034867b079424743378962170218fc425080611a2186c05d16b6323217aca6914f22a1c2cc8928857f296c29c8a5c854b18040198604851b2aa454d8ae715450a2601981cc840f0dbc146805c83ab0754144820684ef09dc1c18da6847b19bc315421f85d607145848bea840b069c1e18607026e2a7c32a86810cf6189452c8aad09d60a04535823d054a0b5c102860d0c2a17240bd89e1057e15846a78849142e0bac6ee42058eaa19ec55682810c0e1a0452c8655117a22fc2948c3703da37cc4f086dd043e15843c182050d4e148429384d31a410b5e3038a7b19e2371215fc3c3155a1d542b08a6b054a2fa42e485211a9e102c73c8a1685530a0433386070cda18bc31581a70d622ee447388ed0a5223040f68be913c208d4678426b8f0a04dc3a9866d0c5e0f540d78b0f11e6108475a8d9707ee161c2c5884104d50a9653586070b2e16645448e8d0f521fbc09b866d0c5a0abc587415b83d6011411e8a5914d6181c1e1828b02b61e1409b866d0c5a06dc4a88b0f055e1ea20adc3c30c0e0a2c33384eb054a22f445f8c65111630dc2838d41088a37cc04e89e108161b7418e8cfd153e105410f8a7b0f061d542b086a7020e149c29084d302b6180a152c4eb0c0e2fa430a8cf102de05ec4f0831d17da158450b8107020a39ec175809d015a2a7c28381c507810a2e38f87ee847b296453585490a862ac43eb8a94830b285c52289e105da05ec3ea8aad047a0d0c5178bb3030a216c04e88751d4a0f344fe8351063606d4161423d868620b2116ca450c0e14241a18a6b151233c42cc8c0a84331e0c36380f5040a1364322871d12ce3dca102c6a707ee259c3af8ef283471d0c3c480330d5e068c6728d2500e601bc74f41519b9618c40db81af1a96129c02e41359f8a303203fc07f12263ce40138ad51ea501fe79a8bdf0e9635b44f540558b9200cc02a807f15462ac45098aaf15521b845e487df12262a445ef8a67040a19540a88ab70a8e150c2fb85f313ba29542708135153635b44fc8289043105461028a6700662ac455485c915462f244898bdf157e1f7c509822d02a108662af8041063e0a1c103840b0372190a0a8c6551552295432c8667153605444fc420594ce00cc5588aa90b922a8c5e4891317be1f7c5488a13040a14b455b85470a8617cc4ee8a55026a073454d8d6d177a08644fc420580662ac455485c915462f2448b88c1122a30dc4898bdf157e1f7c3c286e11426081452a822d845a2a6c6b689f906261a6a116ca130b9200cc337813512fe29dc7b6850d127e102c4ee864f062a0ab460e81e0840b2a4455484eb17d21ca42cb86b106e61ea20a9c0330be61d7c28b847a80ff0f9c02a807f0fbe3c7a03fcf1f00aa1d2c03f86550cca2b040a889ea80ff00cc02a874b14d617245318bc9122e230448a8c3712262e0422c89a5127a297c2b9807f148e054c3b58ab70bee17cc09a8e0b039a298440181b90df60a2459c4153940a0ba417a82f3139e27ac020868503d205461b98785184e1fe477b87c31a7e3f7209ac66f017f00cc154409582a60544165407f8a9e13ac5ea87290c2604d435a86b70b5d007e24d801e80ab17240198095039a01fc5518ab114262abc5548a9b114a244c55f8bdf1ada27e402a865914aa014c2f385e914ee299c49f89dd0aca010430d8e3e80ab00cc2e48ab1114a244c5ef885b15462a6c5208ad9039a22cc02985e70b66249453b86f70836265c02a8a2a80ff0f9c04a807f0cae3cd203fc5c900a6179c3a580bf004e2294489891510b62f7c61b807f127a28cc5028a6114b60e34177887b0dee2f6a05fc03314d5025678d8f0b0b9200cc3c2822d047a08144c589bb14ce2a8c5588a1315b229043708b671226244448a891910b62afc46a8c3710121fbc30e86190c0e179c2f485ed14ee24fc4ee82a5170a0b2c05f828b13f20a040998609012a1c9425d869685170ab46138f750515081611e865500661724332866300a6179c2f485ed0e961da45358a33140a296c60f89cf1c1627ac52381d5008206d418c8204855317cc3af842b08f508f601987850b9208f45518ab114262b645208a2b0dc22d9c48989151232216c55f8c3710121fbc30e86190c2e181c2f385e90bda29dc4d489dd054a2dbc16580bf055214346298a55055a27e45e5891d1ba90ab618c869a855327744dd898b08160a2c4fc828102661cbc25e8094851719c418c828b1d110a965208a1305d20bac72089f90ce201046138e891eea0a2e3a18220847b1e142e480330fde185c2f385e90bda08f45b38913122a216c5c08c371e821d2c5198a0514b6382c50e82ef11d21dac29e8a470cde264c33786e115ae2f2c13a830d036a)) (q (ReplayFast.packedGroup 6 0x12263bd8486885b0024005800d0eaa10b2243c00d0eaa00240058ce088fb172c60544798016003400488e10faa119222ecaed01ca2c62228cb19116d10e60ec852d00160034004803700622bb407288e108723b2c29785310a6a36d471e886f08a2005422e810502de061c61d8ae10eda167470d807d0fa233ac14089ab1dae0bac2ee838d16c234241e8445d8016002400681d911c210e47658535063a21ba22dc5dd17c9114634384f2887300342968009001607643aa8ce0886b1d4c0068009001610b601b85f4883b1b9c61c421b80ae086c648441b94862854516898d16922ec21f3ca9306d6040a1f0c5570856148a1ddc74b15821b4465e4367850e133c236434580321fb219ec75f0a3e05a411042cf8d6e36a20aec31d05322fb46ae815d03150a8e33c8299113509b63a98cfd1ad219420d4c1b50c52010c237414992d210c40eb86710ebe05241708bdd006a0a8c0d48c6d0775099e3a183131d11096e2588fbb0b81093612d824d04ce14d44f58d3d14c1099e4eb8d3d1389096e4f68d3d14e1093660f824d1a7a275a12bca1714f629ac4f08a45145e14d42d5423b8eae142a116cbf31c56351a10aca590aa22ab454f89fd05ee067c2cc8a6a83b711d4379869682f305e409883d28367098c2a7876a833f0a0432c84eb007605ec30a88bd117e14a44458c3717a2112c31c8980831f1e24353418d9566173c54341218242277a0c0ca39141627545d98a228243290c0908a1482b328e44f8815913a9058e4e98a3713de056617b8c7482432acc7988edd16c1047e1f98de0822b222c6a04113946628144e78a6b143a3a8452e410393be290c50a8a6915662a1c0bd85470b9e305473540db979e2afc489893a819f16ac502817b0b56285c50489b50b323052061ca0514b629ac04b8a5d12a62c843d740a386ae29a204dc6dd076d013e416845d1fdd00663a98019035e22d4027873301d5013e20587e1003206bc45a86d30da219cc60e831d060a2c4c14e8753172a004c3f187cf0e6631840cf896f0c5e0fec3a98b111d36013c11d8f1501360d0c3f4811506d633c404e818f06fe1ec4489891718ca20cc55f88c10a0e136c1ce821501b1026e24f80a310fe216c489874d1e622632027cf1515662a5450b8a7b13c208b40d940198ce61d4c00c80110fc2013c28583050532226c04d8cfd18c2386421883f3085e077c2b680450c5605640c086d481371f8400c87330859013e00c80db0862006406d83f3184e1d4c339862b0e6631840f0806f03721b5431787d50f9e102c08187e10fc618d40278d65063a0ad415b818d019e0d0c06181b3142a026c53c40cf9a1a16fc7c2814b0212033c7f940db8ce61d4c075841d1bc1013e3f087530ce60064081856d0ef634343e787d500221f8c613862b1bc2011436a86d30e6602a44d88c6103c201bc4bf80db009e03f43a2816f0b8e0dac678841b0c1e22e4599898d1f09040e2018425184e378206cc9d114de2fbc51a40cf819e28244f78a371496274c1c68bc0819f177428688a3157e210c4898579019e2d8450285a11429033e52185a11465030e52c8eb7142e29ec4f0882d1781026e52b89df13f63ddc5e0407b88ba0b2200cc6730ea600d414f80190e8d013e18e876d03162a5a00cc7e10f9e1f5400c86730ea600d414f899f118e1f8c027807100de01ec089816d018602b40b380cd03c2193432886dd0df21ccc21a82270c56063c228849f07ce35941748e591f0a1fac489885b157e34046ab8a1e80f7013c03780710f9e1f5400c86730ea600d414f899f118e1b5402e862b080e129421a8d390ca2078457c81210f29013e00c86730ea600d414f899f118e1f8c03d809b009e1b5402e862b080e3dd42658073051d026e32681490e0a002203dc75301d61c0c2fa404f8ce61d4c01a80a700b21f3c3ea8019053e267c324804f060a0c740f080d900e6099c04d8119023612343ca86c10d55013e32480a700b21f3c3ea829f133e19cc46387530fc639ec15e83650276394c04d804f1dca10a406c826d198d013e21a8a2700e607942c6828f0f2a1b0426540198ce61d4c01a829f127223cc02780cf044200242d889b908560984133811f0d621b4436a86c10da6029c19e87cf00321dec28e82bd0276026a00cc7530ce61f84053842b1372096c0dc8235053e1f8c6b282e902c602b44a4851f031e1e540ed85971cb23e14081838d059e216442f885b120e20dc43a807b01460b944c78a5713be2a4c16d801904ad0b961ab879a831f0d9c1a241638136149408d8602823f1cfc3f084f4819f19cc49c829f133e231c3a987e300de033c147843902c605b46b884f51da9013e3398753006a1f8c32686510dba1c043828ecd019e2c640b1816d0daa18ac08f83fb009d05b614f81131f35058e2f885590a49047e339862b085608d43a987e30faa047c1f08d64823f033c14f877b0a2e102402c818f02da047c125404f819e23cc11a829f0ea60dfc172816b02c61e1c1a18525013614b42ac836b047602747c287af1226245c63288c10a0e28cc52e89cf02f6013a21cc0cf0ea619240f0845b1ddd10b6339862b0e0a1c0c6dd88c70ea60fcc2018405001a1944022805d03c2142c1828299027e10e42168b7901a6116e0b58b5e8873031c21c4181818e060421cc0a901f910b6201856c8243) (q (ReplayFast.packedGroup 6 0xacc03486dd184e100c1fd803f041209d41b88507112e22745998c371f0a16043a6855b0e590dc62968a6514ba29a45358b7314be128442a872c848b1d4c33c89e306861e3c479874700d209142458841096a38047cc436186e2372a1a7ca550a62150c2208a7686972dcc30643218e860aea170cdcb05530dc40548ef680db0dcc77b806d01522d6a133c75f1dbe192c7f4847a82d73b7c6fb816b04f101b633882670f3a1f743e6806d0d8e25cc1548299053e01ac76f847b00e2135c62542a98f3a33320b5c16b12c901b6363806c848b002c43e8dd280db1e743ef87dd0f9a1f6418986b11d12309c0da829b05320a7c035806d08063dd423d406d8a8201c40f284d7085e2eac32583f919e2091436e8403007e082413a8f3916ce244c48a8abf186e1d2c4ae8b730e5901ae14e829f1f5101a6034806d00d6002a122cab113ba2a145098a2b14ee1774653898884871a7c325407b99de2e0c03d423f8e0a1c0c00542278f021e143c1874114e629b453b87d50fae29d46788a6f1bca296c48b859911822fa47728a48840b281452e8a1d14b62ec40fecbe3127507ee1818d5c83c31b444474199833207820eccd1915fa005a0cdc9910d5d00d618c80410d0a06d44ff8c1d03d218bc3a1829f080600d20a4c75f05c205240eb8969161a059c1718431184104a62ee90388223199c5ae888d17a2334422440db9c0a2992063c6411559002606d86350686031c008800f0faa1f1c3ec87d700120a6c1b487871646010c08881290eea2ffc07f8d6f0d8e30fc1d08c310ede0efc3158071129e2df2094c34302221f5c0048f150f8e036c31a8cf106d20a6c5918043018e1f543ec811901222d6c15e87fb060a1de43bd87710b2e170425684b108de30fc1e38f9317ea22947938913122e2afc5ef88c116d6218c6d741118536044207fc29b06d21e1c1a6802500ae03fa06dc29b01b604463aa8ea681ff016c12185c10ff5036e06d8a71018e1e1c47940db818e1f643c380db11e628ea06dc78706d20a6c00487d70f8e031c1a18cf10222022400787d5065203fc15d82bd036e12fc5ff802506fe30fc3ab80da81ff1e1c1b4829b00121f5c3e380c71646004400783050ef21dc407f8ef304d904464798a9e81b73c540888a7d13aa036c50541118222274c52e8df91411044649d89131222245c48c8abf10862304404850d0a1e02b408889cf14ca025c5308ea5140a3ac44f541119c2616645d6857f0af215dc30784bd02220fbc0bd883b13b62214487840081ff275c54f8a7114c228346fc8a8a818f03fc06387fb0db21b1c1b4829b00121e1c25f80250252362a07fc36905361e1c0cd40c780120a6c1b487870f460d0c6fe80ff047e031c0a3819b857a04a63b88746818f02ac02e82bd09621de4315400985360da418e82bd01520d0c05281d90576066c11f87870fb21f1c063812900de089c56d800900ba1fec25880710faa120c353871d073639ea094c29b02521dd41df8bfe801301b403580690011076614d83690f0e0762063c7d50f8e1f643eb829b06d20c7415e80a501520d0c15d82c50eae09140cd823f073e01740638a6b152a2a245228aad0b322c8c4fe8b5b080a232c31582a90409031e14d8369063a0aec1a187d70f8e1f640fd8cf103fa031a122c29b06d21e1c4cc834d075604a2063c75705360da418e82bd014a02a41a182bb0f0e267459181af036e2d6c1cf87fb080a129c315866d1c6a031c0948bff1bce0dfc2f186a683fb0c741b483430fae1f6414d82bb057a02940fd87c719e21d5c3ea80a9013a244c48b8c65157e23044ce8ee5164606bc5ad897b073e1fec20285970c5619b45b58ffd1c6a141c056834f0a1e2fa452441fb8ac208d40ae80cb03fa0d2c7ed41d986c226620cfc4cd050d03963128cb080c707b46cc8d40806f05ec2a88614806308d42b0815d07fe032c0fd834b0a45005e17981c500c5005636f841e801b1d6476d400b83b2002600b8ed701ca16745768c3b1c360e340058009001a11e400a8037006233ac175819f04da0c820cfcaed1876386c072859d006233ac00b8ed7071a067c765800b0012003423c80150caa19b434085c51bea38f2018c0e508f20034005800900620c6c341824486430c842e24435838a2e1200bc0170fa236d2216c9530bba342a072c0170fca36d2023c5dd1845005e00b842d1c7a181c0058009001a11e401b80310f8e270c3e9859d008e1a041434047802e00cc006800b0012067c76589ab0b9610b471e843915da03942b4886f11c2249c2284017885a38f40058009001a11e400a8ed7008e1714373819f0c0e3b5c004800b001a11e42168e3d008e171476585d5087200dc01880170f5a19544898287157e15a422e886f179e386a023c7530cee00d200bc19f1d963b5c2ea87ad12262f7c0cf8ecb10f617540058009001a10e4023801715da03943d68d5912262afc287863d16021142216c19f1d96002c004800d08f2005421a85c50cb210b476b86e7204d10b60058009001a11e400a84350b8a13ac0cf86071d9610e401989ab0b96327455f88bd0c1a25ac4a1419f890e1ddc22e8e1b090e15646da856110de157471e800b001a00244708479002a10e421685c500fa26ac2cc848919d60bc40cf84650b391226005800d00122384244847900620914232c7d908c9) (ReplayFast.packedGroup 6 0x28cc53287c714d601f45308a5d0dce196421c837d0f5a119440289eb122a245c52d8c3711821d544c081570a5a0e3c16d415796e6291c52f8a65127a26944ba834b0c26166c2cf8a50801f003c03e8a6114ba05f41b38a4702ae1d443aa8a6b14b61f543eb8a651a1a011a1beca470cc21f543ec87d7087229945b98a33050210720abc367148e05f4007807d14ba298424a893d134a25d400487d90fae28745198a5f06fa28147fa87c714d6173c4c689131222245448c8bdf108630dc6bb87d514ca2dcc32c86e718f61cbc11b88051946103c6e187f502ea055c05d87f286fb05f43c1880a86cf05f402d805904a90b4651989eb050224f44d28a050df63fd461682eb19ea217442d835306aa2d7443a8ae903ee3a9473a42558d020c320bec6c902fa101c340862a82fb1b2439c89eb001e01f452e8a6112ea291c330810506ce3364318867b094a1014532837d14be0dac5b982d114d61b9c2e787ad100a18444898911122a245c5ef8843186e230431e85791be626046978255025e053c0be42d18f123dcc353870d05a10df600786c90e7204141b38cd90cf629943188405148e220453089eb0cc201f452e86e708ca296c3f285591466079c0c387af12262f7c31e81b90df60c141ff8e86830f0dfc1c68e59060a3472082c045148e27ac03e8a5d14c21d443aa875714d6296c50286fb082a17744978c45139e233c468831d103a316c73085151ffa14b40568105030e17ac5194367835e1b240078a6106ce19ec532837d0dba1b9c535878908ba1a9a1bec3670cf6299431381af034e003c53086c90e7227ac523866100fa297422887450f121e445358a1d08ca296c23784790fca28cc1c38c7b08160fe41be44798b7e12dc27d8073099e2584355446f801e298403e8a5d148e1b2439c89eb0cc211443c48a6b06ce19ec532846514b61e443a281af034e11c4241896706fa297c1b584418b9e15dc71487ac86fb29a450e805b00b21f942ac837d14663fb415e8357070e0a04220446589822f847064451835e1b24228845d890630a403444518ffe3cf21b3c1af001e1b24534862b173612942028069053e1d1c12fca610e7227ac523866100fa29743c4879114d6287412f811514b608d44e783670a5a156452f85cf1eb61eb451989170fc60f5e46083aa86cf1dfc28582e9062e304c50286fb1709045620a85dd022a311a12fc78914d61e4436e86e70d56097c53241158a5a316429f400f8ea6003c364866d0e7218ac31689eb07f6101c2528405034e06bc0348367022a32b479e411580322994523866714d21e243c7879114d6297450e811514660d5c1408387088239ec1eb87ec88830ba418e83cb139e21d40f6c52903d90f5e2ac856714b6273c49d8b0703d9045614f801914ca291c33383171cf60af43f2852d014a269c1d589cf022a22f21b3c00f0d921ce44f5801914ca19b43158407148e199c1fd862d14d2125449e89a512ea0d4415a8e7b0a5a0d9c3c4878f0f2229ac52e8a1d1eba1f9452f836b134e0eac2e788bd117622e4445890710862ccc222879b1aee1eb43d884c51b250d9e364866d0c56101431681af11e601a2007c7830d9a1d4c02c80090fb22874519800f094e120c23f84850f5229743e38351087229ac6c28387122220f4197820b19221c2c168c7c10015003e36687d91466002450e878300b601646a58f3d0d5a1a9c007829d05a2082c36e870706a229ac1c38d370f5d0c46412886480630a641888d5d07fe2d44018434d85360d32195c42103090b5e4fe8009145e27842a38257030a09843c2842084c32914140817b0a8e181c5448cf10c1e22ec4628843101215e448d832b1d49061653d80090c0e061212bc7530e3e181c12b8a59026e19dc3b6855d0856010c1b3864a84af095c336823484af150c275843b148a00fc4f083c7117a22fc294888b186e1d4c522871f0cda018c4fe8861063606d436c820904c20a4a031c2810cce319c3588062830b095c0c28cf084e3199c522828114f61c7c30384eb0b9616645d688bb117e210c61b872f18ce1fb435886dd0aee11c43488aa70f061a9a0d8c2d70b322a2209bca6b0fae2a543ec831b11f629ec004852f036233c409b896302ce06120d8c31b11f61f64004868b036209c40d5825684e339fc020875713c906c64b188fb0012095c0b3c0190eda1d4c34582991d623b440eb8e5102ce06c41de805104e20f5c32744398fae1f1c52f85cf14d50d2e1a58a5e8803172c200442f922639aa200ca4714ba297c52d8d0d121e30245cc43c789d600da1dfc13d00b90eae5358a5f14ba2dcc25043a189661d14314814483c718ac3588305183a06d41cf8757053238d40db823b01ae01a428e807d10160fe43ce84710d4212a465084910f9e01cc3ca81e305420dfc7c28d9d07421d343f385a714c50e867b885a715490e7e3ab8299060a38d4037816703c639c21cdc29906c318bc31684b30289062609f8188867b3c0c19e8fce82d30b842a0875f06c214b42938fcf02d20e6a128c2511fad0e6e33784d70441066e383819b098d0d862a0842b05c322b44ee8a670a962952121c2e10ea619e41b08cbf048a090c1cd87912069090e2548cd504850e6e36482e106c232fc12287e50fa601b41898f991b6e0dc604e836b0cf21d4c3bf852d13c61ac414c829f19ca)))) (q (q (ReplayFast.packedGroup 6 0x336a04dc093022a03f434085630fa229ac11d8a050fca2a3451989eb013628741a18a5d026a1d543a98a5b14c21bec22d413593d6024c3e8809b18822872095ca050df60b7204dc093022a03f42b181570d021f945198a6906ae08ec7fa8329140a2a34535812b0fc2299467a82811d0601ee530807b10e206e4599809b187904ae50287550ea6025c03e8204822b024c0ab8a69001e1f4418e89b1143a04541a483a7057504562b3831d1cf629843a182990fca336c50286fb0fc228cc4f58a6505020bac03d40fd948e024c0ab89cf007e1f8453280fd0e860a6c14c8a1d022a19b4095831b0e7206d412188f104121b2c149412b8fa229ac0ab866d053a0a7c034829b143a0a644f58d9702560fcc6874115940a29945238a6914c2279479586fb13d600ec6e38daa81fb2c8c07e8753020903f66208093143a220404987e114ca291c0ab8b2313d6199c4e7800f0256069c08a80fd081104ae5348dab0233199c17b828106ae0e1c5b18b58822b2c8c4f582bb0c6218bc18283170d6219b45198ca5068d03f600980930fc229945238157164627ac33389cf007629a41f9874701fa0aec1828317140a28cc6e386fb14c219b413640fd8f1e29747bc83fb0fc2299452389eb0cce273c01d86290c4e03f41368cfd04761b7429685590fca296c5198e0d05ee044448a40fd8f1e2974523815714d2298412f86e70c3604541af8a5a8127055c534800f14be024c0db81b5035e01744f580fd0d82215c00c825d00fa0d2452e89cf0232102409a85830fc628745358113146504660ab800f012606dc02e81af01fa1b0442b825d0692273c00c807d14ba29840da89eb14be29a42018069014e0af41748305062e1bec51983b50eaa1f3c61f8a6b143a044e2e78f5a81fb024c08c874305560a7c07e86811dca119207ec157012606bc08c829f00d20acc15582990536003c0db805d036a297c02281130cda39ec136852d08163b7c1fb8a5b0ada03f43f68707034503f63e9818314d603f44db85d5015a2f4a089c157012606d4022811905660a7c15582990536044c4f5800f036e01740d3807d14c216fc1b586fb03a628cc0958a65148e199c5028a5f02ae29a44e782db05e200ec0fa87d307ae213a08cc113001e024c0db805d036a297c1a481190d0219b416d847e8233055c0078093036e01741a48113035e06d452f8119143a0d1415e813f014e119416d847f0ea639ec2b68edf15e209b467e87ed0e1224841d183e888ff27ac5328a470cce2dcc0ab8a6900fa298408287470f1229ac1d586e710a111960d78069036a010c4e789eb14be003c201846f17e601f453081e314ba1bec50282f1076904660ab8093036a003c0db805d0692010c4e789eb035e297c1a1879114ba16fc08c8069026a11942378a6103c61bec50282f11a060ed650289cf14b6191c5eb83b488df0c7c21284f9099e33f2232c79108c904d63c8846e8227003c0ab8093036e01740d781b514d21ac43cc81130c56097409a83430f2216fc08c806908df100c232d035020a30fa08cc349014e046415e8bff02960c5c7624135836e01740d7862b04ba0d2453281b513d6287409a840900d2029c15e8305062e28145198d1519ea2984215826c826b273c1fd8a6514be04d420183f5148e2dcc16d8f3d0cce35043c4888d117e0eaa12ec74505360a7c6a583f500d1044e4d2815714d2299435c893d001e024c0db805d025a1aec02488830f3206d44f581a714be1954340866d16e6011403e8a61020a16fc12e829b05320aac14f82b3143a281437d8cf5022628cc095c183029603f40b0812a84bb2dcc52389a514ca1ae449e812d0d7601244418a5f0692273c16d803b04ba22343a388bf0f120eaa1a4c31d1d65044e523893d139e0b6c178803b03ea2c9c12e409394be055c534800f06e2299404983490d621e6450e87390c5a18c46c786550d0219b40118a61020a119415d874705d20c1418b831d0f12044a232c73913d61d1414c8ac9140a1bec36e8cf50c7a28cc466891515aa11763e98a6a86e31b04682409382ae003c5328349143a0d1416182bb0642024c3a28299053a01a4502837100fa29841b5845d1dca02a45238b7300ba372c32c8d430e722b240e986dd14661f4c63f8a6a88bb29845028a6502ae273c20e89eb03a61bec1788a330fa629ac37389b71709107634181e919b618bc230803e86e3055c5328349143a0d1415d829d0586024c03482990e8a19b4316862f0d96372c1f983f5083a02a4136819b1fba0dc21a4ca5f02ae003c1a18cdd0f2226c4719829b0fd20dac51989cf097e0ba4182831b069228144f5837f1d4a21d443c885b11820b2c57a83c7015a025c5308451962e291a1a2c305062e29a45198357140a0ca45328a5f063627ac0e98cf5196a29840198344883b165c0a38fbb05860a6418b831b03a628ca0abc7c70faa1f643eb8a6b14ca28cc0ab841d0dba1b9c53087530cee3624325840b14be296c2ea80090eda287478a8b1d1b09107636387d914661f1c5358009143a309448888430839059e5358a33143a0e1c3b689cf1d4a27ac18d816711f623a220ec783001e117c2cb800902ae1a04375827b1e7a297423884390aed0c961a18a1c82af0c940ab43679be6301461243258f0619b400480f482fb19e419241578faa1f5c5238a5f0fb2) (ReplayFast.packedGroup 6 0x28cc533800f14c61b843d5801b127a26944ba8009143a1f5c52f85d502ce291c68689a7082235f4309817504a6199c3a789eb01ce218410786b10d31030e0598915186e244c42d80411466299c0078a630dc21c7c00d875314d21acc33680c314b603f408289cf135228141828f2500ce27ac52386671795041618e85671cf503f63d587ec8187299c3d580410e3e030c071c5590fd9030e533801b0cda08d40078a6314d21acc0598915186e244c42d804114661b843a98b3d047627ac5028a8d17960e341658667015a1142059c0411466299c0078a630dc2006c6128bc90f5e28741c68343140a29742ee85cf14b6297c2ac866d04750106533800f14c6010453580c314b602cc6448c928167299c00d80c314b61c7c0208a6b0786003c5318917118202cc19187e51a1a1f6452f8a690baa0eac07183248167273c48888d512262afc533801b0186296c0078a63008229ac37087530c6a24f418b8e7b0fb21f942968a6914be15b435985d508761a6434b850d179e143c72c80ad01662d940008211143903ce6028d2c81871424533800f14c6010453586e10786006c31a89a512ea19b43f28a5f018629a418b82350d662fcc4e7803f05b6291c4d380f30686287407185db0bb203f447388e311162ccc56a83931cb2039c0a4888713d6199c1f640fd8dc234b4396837713d5038e4d38a470d66297c370871f127a26945e48911122a245c46a8c3711821a64696872d0696038c10782310b5903ce5358a5f0e3e29741d585cf199e22e2061c7d914cd01063e98a668037299c02080f308ba1f9452f8a61003627ac0618a650cb601f452e800f14c6173c40186fb06162fcc0078a610186036c531801b13d629943f28a5f0cb601f452e85cf10061bec0dc8a5b12f62c64056842c81e7299c02087e514be030c03e8a5d001e291c5328a6114c61f643e98a6914d631a42e7848111c5010653380c314ca006c4f58a61001e298c5198041140a35b44688bdf18b6239c04d8a6b14ca28cc1408a610cb6036c5318bbb1c290106533801b13d6030c5328a330502298432d800f01b601f453180410fa203f4534836b060a1acc5dd80f311ce28745ef8c5d03722b9a07eca670f8e010600d89eb01862994519828114c2196c00780db00fa29745318a6b0082239c4898bbb179229a42e787d714bd010600d89eb01862994519828114d6298432d800f14c62f7c57381b9020a2f64205804101f90416530801b13d6030c532865b001e036c5318a691ce22eec1bf88e316663efa07ec0c30eae298400d89eb14ca196c00780db00fa2974531837d08722e743408bc91d5a24542368c371d150106530801b13d6030c532865b001e298c5ef81c3157e28cc535828101b601f452e893d12ea14b40208a5f0fda173c1be8bc915ae15a42ae8915122e1adc4e78a5b186e23040bb80b7086d030e00d807d14ba29840078a630faa1f3c3f187e114d61f9c5198a5f06d619ec2e78c9f1226245c42d88c101361d5c11d8305053214b460e860f1c6a05ec05689cf085a08d452d409b93d6281437d85ea808314b42b187d10ab2291c535804714b5006e00d830f0d063c9200dca050d060c6c0f481b500f6336c020803f0036024e07d82c280830c6c03d81b50d0607a4020841c80f71d0c4cf401b8d0600fc00d803580061b5c39c401b846a296c523807d14ba29840078a6300361f843e78a5f14d63274590843e803708d452d8a4714c2003c5318a6501b60b644d087d10fca23345358a33122a111a007c00f02ae024c1b2836f006a01ec04d831b0e72267c0da86831d56336c00d824f0d82372c3a2862f1622299409d8f7907e6164c52e80c314c210742b3856114be0dac2008a5a818714b450e8ff5033633f43f686dd0ab2159c061409b806a291c007815701260d9450e836f13d6026c3368019020a044c72c830506c2069c07e8a65146629a453587ed023212644e7411382ae003c049836f14d2026c00c8a6513d601ec5198365143a0bac741887510e2216c5998bf7037230f436e8707184a29aa082c66d05320abc14e862f16220fcc136409b93d6003c049836f14660d9450e835114c2026c14c82af140a0dc467a8a64813701f452e8a6113d601ec01a8a4702ae003c049836f14660d9450e835114d224f44d2897501361d1c3c48a6b020a299433d87e1046a297c08989ce820b0e1c3308c7b0dce103c6128913122224545ef883d186e368c198841f1b1a1ae4571409b806a291c4f58a6102ae003c049836f14660d9450e8a5b082a30d472c809b01fb1e2419f409b94b6298401a8a47001e024c1b78a3306ca287453583870a6e3e7c3f08a5e80f700d43a18753133e041201ac157001e024c1b78a3306ca287401a89eb00f61d443aa87530eae29ac0278a5b00fa29845028a5d03fa30b203dc00f02ae024c1b78365143a00d44f5868114660d445348ee5139e01ec52f809b17e6296c78a80fd00321f3c03e8a6b19e23d6a07ec9cf1466297c0bd86ff0fda21e401988c114ba0dac494409b801e055c0498365143a0ad41b8862d0d620d1203dc157001e024c1b78a3306ca287401a89eb1dca273c17b868114d2158c3e8823b14d6013c50287e114ca0a04741812b00f500d618d8739133e06d4755803511f61d0c03383748127024c08a80fd0ac6026c18d81b50642)) (q (ReplayFast.packedGroup 6 0x29743af852b133a07fa006c01b14ca003c0208a5f197a24f44d2897501ce29ac01987590f02297400689eb0cca0be414080eb0cde291c4d380f701061dac35888fd11ea23fc61b8b5d111a22844608db90dba047c32981b903e6069c11c863107f63de4222818f098a298c35a83b30256165c5ea86150ba22ea2095c01b14ca010400780eb0cde269c00689eb05f2199452f80f70ed623f461b8db9148e020c36e80e714d61ac45ae82810eb232f43c0803314ba223447a88a1023e194c0dc81f3034e18c47bc818f14c61a4c1d986b507f6111426282391202202447b883d127a26944ba87fb0f521c8450e8351070a0ccc40f81790fe9047e2058539024a296a075c00f001a27ac00d8a6501ce29ac0198a5d197a1e043ac804114be03ac328864d0dba047c35881150c55047e33280831796291c4738abf013104663c087590c5e04561f98ef281d7006c532800d13d6003c0738a6b0786010452f8767197a06e421e8a1d01d618b431786b10dae2d6c0418003148e100c07e8069053a30740ee8f0881fb0a7c05382c081d7006c532800d13d60a0400782f90cca32f40738a6b0f02069c0f9884915be2fdc19f8a04801b039c53580330786010400d800f197a19c443081b501861b1c00681d101d6287414d80ff000a27fc25f40eb801e006c1e180e714d632f433880c3001a06e443086d7036a3aac50282ef16b604b43638a630d62309c0198a5d0eb2010452f8a65127a26944ba8bf710b2217c46a881d01d6192c1f98099162103ae3ac86dd0e22192434c86971c3e0884107820d08ea0534410400d836a309c3388759001a3ba41f1871316220a4c56840e78786006c00780411ccd01ae33282f9050236e43b5860b07a1010600d8a65001e32f4020867113d601ac1a8836906e60dec50e8a330f9629ac1c38d1f10e621c441e8b33065e309410586dd19221162035c00f008219c44f5866f148e195400d8a65197a24f44d2806b0f021e0c3c2878714d6298c22c8a5d143a039c00ec2f905020e1c61289131222245448c85291702235461b88090ed6387c13e8db90266205c221884503f207dc0c9801c80d7003c020867113d619bc32a801b197a1f7c51982f90f9629ac05187a90b6631c42de86170c3e29740db863116fa00441f98c831f9e281452d838d1f4e30bc49d4041801e32f402089eb0f96003c65e886100da28cc36b81b51d562814177801b14ca000c3638a6316b61ac45358459071a2e146f281b91226244442d88d51cae1a6410580eb01fa1d0c1f1806a81fb27fc666809681d706d43a287411e7e0b041f180e9814e01a2020c00f197a030c638804101cf1f7c51940c38db21a92020c01b001e32f402080a30f9629aa051c00f197a1b1c53186b114ca199422c8bcb11ca238c46a8b330d3230943d7820b1d762872020c01b14ca0a0400782f90cca32f449e89a50c5618b43e587fb034e29ac50e8387005e35bc3d48a6308b21e146f28a5d1226244448a89190a522e0446a8c37101207e43b58e1f04fa1cbc09983d115d2110c0748e74805f0e1c532800f197a0d440018d1f094a21cc438883d16660cbc612820b0dba1aac22c401b801e32f43ed800f0ece19ac65e86d10c5a06bc0f089eb0c56231c52f8ccb14660be400d87590ebe1d845358a5b156e162450285d51226216c55f8b811cae2dbc2868041015a06e42058a470c9e100c186823f02da01a200dc00f199628cc65e81e113d60be433586d10c5a06bc0d3862b0036028c52380f7182e23d459980c301d6194436e8701047e06e45358b250f5e273c1bf802e8187003c65e876703c227ac52f8a4705f203dc60b88f5166623f4446866905320fec368840b07e611240348b7d00761f243fd89cf14d6287418180a5018a2efc75f808514b9028e007801b0532297c6658a330ece19ac65e86d10c5a06bc31588c70676100c1868de314ba01a405387c9057a29ac18185cf02d2273c0bd80a301322afc45e89130c1e2efc2cb87fb1439028e14c80a7057a19d4328823f05aa05b204cc40b0856026200dc00f14be332c519866b197a1b4431681af03c227ac3158a051bc2047c205801b079a1f2436e8a6b071a1ebc4898abf17020104523833b08560afa04cc53914b5010633481b28037113c783400f94ce006c007801914c9003e04c8a6b14ce1f440078a1d0536006c04c8e7d14d5003e52f809914d600cc52e804114661c7c00d8a67001e298c06189cf02f6028c52387c714d20dac35982e5068a242c5f988c114b63c5449440a39466297c4e78033014621e446083c70f8e0daa051c9cf1466039c1518d1b0f8e028a073c3091c29030e52f80c3013229ac0198a5d008228cc533801b001e298c11a876d14b61f1c5238a6906d61acc4878bfd05c9030e00d866d14cd02ce1828f968133006c533866d14ce030c00d875301ce1f5c52f80b3122e23040208a33001e03f40be89cf013217fc523409982f61eac38f843b0aa213ac1e381ad0c26165c2e485cf14ba1e147328b4d0b1602647bc826681fb299c061801b01ce1f5c52f80b31232202448a8c371226216c0208a33001e298c37089eb01fa28141758e57015a2c5c52381138cce37ca07ecc1113d61f5c52f8a33139e3a941c38e6f1439039e52d80c30f2e02cc48c8809122e230448a8c3712222354489885b0082) (q (ReplayFast.packedGroup 6 0x107c03f400780d6006c519800f0ece32f400e86d114ca1b5c001800d14c21b1c06d8a6307762d6c358811b06fe3fd43ae811f012e273c00382fb078a38943b540978152025a08fc25103f62ada08dca5f003628cc0078cbd003a1b4453286d700061b1c5318b5b0d620034530809b13d60be400a8ec911ce273c42d80a9012e3e8204dc06b0066297452f801b1466003c3b38cbd003a1b445328b5b025a1b5c00186c714c600341dd86b114c224f44d28975036a3aac0a28a0515760c644e782510ed623dc47e88f511aa30dc4668adf03b62f14109406b801e32f43b3801d0da2006c3f7401d803628cc0068a61001e32f40618dbb0c5627ac32f801d0f9229ac3ed8a5f008228741b487fb0b2e25442588a5d00ba173c0a3813d11f20af403c89cf06fe0c0c5a58be3013501060078cbd001a29845198dbb13d6030c3e487db005e29ac17c865f0c5a06bc3158329070e010413d80f51e7a1b14201848d09aa01cc4be4041801e29ac0068cbd00823efc22f8913080e2e0407b876a805f29ac17c865f0ece1e0c3c38a630fce28741c38c2503b222cc4898a0508162e043b58251156e241407b401d801e00345308dbb13d6197c3158cbd0186006c519893d134a299408d8a6b0dce00bc3c187850f0e298c52e8a1d003a0e1c6128a471166244c488891512320c345c088d5186e20240968e1f04fe36e40358552805f29ac519800f197a1d9c3f78c710ff61ea40178a1c8237006c519800f1b7627ac532828105f20034530865f0c5a069c65e878102360cfc50286fb1f222bd208dc00f197a030c3c08dbb13d618b40d3801b067e0dfc5198a650502003c0068a610cbe32f45028ff5043e287436e80db06d21fec5ff8cc5077d001e5198a650ece273c12882fb0ed623f448088cd10122b9c37f81b9000d039e140821e8133029404bc3030579020e12d87a880ff06d44f5404982162b8c024847711be1afc2d3404194be00345308a630de228cc00787ab197a1d243b3893d134a25d42cb895114ba173c3d68911107a210c46a85770af211cc08480ff143a0e1c6bb8b9f065e1a641a980490fde237c38f86be803f1a6435b81c68037003c3b38cbd001a298400d801f0fba29941b987cd14d61b9c56087a90fbe297c0618dbb0c5625444f584b114ba1df42e789cf04a21eb417e8c2e803f1f7c52f87410f021e0c3c28787018636ec315862d14d6298c52e8a1d13d606bc2e7865f03b2200c50281b905fe2ae4171809d015a3fdc20284030efa291c2aa89ce8037003c65e87df001e32f43b386d90dae1df44e786c7001a298436880db14ca298c1dd8b5b0d62094400d81b50c5227ac17e876b11fa23d458a804317b2102c61b872909be11a45b9401b94ca298c1b98f471f020aec502813906261f346f6807e801b003c3b38cbd0e92006c532804114be00345198373003e1ac4363806d0dae2d6c36c8a6313d6199404180e711fa23d461b888d1666025c3be8169139e010c08f812b0276026403481af183a3d1c7c081390f9a0f6c5358079136e379204cca6514be1ac43638a6300da27ac33283730dae2d6c36c80e711fa30dc446876702d2273c095804311ea228459580a70c522ae409a809914ba0f5408d80550b1d04d609a84688277100c212831f026b11ac257856f099e2e5a095ca5f148e269c696803b0e5229ac22586dd0eb232ba08fc06d13d61b1c53186b10cde291c69680f2812f003c020801b14ca00345198cbd06e6007c03686d716b61b644f5866501ce23d456f8b330e860a6c14c8a1d140a0bcc04b892d01e71f345354097801e1d9c020800d146632f41b9801f00da2d6c07981690532281414f829d0036299436b86d913d6199407388f51142102c76f8a5b012e1442079c29d053e01a414c8315030602a416186251b2e3b7c212856b1b05039e4f5876701ce0c543be80a9053a0a6414f82c3140a01a431282f31b2e1dac76f8ab68107006c532800f197a0034519801f00da27ac33286d90dae010452f874502561df44898b8101cd007e00d8a65001e010452f8cbd10c227ac041823d148e04d408f801f0f021e0c0958a6b01e6298a09ac00f010608f45238cbd001a28cc1b9801b14ca010452f88f511fe2ccc460812b0f521f342cb83d514d62f542e78a5c82571e043c1878514d6298c52e85cf1791007e00d8a65001e010452f8cbd023e1e043c18785003e29ac5318a5d1112173c667411f801e006c532804110c227ac3328083047a03dc3b582f30842281200fc00f010618c40d7801b14ca010452f886113d619940738cbd001a28cc11e80f70ed60bcc5028ab9014a01a41f589a7148e24f44d287810f061e143c38a6b14c6116452e8a1d0d6e173c5e48911122a245c4218c37118235dc397801f03de1132041c01b14ca003c43089eb0cca32f40068a3306e6010452f80830e8a1e043c1878514d6298c52e85cf1792244c5c080e7062a251c15d80a9014a06dc0d7805d01d7101403440e78ece05a45da89ce810721844f5866506e6297c3b387a90f9a12c453580830cde100c061862d00ba25440d78147027a29740348ab90b9e0a7c502877d128e0bcc0b483db0ed601e447a83411439020e258859707f6199452f8a47134e03dc7bc8b7d07e6108450282f30ed623f447f888d118235045ea8dd9139e17242e78a5b062a) (ReplayFast.packedGroup 6 0x35aa00ec00f000e0a64502801b14660bbc14d8a1d1fea32f400b8a6b0f96297c0068a610cae26944ba89eb0df63e841408ec910ba216c62d8b5d119a21d44808bd117d60e2c0d980290dd2203200dc00f197a03cc00bc00f000e0a7414f80690532281414d8a1d0e8600345308cbd127a26943d589b70036299456086e70f5e244c488891510b62f7c46a8c37002e18ec31e89eb0816072c0da802f0c5a18bc37586b116b6100c531872b025a291c7cf809709ce0074141402f801a298400780070532281400d8ac114ca1b9c14d89b70f5e244c5ef863d039618ec2058a1d10b6005c4f589171182245461b891110861eac3a18767197a24f44d282890d0a29745238f9f003a28cc3ef8a5f01ee2dcc2e789810b3608dc6bb8282803b1b9c3d7891310b60f0c17787b3120602b429685268037003c0038299140a0a6c50e800d14c21d9c65e86d10fb607843ee804114be27ac5198289002e297442d842e800f00340078767197a001c32a828914ba007452f803914d6173c00d836906e628745198d8512262e040178a650cfe19f44f580f71c9100be006800f0ece001c1448a5d197a006c1b48a1d007229ac1b98a33070e0d4400e8a5f0b9e3614488883d0662043c086832f123220244898bdf0caa298449e89a512ea1b9c68f863b0c7a27ac12c81950d0a0e24523401b803a297c007803914d600343b38007051229742e7865514c232f40328a650dce1eb4489891117be210c31e801b0fde00bc50e87f90df601d408489870b2e15e2017c00f0ece019401c801d197a001c3f783c3001a298432a8a6b14ca1b9c52f828914ba173c3d6891317be18f431d89171182244446a8843107a1d2449e89a512ea35dc0178a631ade165c2bc857717aa043408784c307de291c016868513d500be3738e1f012e026c051401b801a29840038655007229ac0328a650dce007452f800f0ece0a2452e85cf0f5a244c5ef863d0c76244446a8843107a32f43a4893d134a25d43c1878714c6287470f8d77012e026c05183c3005e006c71889ea81472ba46b3881b10d60d6c198810d00fd026e23a84190d3a15f40ca8ae2812f1adc106869880ff1fd440d8cf9103e21ac107835b065d007e70f863b0af215dc5cf810d021e130c23b801e80cb00740078039001a001c5308cbd0cfe27ac032802f0dd90196007801d000e1d9c33e80f7148e19fc4f58a5f007229ac006828914ba32f43ee87371466165c17c8c1711ee23d44218b33177e2d3c50e4039801e32f43e48039003a297c006800f0ece001c1448a5d0caa298465e893d134a25d453287cd146601940da900d0d0a0aec5028abb148e03dc18c876b139e23f447f817b186e23344608b55078e17342e885970b3e084c6b78a6280cb003c65e8767001a001c00e80390f9a28cc5328781051229844f5868d00fe281437d828100ca1ea404b85c1080e129c3188a65050219540d3821f0dba1a9c06d4097801e0bcc0038655001a298465e8fbb027a069c0f9884915be30b457a8a1d06fe01e2032c6d716b618947904039801e32f43c0800d14c20d441b4837306f20dec0018a1d14662d6c01c86dd0f92299406d8c910d4e26442528d6b1f3a06d415a89eb19ea01945024039801e32f43e4800f003a00e407b8a47197a0dcc5198003092a0da450e8351001a1d9c003828914ba1954530893d134a25d45328b7300fe28147fa82ef0ed623dc47e883d186e233419882370c76328c2078ae280ff003c65e806b8f020cfa01cc00f003a297c65e83731466000c24a837b16b60da450e8351000e19540068a6108761a1433e840713d6299417c828105a21d7401c8631034e01ac0dc8b0a80d70c0c17c876707fe0b7c55b837f16ee1daa01cca3313d60be43b382511d721bfa00ec00f197a1f2c006800f0ece001c1448a5d0caa298465e893d134a25d4535801d00720d441b48373143a28cc1c387af1226244448c8bdf107a202431e863b06620cbc087810d04b206541c48a470d0a19f44f58d1f14c900e65358007001e32f403587df146600e480689eb00fe1b44051407f801e001c65e806b0fbe28cc01c82c105760c0c25f89cf201a27ac174800d14c2007453587db14ca01fc3cf874706060ba4169876317fe14cc50e8387120501fe140800f001a1d9c1448a5d0caa298465e893d134a25d43fd8d6f143a298c1c38c251166244c488891512322f7c46a8c371012070c70f8db904fe04cc1e884bd1d9d00e6535800f197a0034530801d0caa1d9c0d381b50c4a06dc31389eb18e20be43fd8d6f143a1f6c5318387184a299434688b3122624544818281081614a461b852d0e5e07e426f803908cd01ae0078cbd001a298400e8a6b0fbe006a00eca6b0dce1f6c532401b940a28cc1c6800f1576001c32a800d14c22e143d786fb122606d43428b8105761dac18c88ac800f0034530800f197a24f44d2801b1466007435886c70da21b5c1dd8a6301b6000c00387cb14d6028c4f581b51d5605145028abb0632273c5d1838d170a244c45985a710b60fbc26182cb072e02c45674007801e32f400e86d1001a298436380db0776006c519806b000e287403f837f075a026c50282630df62bfa03fc00f197a001c50e806b0f02006c519801d0da2299436b8003001a298436380db14c61b64358899b17fe235438a88e5000a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a0477281370e863544061835106920952018c07d0fae003438f80390d0606d40d586eb0f8e00c452c8659153d00e63ec82c500fa1f5c004800d000e1f1c5178a9513fa2a2454f81b10b32232c13089e0806333c4707402f8a0a03b200dcb0716b1003e4b8824c801b001c3a6874b001a2aa45558a8f000e1d340068aab0e962aa4303800f005e006c541402f8b92002401980210f0a3cb43a9866d1cca27d4061827b053e22a44a882671ef2162a00dc5cf0061003e00680070e9a2aac3a58aa90fb2003c003800d0e962aa43a68aab13b6151c017866d00fa2a0c2cc8009003628a2017c007001a003c4ed85470e9a2aac3a58aa9001228a4017807d150616643ec801b803600c63e38aac805f001c006874d15561d2c5548009005e006400789db0a8e181c51487530062362c3ec877f0ada1f1c556801b0b2e1664541878502a613dc5a688f30a2500c6003800d0e962aa43a9800f005e294c4ed85470e9a2aac0048a2905d20c5c182831b147e28444fb85ab007629d4018878112e623cc76f826c806328fc0bd85470e9a2aac3a58aa9001228a4556801b1b0a140c489883301e100be003800d001e276c2a386070e9a2aac3a58aa9001228a43e38aad005e1f6451f801b1b0a05ec2cc8913122e2a0c55f88c10f0a184c26f80311c560c145f8895c80631d4c5f9880b12b900be00680070e962aa43a68aab001e276c2a387c700fa2a0c2cc89db001228a455687d9003728fc7258d84801f181c00680070e9a2aac3a58aa9001228a43ec87c7147e2ab46c2891310b62afc007823514ea14bc287850d015a006c77280810eda01ec48f401b881608d453a831d183a1f1c3ec80091e1e1d4c73d8cfd0ca2030c1378293003211ec03883bd16be09b443081b504121e9404940198f0603d2007c66d0d021a0c54c8a53123e356c0188a74801b001c3a6874b001a2abc3f080070e9a1d2c55787e3000e1d343a58aaf0f9e001c3a68a4300363964549800f0e962abc00c807d150e2a7433d8f8507ce39ac772891300f6216c36289b113cd006e003874d1526003c3a58aaf003201f4543867b0fc608ec0408a430a5a15743e789df14f23cc47c2817b05ea22f445c8abf1666037c4a9400f800e1d343a58aaf00322a7403e867b14ae1f843f187cf15260dac7c28543031a003c14c899f060a307414c823b0eae290c54e89fb0cc20e6c0d38e35015a006c53c856113be05ec01d82f7009a40ba00dc4150a6e37241bf8f7703720a82007cf85000e1d34521874b155e3964081838d046a14dc53c400d800e1d2c00687d500361954335867d1536003c52a401d9c020044047901f1fd9003e003874b0faa1e0c551878115621bc43c28a85025229dc3c38a2b03c227e43ed87dd16622a441c18a411b0a200c2a1800f122e06e41ff88c117de277200dc0070e9600343c387d514561e14542878315461e0455881e113f2262c4aa89bb0da218b40d387db0fba2cc45488383148236141c38911107a210c2bb8579173e35dc239847708ea04341978353002f2b8c3fa8d2b032d00363ea86d1000e1d2c00b800d18362a6a006c635000e1d2c00681af036a27e400b801b0fba1f6c0d386d10c560a243e480070e96290401c8ab080371f74003874b14821f6c5488d810f9219ac144867d12ee2ac454d8a8507062954238800f0b9e150c2bb88b110862afc4888e611b0a29dc7318a2a802f00340db81b5000e1d2c313801d1536005c37c801a802f001c3a586d10fba06dc31387c9156206d44fc8a410fb62a8c017842114262b6401e89510f52117c15784ab199a21042c5823f12fe005a01ec2eb000e1d2c548898b12aa26ec54283830b9e39ac489891110b6210c74a8b6f059615dc2bc81c102aa022c23b84750fed0076003874b0da21f7400681b70f922ac40da89f914821f6c54881af034e18d40078299003a00e44a880850ff600f201cc0070e962a8c3788a91131625544dd874d150a0e0c2e78c9f122220f442185770af211cc23b8475021203fc5158387173e043c086832f005a0d4c0cb8048805f12947bc83f50676124a00ec627035e06dc0da86d100361bf400e827b0dea3cf200ec29906d21fec1d48c7309620efa00dc7dd0da2390c56486a708be2df44a886f500e613bc00bc28f0e7d003e31a8ab11482284c56c81c505d62dbc5c2885b0de2244c5518e6b150a1614050400d8fba1b44003874b116a1f5454d87c91562005c5098ad9001a1ea44d78aa30de22c7c4898bdf0c5a195433f8db2801b1f74003874b0da200343e487d5002e2b6455888b515360d441b480030f4e28ac24a8405094a006c007829d053e01a200dc74b131625544dd874d0dd62a8c3788b1f122220f4198832f02120844106859300922a1200bc0170da219f4316401785321b440068f790c5a003e003874b0da200343ea87c9156222d454d87dd14821f6c548898b12aa26ec1448977150a0e0c0418aa30b9e0d441b48c9f145624441c38d12801b1b443184007801e32f400b8a6b0392003c65e801714d61f2c0198007053a0a7c0348299140a1d140068a610e3e195c00d8a3305de00740da802f00721ac402086851281010638f80f716e606fa01cc1b514be36ec3188685080a291c07b8b730006117c2e0876b0b2e051c47f82c311820c6401b89ce805f1b7406d86c71592) (ReplayFast.packedGroup 6 0x1d543ec8027002608d401f8009001a1c7c02087c700be030c045826d007210c43c28ef2811706d46ef403980321f5c006871f007209b451c89d5152a288c52689f114160f7421882810cce2b545888913034e07b202fc00f046a009c3ec87c7007e002400c87d700fa27940154027801e1d54004800d0e3e1a047728bf30aba1f5c17483171c560c1418d87c700be01c4040840b084e108c0f38de9004e02b4292860302ca057c34080c31de609543d0879f0f3a39140a54027809e003438f8007018e009c5db8913122e246442d8bdf1182202411187b3138e0f045068a01072a18ea040c19f0a4101c62ae868117e210ac6b884cf050d017e5f983050aba1d547728681001200843c2827b017e0ee2020c7c7063600740078755002601040108785024a09b2020c00f003a004c00387550fae0d8c00480190ef61f1c18d82e9001a00ac13684311dbe10cc77981e716221e7415b862b07be0fec301886d015a00e451c89d5149a27c410b803b0222217201cc04f001a1c7c00380350b32095c2e78b5300ca1a8c48c401f8c1e22f445d8bdf108623546bb801e806b28845448a3714962a044f786e10cce0d9a015c00d0e3e001c5fa80351406009c01585990071004e0098f54803b00743bc8d8a803b1de400e403584462bf47c4403189ca02d40588388803b1f5c00e402b8f56013c02f401d801e19b403e86830d0219543aa8009001a1c7c01a80410e8e0a7c03487d90f8e1ddc018804f003a01c4015859700be086406a852680bf003438f8007004e2edc4898915122e216c5ef8c371182088c12082a717d2017c5f583c080e3000c15787a500e100ae4ec82c2803b003438f809d056200746b7802b004e2edc0568913122a149c42d8bdf186e102c111863b054d01c6202863080831f6402040658e3e2e445b3405f801a001c4f989ef13d2173c68840418f061e04336807d0d061a0432a8009001a1c7c003804f00622edc0138913122a245c42d8bdf186e230411182411c6e0a9c507898115a6242414083c70b3227ba01ac00f0cda1a0c3aa82991c6a202c05680348073288451b8a4b06ce27ba018c6830d0219b401840358f061e04336807d0d061a0432a800f0eaa0024006871f0fb21ddc3d082bd013a00ac018c9e115122a5410a8a448057001c1b1800d0e3e009c01585c90a42102c0188835105e2334599863b202e2eda018c1590b9e058a015c00d0e3e009c00383631866244c48a8917106630dc460815902c60a9c2cc8d110c1e0ebc518400f801e1d5c18282990056362c018866d0d060e7c71a80d7011e30c43d082bc8063003c182802b1b161f5c14c800d0e3e08ec2b681ab0736010c0db825500b20dec15e8031014e18a4034846f03c500c63158255080603a2015c00f060a00ac60e8031015202945ad8069018618ac202805c80630c1414c8757057a1e843a3402b801e1f5c3ec8299060a1d5c3368683005620a41cf818b0eee3692015c0090fae00c40078757060a25ec3ec80810cda1a0c03e802b06f62d6c00182b9014a18c420280690f4225ca015c7ab19e20a6415d81af1c6a02b43a3800d0e3e001c3a587831866244c55f8bdf0a1e3d6471c8387044d003e3ec802b001e00e401887d7146a28e401a8a3080731a0401c4035800e14bc2ea87ab0012013c5bf8913157e1434205831d001a308c51d8d31183a00f4136402b80621eac004804f0fae003438f8007005601f46938cf11226245c42d8abf118200d434086831a1a36bc5b58f5904822fa42cc89ef185a29fa01ac7d700621eac006871f0012013c6938915186e244c5ef8abf10b601f4678800f063a010401c801916d6009c02f81b500f60e3c0f480fb006a0b0a02fc00d0e3e2fd412082a71a0e0a1201cc0391dc9010618e852d1a1a1dfc01cc743018609541bd83488057003c18e80310f561f5c004800d0ea619b43b680c3183a343400c803d04da102c01585c919e21e144a88e811de500ae4c68913122a2afc61b850d14de292453989ed0dc2044a007c0310f561f5c004800d0e3e001c3a58f1500821f6402780390baa2dfc489891712322afc46088090056355c1ce850d19ee384c4d682c70816003c3a9866d19fa194406181b904de0a4c02f8be5138e02dc0bd8c6f06d9017e33682e912e239ec0da8c27041211842b6400f8062010400680090fae3c543ec80390baa1eac0278b7f12262afc3c9839d00fa033c4e3800f063606d403d841c80731eac027871f14720604511803910b6102c4898d27184a013636e8cfc8083281c3ec80408093244441e884311aa35dc2bb80971c3e11d405140418012287c0188391001a1f5c53789d11e2a1eac38f8007146a010403e8d2719e229b448b859911820362020c009143e0e443a9866d008229cc3c186c70dd609ec3158f3d03ca1bd2020c2ed02f61b846f28b85123206e44048ea507a227b413a831b166d00c63eb800d000e00c433680410532226c4bd87d90f8e2a5402482d70b323a341954049853219b444d87c713fa1d4c3ec82c5119609c4746880a808300c433687530fae003400387d90f8e2a5474c8185063a3b9460e8a59007a27f4136827115123a3408a826a807b06d44308b5b0f4a32c201cc9d50302282c42f80b900bd00c63eb800d000e00c403e80090e3e1f643e38a951d322a7c0d8818514b2)) (q (ReplayFast.packedGroup 6 0x8ec1cd856d034e1f443f28f8514862d644248b3311423a442f28952804f001c3a689fb0076003433385311cb209b405c82f10816144445388ab111a209c0178448803b001c3a68009003629e452b80070e9a01f45438a9d0a6200340238f850fa22a4c1b585cb1b89006e0078009000e1d3452b800d0e3e08d401f801d148600ac00d89fb063606d40f482090116091c806401b801a001c3a68a9d0cb201f411a89df0eaa07ac013801b109e1f444608a9306d60f1a015c01d000e00243a68a57001e08d44ef854b007e004c3aa800d0e3e00e44fd8667006a00cc1a18f85005a0c14136802b086215642f38ef316222e243c781b712920c1c39a858c80730c6c0da8861041209240454035800e1d34004801d1486295c007823513be152c00680350fa22a4c1b584eb078e22f445f8529111630dc0314035800e1d34004801d1486003c11a89df05ee295c006866703d6004c3aa871f1f0a00b41828e5904da0f9c1c684310ab2079c58881a716b221245998adf1bca00d420d402d81c6326a00ec00700121d3452b800f046a277c2a5800d0e3e1f943e98a931f0a007454e802d06d6063469788bd1172222c59987ad0dba33f44b7840b036a3b9c33389fa805b0024003874d14ae1f9400787d3003a2a74006871f007227ec333802c80730c5c3e98343046a00fc00981b510c2309c4cf81d5048a2c444b78f790e8a3db4093871a805b003c18b87d306860024003874d14ae1f9400e8a9d001a2a4c2758f850e3e08d44ef854b00261d540f5802b05320e6c6e681b7154a1b8401687af06fe2d7c38b82df01a6099c034829103121014742402d922624544458c371a8224d4394402b83d608d43aa871f04da3f4c2058431130a3bcc444878f16663794552401d8c6a01f4015400f8012001c3a68a570caa19b4341800f003a006c3e98755000e1d34004868313f619b454e86551486009c4248b1500121954003874d0cda2a7434189fb0eaa290c013884f106e212456f89df05ee006c01d854b137e2564006871f00720c1414c80d11b1601a471a83eb0e8e02b43c480ed01de2a94415809f02e22b9c209802c80731d54003874d001227ec0068e5913ce35b414d8035987e2a92013c0070e9a277c17b803b001a2d645e881a7037207140598e5880371d54003874d13be27ec03e8a9d001a1c7c7c283e500561f9452180270c7a2fac0dc8e591ce20c14743837f034e006c3d74027801a1c7c003874d153a01f401587e51f0a233448a802705360502015cf85001a001c3a68a9306d600d2013c8cd122a234442580070e9a2a74006871f07ca3e143aa89fb14862d643d781a7030d007600380090e9a295c00789df0a961a0c4fd866d153a1954006871f14f224bc20a8e590eae0c1414c8d8b1c6a02b428888a70e8e23347d984c10f120f92007c0070e9a0024336807d150e2a7432a8a57001a1c7c0078a790a62105400e88a7157e233445e84c107ca1f44549836b121d0076003874d00fa2a1c65b8b7513823e12007c683008a19b403e8009000e1d3454e865514ae0034007801d004e396401587e50fa62a4c1b58f85006b0634688402b86a21d5434189fb0cda2a745218cf5188228b2013c5610eaa0c7414c8bed01960ec40ae861d0a49007618e80070e9a2a740068aa5004e0a641d8801d02ba1f447c24027800e1d3454e800d154a1b7c4fd871f1cb2009c6b6835d17be290c0ce88e70fa2044c549400f8eaa001c3a680090d0627ec336807d153a1954006871f001e0a6c3ff8c3f0f1a2a947c2801d1cb206740e287e51e860634549401d81961dca007c7550d060114003874d001227ec336807d153a1954007801d1016009e003874d154a27ec54e800d1cb240946b68f8511a21f4c62d89e6803b0034003874d154a1b7c18e87450f2a0aec3e887d3034e057452180e71cb1003e18e85610eaa19b403e8009000e1d3454e8a57001a1c7c00780270c6200740db81af0e8a1e246ff83491f0a029402e8069090611e41fc87e508163002013c0e51b9500762b08755063a1a0c022866d00fa2a7452b8631036e3cf44b38c31101614840f382b30b92120c083805d0c3a060c549836b13ce006665d8be8801f188c3138f7905761d1414e81e71ee60fcc29385210192268c0054009801a00240078755004e006432a866d0d06007403e8045063a15843ec87d70f8e05740158783006a35bc01c833702a100e60548d5e806b1b1c3c1804f0e3e0d440018d51006a120c0f38de8806b1a9c35686dd04160edc4898911122a216c41e8c3704460cbc50d8a188033009c007800d0e3e08d401f87d900720c1400c81b5201a0de40454019808201f401c87c705320c1400787550fb2009c0098235000e1f5c1b1800900320e6c0688e3503c602b440583fb07421e846ff809d006a244c63288330a0e05642cc8162806b003438f803507ba023a01ac00d000e00d42cc805f13fa056c522405f8b9e1bba020c0390f8e08ec14c8305001e1d543ec8027046a001c3eb8363001200640068421113639943d0879d1bfe18ac04e83fb0082017c1bf8b5f0a3a192c36e808f006a16647398256811f28e454a8c251445017e006871f00be2a541ee87ae80bf003400380350b322d2c12b40419226245463285070082166401a40419472275452689f105ee00ec0884039801e) (q (ReplayFast.packedGroup 6 0x69c52a834f0b220cc419782810cce2d6453b820f079e104410e4011800e1d2c0048f1f0db2030c008802315090046003874b00123c7c1bc81b70db2015c02d800d0186006c3d487df0e8a2904013828113f21a1478b80110811009e00480070e96003c551800d1e3e1f2c55886e106f21b6400d87df1482309448888d51c3e24644048915186e210c4898bdf10b606dc3d4874505760ba41c382c10186195402b805b045e181c4c5895513761c7c39783d102662ba441f8893004e02ac0088409087619bc2768a9b051a177c04d88b2804f0ba4003874b00120374181817f012a284a010c685063235ca00dc597000e1d2c0048f1f01860de40db86d900ae016c1fd800d0f962ac40078aa30dc21f7c520861f0c2e0e1c61289131222319442d884311aa387c00d89f9004219bc2298f670532012c1608099074a02742a085068043001c3a5800913f2165c78f8379036e016c117898b12aa26ec006871f08121a3400883eb07e6012c7e78a1314ee3a542ee8ae30af1006e32a88610d0a2494204801107e600aa007c0070e96002478f87cb1562003434787830d8e1f7c520800f1ade16cc30f85bd0c2e31c42dd8a85045e06dc0618d430caa006c0138a2b004227e4430868515362954204812900220fcc53b802b9e2e1d0c290402799fe086c26a86f48043003414080070e9600244aa89bb0e9a0e1c6128911122a20f461b8bcb0e5e127435e88dd10360d54085833080371b743738945153619bc7bc400f8012001c3a58f1f0fbe29043c187cb156200341a8836906f628ac1c3800f13ba006c4fc828105ee0f2c4398871107a2ccc1978c2504161b74575401b800e1d2c0048f1f06d228ac1c383510d8e1e0c00681b510c236ec6b58a9b0d0a009a007c009000e1d2c78f87df14821f2c558836914560e1c3d3837b06a21b1c3c1800d001e006c509802113f206d418c803d1ad62a6c013cf790dce1ab4612820b1a6d00861a882811baa256c438820b16662bac36e8c248037002478f80070e961e0c00d8421153500763c189728037001c3a5800905323c7c1b4800d0f962ac43ef8a410f4e003c52a8a2b070e1e0c63d8415010e29da007c36914560e1c001837b06f20d443638565061a101c27882ad0cde35ac25b89f9153606bc15a82b909060a0467a86e700d2284c61280c512320404404816f079d0026006871f000e1d34004800f08761a0400d89fb003a3b9411a876d12561d4453c8a9d00fa3e141f2865b150e211c706401d800e1d34004801b13f6003c006801d17e60ba418b83051486396401087d11f0a0e3401380ad1cae216c48987af0dba1b9c6b88a9c804f0e3400680070e9a009c42d89130f621ebc2e486e707c22a72013c38d15ea2c5c54e4021801e1a0400e87550aba00245f983051cb2001c3a6831714860ba400d804313be27ec006871f152601c4040854702f62a7403e840b0cb607141b5863f1192233c4688b411182212c62d861517a20b3426f80e104ca08b200ec009000e1d344ef801b13f6003438f8a790a6a00745218021152605ec01387ed00662a1c17a85cb117a231455f88090a1e17947524027800e1d345498a4313be29e429a8e59024200cc543836b08f90086003874d0012290c29a800f0d02158c11d87d11cb23e1405c838d1352307c42f885b0bba20744898a870a221ebc010840b0099007600480070e9a277c18b8d8b0fca00243e98f85000e1d3453c8535001a1c7c5498f31003a1d4c3ab8a9d00fa39641f28a87017210b200ec009001e0c5c3e98f850786001c29a874d003627ec4c789bf12b2003400e8e590532009c4898911122e2afc41e88d51182143428780b70b5233dc20580ad1c6a2d7c5b28cfd074628b436e84b90e122a9404b807e804f003c3408009001a001c3a68b7f0f5a0dfc36e86e71ce22d7c54e81df1c320334214401d800e14d43a6898f137e003405c8bcf05e222ac55f8c5b122634041cb8af7059a1eb41cc81b90dba317c54e401b801e1a0400480070e9a0c6c0da807b1cfe336c0338bf31b16277c2968a9314f2006c3e987f91f0a3cc400e850f157e244c5bf8f251fa5007605680b91cb240341ec8b5e8037001c3a68a79152614b473f89df0636003438f8a430fda05ec01982f5150e0dac45e88bb0b962afc4218c0b0a1a24dc2bb8e59081602b42388299201a2d7c5828e090f7a1efc030820908c61372007c009001a1c7c007801b003a1d4c013831b036a33a44308c27162212cc1f9864b0056041401680390fda03ec3838e4d0db500b64cf829b10c2309c259831b1e4a33a43e982431f320aa471380f9040d00ae01f856d0fca00e2013c01d0ea6001c3a68009003629e4007801314ae003438f802b068600b44ef8027060a0a6411d8dcd0ada187c30c83070fca092c2c6402d8012001c3a68a57001a006c53c8531005600cc7c28411068628b4007801d0ea6004c4fd898f0e3e03740828a930fda3cc41e1802d154a373472c826d156a2622016c4eb0cce14c46448913122a245c55f8c371182143c1d986131afa3e32015c01d000e00243a68a57003629e4298800f00260034543802b020a2a4c1b585cb121e22f445c8abf1666143449b840b015a09b467e8b5f06fe1ef4748402b800e1d340048a8714ae00344fd8667003a006c53c8531001e004c4ef8027060a) (ReplayFast.packedGroup 6 0x1b1c36b8cc1154622bc38a8109150a0e0c15e80110fde2ac41ed85cf0dc2266c2bc882511b1004600480070e963c7c00586c715460a6c3c381b513f2069c00687cd14820a0473e833f1536284c36f865b043d002e00480070e96069c0da81b7035e3c7c3c3836905360034007801114821c7c3f789f90502006c3fd813d00ba129c258862b0caa002c5518e7d067e2a6c50986df043d002e4fc873d0d5a1a9c74986dd0f6a1c1c3868a9b12ae002c10f816105ce284a00dc009001a1c7c78f800f00221fbc14d87871e1a01e2008c0070e9600340048f1f001e06dc3fd8951150a165c14d83690f0e06d44fc81af15221f3455885cf002201e4012837f07b61ec415e8913122e051c5ef88c100ba2fa425884a714aa18ac353866f0caa1b7454d8beb00ea284a008c009000e1d2c0078a911e3e1fec4a88a850b9e165c3c3800d021204f42bc805d1086129c48887ad17921b743538aa2801f0024003874b1e3e004451587df14820a6c1b4800d0f962ac40078aa30dc225544dd874d00361fec2d98c71150a08bc0db80c30c620b0415d82e9004227e414080271222246446a88091c3e00ac1e5813306b100ae14d836905820dfc56c80790122012a013c0070e96002478f80111456006c3fd85b3150a1f7c0078aa30f962ac40068de51ac2009c56c401b80123c7c003874b002228ac14d83690f0e00343e58ab1001e2a8c37086b10dae1b6400d862905821c5403c834d06fe082c6f2865d0d31006e0048f1f000e1d2c0088a2b16b61f7c0078aa30f962ac4006801b11ae24546f2837f15b201e408e8a851ac2009e7378a768037002478f8b5b025a001c3a5801114561e8c36c86d70d621f7c520829b06d21e1c00687cb1562003c55186e112aa26ec3a6899b0d320dfc1058de5181e0d3448c8a85130e1c544048e1f0c5e0af40da82e913f20a041e5823306b10046008800d000e1d2c0048f1f0f962ac40078aa30dc2181c4c589551376006c31586310caa00ec0d381b5036e27e46388de51222245448c883d11aa30dc40480970fbe29045e586b5004e0d441aa87a915d21e14542802b0d2a11dc23a8335021a2b8c56581bb032d00ae00480070e963c7c00d80110c6206dc63886070c5600ec0da89f9001a1f2c558800f15463794488883d1232202437088d5012e1f7c5208915186e19545e586b5004e0d443d48785150a210c34e802d065a13fc2bd4027801a0a04003874b001225544dd833107960f3c17b812f029e205200dc009000e1d2c78f87cb15621ac45ad812d003606d44fc8039001a001c3a580091e3e1f2c558800f15461b843038955137637942d38911122a235461b8097004e2f2c140866700561cb2013c009000e1d2c7698f1e8037002478f86b100220034003874b0f962ac40078aa30dc218bc32a803b0036309c4fc8de5122a30dc5e58ed28037001c3a580091e3e00ec3e58a9b039a2a140048f1f16b61ac400680070e961f2c558800f15461b8458f85a7004e2442008c0070e96002478f803b001a1f2c558800f154631dc0088009000e1d2c00d8a851e3e0fec769802d801a001c3a580091e3e1f2c558800f15461b844c58955137630942d389110d6e1ad442188d50d3a083c016857d0af617842ef85a2805b0024003874b001e2a8c0068f1f0f962ac437088d50d3a083c108898b12aa26ec38f810d02162b8c3fa83f1103e102c25c84170832103453b8a9b14aa1d7c337847a80230024003874b00362a140068f1f0f962ac40078aa30dc2262c4aa89bb08ee11d42398011034e06d44fc87df14820e1c6128911107a235404b802d065e0cd40988017821a005a016c00d000e1d2c0048f1f0f962ac40078aa30dc2309448888d5012e245461b883d05020e1c239847508ee181c4c589551376084434a8ae30e561cb4198866706aa2252008c009000e1d2c00d8a85005a003c551847308ee319478f801118e20fec00687cb15621b844c58955137618b432a802f00ba101c202803b1bca244448a883d11aa30dc04b803504221a54571833106a21ea43ef87450e562904140835513f21fd45e38f16806b001c3a58009131625544dd8f1f065e0cd401a835115c60b843d481910e8a2b34034403b8f962ac401cc3871da500d600380091e3e0cbc19a83510aea1ea428387451fa900be0168009000e1d2c0078aa308e611d423b8bdf18ca3c7c0088c7107f600343e58ab10dc2262c4aa89bb00b204b41bd845f0e8a1f7c1608a41013a02a41c38c25122220f446a8027012e1a5419a810d021e15d40e3850702d22a6a016c009000e1d2c0078aa3001a3c7c3e58ab10dc21ac45ad8629004e24446128ed2804f04b400480070e96003c551847308ea11dc0068f1f0f962ac4370898b12aa26ec42188d5012e1a643fa8211041e1fcc571881f0bc215e4281808d015e02ec4ee8a130152364200dc0091e3e0044638800d000e1d2c3e58ab1001e2a8c370860712aa26ec3c287df14823094488891511aa30dc04b801b0d622d6c3d286290d2e04b4238802713f20a045e586090cce00ae24b84bb1129009e00380091e3e1e14007800d0e3e1d3480680550b15006e00680070e96002478f87cb1562003c55186e10fbe290461289191012244441e89130a520e1c4e58785002231c4303898b1376117c3d48dbb0c5a101c252835113f2)))) (q (q (ReplayFast.packedGroup 6 0x115410181b90c862bf45fb4025840227fc0d08c7c8037284c548898b12aa26ec4ee82511c2e05ec17682c1013a141c59f889f09d2204a00cc0070e96003c004800d0e3e014c1c18a8514822a444c58955137633cc45c8be914aa0ab44ee825102f60062005c6710015005e36e86df153619c43ac800b8232192a002c009001a1c7c007800b000a1fba005c00b0dba0024003874b148200344fc828100023c7c1bd80fd00b2284c0078a9113ba0c9c6c583211c6601a4515801b070221c46d3400580123c7c3c0800b0dba001c3a58a13148227e4175800d050200041bd80fd001e1c7c0298383150a2a444c58955015200141608a2b0e860a741c08069003622e447188711baa0d4c0128a55002e100c53b8d6b175a0a545514025948227e4140871f0876199c4878be9177229dc2e486b10f8a18b462a816b0d19006e00480070e96284c52082eb001a1c7c0078053150a2a4456f88a11ece2fdc0dc8c5f0ca6295420584310a862dd453b400b8012001c3a58a13148227e417580011e3e0dec07e800f001a1c7c0298383150a2a440058a550cce13ac089802b11ce238c4768a7710b62f7c59988c117d639ac5f4803715362ac42e489dd0eb202a400282c114560a745d88edf18ad002e00480070e96290400689f90502000478f837b01fa0164509800f152215cc0058a77002e27741938d8b189a0b0c0348745028e38cc21184031ade1ea451583f915461ac41c084711b4e1a5c469887080330024003874b001e2a444c589551376183c67988b8802f0dec02c855f01520b0464b81e70846100c1fc8d6b19c5002e00480070e96000478f837b01fa2904007800d1522262c4aa89bb0a5e172c60589dd015200141608a2b053a01a42018d6b0c6218bc55186b10caa33cc4718bca80030024003874b001e2a444c5895513763c7c00681a7036a06dc4fc800b1456005c0198a850706006400d8a77156e172c0138635004a284c3e68a4118160e04175802b14aa19bc186812d00522b7c450883917ee0b2c2868577037a02f4000402985d60e0414088b9109221c45d6857f09c613a42fd880f159600a40e081f08057243c42a8112804f002400b8f1f0f02009a00dc0091e3e005c3c0801b004f0cfc003874b001206d44fc800d1536196c00c80171e3e002c5158a1317d6234462d8f670f9a290200dc009000e1d2c0d780191e3e005c3c08033001628ac0da89f9034e003c548800d199a108414f82ab055e0acc50980691dbe365c32a86270c4a19bc1fc87a914aa01143e684a7148217041c082eb0226050c473852910b62d641658c1913b900660048f1f002e1e04003874b035e003436e801b15461b7c54d8759003200947788027024a29da013c00700121d2c0078a910dba005c006801b15461b7c54d8759003206d4012819918be29542a181af1de2102c0198383150a172c2868abf117a243a012c017001201ac78f40198012001c3a58f1f002e1e0400c833f14250066003874b001206d44fc800d1e3e1b7400d8aa30dbe2a6c00b87cd14820a04007806f00e61d6437286e300660e0c542800b145606bc548898b12aa26ec1c082eb003216c413c86550cde194c52a840b004a0b240de802710ee22fc1c58da7121e030453b80891dbd009e00380090e96003c5488543001a13ac0da89f914820a0436e801b1546005c0198383150a002c515898b12aa26ec61b888d17720b3c22286b50d221a4c1fe8ae3066a0c442bd40258702217442d8c3710ea2ee41c586b502450066003874b001206d44fc8f1f001a1b7400d8aa30dbe2a6c00b87cd14820bac38f81b7052e003c03780730eb206bc005822b00660e0c5158a910fe209cc2e482a5037235c45fb801914a9006e0048f1f002e1e0401980070e96002c51581b513f206bc0db81a7001a1b1c79e86a90f9a082c4c88225148201cc14086f50c56195419f8a1305d6256c1a88d6f094e33542638a9b1f4a3d9a00bc00b0012001c3a581af036e003c5488f1f001a2ac400b86dd0dce1b8454d8aa30f061b1c19c8f3d0d522a141c18471044a173c2bb807310861bd445d823d17d2295200bc009000e1d2c0078a911562002c78f801715461e0c36383391e7a2a141c184710881005e0068009000e1d2c0078a911562002c51581b513f2069c4c5895513763c7c00d878516622a141c187ad1222210c46a8d770aee2e7c2bc80971c3e11dc23a801680371a3c0068009000e1d2c558800b145606dc78f871f0e9a00841e183730036004414c8a85142601544a883910b161ea423886b10b4d0086004800f0516003200dc009000e1d2c007800b145606d44fc81b71e3e0f0c1b98011150a25443d486d70efa277400d8f191cca02143af8a1315360e4417884348037002400780070e9606dc78f837300160f0c0088a8512a21ea436b877d04a227745ad812d0d6200345488a2b036a27e44c5895513761d345e489131222245448b8abf107a235461b88c1012e1a5c34c8d2d08e2083c52a801b0b4a34d43fe886906b600846b383310212164a010c4710012003c1288625000e1d2c0db8f1f12a2003438f84b9098612bc28681a90a3229da00dc60f02e61832008c00d0012001c3a5800f152228ac4c5895513761d342cc85cf00921eb2005c009000e1d2c0d781b7001e2a4478f800d0e3e1e1c1b4829b0016) (ReplayFast.packedGroup 5 0xc0400c86330116101c01f40198012001c3a58f1f000a0a64006800f00021c7c0298383002a0dec5ad800b06d20de4001801d152229041a889dd003e27e41808de915463e5c0eb83c91ca228ac32a8685003229542b885c90a4a115a00ec2990606364405286310c5a101c2028069039e00740d282df04d208a200fc281123621e446083c714aa101c3184015800e1d2c00480050532003c006871f00a60e0c52080011522262c4aa900d05820aec4fc809d05d20c0c14089dd04a212fc0bd80211456005475283d304ee0e141a9835519da2cfc30a83fb117e007c61b86b117ce1cc200ac0070e960024006871f001e0014000829905820aec18184bf004228ac12889dd013a014c1c18a41152221d443c8c651182141c1e383fb14aa005469d8a9a80432db43f7401580120004003874b1e3e007c5ad862f0caa04b43588d6b154629040078a91000a0a6415d830313ba05ec128800d201a27e414082e90e3e014c1c18a851316255436f80150032213447388ed0ba20d4c5ef88c103863b1a00fc0010c61006600686df0012001c3a58a41001e2a444ee817b04a21c7c0298383150a262c4aa89bb003d0016006871f00123c7c0078053000200145ad8019003618c42f7808280372d6c3a28631066e1ea200cc0091e3e00145ad80010006006c00c829d053e03ac318401b80123c7c003874b00060da40028b5b001e003438f80530706000454887810f062cc43188ab100ca101c52a4019800e1d2c0048f1f001a003c000871f00a60e0c0028b5b0e8e002e38f8053150a2a443a187410c62020c00187ef080e248c3ac8a550b96371454d40058012001c3a58a13001e003438f8f1f00a60e0c5428a4100022a441bd8005004a2774128847d14ee002c3ad87ee8017002478f8001002e2004005401786f6015c3638d6f1ad63eec14e825c8017002478f80210f021d1c003874b001a002478f800106f603f400280211546005c51580250e3e003c0298a8515220a74034800b10c2309c33881190d62100c34480190ae20cf42e58a768017001c3a5800900023c7c1bd80fd053a01a4006800500422a8c00b8a2b004a2774509800f0e3e2a6c00d8dbb0c5e002c358840307e61eec03b85711855006e00480070e961954342801b14a9009618c8cb08037001c3a5800f0012003438f805307062904548898b12aa26ec17683c7117a216c5ef8bb1194600c431d400b8012001c3a58f1f00020dec07e80050042002c54d800d002e1e045098a4114560e0402b812d001e1c7c0298383150a2a446dd862f0d620fec00c85c90b9a172c2e887c514ee014462a802513ba006c176840b16ae)) (q (ReplayFast.packedGroup 4 0x6c0418a550f9a35bc3fd8b3100ca2ac2005c0091e3e000c1b98001001e002c6b789bd002e1702005c0070e96002400a829b14560a7c3a28a131e3e000c006871f0e9a2a8c00986b116b600643e6800b15621b841c880110b4e2a142388055022e2eaa00cc00900261e8c78f401180060f0c00686e1002100560048f1f00060dcc000800f1f020aec18a84bf003237b400a40198f061b1c6b589bd0105005600180070e9600240008f811e3e0dcc15d8315097e2a8c00986b116b63eec005401380123c7c00187cd000a000c1e180070e96002478f800d15621b840088a851e92008c1ea4005800218b4003874b001a002478f800f1522000400180050dd60dcc35886d716b61b647a380fd0c5e100c034829d183a3e047dd877d097e37b4005c00d0012001c3a58aa31e3e000c3e68ab10dc2284c1e1871f0e9a28ac0088391150a169c02a8e20800b1bac551837314aa004c275862d0d621b5c5ad86d901fa01a431783f31e8e284c00289f90cce002c3a183211f021df41ed84bf0f9a01e45588a2b0dc231fa002c373004a00fc002400b942607ac3338d7b15361b7c6018d6c800b0dcc189900d03d201b4316400380020024003874b001e2a4478f800d0e3e29040298383000a00541a8836906f20dec0018b5b001600744ee801f13f2) (q (ReplayFast.packedGroup 1 0x40018373000a0a6479b400580123c7c000800b0dae18c40048f1f00161b5c02c8005000e1d2c00183730002003c548800d1396101c2028b7d0706) (ReplayFast.packedGroup 0 0x91e3e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1095575 : (runProg 6 (evenMask 217) (s1095575,get4 s1095575 0) p1095575).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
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
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h58 h90 h105 h106 h113 h114 h128
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1095575 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3331,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z999,Z4064,Z999,Z999⟩,(R Z1718 u50 50),Z2430⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3635,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1181,Z4135,Z1181,Z1181⟩,Z1883,(R u114 Z2687 114)⟩,⟨⟨Z576,Z3864,Z576,Z576⟩,(R u90 Z1403 90),Z2135,Z2837⟩,⟨⟨Z766,Z3967,Z766,Z766⟩,Z1535,Z2305,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3384,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1045,Z4081,Z1045,Z1045⟩,Z1772,Z2483⟩,⟨⟨Z434,Z3716,Z434,Z434⟩,⟨(R u121 Z1255 121),Z4158,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u6 Z1924 6),Z2734⟩,⟨⟨Z619,Z3901,Z619,Z619⟩,Z1419,(R Z2217 u105 105),Z2863⟩,⟨⟨(R u65 Z832 65),Z3990,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1564,Z2335,(R u128 Z3188 128)⟩⟩,⟨⟨⟨Z187,Z3472,Z187,Z187⟩,⟨(R u70 Z1091 70),Z4099,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1804,(R Z2619 u59 59)⟩,⟨⟨Z496,Z3762,Z496,Z496⟩,(R (R u90 Z1320 90) u122 122),(R u7 Z1968 7),(R u114 Z2780 114)⟩,⟨⟨(R u70 Z673 70),Z3919,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1466,Z2233,(R u121 Z2935 121)⟩,⟨⟨Z903,Z4012,Z903,Z903⟩,Z1586,(R Z2377 u106 106),Z3256⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3579,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1142 71),(R Z4117 u106 106),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1840,Z2657⟩,⟨⟨Z529,Z3823,Z529,Z529⟩,Z1371,Z2016,Z2808⟩,⟨⟨(R u71 Z723 71),Z3940,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1510,Z2259,(R u121 Z3040 121)⟩,⟨⟨Z945,Z4031,Z945,Z945⟩,(R u128 Z1626 128),Z2398,(R u128 Z3307 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3339,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1003,Z4068,Z1003,Z1003⟩,(R Z1741 u106 106),Z2450⟩,⟨⟨Z368,Z3652,Z368,Z368⟩,⟨Z1194,Z4139,Z1194,Z1194⟩,Z1892,Z2691⟩,⟨⟨Z580,Z3875,Z580,Z580⟩,Z1407,Z2170,Z2844⟩,⟨⟨Z787,Z3972,Z787,Z787⟩,Z1539,Z2317,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3390,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1054 u69 69),Z4086,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1778,(R u114 Z2586 114)⟩,⟨⟨(R u90 Z459 90),Z3722,(R u90 Z459 90),(R u90 Z459 90)⟩,⟨(R u121 Z1261 121),Z4162,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1941 70),(R Z2748 u113 113)⟩,⟨⟨(R Z628 u69 69),Z3905,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1428,Z2221,(R Z2880 u64 64)⟩,⟨⟨(R (R Z870 u26 26) u50 50),Z3996,(R (R Z870 u26 26) u50 50),(R (R Z870 u26 26) u50 50)⟩,Z1571,Z2342,(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3508,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1099 70),Z4103,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1823,Z2639⟩,⟨⟨Z507,Z3786,Z507,Z507⟩,(R (R Z1344 u25 25) u59 59),(R u71 Z1988 71),(R u114 Z2785 114)⟩,⟨⟨(R u70 Z679 70),Z3924,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1477,Z2237,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z913,Z4018,Z913,Z913⟩,Z1604,Z2382,(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3602,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1150 71),(R Z4121 u106 106),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1848,Z2667⟩,⟨⟨Z545,Z3829,Z545,Z545⟩,Z1375,Z2025,Z2812⟩,⟨⟨(R u71 Z730 71),Z3946,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u90 Z1514 90),Z2269,(R u58 Z3066 58)⟩,⟨⟨Z950,Z4036,Z950,Z950⟩,Z1634,Z2410,(R u128 Z3312 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3353,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1022,Z4073,Z1022,Z1022⟩,Z1751,(R Z2459 u64 64)⟩,⟨⟨(R u65 Z399 65),Z3670,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1212,Z4144,Z1212,Z1212⟩,(R Z1902 u69 69),Z2703⟩,⟨⟨(R Z601 u5 5),Z3882,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1411,(R (R Z2194 u41 41) u59 59),Z2849⟩,⟨⟨Z792,Z3976,Z792,Z792⟩,Z1547,Z2326,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3433,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u6 Z1060 6),Z4090,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1786,(R (R u114 (R Z2592 u113 113) 114) u122 122)⟩,⟨⟨Z477,Z3737,Z477,Z477⟩,⟨(R u90 Z1301 90),Z4166,(R u90 Z1301 90),(R u90 Z1301 90)⟩,(R u70 Z1949 70),Z2753⟩,⟨⟨(R u6 Z641 6),Z3911,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1451 u25 25) u61 61),Z2225,(R Z2885 u64 64)⟩,⟨⟨(R u90 Z882 90),Z4003,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1576,Z2357,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3515,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1105,Z4108,Z1105,Z1105⟩,Z1827,(R Z2644 u113 113)⟩,⟨⟨Z516,Z3792,Z516,Z516⟩,Z1354,(R u71 Z1997 71),(R u114 Z2790 114)⟩,⟨⟨(R u7 Z691 7),Z3931,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1481,Z2241,(R u121 Z3026 121)⟩,⟨⟨Z928,Z4022,Z928,Z928⟩,(R Z1612 u64 64),Z2386,(R u128 Z3296 128)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3614,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1156 71),Z4126,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1852,(R u114 Z2677 114)⟩,⟨⟨Z553,Z3849,Z553,Z553⟩,Z1383,Z2048,Z2817⟩,⟨⟨Z745,Z3954,Z745,Z745⟩,(R u90 Z1519 90),(R Z2275 u106 106),(R u128 Z3085 128)⟩,⟨⟨Z972,Z4040,Z972,Z972⟩,(R (R Z1661 u41 41) u49 49),Z2415,(R u128 Z3316 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3376,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1035,Z4077,Z1035,Z1035⟩,Z1758,(R u128 Z2467 128)⟩,⟨⟨(R u65 Z411 65),Z3708,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u121 (R u90 Z1246 90) 121),Z4154,(R u121 (R u90 Z1246 90) 121),(R u121 (R u90 Z1246 90) 121)⟩,(R u6 Z1915 6),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z612,Z3886,Z612,Z612⟩,(R u90 Z1415 90),Z2202,Z2855⟩,⟨⟨(R u65 Z821 65),Z3982,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1558,Z2330,(R u58 Z3176 58)⟩⟩,⟨⟨⟨Z141,Z3439,Z141,Z141⟩,⟨(R u6 Z1076 6),Z4094,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1798,Z2613⟩,⟨⟨Z484,Z3758,Z484,Z484⟩,(R u90 Z1312 90),Z1958,Z2767⟩,⟨⟨(R u70 Z664 70),Z3915,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1457,Z2229,(R u128 Z2900 128)⟩,⟨⟨Z898,Z4008,Z898,Z898⟩,Z1582,Z2365,(R u128 Z3244 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3574,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u7 Z1122 7),Z4112,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1834,Z2653⟩,⟨⟨Z525,Z3808,Z525,Z525⟩,Z1365,(R u71 Z2003 71),(R u114 Z2797 114)⟩,⟨⟨(R u71 Z714 71),Z3935,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1506 u26 26),Z2255,(R u121 Z3036 121)⟩,⟨⟨Z935,Z4027,Z935,Z935⟩,(R u128 Z1617 128),Z2390,(R u128 Z3303 128)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3618,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1170,Z4130,Z1170,Z1170⟩,(R Z1874 u5 5),Z2682⟩,⟨⟨Z566,Z3860,Z566,Z566⟩,Z1393,Z2061,Z2833⟩,⟨⟨Z755,Z3959,Z755,Z755⟩,(R u90 Z1525 90),(R (R Z2299 u41 41) u61 61),(R u128 Z3096 128)⟩,⟨⟨Z977,Z4045,Z977,Z977⟩,(R (R Z1687 u105 105) u113 113),Z2422,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3333,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1000,Z4065,Z1000,Z1000⟩,(R u114 Z1722 114),Z2432⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3641,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1184,Z4136,Z1184,Z1184⟩,Z1884,(R u114 Z2688 114)⟩,⟨⟨Z577,Z3866,Z577,Z577⟩,(R u90 Z1404 90),(R u58 Z2136 58),Z2838⟩,⟨⟨Z777,Z3968,Z777,Z777⟩,Z1536,Z2306,(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3385,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1048,Z4082,Z1048,Z1048⟩,Z1774,(R u114 Z2579 114)⟩,⟨⟨Z448,Z3718,Z448,Z448⟩,⟨(R u121 Z1257 121),Z4159,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u70 Z1935 70),Z2736⟩,⟨⟨Z622,Z3902,Z622,Z622⟩,Z1420,(R Z2218 u105 105),Z2869⟩,⟨⟨(R u65 Z835 65),Z3992,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1565,Z2336,(R u128 Z3198 128)⟩⟩,⟨⟨⟨Z188,Z3479,Z188,Z188⟩,⟨(R u70 Z1093 70),Z4100,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1817,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z501,Z3763,Z501,Z501⟩,(R (R u90 Z1321 90) u122 122),(R u7 Z1971 7),Z2782⟩,⟨⟨(R u70 Z674 70),Z3920,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1468,Z2234,(R u121 Z2938 121)⟩,⟨⟨Z905,Z4014,Z905,Z905⟩,Z1587,(R Z2378 u106 106),Z3257⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3591,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u71 Z1144 71),(R Z4118 u106 106),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1843,Z2664⟩,⟨⟨Z533,Z3826,Z533,Z533⟩,Z1372,Z2019,Z2809⟩,⟨⟨(R u71 Z726 71),Z3941,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1511,Z2266,(R u121 Z3041 121)⟩,⟨⟨Z947,Z4033,Z947,Z947⟩,(R u128 Z1628 128),Z2399,(R u128 Z3308 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3341,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1004,Z4069,Z1004,Z1004⟩,Z1746,Z2453⟩,⟨⟨(R u1 Z379 1),Z3654,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1196,Z4141,Z1196,Z1196⟩,Z1895,Z2693⟩,⟨⟨Z590,Z3878,Z590,Z590⟩,Z1408,Z2177,Z2845⟩,⟨⟨Z789,Z3973,Z789,Z789⟩,Z1540,(R Z2323 u105 105),(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3403,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1055 u69 69),Z4087,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1780,(R (R u114 (R Z2588 u113 113) 114) u122 122)⟩,⟨⟨(R Z469 u106 106),Z3724,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u90 Z1297 90),Z4163,(R u90 Z1297 90),(R u90 Z1297 90)⟩,(R u70 Z1944 70),(R Z2749 u113 113)⟩,⟨⟨(R Z632 u69 69),Z3906,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1431,(R Z2222 u105 105),(R Z2881 u64 64)⟩,⟨⟨(R u90 Z873 90),Z3998,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1572,Z2343,Z3211⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3510,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1100 70),Z4104,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1824,(R Z2641 u113 113)⟩,⟨⟨Z510,Z3787,Z510,Z510⟩,(R (R Z1345 u25 25) u59 59),(R u71 Z1991 71),(R u114 Z2786 114)⟩,⟨⟨Z682,Z3927,Z682,Z682⟩,Z1478,Z2238,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z916,Z4019,Z916,Z916⟩,(R Z1609 u64 64),Z2383,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3603,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1152 71),(R Z4122 u106 106),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1849,(R u114 Z2674 114)⟩,⟨⟨Z550,Z3830,Z550,Z550⟩,Z1380,Z2028,Z2813⟩,⟨⟨(R u71 Z732 71),Z3950,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1516,(R Z2270 u106 106),(R (R Z3077 u59 59) u64 64)⟩,⟨⟨Z951,(R Z4037 u106 106),Z951,Z951⟩,Z1640,Z2411,(R u128 Z3313 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3372,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1025 u5 5),Z4074,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1752,(R Z2460 u64 64)⟩,⟨⟨(R u65 Z402 65),Z3690,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1213,Z4145,Z1213,Z1213⟩,(R Z1903 u69 69),Z2704⟩,⟨⟨Z607,Z3883,Z607,Z607⟩,(R u90 Z1412 90),(R Z2195 u59 59),Z2850⟩,⟨⟨(R u1 Z795 1),Z3977,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1549,(R Z2327 u105 105),(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3434,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1065 6),(R Z4091 u106 106),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1789,(R (R u114 Z2593 114) u122 122)⟩,⟨⟨Z478,Z3739,Z478,Z478⟩,⟨(R u90 Z1303 90),Z4167,(R u90 Z1303 90),(R u90 Z1303 90)⟩,(R u70 Z1950 70),Z2755⟩,⟨⟨(R u6 Z647 6),Z3912,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1453 u25 25) u61 61),Z2226,(R u128 Z2887 128)⟩,⟨⟨(R u114 Z884 114),Z4004,(R u114 Z884 114),(R u114 Z884 114)⟩,Z1578,Z2358,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3524,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1110,Z4109,Z1110,Z1110⟩,Z1828,(R Z2646 u113 113)⟩,⟨⟨Z519,Z3801,Z519,Z519⟩,Z1355,(R u71 Z1999 71),(R u114 Z2791 114)⟩,⟨⟨(R u7 Z694 7),Z3932,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1483,Z2242,(R u121 Z3027 121)⟩,⟨⟨Z929,Z4023,Z929,Z929⟩,(R Z1613 u64 64),Z2387,(R u128 Z3297 128)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3615,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1158,Z4127,Z1158,Z1158⟩,Z1860,Z2678⟩,⟨⟨Z562,Z3854,Z562,Z562⟩,Z1384,Z2054,Z2818⟩,⟨⟨Z746,Z3956,Z746,Z746⟩,(R u90 Z1520 90),Z2276,Z3086⟩,⟨⟨Z973,Z4042,Z973,Z973⟩,(R u65 Z1670 65),Z2419,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3378,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1039,Z4078,Z1039,Z1039⟩,Z1760,(R u128 Z2469 128)⟩,⟨⟨(R Z417 u105 105),Z3710,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u121 (R u90 Z1249 90) 121),Z4155,(R u121 (R u90 Z1249 90) 121),(R u121 (R u90 Z1249 90) 121)⟩,(R u6 Z1918 6),(R Z2724 u61 61)⟩,⟨⟨Z613,Z3896,Z613,Z613⟩,(R u90 Z1416 90),Z2203,Z2856⟩,⟨⟨(R u65 Z824 65),Z3986,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1561,Z2331,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨Z161,Z3445,Z161,Z161⟩,⟨(R u6 Z1077 6),Z4096,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1799,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z486,Z3759,Z486,Z486⟩,(R (R u90 Z1317 90) u122 122),(R u7 Z1962 7),Z2768⟩,⟨⟨(R u70 Z667 70),Z3916,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1459,Z2230,(R u128 Z2902 128)⟩,⟨⟨Z899,Z4009,Z899,Z899⟩,Z1583,Z2369,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3575,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1129 7),(R Z4113 u106 106),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1835,Z2654⟩,⟨⟨Z526,Z3810,Z526,Z526⟩,Z1366,(R u71 Z2004 71),Z2803⟩,⟨⟨(R u71 Z717 71),Z3936,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1507 u26 26),Z2256,(R u121 Z3037 121)⟩,⟨⟨Z937,Z4028,Z937,Z937⟩,(R u128 Z1620 128),Z2392,(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3619,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1172,Z4131,Z1172,Z1172⟩,Z1879,(R u114 Z2684 114)⟩,⟨⟨Z568,Z3861,Z568,Z568⟩,Z1394,Z2062,Z2834⟩,⟨⟨Z758,Z3960,Z758,Z758⟩,(R u90 Z1526 90),(R (R Z2301 u41 41) u61 61),(R u128 Z3097 128)⟩,⟨⟨Z987,Z4046,Z987,Z987⟩,Z1693,Z2424,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3335,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1001,(R Z4066 u106 106),Z1001,Z1001⟩,(R u114 Z1725 114),Z2433⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3645,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1190,Z4137,Z1190,Z1190⟩,Z1886,(R u114 Z2689 114)⟩,⟨⟨Z578,Z3868,Z578,Z578⟩,(R u90 Z1405 90),(R u58 Z2137 58),Z2839⟩,⟨⟨Z778,Z3970,Z778,Z778⟩,Z1537,Z2311,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3386,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1051 u69 69),Z4084,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1775,(R u114 Z2580 114)⟩,⟨⟨(R u90 Z450 90),Z3719,(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R u121 Z1258 121),Z4160,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u70 Z1938 70),Z2742⟩,⟨⟨Z625,Z3903,Z625,Z625⟩,Z1421,(R Z2219 u105 105),Z2871⟩,⟨⟨(R Z840 u113 113),(R Z3993 u106 106),(R Z840 u113 113),(R Z840 u113 113)⟩,Z1566,Z2340,(R u128 Z3199 128)⟩⟩,⟨⟨⟨Z189,Z3491,Z189,Z189⟩,⟨(R u70 Z1095 70),Z4101,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1820,Z2626⟩,⟨⟨Z503,Z3764,Z503,Z503⟩,Z1322,(R u7 Z1977 7),Z2783⟩,⟨⟨(R u70 Z676 70),Z3922,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1475,Z2235,(R u121 Z2941 121)⟩,⟨⟨Z907,Z4015,Z907,Z907⟩,Z1589,(R Z2380 u106 106),Z3263⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3595,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u71 Z1146 71),(R Z4119 u106 106),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1846,Z2665⟩,⟨⟨Z534,Z3827,Z534,Z534⟩,Z1373,Z2022,Z2810⟩,⟨⟨(R u71 Z727 71),Z3942,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u90 Z1512 90),Z2267,Z3050⟩,⟨⟨Z948,Z4034,Z948,Z948⟩,(R u128 Z1629 128),Z2401,(R u128 Z3309 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3351,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1013,Z4071,Z1013,Z1013⟩,Z1747,(R Z2456 u64 64)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3656,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1200,Z4142,Z1200,Z1200⟩,(R Z1900 u69 69),Z2698⟩,⟨⟨Z596,Z3880,Z596,Z596⟩,Z1409,(R (R Z2191 u41 41) u59 59),Z2846⟩,⟨⟨Z790,Z3974,Z790,Z790⟩,Z1541,(R Z2324 u105 105),(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3425,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1056 u69 69),Z4088,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1783,(R (R u114 (R Z2589 u113 113) 114) u122 122)⟩,⟨⟨Z474,Z3733,Z474,Z474⟩,⟨(R u90 Z1298 90),Z4164,(R u90 Z1298 90),(R u90 Z1298 90)⟩,(R u70 Z1946 70),(R Z2751 u113 113)⟩,⟨⟨Z633,Z3909,Z633,Z633⟩,Z1436,Z2223,(R Z2883 u64 64)⟩,⟨⟨(R u114 Z875 114),Z3999,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1573,Z2345,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3512,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1102 70),Z4105,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1825,(R Z2642 u113 113)⟩,⟨⟨Z512,Z3789,Z512,Z512⟩,(R (R Z1346 u25 25) u59 59),(R u71 Z1993 71),Z2787⟩,⟨⟨Z686,Z3928,Z686,Z686⟩,Z1479,Z2239,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z919,Z4020,Z919,Z919⟩,(R Z1610 u64 64),Z2384,(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3610,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1153 71),Z4123,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1850,(R u114 Z2675 114)⟩,⟨⟨Z551,Z3831,Z551,Z551⟩,Z1381,Z2033,Z2814⟩,⟨⟨Z735,Z3951,Z735,Z735⟩,Z1517,(R Z2271 u106 106),(R u128 Z3083 128)⟩,⟨⟨Z957,Z4038,Z957,Z957⟩,(R u1 Z1644 1),Z2412,(R u128 Z3314 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3373,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1032,Z4075,Z1032,Z1032⟩,Z1754,(R Z2461 u64 64)⟩,⟨⟨(R u65 Z405 65),Z3696,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1214,Z4146,Z1214,Z1214⟩,Z1905,Z2710⟩,⟨⟨Z609,Z3884,Z609,Z609⟩,(R u90 Z1413 90),(R (R Z2196 u41 41) u59 59),Z2853⟩,⟨⟨(R u1 Z804 1),Z3978,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1550,(R Z2328 u105 105),Z3155⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3436,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u6 Z1067 6),Z4092,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1794,Z2594⟩,⟨⟨Z480,Z3749,Z480,Z480⟩,(R u90 Z1306 90),(R u70 Z1951 70),Z2756⟩,⟨⟨(R u6 Z648 6),Z3913,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1454 u25 25) u61 61),Z2227,(R u128 Z2890 128)⟩,⟨⟨(R u114 (R u90 Z886 90) 114),Z4006,(R u114 (R u90 Z886 90) 114),(R u114 (R u90 Z886 90) 114)⟩,Z1579,Z2359,(R u128 Z3242 128)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3546,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u7 Z1116 7),Z4110,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1829,Z2647⟩,⟨⟨Z521,Z3803,Z521,Z521⟩,Z1356,(R u71 Z2000 71),(R u114 Z2792 114)⟩,⟨⟨(R u7 Z697 7),Z3933,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1484,Z2243,(R u121 Z3028 121)⟩,⟨⟨Z931,Z4024,Z931,Z931⟩,Z1614,Z2388,(R u128 Z3301 128)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3616,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1163,Z4128,Z1163,Z1163⟩,Z1866,Z2679⟩,⟨⟨Z563,Z3858,Z563,Z563⟩,Z1385,Z2059,Z2819⟩,⟨⟨Z749,(R Z3957 u106 106),Z749,Z749⟩,Z1522,Z2285,Z3087⟩,⟨⟨Z975,Z4043,Z975,Z975⟩,(R u65 Z1673 65),Z2420,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3380,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1041,(R Z4079 u106 106),Z1041,Z1041⟩,Z1763,(R u128 Z2471 128)⟩,⟨⟨Z421,Z3712,Z421,Z421⟩,⟨(R u121 (R u90 Z1251 90) 121),Z4156,(R u121 (R u90 Z1251 90) 121),(R u121 (R u90 Z1251 90) 121)⟩,(R u6 Z1921 6),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z616,Z3897,Z616,Z616⟩,(R u90 Z1417 90),Z2205,Z2857⟩,⟨⟨(R u65 Z826 65),Z3987,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1562,Z2332,(R u128 Z3186 128)⟩⟩,⟨⟨⟨Z162,Z3467,Z162,Z162⟩,⟨(R u70 Z1086 70),Z4097,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1800,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z490,Z3760,Z490,Z490⟩,(R (R u90 Z1318 90) u122 122),(R u7 Z1965 7),(R Z2778 u50 50)⟩,⟨⟨(R u70 Z668 70),(R Z3917 u106 106),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1460,Z2231,(R u128 Z2903 128)⟩,⟨⟨Z900,Z4010,Z900,Z900⟩,Z1584,Z2371,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3577,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u7 Z1130 7),(R Z4114 u106 106),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1837,Z2655⟩,⟨⟨Z527,Z3816,Z527,Z527⟩,Z1369,Z2005,Z2806⟩,⟨⟨(R u71 Z720 71),Z3937,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u90 Z1508 90),Z2257,(R u121 Z3038 121)⟩,⟨⟨Z939,Z4029,Z939,Z939⟩,(R u128 Z1622 128),Z2394,(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3620,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1176,Z4132,Z1176,Z1176⟩,Z1880,(R u114 Z2685 114)⟩,⟨⟨Z574,Z3862,Z574,Z574⟩,Z1395,Z2063,Z2835⟩,⟨⟨Z760,Z3962,Z760,Z760⟩,Z1531,(R (R Z2302 u41 41) u61 61),Z3098⟩,⟨⟨Z993,Z4047,Z993,Z993⟩,Z1695,Z2425,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3337,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1002,Z4067,Z1002,Z1002⟩,(R u114 Z1731 114),Z2435⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3651,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1191,Z4138,Z1191,Z1191⟩,Z1889,Z2690⟩,⟨⟨Z579,Z3874,Z579,Z579⟩,Z1406,(R Z2139 u41 41),Z2843⟩,⟨⟨Z784,Z3971,Z784,Z784⟩,Z1538,Z2316,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3388,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1053 u69 69),Z4085,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1777,(R u114 Z2583 114)⟩,⟨⟨(R u90 Z453 90),Z3721,(R u90 Z453 90),(R u90 Z453 90)⟩,⟨(R u121 Z1260 121),Z4161,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1940 70),(R Z2747 u113 113)⟩,⟨⟨(R Z627 u69 69),Z3904,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1426,(R Z2220 u105 105),Z2878⟩,⟨⟨Z845,(R Z3994 u106 106),Z845,Z845⟩,Z1569,Z2341,(R u128 Z3200 128)⟩⟩,⟨⟨⟨Z190,Z3498,Z190,Z190⟩,⟨(R u70 Z1097 70),(R Z4102 u106 106),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1821,Z2638⟩,⟨⟨Z506,Z3784,Z506,Z506⟩,Z1328,(R u7 Z1978 7),(R u114 Z2784 114)⟩,⟨⟨(R u70 Z677 70),Z3923,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1476,Z2236,(R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122)⟩,⟨⟨Z911,Z4017,Z911,Z911⟩,Z1595,(R Z2381 u106 106),(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3596,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u71 Z1148 71),(R Z4120 u106 106),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1847,Z2666⟩,⟨⟨Z537,Z3828,Z537,Z537⟩,Z1374,Z2023,Z2811⟩,⟨⟨(R u71 Z729 71),Z3944,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u90 Z1513 90),Z2268,Z3052⟩,⟨⟨Z949,Z4035,Z949,Z949⟩,(R u128 Z1631 128),Z2409,(R u128 Z3311 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3352,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1019,Z4072,Z1019,Z1019⟩,Z1749,(R Z2458 u64 64)⟩,⟨⟨(R u65 Z396 65),Z3658,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1210,Z4143,Z1210,Z1210⟩,(R Z1901 u69 69),Z2700⟩,⟨⟨Z599,Z3881,Z599,Z599⟩,Z1410,(R (R Z2193 u41 41) u59 59),Z2847⟩,⟨⟨Z791,Z3975,Z791,Z791⟩,Z1544,(R Z2325 u105 105),(R u121 Z3148 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3432,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1057,Z4089,Z1057,Z1057⟩,Z1784,(R (R u114 (R Z2591 u113 113) 114) u122 122)⟩,⟨⟨Z475,Z3735,Z475,Z475⟩,⟨(R u90 Z1300 90),Z4165,(R u90 Z1300 90),(R u90 Z1300 90)⟩,(R u70 Z1947 70),(R Z2752 u113 113)⟩,⟨⟨(R u6 Z635 6),Z3910,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1450 u25 25) u61 61),Z2224,(R Z2884 u64 64)⟩,⟨⟨(R u114 (R u90 Z880 90) 114),Z4000,(R u114 (R u90 Z880 90) 114),(R u114 (R u90 Z880 90) 114)⟩,Z1575,Z2354,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3514,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1103 70),Z4107,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1826,(R Z2643 u113 113)⟩,⟨⟨Z513,Z3791,Z513,Z513⟩,(R Z1347 u59 59),(R u71 Z1994 71),Z2788⟩,⟨⟨(R u7 Z688 7),Z3930,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1480,Z2240,(R u58 (R (R Z2972 u26 26) u50 50) 58)⟩,⟨⟨Z926,(R Z4021 u106 106),Z926,Z926⟩,(R Z1611 u64 64),Z2385,(R u128 Z3295 128)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3613,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1155 71),Z4124,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1851,(R u114 Z2676 114)⟩,⟨⟨Z552,Z3832,Z552,Z552⟩,Z1382,Z2043,Z2815⟩,⟨⟨Z739,Z3952,Z739,Z739⟩,(R u90 Z1518 90),(R Z2272 u106 106),(R u128 Z3084 128)⟩,⟨⟨Z968,Z4039,Z968,Z968⟩,(R u1 Z1653 1),Z2414,(R u128 Z3315 128)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3375,Z35,Z35⟩,⟨Z1034,Z4076,Z1034,Z1034⟩,Z1757,(R u128 Z2464 128)⟩,⟨⟨(R u65 Z408 65),Z3707,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1215,Z4153,Z1215,Z1215⟩,(R u6 Z1909 6),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z610,Z3885,Z610,Z610⟩,(R u90 Z1414 90),Z2201,Z2854⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3980,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1553,Z2329,Z3158⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3437,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1073 6),Z4093,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1795,Z2604⟩,⟨⟨Z481,Z3756,Z481,Z481⟩,(R u90 Z1309 90),Z1952,Z2757⟩,⟨⟨(R u70 Z661 70),Z3914,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1456,Z2228,(R u128 Z2896 128)⟩,⟨⟨(R u114 (R u90 Z889 90) 114),Z4007,(R u114 (R u90 Z889 90) 114),(R u114 (R u90 Z889 90) 114)⟩,Z1581,Z2363,(R u128 Z3243 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3572,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u7 Z1120 7),Z4111,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1833,Z2652⟩,⟨⟨Z522,Z3806,Z522,Z522⟩,Z1360,(R u71 Z2002 71),(R u114 Z2796 114)⟩,⟨⟨Z709,Z3934,Z709,Z709⟩,Z1485,Z2254,(R u121 Z3029 121)⟩,⟨⟨Z933,Z4026,Z933,Z933⟩,Z1616,Z2389,(R u128 Z3302 128)⟩⟩,⟨⟨⟨Z315,Z3617,Z315,Z315⟩,⟨Z1168,Z4129,Z1168,Z1168⟩,Z1869,Z2681⟩,⟨⟨Z564,Z3859,Z564,Z564⟩,Z1392,Z2060,Z2823⟩,⟨⟨Z752,(R Z3958 u106 106),Z752,Z752⟩,Z1523,(R (R Z2297 u41 41) u61 61),(R u128 Z3095 128)⟩,⟨⟨Z976,Z4044,Z976,Z976⟩,(R u65 Z1679 65),Z2421,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3382,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1043,Z4080,Z1043,Z1043⟩,Z1769,(R u128 Z2473 128)⟩,⟨⟨Z425,Z3715,Z425,Z425⟩,⟨(R u121 (R u90 Z1252 90) 121),Z4157,(R u121 (R u90 Z1252 90) 121),(R u121 (R u90 Z1252 90) 121)⟩,(R u6 Z1923 6),Z2729⟩,⟨⟨Z618,Z3900,Z618,Z618⟩,Z1418,Z2214,Z2859⟩,⟨⟨(R u65 Z830 65),Z3988,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1563,Z2333,(R u128 Z3187 128)⟩⟩,⟨⟨⟨Z163,Z3470,Z163,Z163⟩,⟨(R u70 Z1089 70),Z4098,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1801,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z493,Z3761,Z493,Z493⟩,(R (R u90 Z1319 90) u122 122),(R u7 Z1967 7),(R Z2779 u50 50)⟩,⟨⟨(R u70 Z670 70),(R Z3918 u106 106),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1465,Z2232,Z2908⟩,⟨⟨Z902,Z4011,Z902,Z902⟩,Z1585,(R Z2376 u106 106),(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3578,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u71 Z1139 71),(R Z4115 u106 106),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1839,Z2656⟩,⟨⟨Z528,Z3817,Z528,Z528⟩,Z1370,Z2011,Z2807⟩,⟨⟨(R u71 Z721 71),Z3938,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1509,Z2258,(R u121 Z3039 121)⟩,⟨⟨Z942,Z4030,Z942,Z942⟩,(R u128 Z1623 128),Z2396,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3623,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1178,Z4134,Z1178,Z1178⟩,Z1881,(R u114 Z2686 114)⟩,⟨⟨Z575,Z3863,Z575,Z575⟩,(R u90 Z1402 90),(R u58 Z2134 58),Z2836⟩,⟨⟨Z761,Z3964,Z761,Z761⟩,Z1534,Z2304,(R Z3102 u122 122)⟩,⟨⟨Z998,Z4063,Z998,Z998⟩,Z1704,Z2427,Z3328⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1095575 ok1095575)
