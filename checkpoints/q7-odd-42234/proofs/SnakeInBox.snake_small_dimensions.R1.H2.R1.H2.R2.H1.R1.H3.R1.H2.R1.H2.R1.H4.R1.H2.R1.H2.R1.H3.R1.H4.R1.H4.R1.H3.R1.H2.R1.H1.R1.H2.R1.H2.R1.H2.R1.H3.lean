import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2477835 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3539273) (lf 548883) (lf 548883)) (node (lf 58827026571307) (lf 138551887888456) (lf 58827026571307) (lf 58827026571307)) (lf 46734412161093) (lf 136904835899561)) (node (node (lf 270353) (lf 3416479) (lf 270353) (lf 270353)) (lf 91880723694654925561987088) (lf 6376005711) (lf 69826438324303)) (node (node (lf 4093878299) (lf 1106010) (lf 4093878299) (lf 4093878299)) (lf 106115288719513) (lf 66526426767385) (lf 17114833137)) (node (node (lf 1351717) (lf 105564391079976) (lf 1351717) (lf 1351717)) (lf 9298023808194401632412) (lf 53332555800657) (lf 3408153))) (node (node (node (lf 188423) (lf 3359067) (lf 188423) (lf 188423)) (node (lf 1053937981860438178) (lf 17046683738) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1646665) (lf 131407546245291)) (node (node (lf 46732801155093) (lf 11274616837) (lf 46732801155093) (lf 46732801155093)) (lf 11363464596172608667668) (lf 1712209) (lf 17114718415)) (node (node (lf 1302559) (lf 11274616849) (lf 1302559) (lf 1302559)) (lf 9150449853405433594024) (lf 1558297154291458122) (lf 16712081601)) (node (node (lf 125906229436579) (lf 12080332852) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705583) (lf 59930162274341) (lf 3309861))) (node (node (node (lf 237585) (lf 3391845) (lf 237585) (lf 237585)) (node (lf 15906218155) (lf 136355548954736) (lf 15906218155) (lf 15906218155)) (lf 8560262142083443769480) (lf 68727060930661)) (node (node (lf 819742003801809030) (lf 15033475168) (lf 819742003801809030) (lf 819742003801809030)) (lf 105015642742935) (lf 132506252353737) (lf 16175177937)) (node (node (lf 12819095703) (lf 15033171985) (lf 12819095703) (lf 12819095703)) (lf 35738222026797) (lf 53332555767837) (lf 3326211)) (node (node (lf 100617059377319) (lf 131953610063926) (lf 100617059377319) (lf 100617059377319)) (lf 140200551866543) (lf 15637995687) (lf 3391797))) (node (node (node (lf 647185) (lf 3441009) (lf 647185) (lf 647185)) (lf 11745452199) (lf 6241755205) (lf 132507057823949)) (node (node (lf 1269787) (lf 10201653272) (lf 1269787) (lf 1269787)) (lf 66524279136281) (lf 14564253847) (lf 1711436585126035516)) (node (node (lf 106113677910169) (lf 100065759117336) (lf 106113677910169) (lf 106113677910169)) (lf 95509714816837451367415836) (lf 69825498701855) (lf 3326221)) (node (node (lf 89464347790445215167578120) (lf 12885590080) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 12953575601) (lf 62129453998121) (lf 3375425)))) (node (node (node (node (lf 1335431) (lf 3391821) (lf 1335431) (lf 1335431)) (node (lf 58827831894059) (lf 15301640276) (lf 58827831894059) (lf 58827831894059)) (lf 97926681079912863791333380) (lf 132506789159081)) (node (node (lf 1319057) (lf 3539325) (lf 1319057) (lf 1319057)) (lf 7084346957107568115856) (lf 7449862223) (lf 13503584176538449985582)) (node (node (lf 4093878293) (lf 15704342535) (lf 4093878293) (lf 4093878293)) (lf 136901614297241) (lf 16711885001) (lf 17114800353)) (node (node (lf 55528894275619) (lf 123156577386536) (lf 55528894275619) (lf 55528894275619)) (lf 35738356244535) (lf 12986944728738600517664) (lf 3522841))) (node (node (node (lf 1237127) (lf 3490139) (lf 1237127) (lf 1237127)) (node (lf 3020251173) (lf 136354475212896) (lf 3020251173) (lf 3020251173)) (lf 99135754527527676485877828) (lf 129758144315562)) (node (node (lf 99516339658901) (lf 12214255621) (lf 99516339658901) (lf 99516339658901)) (lf 846777897163456660) (lf 62127843418185) (lf 62129856946257)) (node (node (lf 2080595991) (lf 12214255633) (lf 2080595991) (lf 2080595991)) (lf 34638710399003) (lf 1558297154224209946) (lf 1144052860462170304)) (node (node (lf 6641602578041397330052) (lf 131953475846196) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691405495) (lf 1603340847750348836) (lf 3424553))) (node (node (node (lf 1286289) (lf 3539301) (lf 1286289) (lf 1286289)) (node (lf 15906218149) (lf 139654620758136) (lf 15906218149) (lf 15906218149)) (lf 58829979639883) (lf 68727060930605)) (node (node (lf 84628054252200188107210772) (lf 15704563818) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 855785096552431766) (lf 8855446076609906933904) (lf 1040439)) (node (node (lf 1318945) (lf 15704342545) (lf 1318945) (lf 1318945)) (lf 33539064504349) (lf 68725718556701) (lf 3482023)) (node (node (lf 12282290339) (lf 105565599039546) (lf 12282290339) (lf 12282290339)) (lf 7084410014100092207262) (lf 15570878630) (lf 3522869))) (node (node (node (lf 1302673) (lf 3539313) (lf 1302673) (lf 1302673)) (lf 16040452263) (lf 14027432139) (lf 9298240007368016167116)) (node (node (lf 50031738724379) (lf 12080701492) (lf 50031738724379) (lf 50031738724379)) (lf 31339638497305) (lf 14966907031) (lf 16980353213)) (node (node (lf 123708011454617) (lf 10201235480) (lf 123708011454617) (lf 123708011454617)) (lf 103916399665309) (lf 12913288357382577569822) (lf 3260687)) (node (node (lf 97318121824421) (lf 128655746220096) (lf 97318121824421) (lf 97318121824421)) (lf 12953559201) (lf 15638241481) (lf 3506497)))) (node (node (node (node (lf 172037) (lf 3211601) (lf 172037) (lf 172037)) (node (lf 102815948431523) (lf 16912449620) (lf 102815948431523) (lf 102815948431523)) (lf 125357748953220) (lf 61030211084363)) (node (node (lf 1812111379) (lf 3441023) (lf 1812111379) (lf 1812111379)) (lf 33538930286629) (lf 16040730831) (lf 16175194319)) (node (node (lf 12684861595) (lf 16643981319) (lf 12684861595) (lf 12684861595)) (lf 101716973658265) (lf 123709622395033) (lf 17114603713)) (node (node (lf 55528894341157) (lf 136350717116456) (lf 55528894341157) (lf 55528894341157)) (lf 35738356211759) (lf 15101321437) (lf 3277083))) (node (node (node (lf 40134926082057) (lf 3375457) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315267629) (lf 131956697071716) (lf 7315267629) (lf 7315267629)) (lf 99135754527527676485861384) (lf 68727060930667)) (node (node (lf 1237015) (lf 12885991488) (lf 1237015) (lf 1237015)) (lf 103366241058964) (lf 101553901350691461298487312) (lf 111225344864161882050265136)) (node (node (lf 6375858207) (lf 12885426193) (lf 6375858207) (lf 6375858207)) (lf 105016045559979) (lf 68725987057755) (lf 1135043461647171776)) (node (node (lf 8412526040113757855876) (lf 102266795671606) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691372719) (lf 130307497435301) (lf 3162411))) (node (node (node (lf 1417349) (lf 3506539) (lf 1417349) (lf 1417349)) (lf 7449485359) (lf 129206509478091) (lf 139104396091627)) (node (node (lf 84122774184073) (lf 16644087928) (lf 84122774184073) (lf 84122774184073)) (lf 31339772813353) (lf 1531272257522401300) (lf 16712016057)) (node (node (lf 35736342732825) (lf 16643981329) (lf 35736342732825) (lf 35736342732825)) (lf 35738221977645) (lf 123160135041180) (lf 3178761)) (node (node (lf 26940786663461) (lf 123157785346106) (lf 26940786663461) (lf 26940786663461)) (lf 9371810785588483047582) (lf 66528037642341) (lf 3391803))) (node (node (node (lf 1433735) (lf 3449251) (lf 1433735) (lf 1433735)) (lf 62125695688749) (lf 14027432133) (lf 9298226494919463764140)) (node (node (lf 10404368998033204142098) (lf 12483354682) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524816023593) (lf 66526963769429) (lf 8523735103)) (node (node (lf 1335331) (lf 128653061865496) (lf 1335331) (lf 1335331)) (lf 106115557138605) (lf 140202833862863) (lf 3424531)) (node (node (lf 6789194545579406164104) (lf 139650862661696) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5033730115) (lf 16175145129) (lf 3227973)))) (node (node (node (node (lf 1220741) (lf 3424597) (lf 1220741) (lf 1220741)) (node (lf 129204361715875) (lf 15704342618) (lf 129204361715875) (lf 129204361715875)) (lf 13893181639) (lf 1630363545496281130)) (node (node (lf 46730922074131) (lf 1089553) (lf 46730922074131) (lf 46730922074131)) (lf 1387141674337476644) (lf 14966972615) (lf 16040943823)) (node (node (lf 12684861589) (lf 17046683655) (lf 12684861589) (lf 12684861589)) (lf 136902151184553) (lf 52233044189259) (lf 16980517089)) (node (node (lf 99517145063587) (lf 102266661453876) (lf 99517145063587) (lf 99517145063587)) (lf 69823350956063) (lf 15101305049) (lf 3277089))) (node (node (node (lf 110512261243017) (lf 3490145) (lf 110512261243017) (lf 110512261243017)) (node (lf 90673421238059478307651620) (lf 131957099724906) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 119310502109321) (lf 59930565189709)) (node (node (lf 100615985504407) (lf 1089620) (lf 100615985504407) (lf 100615985504407)) (lf 4228309031) (lf 132505178595529) (lf 16175194349)) (node (node (lf 14966595743) (lf 688145) (lf 14966595743) (lf 14966595743)) (lf 103366643761306) (lf 51133398294557) (lf 3219847)) (node (node (lf 10846928735012479320070) (lf 12214550582) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 140200686117023) (lf 129757741613220) (lf 3457325))) (node (node (node (lf 1679533) (lf 3309935) (lf 1679533) (lf 1679533)) (lf 11879702699) (lf 6241755211) (lf 130307900350637)) (node (node (lf 7969714099905612644488) (lf 17046741118) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953558553) (lf 1777863) (lf 208915598770268)) (node (node (lf 87045020344130017658339344) (lf 17046683665) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723839311901) (lf 53332690034767) (lf 3195149)) (node (node (lf 26940786647049) (lf 136351925076026) (lf 26940786647049) (lf 26940786647049)) (lf 11806208975238511067168) (lf 66527500738601) (lf 3309885))) (node (node (node (lf 1695919) (lf 3187075) (lf 1695919) (lf 1695919)) (lf 35737416605737) (lf 8707854109071898132676) (lf 62129856929871)) (node (node (lf 12483543195) (lf 13422878792) (lf 12483543195) (lf 12483543195)) (lf 101717107974313) (lf 66526426865689) (lf 17114718399)) (node (node (lf 11208532131) (lf 139648178307096) (lf 11208532131) (lf 11208532131)) (lf 139100905971869) (lf 1144037465621381278) (lf 3162391)) (node (node (lf 8560118009301034123400) (lf 125357748158536) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 46734143692867) (lf 136905372803301) (lf 3408201))))) (node (node (node (node (node (lf 548899) (lf 3162443) (lf 548899) (lf 548899)) (node (lf 58826892337187) (lf 139651399532616) (lf 58826892337187) (lf 58826892337187)) (lf 55530505183301) (lf 128108474212521)) (node (node (lf 401425) (lf 3441021) (lf 401425) (lf 401425)) (lf 106114751783081) (lf 7449747535) (lf 69826438324271)) (node (node (lf 6241361947) (lf 15033171975) (lf 6241361947) (lf 6241361947)) (lf 136902151184567) (lf 15101272265) (lf 17114833121)) (node (node (lf 29139809902627) (lf 109962437656616) (lf 29139809902627) (lf 29139809902627)) (lf 9298010295745849426076) (lf 53332555735073) (lf 3424537))) (node (node (node (lf 319495) (lf 3391835) (lf 319495) (lf 319495)) (node (lf 1053944579064430763) (lf 125359358771296) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 48933703852101) (lf 130857723322570)) (node (node (lf 46732801187861) (lf 11275378728) (lf 46732801187861) (lf 46732801187861)) (lf 103916265447589) (lf 53331750412361) (lf 17114718383)) (node (node (lf 2214846491) (lf 11275477032) (lf 2214846491) (lf 2214846491)) (lf 9150449853405433495704) (lf 1558297154291458074) (lf 16711950529)) (node (node (lf 99517413531813) (lf 123157382692916) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705567) (lf 1603340847951945796) (lf 3211559))) (node (node (node (lf 368657) (lf 3424613) (lf 368657) (lf 368657)) (node (lf 11879686309) (lf 138554572243056) (lf 11879686309) (lf 11879686309)) (lf 8560262142083443753096) (lf 62129722662989)) (node (node (lf 1253401) (lf 15301640197) (lf 1253401) (lf 1253401)) (lf 104465954168998) (lf 8265082710607389065360) (lf 8892402629997261095088)) (node (node (lf 14966579351) (lf 15033573472) (lf 14966579351) (lf 14966579351)) (lf 35738222026781) (lf 68725987057741) (lf 3350935)) (node (node (lf 11745435815) (lf 136351656640566) (lf 11745435815) (lf 11745435815)) (lf 140200551866527) (lf 16040648871) (lf 3424565))) (node (node (node (lf 385055) (lf 3457393) (lf 385055) (lf 385055)) (lf 12819226795) (lf 7315497029) (lf 132507057823917)) (node (node (lf 50029859676187) (lf 11274616839) (lf 50029859676187) (lf 50029859676187)) (lf 35737953542185) (lf 1827015) (lf 1711436585126035516)) (node (node (lf 123705863954585) (lf 102264782405656) (lf 123705863954585) (lf 123705863954585)) (lf 106115557187765) (lf 69825364451407) (lf 3162383)) (node (node (lf 89464347826474012186542088) (lf 12885639232) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 12953575585) (lf 66527500509225) (lf 3408193)))) (node (node (node (node (lf 10872733828) (lf 3440973) (lf 10872733828) (lf 10872733828)) (node (lf 58827831861283) (lf 15704342612) (lf 58827831861283) (lf 58827831861283)) (lf 97926681115943859833552900) (lf 136904835670185)) (node (node (lf 1450129) (lf 3359103) (lf 1450129) (lf 1450129)) (lf 8855234388183685070992) (lf 14027448523) (lf 16175194347)) (node (node (lf 6241624093) (lf 15704580202) (lf 6241624093) (lf 6241624093)) (lf 106115288703145) (lf 14564270233) (lf 17114800321)) (node (node (lf 29140078370853) (lf 125355600674856) (lf 29140078370853) (lf 29140078370853)) (lf 35738356244527) (lf 12986944728738600452128) (lf 3162395))) (node (node (node (lf 1368199) (lf 3539291) (lf 1368199) (lf 1368199)) (node (lf 7315234859) (lf 138553498501216) (lf 7315234859) (lf 7315234859)) (lf 99135164195684672269221896) (lf 130857655943338)) (node (node (lf 85772108734596) (lf 12214902838) (lf 85772108734596) (lf 85772108734596)) (lf 103366442524836) (lf 62128917192781) (lf 62129856946225)) (node (node (lf 4228112411) (lf 12215001142) (lf 4228112411) (lf 4228112411)) (lf 1414164371881812010) (lf 1810525) (lf 1144052860462039232)) (node (node (lf 8412490009117514285188) (lf 136351522422836) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691405487) (lf 13134568226422339960868) (lf 3457321))) (node (node (node (lf 1417361) (lf 3359083) (lf 1417361) (lf 1417361)) (node (lf 15906349229) (lf 139654889193596) (lf 15906349229) (lf 15906349229)) (lf 58829979607107) (lf 68726792429645)) (node (node (lf 84628054252196339615170568) (lf 16107044869) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 104465886920854) (lf 48933972254741) (lf 2039929)) (node (node (lf 35736342749209) (lf 15704662122) (lf 35736342749209) (lf 35736342749209)) (lf 68723570860085) (lf 139103322218701) (lf 3514795)) (node (node (lf 12282355879) (lf 109963645616186) (lf 12282355879) (lf 12282355879)) (lf 9371810785588751548590) (lf 130857454583974) (lf 3408183))) (node (node (node (lf 1433745) (lf 3252619) (lf 1433745) (lf 1433745)) (lf 16040583343) (lf 13758980293) (lf 9298240007368016167084)) (node (node (lf 50031738740763) (lf 12214255623) (lf 50031738740763) (lf 50031738740763)) (lf 66524279119913) (lf 122060287819926) (lf 139104060407996)) (node (node (lf 7084274890716363292816) (lf 10201284632) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139100906021045) (lf 15101321423) (lf 3293455)) (node (node (lf 101716168335525) (lf 131954281152576) (lf 101716168335525) (lf 101716168335525)) (lf 12953460897) (lf 15638241449) (lf 3522881)))) (node (node (node (node (lf 303109) (lf 3342673) (lf 303109) (lf 303109)) (node (lf 129204227498147) (lf 17046683732) (lf 129204227498147) (lf 129204227498147)) (lf 125358017388676) (lf 61030211084331)) (node (node (lf 1812127763) (lf 3506559) (lf 1812127763) (lf 1812127763)) (lf 33538930286613) (lf 13893198023) (lf 16175194287)) (node (node (lf 14832345243) (lf 16644104312) (lf 14832345243) (lf 14832345243)) (lf 136901614280873) (lf 136904298930329) (lf 16980582641)) (node (node (lf 88255274378863047984037892) (lf 138549740404776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356211743) (lf 15101321425) (lf 3490077))) (node (node (node (lf 79790579942186610048679940) (lf 3408225) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4094009381) (lf 136354743648356) (lf 4094009381) (lf 4094009381)) (lf 114912455614661) (lf 62129722712141)) (node (node (lf 30238650327059) (lf 13422362629) (lf 30238650327059) (lf 30238650327059)) (lf 846777897163456660) (lf 114912858317001) (lf 13577312605488510795824)) (node (node (lf 10805829787) (lf 12886089792) (lf 10805829787) (lf 10805829787)) (lf 103916399583387) (lf 53332555816989) (lf 3162371)) (node (node (lf 1368103) (lf 105565330604086) (lf 1368103) (lf 1368103)) (lf 106115691372703) (lf 129757943210180) (lf 3195179))) (node (node (node (lf 1679493) (lf 3162479) (lf 1679493) (lf 1679493)) (lf 4228243495) (lf 13826097355) (lf 132507057873069)) (node (node (lf 101715094462613) (lf 16912449541) (lf 101715094462613) (lf 101715094462613)) (lf 31339772813337) (lf 1531274456545656852) (lf 16711884985)) (node (node (lf 53328528777241) (lf 16644186232) (lf 53328528777241) (lf 53328528777241)) (lf 35738221977629) (lf 138553499295900) (lf 3211529)) (node (node (lf 57727112241189) (lf 125356808634426) (lf 57727112241189) (lf 57727112241189)) (lf 1581121) (lf 62129454227529) (lf 3506491))) (node (node (node (lf 1695879) (lf 3473785) (lf 1695879) (lf 1695879)) (lf 35737416622121) (lf 15906513101) (lf 9298240007367613317292)) (node (node (lf 102815008792731) (lf 12885426183) (lf 102815008792731) (lf 102815008792731)) (lf 66524816023577) (lf 53332287332377) (lf 69826438225983)) (node (node (lf 2617548835) (lf 131951596797976) (lf 2617548835) (lf 2617548835)) (lf 106115557138589) (lf 140202833862815) (lf 3522835)) (node (node (lf 8560118009301034123428) (lf 13422461000) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5033746499) (lf 16712016073) (lf 3211591)))) (node (node (node (node (lf 1351813) (lf 3473749) (lf 1351813) (lf 1351813)) (node (lf 129205167055019) (lf 16107044954) (lf 129205167055019) (lf 129205167055019)) (lf 13893181639) (lf 1630362445917274154)) (node (node (lf 46731190509587) (lf 1187973) (lf 46731190509587) (lf 46731190509587)) (lf 1387141674337476628) (lf 16040714439) (lf 16040943791)) (node (node (lf 14832345237) (lf 17046757502) (lf 14832345237) (lf 14832345237)) (lf 136902151184537) (lf 52233044189211) (lf 16980517057)) (node (node (lf 125905424130211) (lf 105565196386356) (lf 125905424130211) (lf 125905424130211)) (lf 34638576148527) (lf 15101305041) (lf 3391779))) (node (node (node (lf 6198790635083801870468) (lf 3514795) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879686315) (lf 136355146301546) (lf 11879686315) (lf 11879686315)) (lf 7969930299079227113608) (lf 59930565189677)) (node (node (lf 10671562903) (lf 737285) (lf 10671562903) (lf 10671562903)) (lf 11437260579666835849238) (lf 132506252353743) (lf 16175194345)) (node (node (lf 10671579287) (lf 1187924) (lf 10671579287) (lf 10671579287)) (lf 104466155389082) (lf 68725718605853) (lf 3227907)) (node (node (lf 96218610196643) (lf 123157516910646) (lf 96218610196643) (lf 96218610196643)) (lf 105015911309487) (lf 1062977070777794724) (lf 3178801))) (node (node (node (lf 918828892453732484) (lf 3342703) (lf 918828892453732484) (lf 918828892453732484)) (lf 11879702695) (lf 5436448837) (lf 139104127639757)) (node (node (lf 7969822186296669536392) (lf 1187847) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524816023607) (lf 1777815) (lf 208915598770236)) (node (node (lf 87046200935750735069642768) (lf 17046839422) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723570810925) (lf 69825498701915) (lf 3244301)) (node (node (lf 57727649128485) (lf 138550948364346) (lf 57727649128485) (lf 57727649128485)) (lf 11806208974138999439392) (lf 57731139051561) (lf 3277119))) (node (node (node (lf 927837191354318982) (lf 3219847) (lf 927837191354318982) (lf 927837191354318982)) (lf 62125695672361) (lf 1695823) (lf 62129856929839)) (node (node (lf 1286173) (lf 688135) (lf 1286173) (lf 1286173)) (lf 101717107974297) (lf 66526963769417) (lf 17114587327)) (node (node (lf 11476967587) (lf 98967321215016) (lf 11476967587) (lf 11476967587)) (lf 7084401006900703232156) (lf 1843297) (lf 3211543)) (node (node (lf 8560118009301034107016) (lf 128656283091016) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 46734412128323) (lf 132506789388489) (lf 3424585))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3195211) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 58827831877675) (lf 737364) (lf 58827831877675) (lf 58827831877675)) (lf 55531042054213) (lf 136905372803273)) (node (node (lf 663569) (lf 3473789) (lf 663569) (lf 663569)) (lf 106114751766697) (lf 5302214727) (lf 13503521126143666798638)) (node (node (lf 2214830101) (lf 15033491552) (lf 2214830101) (lf 2214830101)) (lf 101717107875993) (lf 16711950553) (lf 17114833089)) (node (node (lf 55528088969251) (lf 11274977320) (lf 55528088969251) (lf 55528088969251)) (lf 9298023808193998979228) (lf 53332287299617) (lf 3473689))) (node (node (node (lf 581639) (lf 3440987) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 128657893703776) (lf 1417261) (lf 1417261)) (lf 57729796874309) (lf 130857723322538)) (node (node (lf 83418980732527781374738436) (lf 12080021509) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 103916265447573) (lf 62128917192783) (lf 9372026984762365821102)) (node (node (lf 2214846487) (lf 12080021521) (lf 2214846487) (lf 2214846487)) (lf 9150449853405299277976) (lf 12765570287955624935450) (lf 16175079617)) (node (node (lf 125906229469349) (lf 125356405981236) (lf 125906229469349) (lf 125906229469349)) (lf 96114251527134608588390430) (lf 1603340847951945764) (lf 3227943))) (node (node (node (lf 630801) (lf 3457381) (lf 630801) (lf 630801)) (node (lf 15906250925) (lf 139654083887216) (lf 15906250925) (lf 15906250925)) (lf 1663051) (lf 62129722662957)) (node (node (lf 84626873552489231146975240) (lf 15301910628) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 104465954168982) (lf 8855378520966094717072) (lf 1040505)) (node (node (lf 14966841503) (lf 15301640209) (lf 14966841503) (lf 14966841503)) (lf 68723839311931) (lf 68725987057693) (lf 3416479)) (node (node (lf 12282306727) (lf 138550679928886) (lf 12282306727) (lf 12282306727)) (lf 140200551833775) (lf 15973810374) (lf 3473717))) (node (node (node (lf 647199) (lf 3482023) (lf 647199) (lf 647199)) (lf 16040452267) (lf 7315628109) (lf 139104127590605)) (node (node (lf 32437539397651) (lf 11275395112) (lf 32437539397651) (lf 32437539397651)) (lf 35737953542169) (lf 1826967) (lf 16980484317)) (node (node (lf 106113677893785) (lf 105563317338136) (lf 106113677893785) (lf 106113677893785)) (lf 139101174472891) (lf 69825364451359) (lf 3211535)) (node (node (lf 89464347826477860678582280) (lf 123158187999296) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 12953559225) (lf 16175145189) (lf 3440961)))) (node (node (node (node (lf 1089541) (lf 3457357) (lf 1089541) (lf 1089541)) (node (lf 10994520702001000833058) (lf 16107044948) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125907840344261) (lf 9150666052578913616040)) (node (node (lf 1712273) (lf 3383707) (lf 1712273) (lf 1712273)) (lf 8855301943827497320592) (lf 14027448519) (lf 140203907735787)) (node (node (lf 85837127663781805736280084) (lf 16107044871) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115288703129) (lf 16711884953) (lf 17114734817)) (node (node (lf 55528357437477) (lf 128654135607336) (lf 55528357437477) (lf 55528357437477)) (lf 35738356244511) (lf 12986944728738332016672) (lf 3195163))) (node (node (node (lf 1630343) (lf 3277151) (lf 1630343) (lf 1630343)) (node (lf 3288703013) (lf 139653010145376) (lf 3288703013) (lf 3288703013)) (lf 99135754527523827993837576) (lf 1941613)) (node (node (lf 98966248267908) (lf 12482723845) (lf 98966248267908) (lf 98966248267908)) (lf 103366442524820) (lf 62128917192777) (lf 13577312605488510992464)) (node (node (lf 6375596059) (lf 12482723857) (lf 6375596059) (lf 6375596059)) (lf 1414164371881811994) (lf 53332555817045) (lf 1144052859925168320)) (node (node (lf 8412526037914533249156) (lf 138550545711156) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691405471) (lf 130307766132901) (lf 3506473))) (node (node (node (lf 1679505) (lf 3391851) (lf 1679505) (lf 1679505)) (lf 1433647) (lf 12175256455500821782594) (lf 68726792429613)) (node (node (lf 84628054252200188107210760) (lf 16107217008) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1515577) (lf 1531274456747122756) (lf 1693419987324829752)) (node (node (lf 53328528793625) (lf 16107044881) (lf 53328528793625) (lf 53328528793625)) (lf 68723570860077) (lf 139103322218653) (lf 3547567)) (node (node (lf 6715398561535624495238) (lf 12482936890) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9371810785588751548574) (lf 15973531814) (lf 3424567))) (node (node (node (lf 1695889) (lf 3408249) (lf 1695889) (lf 1695889)) (lf 8781505959783715651750) (lf 14832738507) (lf 8855504637150434525356)) (node (node (lf 50031738707987) (lf 12214919222) (lf 50031738707987) (lf 50031738707987)) (lf 66524279119897) (lf 1777753) (lf 2089087)) (node (node (lf 8264866511433774596240) (lf 123155503644696) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139100906021037) (lf 17114603743) (lf 3326223)) (node (node (lf 128105521160359) (lf 136352327729216) (lf 128105521160359) (lf 128105521160359)) (lf 7121298999747529801888) (lf 16712081641) (lf 3547567)))) (node (node (node (node (lf 565253) (lf 3375445) (lf 565253) (lf 565253)) (node (lf 129205167038635) (lf 15033172058) (lf 129205167038635) (lf 129205167038635)) (lf 1630279) (lf 61030076604459)) (node (node (lf 1234000593027235859) (lf 1106053) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 31339638464533) (lf 14966972619) (lf 140203907735759)) (node (node (lf 10805813397) (lf 16912449543) (lf 10805813397) (lf 10805813397)) (lf 136901614280857) (lf 136903761928345) (lf 16980582625)) (node (node (lf 88255274414894044026257412) (lf 139649252048936) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 69823350956087) (lf 123710025113761) (lf 3178785))) (node (node (node (lf 79791760533807327459983364) (lf 3440993) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7315234853) (lf 138553766936676) (lf 7315234853) (lf 7315234853)) (lf 119310502125705) (lf 62129722712109)) (node (node (lf 10256524826167014998022) (lf 13422862408) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1499191) (lf 123709085573325) (lf 13577312605488242360368)) (node (node (lf 10805829783) (lf 13422362641) (lf 10805829783) (lf 10805829783)) (lf 104466222637226) (lf 51133398294605) (lf 3187075)) (node (node (lf 30239321546787) (lf 109963377180726) (lf 30239321546787) (lf 30239321546787)) (lf 140200686117047) (lf 129757943210148) (lf 3309867))) (node (node (node (lf 1417373) (lf 3211631) (lf 1417373) (lf 1417373)) (lf 7449468967) (lf 15705161931) (lf 139104127639781)) (node (node (lf 101715094462601) (lf 16912523388) (lf 101715094462601) (lf 101715094462601)) (lf 66524279136309) (lf 12544200349672429617172) (lf 136904768684216)) (node (node (lf 53330676293661) (lf 16912449553) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311925) (lf 138553297830044) (lf 3227913)) (node (node (lf 57728185999399) (lf 128655343566906) (lf 57728185999399) (lf 57728185999399)) (lf 11806208975238779568176) (lf 62129454227497) (lf 3522875))) (node (node (node (lf 1433759) (lf 3506553) (lf 1433759) (lf 1433759)) (lf 62125695688745) (lf 14832738501) (lf 1957999)) (node (node (lf 10604478619) (lf 12886007872) (lf 10604478619) (lf 10604478619)) (lf 66524279021593) (lf 66526426865737) (lf 1720444884026638398)) (node (node (lf 2885984291) (lf 136349643374616) (lf 2885984291) (lf 2885984291)) (lf 139101174472885) (lf 17114587343) (lf 3227925)) (node (node (lf 8560081976655523119240) (lf 13422510152) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1613893) (lf 16712016041) (lf 3227975)))) (node (node (node (node (lf 1613957) (lf 3490133) (lf 1613957) (lf 1613957)) (node (lf 129205167022243) (lf 16643981402) (lf 129205167022243) (lf 129205167022243)) (lf 1646791) (lf 1630363545428901930)) (node (node (lf 46732801122323) (lf 10200743941) (lf 46732801122323) (lf 46732801122323)) (lf 1387139475112755220) (lf 16040845519) (lf 140203773485263)) (node (node (lf 14832607389) (lf 10200743953) (lf 14832607389) (lf 14832607389)) (lf 136901614182553) (lf 51133398212635) (lf 16980385985)) (node (node (lf 99517413499043) (lf 109963242962996) (lf 99517413499043) (lf 99517413499043)) (lf 34638576148511) (lf 8302034753247350751392) (lf 3424547))) (node (node (node (lf 7379382255801213173892) (lf 3539297) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11611234469) (lf 138554169589866) (lf 11611234469) (lf 11611234469)) (lf 8560226109437932765320) (lf 68726792478797)) (node (node (lf 12282175639) (lf 1089626) (lf 12282175639) (lf 12282175639)) (lf 105015777091735) (lf 123709085556937) (lf 16175194321)) (node (node (lf 12819095707) (lf 737297) (lf 12819095707) (lf 12819095707)) (lf 1548349) (lf 53332555767885) (lf 3260675)) (node (node (lf 100616656707747) (lf 125356540198966) (lf 100616656707747) (lf 100616656707747)) (lf 105015911309471) (lf 16040927431) (lf 3211569))) (node (node (node (lf 253969) (lf 3375473) (lf 253969) (lf 253969)) (lf 12819243183) (lf 6241787981) (lf 139104127639725)) (node (node (lf 7969822190145161576584) (lf 1187975) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339772715033) (lf 14967054535) (lf 208915598639164)) (node (node (lf 87046201075363972919820304) (lf 92369177608216) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 68723570810909) (lf 53332690034719) (lf 3260685)) (node (node (lf 89462576903014139050622984) (lf 139650460008506) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 12953575613) (lf 66528037642313) (lf 3309887))) (node (node (node (lf 1187857) (lf 3375485) (lf 1187857) (lf 1187857)) (lf 62126769446957) (lf 5436465227) (lf 69826572574799)) (node (node (lf 2214830107) (lf 1106004) (lf 2214830107) (lf 2214830107)) (lf 136901614297269) (lf 53332287234073) (lf 140203706269886)) (node (node (lf 11476983971) (lf 100066832859176) (lf 11476983971) (lf 11476983971)) (lf 9298023808194401697964) (lf 53332690018385) (lf 3227927)) (node (node (lf 1400875) (lf 131954818023496) (lf 1400875) (lf 1400875)) (lf 55530505150531) (lf 132506789388457) (lf 3457353))))) (node (node (node (node (node (lf 1335429) (lf 3342667) (lf 1335429) (lf 1335429)) (node (lf 58827026554915) (lf 15033172052) (lf 58827026554915) (lf 58827026554915)) (lf 55531042086981) (lf 136905372803241)) (node (node (lf 1187977) (lf 3506557) (lf 1187977) (lf 1187977)) (lf 132504104607913) (lf 6375989323) (lf 13503584177088541343790)) (node (node (lf 4093911069) (lf 15301640199) (lf 4093911069) (lf 4093911069)) (lf 136901614297257) (lf 15101272217) (lf 17114800369)) (node (node (lf 29140078338083) (lf 11275026472) (lf 29140078338083) (lf 29140078338083)) (lf 1564735) (lf 12986944728738600517712) (lf 3490073))) (node (node (node (lf 1122439) (lf 3473755) (lf 1122439) (lf 1122439)) (node (lf 3288703019) (lf 131956428636256) (lf 3288703019) (lf 3288703019)) (lf 44535120437257) (lf 1071986469458493610)) (node (node (lf 83418980840616371454885892) (lf 12080685108) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 103915996881045) (lf 53331750395977) (lf 1974385)) (node (node (lf 6375612447) (lf 12080783412) (lf 6375612447) (lf 6375612447)) (lf 1531963) (lf 1558296054712582170) (lf 1144052860462170336)) (node (node (lf 125906229502117) (lf 128654940913716) (lf 125906229502117) (lf 125906229502117)) (lf 96114251522628260181950494) (lf 1603338648727093284) (lf 3408169))) (node (node (node (lf 9887797121271134814212) (lf 3506533) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12684992677) (lf 138555109113976) (lf 12684992677) (lf 12684992677)) (lf 58829979623499) (lf 68727060930637)) (node (node (lf 84628054144109948558278664) (lf 15704342533) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 101167352037526) (lf 8855446076609906966672) (lf 991287)) (node (node (lf 8191210140627843104918) (lf 15302008932) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504365) (lf 68725718556749) (lf 3449251)) (node (node (lf 11745419427) (lf 139650191573046) (lf 11745419427) (lf 11745419427)) (lf 140200551833759) (lf 15973810342) (lf 3506485))) (node (node (node (lf 9961593105864873607174) (lf 3506545) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226791) (lf 100344827939109294114947140) (lf 139104127590573)) (node (node (lf 50029725442067) (lf 12080021511) (lf 50029725442067) (lf 50029725442067)) (lf 66524816023605) (lf 1630359) (lf 16980484285)) (node (node (lf 123705863938201) (lf 109961363914776) (lf 123705863938201) (lf 123705863938201)) (lf 103916399665325) (lf 12913288357932668928030) (lf 3244303)) (node (node (lf 89464347826477860678565896) (lf 125357211287616) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 12953559217) (lf 16712016101) (lf 3473729)))) (node (node (node (node (lf 73733) (lf 3178833) (lf 73733) (lf 73733)) (node (lf 10994736874783114616866) (lf 16643981396) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 112163609419908) (lf 1925227)) (node (node (lf 1543675923) (lf 3408255) (lf 1543675923) (lf 1543675923)) (lf 1482805) (lf 14966989007) (lf 17114734831)) (node (node (lf 10537361557) (lf 16107233392) (lf 10537361557) (lf 10537361557)) (lf 136902151184565) (lf 136904298930377) (lf 17114734785)) (node (node (lf 55528894308389) (lf 131952670539816) (lf 55528894308389) (lf 55528894308389)) (lf 69823350956091) (lf 12986944727638820388896) (lf 3244315))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (node (lf 4094042157) (lf 128658162139236) (lf 4094042157) (lf 4094042157)) (lf 99135754527527676485877768) (lf 62129722712165)) (node (node (lf 98966516703364) (lf 12483338298) (lf 98966516703364) (lf 98966516703364)) (lf 101167217803412) (lf 101553310987325458780586000) (lf 13577312605488510992432)) (node (node (lf 6375596055) (lf 12483436602) (lf 6375596055) (lf 6375596055)) (lf 1414164371814563866) (lf 53332555817037) (lf 1144050660901912768)) (node (node (lf 8412526040113556504708) (lf 139650057355316) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200686117051) (lf 128108474179749) (lf 3522857))) (node (node (node (lf 1286277) (lf 3457387) (lf 1286277) (lf 1286277)) (lf 3288719403) (lf 12175328513094859710530) (lf 132507057873125)) (node (node (lf 84628054252200188107194376) (lf 16643981317) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 35737953558581) (lf 1531274456747122708) (lf 16712016089)) (node (node (lf 53330676293663) (lf 16107315312) (lf 53330676293663) (lf 53330676293663)) (lf 68723570860061) (lf 138553499295948) (lf 3383707)) (node (node (lf 1384489) (lf 12482986042) (lf 1384489) (lf 1384489)) (lf 9371810785588751483038) (lf 1908841) (lf 3359035))) (node (node (node (lf 1302663) (lf 3424633) (lf 1302663) (lf 1302663)) (lf 1450033) (lf 15906480331) (lf 9298240007368015970476)) (node (node (lf 10404224882845128286226) (lf 12482723847) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35737953443865) (lf 53332287332425) (lf 8523735135)) (node (node (lf 8265006124671624773776) (lf 125354526933016) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139100906021021) (lf 15101321375) (lf 3391763)) (node (node (lf 128104447402121) (lf 138551351017536) (lf 128104447402121) (lf 128104447402121)) (lf 4765294659) (lf 16175145161) (lf 3178821)))) (node (node (node (node (lf 1122437) (lf 3391829) (lf 1122437) (lf 1122437)) (node (lf 102816082649251) (lf 15301640282) (lf 102816082649251) (lf 102816082649251)) (lf 1468216364241534982) (lf 1630363545496281162)) (node (node (lf 1220629) (lf 1187845) (lf 1220629) (lf 1220629)) (lf 33538661720085) (lf 16040714443) (lf 17114718443)) (node (node (lf 12684894365) (lf 16912539772) (lf 12684894365) (lf 12684894365)) (lf 106115288604825) (lf 1117015867454455960) (lf 16980582593)) (node (node (lf 95119098552483) (lf 100067638165556) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956079) (lf 15101321377) (lf 3211553))) (node (node (node (lf 79791760605864921497911300) (lf 3473761) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7315365933) (lf 139653278580836) (lf 7315365933) (lf 7315365933)) (lf 128106595147913) (lf 68726792478821)) (node (node (lf 10256632915856606773254) (lf 688133) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 34638307581975) (lf 123709085573321) (lf 13577312604388730732592)) (node (node (lf 12819112095) (lf 13422960712) (lf 12819112095) (lf 12819112095)) (lf 104466222637210) (lf 68725718605909) (lf 3195139)) (node (node (lf 30239724216359) (lf 12214501430) (lf 30239724216359) (lf 30239724216359)) (lf 140200686117039) (lf 127558718357668) (lf 3440941))) (node (node (node (lf 1679517) (lf 3285391) (lf 1679517) (lf 1679517)) (lf 7449600047) (lf 5167996997) (lf 130307900350669)) (node (node (lf 6789122479188201341064) (lf 17046683653) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953558569) (lf 1827033) (lf 2072701)) (node (node (lf 53330676293657) (lf 16912621692) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311917) (lf 1826911) (lf 3178765)) (node (node (lf 31339370061861) (lf 131953878499386) (lf 31339370061861) (lf 31339370061861)) (lf 11806208975238779568160) (lf 66527500738633) (lf 3277117))) (node (node (node (lf 1695903) (lf 3539321) (lf 1695903) (lf 1695903)) (lf 62126769446959) (lf 15906480325) (lf 69826572574827)) (node (node (lf 12483526811) (lf 13422362631) (lf 12483526811) (lf 12483526811)) (lf 106115288719541) (lf 48933972287513) (lf 17114718431)) (node (node (lf 1306066984232058915) (lf 138548666662936) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 139100905971885) (lf 17114587295) (lf 3277077)) (node (node (lf 8560118005452542083208) (lf 123158724870216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 42336097181763) (lf 15638012073) (lf 3342663)))) (node (node (node (node (lf 73735) (lf 3539285) (lf 73735) (lf 73735)) (node (lf 837765199746654370) (lf 16912449626) (lf 837765199746654370) (lf 837765199746654370)) (lf 1695943) (lf 131407546245323)) (node (node (lf 46731190542357) (lf 10201636888) (lf 46731190542357) (lf 46731190542357)) (lf 1387141674136010772) (lf 8781650092566125297862) (lf 140203773485231)) (node (node (lf 8117414157133615939732) (lf 10201735192) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 7084382990303170461848) (lf 52232909840411) (lf 16712081633)) (node (node (lf 125905692565667) (lf 12080283700) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705591) (lf 1876069) (lf 3227941))) (node (node (node (lf 7379454313395251101828) (lf 3375461) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12684992683) (lf 139653681234026) (lf 12684992683) (lf 12684992683)) (lf 8560262138234951729288) (lf 68726792478765)) (node (node (lf 12282224791) (lf 15033171973) (lf 12282224791) (lf 12282224791)) (lf 101717107859607) (lf 132506252353741) (lf 16175177961)) (node (node (lf 14966579355) (lf 1187930) (lf 14966579355) (lf 14966579355)) (lf 35738222026805) (lf 68725987057749) (lf 3293443)) (node (node (lf 11342766243) (lf 128655075131446) (lf 11342766243) (lf 11342766243)) (lf 140200551866551) (lf 16040927399) (lf 3375413))) (node (node (node (lf 385041) (lf 3408241) (lf 385041) (lf 385041)) (lf 16040468655) (lf 7315529805) (lf 139104396091621)) (node (node (lf 7969822190145161560200) (lf 10200743943) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279136297) (lf 14967054487) (lf 1711436585126035516)) (node (node (lf 123705863954589) (lf 98966247473176) (lf 123705863954589) (lf 123705863954589)) (lf 95509714830349899919622172) (lf 69825498701903) (lf 3293453)) (node (node (lf 89464347826477860678582308) (lf 109964048269376) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 12953575609) (lf 66528037642281) (lf 3350935))) (node (node (node (lf 139273) (lf 3391869) (lf 139273) (lf 139273)) (lf 62126769446953) (lf 5436465223) (lf 69826572574767)) (node (node (lf 1946378261) (lf 737287) (lf 1946378261) (lf 1946378261)) (lf 106115288719529) (lf 66526963769369) (lf 17114833145)) (node (node (lf 93469629776035) (lf 102265856147496) (lf 93469629776035) (lf 93469629776035)) (lf 9298023808194401697948) (lf 53332689952801) (lf 3326231)) (node (node (lf 25841543503907) (lf 136352864600136) (lf 25841543503907) (lf 25841543503907)) (lf 55531042021443) (lf 136904835899593) (lf 3490121))))))
set_option maxRecDepth 524288 in
private def p2477835 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2da25c8c1c90b992e2e0e485c88fd71b144a9474d8e9a1faa52cca5910852e2617e82aa96cb17d4491486f895a1ab240bc4ad0d6d1d16364892a8dc313b4370874510da205c49981810b3e1b144ad88410d9a173c2e88b8a90831b1c49582cd05e2248c0458087038a07c240bc181102e248c0c785d9124e1b14363895b12562be405e891f05ea1b3240bc08b010e1b1c49581c505fe07c20e8c1d107a91cd620185a28dc32d944918b8912a6063c49386e10e6a1e1e17d8b628e6b2e244a9887f1082252c49d873512ae18dc5af89370a06250c3bcc53f0db11cd6024889b01561cd23abc541099d1cd64208b8912761d5c39a89428eaf254c4a58503126e2d7c3178719129d1cd64a588411712254c5b289230bb206040c7818d0dc224ec5ca891f059a249c27688db112e01f440b886f10ea1d1c3a587e50f0e0ac419e837517220dac49983230132027c4978157056a011c1eb83db0eae0e340ec8735019a1de405b4b798c6e1b6a40bc2cd0d991b865b289231712254c0c7892710fe21040c0894b102e255c31b893b05562d7c19e89370dc2140c29f8942902f2e244a9881709da2de448f850b126e24ec2028b93012e13425c9c089010e035c05e8b6296f32d944918b8912a621045bc894a97230cf41ba8b9112652de62ec818f124e0604276893b05560cf41ba8933171e2e445c98943129e140c5bc4b958c72101c2d14b938bb213b45c8871912852e4617a81570d9a21bc43a87470e961f943c383db03b2033a5c4cb65124621044a58b890a1224dc2ed85a30c6e18bc4ab8713129d2e3e04b82ae971719c44a74b658302022c0438b6512a617d436981fa9713142449b840512752d9642081811296022c0438b8917162d925c6c62f0ba2168a5c5c5cf0be2168c317894e971321040c0808b010e1684363892b038a07d42fb893716be24ea39bc87b0e6d2e1e20e843c970b05543b2c76500cd2d965b281f48ce30234045804d00961a3c38086710d852e0e119822d07b52e060a7839307b12dfe18981fa96fb0cfc1eb4b7b85ce0cfc14c4b79926e18bc5af4b778bee17125bac1c505952dce3ab804696e31c144ad4b6f8e0a2d525b6c6dd16d7220c3a387c305352da60fc81c512552d9e2e38b65838a2d8e363892a9673071459c4b618142133a5afc5d716bb10142d14b5b8d8a0bcc4ad871112652d6636d835516af24cc3888b558d8a256a5a9cab30b451cce39a873296a30d5436e4b4f81420a6a5a6c5a3108a13325a5c2050416148c29080e901da112c2238a6a9693063c5a28aa50b492d1e1c786f4968b02840c782e90539200e43c880286ff11ac209437d86fe01541be4b4385fe2d060e281f8967f11cc23885b2967b071c2e44b3b8d26071c2e34b3985fe0b0a59bca330ba610744ff4b1d883e2c7259ac475081d2cce2828a229663142428289f6965f11d42094b2996522cbc4c185d513f12cbe2f085d313152cb650185db146d2ca65948a3096570ba401880ce965327f42ed898e964f0dd41564b2588361712591c5ef0b8d2c860de82c68ffb21943fe4b1f8ad610642754b1d8d22171258dc62d0b652c660e482c6962f10542e64b158366171a589c1b3058d2c4628686d4961f17cc36a4b0d84fe079a585c76910ae1f6a584c745102e1342564c01500222b223b6c36305551d0e03387430ed92c1e1a5832c95d32ba426a4b05902e22044194b0385fa1b523d7c74d0f5d1ea643887a89603222c41f4aff828a099c1e74afd95ee1b7257dcab315252be61da8aba95ef29643e14af594b22062579c3a905892bc60e285c695df0efc19b4aed883a171255bc1c5156d2bae133807a95d320642c7874710692b9e3f187c191021f02572c7f915c722044204ae190ea2b7e41d878695bb10742754adb8e8e21ba3c5c8790f152b6643788710fc92b5e3058aa68f1b21ec3c64ad586ca0cda569c3e5066d1eae1b583368e931eac1ea87490fcd2b4617e82c4959f0d1436e4acd8e921eaa565c66700b52b2629f84d4958f0bfc1644ac590da2b0e440887e958307141634abf8bce1b5255ec3af14c92aee17b82c48f931d343e44ab991021f0414e4ab785f20b1a55ac74b10392ace2688845908a219440d4ab1853a2abe40e8aad90761f1a555c7f91553220440b4aa786261b52552ca750f89222e446888a954721bc4388860953f14c436e47a590d61e923e7ca9f11491d3e3a787ce95431a3c2e54a9f8026004414e4a9d8f5a1ffe3a587fe953710742e447f58ece21ac3fa4a9985fa0b1a54bc41d0be6172254ac34b05312a4e20285a69523093c10647ef900621e43f74a8f8b6e16d423b866300b52a362db85b508ee103a53ec49b14f92a2e351849b00f52a2610e862a950f18bc30c4a85837e17d42e44a838d1618aa540c6370c2d29fe43e884b911a212a53ec26b00f529ee4b680a1134529e604b84ce94ef0f0c2bb86fc94eb1d244224a738e8a205c2674a69800a06445344a7186de299a537c6250c56092c237805a94db06040bf47658eca1d6602387398e721d62399c733000929ae0028a69808e1ccc43c875694cf197432d805a94cb0d8c19b4a638c8229861aa86da94bf10144fb4a5d800a019c39b887b0ec9296e3b2806694b31d1c4414a57837e172252ac1c50b91294e17389b294a326cc527c2f112f9293616a82db1335) (ReplayFast.packedGroup 6 0x5c01f403b802e00ea01ec017007900d603f8034806701fc019403780fe00da01ac01f006900ce00f8032806f007c01b407b912a01ea004c00900f5002e487800a90d723f4005486591ea002a42bc8ed001520ee48b800a905f241400548299226002a411c91b00152086485800a901b23e4005480b91d2002a404c8e100152016472800a8fdb23c400547df9202002a3eac8dd001501c6038800a80df01bc005402d805a002a015c02b0015009e013800a80e701cc00540298052002a023c7df008d00163ef80048eff1f7c3bf4067905e019a39fc82f0e7d1d7642b875c8e83215c3a0473d90ae1cf239dc86b0e751e7e435879e8efb21ac3be477590d61dd23aac86b0ea91f4643d88048f6721ec3d947b190f21ec23b5c8710ed51da643887688ee722043b94177910205da04ac88101291ee644088228f6f22043e8479d911a20823b0c7ed0ec11e6e3f687d48f131fb43c4410d907604323c9c83b1051119e43284668473219411c4467901a119a3b9c80908cd1dc6405846684731ee411c476f8f6e08e20bbc79b02ed1dae3ce8176821b1e4c08640958ede02523b4c77101291d863b9809480cf1dac033475d8ed2019a023c761008d1d6e3ad80468e831d7402340058e82001239fc73f00091cf639e80048e771cec0024bb38bb62eca60cc641183131060168c40986f0c0461b4a8b805a2a2a05ac02101690566040815882bb02040ae415b8102056a052c0110149029e00880a68503020c1404195802606520c9c013032502de01080b68373008c0dc4417804a105a204c0150811102e00a840a895f02142574035801e00d2019c00f006512c604284b0806f003c01b4c8f8bfe2ef20d7c23d035d3236187876c9913022c6444c55861631525e8c50d17a12cd600e8b34973f17d45cf4b2f803a2cba264c08d0991104600e8410807f009c01f44c3811a130a263c08d098d131604684c4815b006405640ab803202aa057c019015d0a2e045828a8513022c144416b811205aa01dc027007500f6013803c9523089c548416d811205b253ec02d14f9030601480c0839b00ac0e6440f803a103a146c08b051906c600d81b082df02240b74413803a104a0d5c01b035506b600d81ac8353006c0d44c69803231a21bfc01d06fd322e30086d4991308ec1464c8782ae0b941eb4c8580b20e12641c03901b9317620f85cc98b7316c1d489b7075e3172427c865109d320601c80de98ff06cc20a85c88f8721c43e1484d9102213263ec6c9136d31ee32b862308d616ca63cc13f066d31de10a833498eb107c24f47638ec6019a639c42f08620fbc2054c718a8a0d7436e475f808e20bc3af4c6f8c621b6a636c5311409218e4318865106d314662886ac96172c2c03347378e6e00123dec53117d91ce614080470e721ef23f8c86b0fe131ae10d833498d3043c05741af82f606ba633c17d0669319620a85c498c714c436c4c618d2e1bf262fc6750df9316e59c89b718b631763648a1298b72ce44db870b0d8e283a62cc21d0669315e0c0829898ab06943b64c538d5e314636d8c4f9586217a626c40d0b6519ae19d8335022229ba334c66900b219aa625c1c5058531262ea8ba2988f072416543cd80ae015433643cb879a01d41e54c45910620d42a286dd020e1622621c33506720ef407a4c41877a29f261fc54b0a9a016a61ec05700b20dea61dc145079d30e615782ab023202aa61bc3b301720b1261ac9d5068a27a2546ca8d003a16da5a6c4ef169930ce0cd85b495572aac2164aeb80562baa618c4ef17411d8e43c8762985f1bf41d7873090a721e44294c2d899a21142d34c2b877e0b2a614c6ff12b5309e55584cc984b18dc36c4c2384fe1ada610c641080a307e36c8c1d95ea133240cc8711031306e356887f90fe217a60cc5d30db229642d2484390e2210a3c1c8710f05305e1aa80a105ca2dac5a847fb90e21fea60ac3b516c5304e5d5895a9823101426a4c0f862e0fb243fc88110fd3036024804d0aa21554605c7030e2a1fac4ad4c0997f21f9a603c94f0d8a1c344ad4c05811a022c31686370d861a2c4a54c03837e171a600cac50d992ffe2f385c697fb1404366487f90fe1b625fdc08d010e173c20e844097f321944314bf7895a10a25fac6ff0d492fce0d28aad8bd616da40ec81d155a0a6a370c94b0c5e1b842d24bf18bd616ca3b3c76700cd2fbe2f285b296d30bd45b48922907320ec41c4bed8c621b625f5c62f0b4929fe53f861897d319042d14be78d8e254a5f2c62d0b692f8e5a1892297c30cf436e4bdf86961b725eec8890f920a625edcbc1126d2f660ab835517af162436e8bd5958620ca5e9c6d506061cb25e8c089010e02f45e7c30901b92f3625684fb0b0d1d2e3a588389797063c2d24bc987ea10ea5e3c18f0b4d2f16364895a8feb1fd40334bc38e2e24ca5e0c08d010e2efe20e85f30a1211025dec5090da92eee2798bb982ae16225dbc0a105392ed627784ad0b0d1f3643887cc9767063c14c8aa515252ec614e84cb0b4d2ebe05e830101b92eb605e891e97571c14499474b902e1d2c4334ba984fe07925d3c7030aa12e96034804901e92e8e13f86ae974310142664b9f8116021c5cec30716812e6e383894e97331bfc4ab4b01960216925cbc307058d2e4e19e86ea8e8f1d1c40c84ce96d3022c04382cd05c2)) (q (ReplayFast.packedGroup 6 0x1c8c38f88b10016190453088830bea37f66e888049a67006400b8d329bf7142420e843e91db23b414d4df991061b6a698cd31053937de13f88bc9beb037c06d813502dd37ce00e801700a610fc6b184429be3055c5b08def960a16226f6c4051bd7063c6164de997aa1b8a6f3c4051859379630586d49bc7101c1ff8a6a9bc304e40b74ddf832216926eec6590cae016a6edc605088537661bb837900b5207640e84d09baf0cdc11f833a9bab06942da4dd384fe177c35a4dd1831e36726e7c5d50cee168c6e6cc491b972b8c42f4dc986b205441ed4a69834a196432b82ab055e046402d482f928600244174189831229a26e3c35b0c9a1b6a6e2c2fd0585370e1a585371a292abe55784ce8edb0c343b64dc18aea36fe35086fc9b7b04ec0604dbb8262296a6dcc1c5060e07da6dbc009005136d634585c69b67021403f84311269083e0ba8229041d36c62e8898a97cb06045f24daf8e46278a6d6c6410d6d36ae39189309b5319043564da790fa1e74290479b8f3622226d2c27707a92d3e1728b4e9b4717545f5c18f17d5368604280830d692b2e3328aca9b3f34440c789449b3b210c2d24baf8caa006c00e85b882d305a42838bae9b37011c4094d2d8a52148407680e90a6a29aa1a4c3491a59366617582e313d9365e19f8cd29b2b18b43754d938bda1b526c8c6cf0b65363e2a2834f0db9102e20587f10eb5363613d86b69b1720d4622854316e50d361a686490db50956128825503c936262958b929b0f179c2da4d8585de055c1ec4d598caa17a46ac86249b072f542c54d818eaa1d6a6bfc3db1afb1d3441e4d0b8302342a6bdc515113535e62da85b90bfe103a6bbcaf717bd35d61748b4e9ae709ec32486ae9ae3173c36a4c9d810a327268cc2e51a3135be06d80dd022a05ba6b4c0311ad135b62f98aec9ad714545874bcf817a14345e74d6999f610bc1fc84169acf1e744184d65871e330619f8cc09ac712342634d618e2e27126afc64f0b6535762dc8d5b910218a26acc8810b69355e6958d209a9f12b46a74d558bca197c2da4d518a663542643c33f190d354e25486330d59354607485229a9f178467d4d4d806210b26a5c1590eba1e626a4c4450c45351e3db87e2996f009400f8cb711ed35162f48aec9a8719543754d418caa16e269fc71b13d908ae1a686db04560caa69ec34502ae0f5a69dc9270012202a69ccac317bd31b629f8c6c9a6f00244144cd98f6e0cb22a1c54319b134d6251858c9a6702f406d4d318f8e2b7c0654d2f830629aa696c0a3053d34ae04e84ce9a431d8c6908a5a9a53269c33b89a89a4f027c0674d2582ae257a691c5ef15d934865b98d0d0e6d347e51386771449024e04980b68b071f1c56f8ab50f8a1ff405084f3006210145d08b2b0b0610c268ec76314b61d9c39d8b730a7a343268dc17d043d346619f8d029a2f27c41c489c69a2b20742674d13839200aa688c07f0106079a687c25104aa077a686c3fb0999342e1fa85b897a324ac5e8891e9a1310142d54d07946219dc5174d0593d219dc4f54d038142321c573829a9a030cfc0a783d699ff028c14d4cfd8c9e33e267dc031086133e62f285b499ef190c25586ac99eb063c2d54cf38d16171229ec5410a7a1d62678c7fd0f0933be2028819099933b60508ab119bd33ae2f385b699d314f466c4ce78bb62a4a672cbb512e5338e2f389e699c312b427e858699bf13cc5b04cdd8c5a205a66dc4ad0cee1ab266cc4a70b0d335e0c085b499ab16dc2d982490351130e59f84c299a709fc1ea4cd1817a0b121a3c347199f062c14c41b983ce07940b981b8999b09fc4464cbf999612b465f89c09997277c18189b4999328e425689fa998f2c142664cc587ea06042db4cc38bf216d2660c27f05c60f5265fc30313d532f62f385c4997709fc40b43a384ea1ad21d0c3a307421d92657c18d068209e41028cae997303b45354cb7895a10ba65ac0850102163249fc93f00121f7a659c79d10962d2c30c4cb1824a024c07e80ee995f18ec11c4cad82b21d043cc4cab8a7a101c2664ca999520b7c1758996995325ec16a897c994f0cfc46a4ca5945214c450e4ca3891e12642204ca187120d141ea4c9f843a19aa64ec4ab094a1d9264dc9bf0c6e26f264cc13f01e9325e17a803103cd325651685311441324e132826902fd32460e385cc991301e424a862b112a087a56ac5ef0b89246e3648960922f055c2c54913944a14c450c439f871e0e7c4d9490b9216243e51f8637146d242e2d18a3691eb23d451c8637146124162568031085d240600d8019055d23f62ea85df146500fe043803e91f323e44be82d912b923e617782d712c123d63188641145d23c63ef8531105d23861a5864111c223b657b86da91d300b401585cc91cb270c414817d058522060bd888091c3063c54a48dd855e0ab412381aa91ab0b8c464c18f053122f61c482d707a9226e2ff86d4912b188c120862a911b055c17783da910308f40d4487b831a1692370c5d10dc1002e466800a90d722e443548659162219242bc8ab10ad20ee46a883a905f2304417482991a220a2411c8d9104520864648820901b22d4406480b914e202a404c89f1011201645188048fdb22bc3f647df917a1f7a43cc3a915a901ee44d807a8fab226c3ea4027802e009a0d7c01b035d21c612c8c88807f) (ReplayFast.packedGroup 6 0x2304436853f17c32b0c5f04e61817201ea6fec01b003237f4720c2af114d37f672c80070fbe20a42e786cd10da2b8c45c8dfd119a39042f888a29c83173c0038e070bde2032703cbaf1c0e23126fece59000e1f7c41485cf0d9a21cc566886d0f822ebc46288b109ae37f4402818f04fe329c0ef87ed03660b0c1df8e329bfb1a9c26b8051002e006c73047df800e1f7c4608e410fbe23040038901101622c45d788c50e3e37fc0058e051bfa17544024dfd975e2314003864114c6220c7328dfc9cd3053c3b247df800e39c441d87130016240440584d7117222c472c8d33101202840ab87df106a20f43c1874d019202c4162838707b209fc73447df9162001c699880902ae39c441d8713001639cc00388b90a5a1f7a739c01d002e001c2c784a1095a203428485f3088539c60038901101622e44588e591a66391c4044e6f97aa2d42736c3990ec939ae72c8baf118a135c36685d91896228a72cc2cd000e39644688901101639ac40482e91cd139ae72c88d1059a34ce26b850d1a6539a64518e6589ae005c00d8db98bea36e272cc2cd09ae014400b801b1cd2396445181c503e207dc12e85f11cca0a32734c4d7059a001c62582c5100a0bd405e889e9ccf228c732c4d70d8a2364731c3b5189539860e28c4b03e2397e12e828c9cbb0c0472dc0bd15e539561df86fc99d70f141e3807a975f2ebc468801d003633aa71bc15701420322715c27f06aa314a711c6d10585385613f83d51c031b6c644cac30fc52ebe5d783871c02006c00e85b70bd222d400385e5001639544028e591c6e135c71186cd10ee1d3436288d9076a334c4584baf803a006c2dc862d0b6e17a445a80070bca002c72a88051c6e01440298baf0cea322433786c50d2e2362644ce59000e388c366887317f21abc356827f095a38ac4324baf803a006c2dc85b70bca01440038053175e396c70a821f0cde1b1431588d90dfa32242294e15803600742db85e91cb616e431688b5000e17940058e55100a396471b8e230d9a21cc5fc8e330dfa385438288c1197622c26f4cde909ad396e26b81cb1bd3173427382ca975f397400e801b0b7216dc2f28e550d960144003805306760cdc5d7866f04420d941b582611cb52ebe72e833b1c02007400d85b90c5a16dc2f488b5000e17940058baf043620ec36288d90dfa155c70a88c111e237a45e64e01803600742db85e9116a001c2f285b909ae39544028e3700320cf4158880b1c0220845d7883b06aa0d2c43287ed07520cd419b86211cbb397437e8e329cbb013c64c4e338d8a2362700c0070c5a002c72c805100a6183c3378e230d9a21cc5fc8e5d10ca380471986ac9c0319dc7004e5d84fe205c35788c10cee38720e8c28f10ee1d3443687c11162001c40286cb09ae06cc72d838703a1396e26b82c3059602f419241d1877e22bc19f81d116f5396616682eb1c41395e47886d89cab007400d8aac9ca317942db4e4388fe12c2713c64116bd22ae1fc8a6a89af22ac36386c911a2236472188ab0d8e234400386c911b2135c453801900360abc1898805062a202438488c105620cf471388b104fe22343f18ac30dfe20ec47886dc9c97006400d8e1b86d60ac270ac5711c29383629b86dc9c1714dc2674e0984fe12b435a4ccf86a2333a6fac35105322df611683d489af383444f88ab000e39547138e0d113e394426b80bb00ea22c4455804f0032005c00380d90292378409b81331c12236437e8e0b16fa37d43f64e0b89ae383444f80bb002e006406c8137009e389c7288de11c12236437e88b91182001c3ef852d026601d445587e3158637d44578bdf10761bfc70d4df580a2001c19d86970441135e4558e0b1c1a227c7138e51009e05bc6fa8019002e135c27280d89beb37d472588aa9b0336040194e4b8d8e1bfc4684df59c4e3944027816f1c1a227c455828f00a2001c41d83851c9637d472ac50d1c35394e3ac877a9beb389c7288e0d113e22ac00c8017000e37d406c80b11c36389c45883551ca22304706889f1156001c18e88b9100a14fc5a882cf110622243e187cd0e9a0a640e882ba9ca3382446c88ab0d8e3942725ce27116222ac0288007070e0e243f683351c961bf2728c70911a1393e3f18ac316a1393613583d09a5f062c6974cff86a633fa5bec2cf07122df2725c26500f61a741104e498bea1b52706c8ab000e383470d4e118e022362706c8ab1c4e22c416780071c1a2304708883b10d6391e1aa8e45814214fc2798d149c871c1c46648f1800e23c2708ce111155383670688aa9c831c5441d4e3f91062d42608c4f71821160e05085829c7b063c60c4ce7831e339a71dc1cd0b8d38e634087629c6f007400d8e358b9e16da719c4ad1c5538c604880ee9c5f100c22e84289c5b007400b84c10a06110a3ebc7410fad38ae38e88c09c53151c36c4e279c4e382446c4e279156001c3858e1a9c4b02846e14e2389ea22e2710c901114d387e1b183349a030e34680410787b2041c1ea4e1d8e06236270dc6c71051386610d86249c2f1a2c6914e158ae601ea709c6c51051384637f8e0a8fd31ffc3f44e0f8b8e096c1444e0d8e12382e36488d89beb013c00c80171be9382636488aa9c0f063c5494583831e160c14e4e0580a2005c00d8e0383ee07ec12d828c9be714246f94e018e0a23626ffc5cf000e))) (q (q (ReplayFast.packedGroup 6 0x299a258c00714e1123e235845288ff19d42e64331847a087a154c11301e907462408dba83131a5c2e64053855a0ac418981aa80a30d54371401d880e0ffc0c44019831a0614535401785fe0ea4625400d81422ae2003c4d7000e003400b88a700320bf417d8829101213e443540199c42005e00684ed09ae007400c8017000e0144029882909ea13e4278880d113e230405e80d9083a13ac2ca843a80a7014400681d100a623020e8c4d709e6227c1848d3280a700342768053175e231400386d50e2a37fc41d405380a2003426b80070612202427b8aa110190146003886a803735dc54a400d89ae001c029800d113e0c24414801b1c65013e34d8e188037001c5d788c509ae014c006889f05f6202c1828805031e0c044588309105239642ec86cd10da1f045bd87ed00a2013c1df801b119a1a3c37e8701070a3264577401b800e2ebc46284d700a6003444f82fb10160c14402818f060222c418488291cb217643668873159a09fc0e881de801b014c26b88a3114e001c17e88291c66014c26b88a3114e0bdc458801b02ae2304381800c8037014c26b88a3114e0bdc458800d1c9622bc2478e59000e0bf44148baf118a0be440285d90d9a21dc3a683d707b60e3c13f88d9119a1c04006c8a3114e006400d82a9000e20ec5e38e5900a6135c45188a705fa20a45d788c505f220142ec86cd10ee1d3443987fd10da2b0c17b88b1113200345bc8821066211fc6e4888d0db6190432585a109621d6445a84b9902200c467d8e43085912c626b80531146229c17c82f7175e2314028862d0c82233434585ef1c1e33aa23fc0071076014c26b88a3114e0bdc4588e5905fa20a45d788c505f220142ec86cd10da2b0c5bc882104de09fc466868b0db618b423f8ceb101911fe003883b00a6135c45188a705ee22c472c82fd10522ebc46282f9100a1764366827f0662076443987fd0b4233ec216847f10d62ebc462864b178e3964003805309ae228c45382fd10520be440285d90d9a21b45618899001a1b7425c85491b3612c2198c0071076014c26b88a3114e0bdc72c82fd10522ebc46282f9100a1764366886d15862de44108873159a0144027801900361b6c3168641119a1a2c60c826f19d622d401881e303660ac41c08625066237a2675ce59000e014c26b88a3114e0bf44148baf118a0be440285d90d9a21d441c82f7116217bc36184a1098223040ab84b90b1d30665d788c50bb2001c64b81df101a06cc5914bc79cb2001c02984d71146229c17e8829175e231417c88050bb21b344368ac305ee22c45e3883b0c9a0d5c36d4bc7800e135c02988a3114e0be440282f7116209e472c82fd10522ebc46285d90d9a21dc3a68e4b115e123c44683d511820e3c70e48a3800e228c4354b158baa3742480c5d10d9923c62f88af091472ebc46280531cb2135c00388a310ca0c0c17f8829100a1764366886d0f822d12451c0a1175e231414780c300a6396400e8017000e0f4c451835111a21f143e08bf9159a1f8c4368901100a0c9413c888d15722304406850f0be6110c25084c1162a002a451c0a1175e231472c88a3031e2ac405088f109a12ae62028ab319cd23c645183d300a60a3c06181cf064a1b4c0508baf118a3964451818f07a6014c14780c3039e0c940038405101a17cc55c885f0f4e007400b844309422c5446684c11182391c4784b15975e23140c78e5904fe175435a81df161719d458a4aa18be6007400b8dfa91e31c4c41d48a39cb2228c480886d10ea2b7c4784901800e135c02983071052071472c8baf118a1b342e785d10bae1b14466880d083a2a8446c48f1914602845d788c51132007400b8007001a1f0467f8b09080e10143ac880d0ea617dc01b841d019e10fc0ab8503118123461a88191054122e658583a68fbf09e40c681de897315ec478448f867e229c00c801b05530cf4158407b817e0b2a029c05309ae01ec46c83b5000e0aa438588291cd621b45618baf118a1c3c388800b0c82395a03dc07b00a6123c36288d10be61c8c6f9448f80a61b1439088d08553014c003883b0e0a236438b8e1280f722d4029807b11a21c84154443d8a7e3082154c00700a61c5c41d890110162ebc4628e65100a002c391818f11e2306203dc0531cce388445a8e59175e23142eb86cd10da2b8c03d8007175e231445a840510d501ee5d78bc71189014e00c801b00a622d47038e4080a722c400387df105237f403d800b1c0a201472c8baf118a1744366887317f221dc3a68e7311b2001c005827f003a005c029841d087a10fc25085030a16374c46084c7101219d46c2848f070e1bf203dc07b115e22c4003890110160cfc3ef8829175e231445c8e5909ae381c40682a9097239ac16282c310da1f04653829b114602840e08e61113d12e600387df105238cc67584d6855337f400e8017097101ee6fe801d0032005c003801b1c220aa44058e07101a38b44608e3700f612e625c8419087938de00387df105222e44588e5909ae39ac162887515be38da03dc4d7077a0eec03d4e079bfa001c3ef8829117239645d788c509ae005c00d85d70d9a21b45718e07114607140fb4b1381622c4a708ce711c2239ce00387df1c2538de26b8007016202f471b88088193055c0644e71800e1f7c4148e33000e20ec3ef88291172135c1df870d1cd6) (ReplayFast.packedGroup 6 0x22d449148498e8a256c338895312760ba40c78b55128633b429f8b988ce31d144ad86710d2e24ec5aa894310aa24dc1768aed0bee17bc491894f031e389c43687c1176d19c642a89370e8a256c2cf8b5512860234043894b1782254c1768849124617dc338894f0dc31744713862f10da2b8c2d186e11785212649d8855126e176459188490f922d12591c18f0e8a256c046808b17d616944a7862d0d1e17bc36148b5973e2c8c495485596aa250c5cd8e41129e21544ab893b1163101429f8ddc90ab21544a98745185121563a2895b16ce2eac3a2895b16ce2d544a18e41129e12b45cd84fd181a055c1798bfd10ea21dc41c874d0b1a155c42a862d0c5e252c34b86fd070e22c242acb6316aa250c720894f095a055c27e8b9b05e62ff443a88390b1a155c3a2895b16ce21cc5fc86ad0cea1bf41c386b704ee308c491858f10ee1d343fe859f009601340e285cd082a22d471788550cd92d9e5aa8e410d961cc42cf86cb084239045b3860d0e8a256c363892b076a2ce25b3ce41129e255c3208b55128612b45cd84fd16d22ff44398bf90ffa1ab433a85c5082a10bc0188b67124539065cd874512b61c1c4a9870f12660bcc5fe886d15521c044ab893b16aa250c27e853f17412e6e3a2895b0bae174c5cd8952951f2a3c34448558d6e256c3078b55128601f444b815704fa16342c785571c1e1bf4344838710aa39041eb4e638e8a2dc271bc74512b638dc5cc4e61812e0cf41564e59859a0bd417989231cc624ca5e4c74512b61fac4a7808d010e173434b894b0dc22f245c64e2789fe24025e1c3f508852c8e3638e268fd71a3c59147458fd624ec5aa89430e8a255c71b853f0db2220c40c8bdb16aa30c44a147458e8a2f0a72bc5db00620bbc0ab827f095a163441a88370f521fec5fc81e719f6168440b4e4b96aa250c278893a9a6b157c69a4e4182161d623a2c745056a2d544a1806b00d201b4362895317a22f0449b84fd1276390441a893f103214b45d04e4196aa250c5e881571c81391e1728e469c832d544a1806b00d201b449f893b0ab613cc29685889c6f19044a785ed180938ce31b8b790b4a0cf40c082aa9c5b19145b94e279782254a5aacb55127538161ac85490db9151e2a3840109992d56702895b0fd638144ad8b5501861b245e84e218112021c02480af01bd387618486d49c0b38145aa4e138bd6248a457c277115d381e324827d0d5d3816283808d011230342b6859c9bb3148436c8c0b888a18b431142a181420a825f1c08b010e173c2ef8be2980f06841584b578bc22c3601882ef16192d5648f8c0b12ae01ac034806d16aa254c28287090e46256c499893f0a6e2d5c4a38c0709ee2f6a603cc07124e179c36a82fd0e892c6e1fa8b1a980f14dc0508bfb96a22d6e57a8e0a96af302c4ab871f129e2f0449b84f718412d5648f8b57128e2d6c5aa4b598c8236ea5aacb5909f2303404680890b3a140c49b85d70d9a21b45718b551816255c3868e27129d2d5e606808d01122d5c2818b590b392d5e49b891f16ae384c034806b00da2d6449f84f91816255c29b86c70d8a24ac4ad870d0e22253c49985dd0d9a21b45618bed159e252c49786971ca92d662b68b5496af2d5c48f84f916b22fec60589570096012436386c51256256c2b6870d0e22253c1c08631077e31844a54bfb867a302c4ab804b00921b6c362888312b62b6c38687110d9a253c1c285cf0bbe381a5abc91f09f22d5c19e8b590c5a302c4ab804b009a1b6c36386c5110624ac4ad8adb0e1a1b344a7866f0b9e177c34b8e0496b3247c16682ed05ea249c49181a50fd92d5e6038e130c5a247c27c8c0b12ae01ac034806d16ae24dc2818bfb0d9a24fc6ec886c96af247c3168c0b1c2613e44ab806b00d201b42ee86cd10da2b0c5ab8b591a752d5e48f8e1300922d5c64b4e19868a1b6a64bc0ab05612d5e27c85dd0d9a21cc5668181034a248c64b827f16ad384e48f82cd05da0bd44938923034a0aaa708c35707a9383e24084890d5929562f58a5483db17342e281ed0c19381e6ea89229c0b2bc44914c138d8a304a6ffc0bd01ad37f60a685889bf708c41ea46ab8c5a1aac375833d07a937ce0a583d69bd318dc2d24ddd8c8234cc2d14c1f8c62307a6eccac31b7714dc36c4db7880a13426cdcc8907ad35de29f8bec94d3174c5344d47895a10143568dcb0b4534ce53a8d13910a1b62675c08b010e071418281f8993f0ea464f810f14c9327e17b82ac99330d144d84c3f86d60cd261cc62f0c2d30663a683d4917b0e2445e8bc79a8e0caa5d7c21d0c512a8615782ab02322a825aec2ab15970d9c1b4805a95730abc15585b50b6e046423b8aa18496016a547c74310b529c62fa8aa694df0c4c18a803a94d318bc5ae4a6780f20984474c62b08de114a30ec2090c3923660e185c68e6b192c39a48cd9256002442b48c5802a004c2d54809923e002440448c1809601241da83bf06f522d660684ff05e6055c48088770e9a22c65c983d6915f09f43b24007800e3762453c0071b6d228e0038aca913f001c6ee4899800e29a2414c0071a2520860038c9e80e3001c038406f800e01ba014c007005101ce00380728057001c015402d800e00b2405c00711d120160038c3e8cd7001c33547ed800e30e2371c007151d016e003805a8b2b001c53744d7800e)) (q (ReplayFast.packedGroup 6 0x10f42f28946854b02f417d82c680d310f44a3862d0cbe01f2024c43d128e01242f389528093173c21e894716aa250c035806900da13ec0248adb0d9a0a9469d82eb1c2501f603e8956854b2d544a184fb011a24cc36686c50d8e256c4958e59175a2be2046c6cd087a251c17382f11082249a024cb550d961a9c152872f011a0a943168c0d087a251c02580490dc21bac2dc87d5174a06840bd837b0d8e0cec460892a8dc32d5415286cb0d4e1cc2152c08d0c5a2dbc4ab8631129610f44a385b90d8a256c34b862502f61f52046c86116aa250c2568c0d0b9e01f435686b712ae19d404682a5129619dc5b842a5887a251c035804b0caa18946a185b902f60d9410f408d887a251c499827f1c25022e2858442811305e42db40878bc2336a03ec93b16aa250c21e8947010e254c045807d061e323c49b84ef0a7e1b8444188190549021e03e808b12762d544a1853f09e21b84441881915b6023453c82cd087a251c0448087055e069449182f505be247c6ff892a854b10f44a387d5099e06845c7408d96aa250c27886cd0d8e1b14495895b17c61c3c4a7407d811624ec5aa89430a7e10f44a3808d010e24bc370888310322b6c03e895309e21b342e784cd07ea2fcc49185e3170e24da03ec43d128e022c5aa8943127614fc49786e111062064443883911121d3403e81a10fa901f643f8923126624ec5aa894311b601f444b8b63067a0a941578315123e13cc0ab888d099e13342c7858907ae09cc13c809f08b61d640e842a5927610f44a38b551286012404b82a5099e02ac2778d7b126d2d8e49d8b5512860aac1588315012e247c27984ce925f022c499843d128e24bc4a982f11083248c0d28840925f24cc43f892305de0b5c5e8408b925e01b403580691a7610f44a3808b010e2d8c4a982eb05aa0b9c491892b126617ac5a14b6380da01ac0348d3b12762d544a1853f16c6247c5f58cde96c701b403580691a762d8c49982e3059e248c5cf892a925f01b403580691a7624ec5aa89430a7e10f44a3892f12a62fac66f891f0dc2220c3e18b6312660d5414c81810bce2f045464beb92762d544a1853f17bb206444186d8925f01b403580691a7624ec5aa89430a7e10f44a384f117ba24bc3a2888310321f0c56d84cd152a1b341fa81811c692f7649d8b55128613c4036806b00d234ec29f843d128e1b64441881915b61b1c366892b0d8a173c66f84cd12b6247c1fa83bf19d602f46238cd497870d2c4764bab81420b4c14d4b9b868a37da5bfc91f16cb0c545884b6386361434710487f887a251c300808b010e21fa58ac35517b921fe0d28b7e8e8b0d2c36d4671863a1b52304c31d1c9110f63a2895b0c121bfc4ab8707129e10f4338891f162a0c5436a8b650c122c543a2895b0dfe255c5aa8943127614fc5b1887f0c121d144ad870b12661c1c4a7827f0dfe255c21e8671123e0c5436a85cf16c62d544a188170be624da58ac74512b6182437f895716aa250c49d853f0e0e253c21e870b12662d8c338891f00d601a40368d3b1c42014418e8883162a248a21ec6090ce2247c5aa894309da145449d843d126d2d8e71b8608958b0d1470c8c891bed1826338891f12a61b1c49580bd1c961d144ad86090e0a24cc380894f175601ac034806d158a0b3417d83050d9a34ec491886d10e6063c13f87c1159a2dec0ef892f036630aa562c671123e254c363892b017a1d144ad86090e02167c044808701ba0b14163850b0df20714306884989b217123ebc17b03551e1e1b586ea86c31f5c1b0460992a619c448f8b550c121a9c398878706022d8a3c3cb550c121a9c39889530ce2247c3c386c71cb624aa3c3c78716aa1824353873112a61d144ad808b0112012c0248383182a0fb23c3cb550c121a9c39889530ce2247c3a2895b0d8e24ac05e8af88c13254c3a2895b129e1c3c4998609059a0bc416d8923173624aa304c95317d6392c4a7895717561b34436860910921d144ad870f12662b1431b894b178619c448f89531c962eac366886d180a2b0c35d86bf0c4a167c02586dd159e0cf4497821d03561e1c1594c0595522d544a18097127614fc267460995862aa45718671123e254c5f58e4b12ae253c5e18bab0c120c4449b88490dba0cf449d8a93080a060426a809705652fae4a7895717861d144ad870f1266254c035806900da34ec173835517d630140c785f1124530165d589530d9a21b43e0829897d7253c4a986bb16aa250c27d8d23126d2f2610e8624958b2f0c3a2895b0e1e24cc5d589531c9617c45624bc38e8a256c38789331756254c338891f180a1b1c4958ceb1c962b1649182f10d9a2b143704bab92a619c448f85cf0bb2248c6758b62973719c448f8b99838a02f416346e196aa250c37086d896470d546e88df8916b2aa42664855837a0b0a424cb5512861b8629f893a8ce3030c5aa894310aa24dc33889271092254c37085f70bde248c4a782f51c4e21b457188b51732255c5918855083a24da591cb230b992e665aa89431092254c42a89370dc217dc49182f50bde253c713886d158624ec29f8b698c821b62591c06b1cc62c8c19181cd16cf05e43f64b2383921f5245ac5bf0b7a2f22370c84912a6215449b874512b62d544a1808d010e2da4576868f0d2e253c370894a909321545ed467190aa24dc33889531092) (q (ReplayFast.packedGroup 6 0x3ac45228eb70bbe3a1c4bc82f51d66284c27c86cd10da01cc75cc84d15c6072416385cd0cea3ab451f862f150e16940fe8a6c9d6f36fc3628eab05ee0ecc1d48eb307623a1c4ca81c5156e17347568073033238840bf828504453ad62818a2c9d670ecc46d82f70762229c1634eb19d5e3a1674282c69d5f0b0475485cc9d571b146df8e8712f23ac475780bf01623a8c4ca82f5051e284c41184f903922e2c16185cd0b9e0bdc33a8ea91d5a27c45228a3f04fe1b344398bf91ba61abc22f8eaa9d63139c757cc4710453ab634d8699114d3aae13f82f50bbe1b344398acd12b2235c31a862f146e17a4501803115c21b840f2809f02e61e7a754c6910d26229a6dfcea71b7d1e7e0ca879f0eb53a9e05f83c7188e01ba752c27f183330644444ea385f2312a750c27f18a505ae08b816a9b7f36fc1e28e818df2248c606c41f181a17326dfce81059636fc0e58e9f8aea23026dfce810596072c6df88c09ccf023c05b4ad989fe177c56c8e649a7b0d1469e8e670fc5390e2168e4308613a762ee82f317fa21dc3a68873159a00c413f8ae103ce0f5404b8181067a0aca74dc03b08813a067458e8109ce173274cc38100ae3a5e08b811d098a167274ac7ed015601540d54e939586318a570c2f500621b3457080ca8517090c1454e918bee172a747c181055d3a360e583c505853a2e35086a3114d3a2641482c6893f38dc25b849f06fe10ea56ccad90d993a1e41482a49d0b07244114e83858a3a060e480289cff26544d78bf3146d38e63418e389cfb0c045794e7b81520ab2288c511054a02f46688c37163e236a73cc5370a4d39de1b9837100b539d63158895126d39ce1ea8ae795ce0a6263bc309060e00ea1b6c36d18ed0b86170896505b62582170c2f305c226ca738c23f044539ae32b85e7197a171c674817d0c55399e5618a9e9ccb09fc6c24e6383320aaa72dc62d10dd39660d085b8843308640044e4b8672390609e80f49c6f17a4495436f86de0db402d4e35888e1d92718c46f0ce529fe5bc863714fd38be35086fd093217326fdc5711b7d2df611b8dfa94df08cc5be4049809229ba550c04915412d760248b5c9573012455c40078092001a451c0491145227e024889e9133012444c482180922082004c049001131060248c40900b0124402466b809219aa545c04915151b8e02486e28077012401d403d809200f253ec04914f9016e024805a8b2b01242ca44d78092135a258c04909610aa619c8335027a0aa2713c0491182002401685ca9c4301240f88cdb0079384e08880f49a6f012469b4dff809215dc2ba8d369bf301240d28dd50b6e11dc5504acb80922b2a6f8cc891c31377e054830d0559373e29f8c249ad3012426b862495d7012416385c915d6171a6a5c63117da313c3564d4787820cd413286fc98f3051463c4d438b92171468dc2690399087e314862304ca087a675c263043d33a624984528ec317d42e340e58eb21cdc04d80e50ec1336e2fb8a9a999f066c6494c6d8d461bf2615c631134d30a62b08a5a982b17942e34c138bd2171a606c1c900e53016170899697ef0d147064bf586ae09f41ea4beb8f3e06525f3c5270a4204b47184be3882a06225edc6c9135d2f4611d8288978b1b244cb4bc1880a13bc6638bb4975b053c64e4aab80622aaa5d2c5d31bb92a460fe8618950306fc0fb47d18396171a086c53f184a22144278a87150221f43ce8bf91106210c44386371bba2e542d286ad0d5e0ffc0ba8229094a093c64e8a5b0f661f4439b8a91089a03b404d8d51069e15fc0864b9f848e0cd25c3c9d3031e25fa5c2c2cf05c625f25bfc9d70c82274a5b8c99b132e257c4cc82d9071234f25b7c5d3080a13bc5fb48a78092229a5b1cc6d140e14dc50a4b55891611a42634b2589e637c2064c0a105ca032241dc049001220ea589c43f088211c42094af98c5a188c47a4aeb828229f2551c03903f529e613488c1809223024adcc6d0db1160e174858292af18bc6e749438bce250a2a9c63b1bbd153e2a780570aa5254e27b8d68929f174c6a3494b8c82314a458c5d31161160e2ed85828033004c00c401d802600724a3c0811a95250e6a28a8c92770b8c66741d189de33a2094c08503a1024e0948092926f098468d433182f60cc2499c2e3176524be61089b490cb0124004886492572c9449149278d2e1892491c0490012202a48fc1c51321236e0248aea9183002401548978f12207a43fc3091af510f61878c8e809310f44958be700922f6a3eac315191d10f63ea843d128e01242f489368fab012449b841d17161f52420c1a10fd917f63c187a9019a2c4c0f1408d86aa01f6167829880db17f46ea406b829e2e12026c6750b890126024804d0842103a034c55b0a62161a025caa30d99012621e8947009216cc034894f00d6254c2ee8b55128612b4025804d00fa19bc31685b700da21cc5fc86ad0cea171c0bc87d480db17745aa894309f60234609406b8096013421e8947009216cc034807d0cde21040358b9f12561bfc5e2406b8096013421e89470b6601a403e866f0b6e01ac0368cd502f22fd42e348418096013421e8947009216cc034807d0cde253c31685b703022d544a18bf30e2e248c49985e104fe205c43087a916fe1b8601882ef03cd01f621e89470c5a195403e437b877e0b0a024c049129e) (ReplayFast.packedGroup 6 0x171a757c6c701263a7265cc0e919713aae1788cd29d3b10144db4e91936a300620e8e908baf1b143638093138e175c38789b28baf1b143638093138e1a3c7558eb11d3a175c757856d1d3e26ec4dc82610e0227146918eb5136a30046314ebb84ce0732757ceaf0d8e024c36289c71d3a1a3c75d81cd04ce1bf2600c4fb18013aee36380930d8a271c3478d23136a1c044e28e9d1d5626f40be8eb51d76220c36c870d137614fc4db4ebb81261b1c4218b5f136d3ad6316862519353abe36380930d8a271c74e868f0be206fc75745d781261b1c75589bd0d8a271c34785cf0bae2bb44da4e9f8aee3a7a74ec6c50d8e024c4e38ebb1d6a3a7275dc0930d8a1b1c4e3868f1d623aac74e8eb98b9a024c36389bd083a26d42eb84fb0d9a21b45548eb7974226da75ac9b90a621c044e24eb18d8a1b1c04989c70d1e0bc44be85f10b8e024c36382f112fa06fc2f886c5138e1a3c757c02d0b8930762028c1c9d57024c36286c7138e1a3c2f285c71a8a215c0bc8a8c9d5306fc42b4e9d8e1a26ea742c3c70ae61bf26e6cda30c5e3732740c13f067631e411f82209c43322466040939b7e024a482c9771486241451544e98a6e2d420a1c5770aea1bec37b892303960b2c0a184e91921365e623802b059534b61e283c71d012ece1a5874516f71e6c1964b498a5a337a164c0bd06020b2207ec5df05d61b3443688750f821ee441c893b0a4616242c380fd02463272584c34b18dd07060e082c88d770a0c0f8451d8a5a2c92119c1c519b5089e05c82c882bb02844e48dc313dd054605f8e8a828700a4165412589f213d44b3407b878e01ea049c0930d8a235c4d789591232208c5098a2102e207240a182c705960b341c38125083a08cc7298a0313e2277427a833f02a22654182897901420a6c3df87c70f821d3c3ce8ab50fc60cac19684cf09a20f54113851b0a3a0fe4696415181261b144d788230392050c1658125046627c472989dd067e10745018387058e0b345098151176628dc5098a0309ea1b3443688770f821d345bd8d971691049636288230392050c16382cd059605c45108a131232256404989af11ae17242e685cf1c4213ac276812512f2142c18083050a0e280c4f88995145a14b4366886d15521f042668d2b127633fc20088aa824b1b140a1882303920b2c2e68e2109d613b42e485cf058e0b345098093135e030c050812514061aec52a815d0d991aee36580c30d8a050c41181c90596024c16383df064904963628143104607242e482c71426024c3658cdb0bde0c940928a4482871b1441181c91426024c4d780bd017e139c4bc85c90b9a2c242e78ead148a28fc35d8a0319b617a44ca8143146d1aee36280bf104607242738b09148a17242e78093135e284c05e8979014213e42e680b10d7628dc52a8ae113292d2652281811691394e20f8c4107760ef44914e218446208a639ca790b912cae2f585c896131734348869300112b7e05f83b3059508ce20f8232958300c4639423387660ec453e892282bb28dc4368405161104961e980930d8a26bc0ae80bd017e25e427c8125132a071417f8b3919b60ec45758a03114e17ac20f8a370d761732092c5df024905761e986c5158226542ef812512f20c04742412581261b144d782eb12b2235c05084f90d9a21b443a8aa90f822b7c26784d11aea2d145db8461021608cc3ac87971c42280c5708b2b024a349c0ae4e21946e10742f48b8b1045349e2968a2095830bfc5604b498bca2a32559c1c505fe17c45758b388d77101405e80bf1d5a25e451f80a1156629a20a1c62f1691024e3628dbf1046024c0e48143156e3a8c27482230b99050e3628dbf01261b2c4ca86bb09c607245c585cd093a088c6238143114e3aa464981a10c191aee3628dbf02a20724049841d171617342f485ef0cea127451b8a450446311c1618143114e3ab417b8c93147e27c40c082f38c5e37342d24223893a0514135800882a3173c2f18b8b083a280a049c6c51b7e3a1c7558223083e107450186bb1a4e26542f18dbf0d8a088c20e8a031d0e25e4755841f0d76349c4ca8031039205c475989f105e6140420a838712b2235c36386cd10da21cc43b87b7159a1ff43a68151085a10bc537845b1d3a0ef44ee8e2102fe07f4197832b012604047294e218d8a388274ec6c5083a280c20f800904c605fc710c1a1146e10145094d2783920be455b81990282229c12e8e2082a30bcc28086cd10ee1d3443a8adf10e61ff4566891912b2235c147803115c210b421780cd08b605445378b730e821ddc69380991425349e39983f9014d29be537827903cd1aee3628dbf10450dc60a88d2684471b146df88230d8a3a1c6df8979044627c41798eab070e256446b828f02e207245c585cd0b9e19d41b88ab709d6265427686cd10e621dc5fc8acd0e9a1aec2cf85e90bca280c522803104fe374c0f386af020e117c11a879e8d771b144bc83871d3a1aec5224e9d932a0bcc36586a715b23ad430643718d8a36fc0e485cd0cea2e2c2e78e8712f2088c4f882f31d560e1c0588141057a3abc7568a45147e0dc451b8eb90c5e217c4368c4917fa265466d8a0286e317ac2f489951406140474e42238d8a36fc75583a905ee0ecc1d88eb1104607240d082c70b9a05fc1558ead06e2088a758cdbf0d8a28dc75582f70766))))) (q (q (q (ReplayFast.packedGroup 6 0xb9e3638093009626dc27a85d7138217744dd89b3080a22e44238a75156a21cc26886cd012e0b3417382f1132e25f4157819910ad22e604986c50d8e271c2eb89c116be19043eec7031389012e04986c7009626d43ee8ea919b521d634b8aec8fbb1b1c04986c5138e03f402589b5136e13c420e85d7138226cc4be85df05e209fc366887317f21f744de8875039a05f445c862d0c5e249c4df48b98d8e024c2eb89c112fa177c4d986c5138e03f402589b5136e13c417886cd10e62b3413f841d17f21f744de8875036607940178e9f10da2b8c61186af0b46128433a83f50dfa10ec1c3850b15b2258243ac6c70126175c4e085df09e20bc4366887317f209fc36289c7031226fc317847f0d5d1f7620e8d450bd219d42e486af039a18b4194c1790b69012e36380930bae27044d988eb125222a436289c70842177425684fb065226f44db8857137205c4296858512fa0bc402586cd0c5a21b4439887510ee2aa45fc8acd10721d3426684cf1ba6163c5e683f5020a19d40a78557091216e437e818103420e1c687899716fa355a2c2c5eb0b03066c54643a587ea2fca025c5dd05e209fc025436197f21ff43568b1b08510ca604986c713660ca41788e9d06c226dc29689b886c3024c36384fb1d6e13ec36380930bae270425685dd125222a440d8aa914ea1ff441985a30862163c321864502150ca636380931d3a1b1c04985d7138217744d984fb0d9a21dc3a68875107221cc3fe886d15c6167c256842101fa24a445486c5138e1b2c2d18b8d085210c431686410c8619144df8415138a1a5c0c485c51d3e183437e81cf070e042c1eb8d890b1d042e0aa81571b0103f636380930bae270436289c70d462c5c4dc80fd03863ac44de8c01136a3abc4dd86fd0aae13ec2568e9d021620d42c3852d136d042e2e888430ff62e342148be3137d03f636286c70126271c35185d713823abc4dd810b13661c144e280fd0c82302c4de40fd81261b1c36289c70d4626e475789bb021626cc38289c50a62175c4e080fd12fa177c12688eb1252318c442887d110e2fe43ce8839065214845e68361088a26d44df841d0312098431543298262383c194436181261b1c36289c713723abc4dd810b13661c144e2853101fa093447589290a42148c224812b0653019c3ee83a482171b1c04985d7138225f413f82f107a63abc4dd85df0d8a271c3518b170d961cc437e810b137e0ca4316804b136a1074533818886531a8c312826109c61732085c6c50d8e024c4e386a3162e1bf42ab85d7138225f413f82f11d5e26ec2ef89b9049a23ac49488a9021626f46a289b5095a13ec02586cd0c6618d4439887517f220e46e98bcd0b1a19e42998e6882171b143638093138e1a8c58b86fd0aae1b5c2eb89c112fa09fc1788eaf137603f42ef89b9049a23ac49488a90c5e3ad43f28825106a218461184ab06521b344368ae30b4a368c0c68581029e0e341ed858902160d822c0c4a5193a019c6a88eb886531b1c04985d713823abc4dd84a512fa09fc17880fd0d8a26e412688eb125216042c2852307b604ac19488b89d731f741d34eb58d8e024c2eb89c10bbe2b6c7614eaf8d8e024c58b86c5138e1a8c75e40fd8d8a1b1c04989c701fa26cc38886c701261b144e380fd13661c144e286a3137226ec6578c0b9a8a26d404986c70d8a271c3518b17137214c42eb89c10dfa155c5e6883315861ee45f686d90a42302c4df4caf8d8e024c36289c70e0a27142eb89c112fa177c4de864118c6220c42185a5179606340c28997136e024c36389bd0bae270436289c70e0a27143208c631106210c2d2818110fa1d3c56d85311bba23ac49488a909e2101c1ff87470d9a025c16682b3067a0d8c4d88cb9065903f636380930bae27044be86c5138e1a8c58b89b9049a23ac45482f11d6a3afc38186fd1376155c65789b1136e13c429680fd132e30fc1308eb8995f1b143638093138e1a8c2eb89c112fa177c178827f1d7e1c0c4dd8eb51d5e012c4da8b170dfa155c4de89b9049a23ac4548ec1137e32bc761c6cd09e226da657c27f10da21cc43b87b917f232bc3a68d5118462eb65d683d89d831a8c20e85cd04c2299c3124eaf937a1a8c4e0862d0c5e26fc31282610b9a10747574eb58d8e024c36289c70d4635144da85d7138209fc17885df162e3ad475f87031376012e27d804b102d3afe36380930bae0f4c58b86c5138e1a8c3658ebe9d6b0f4c4e086cb1d6a3afe3988ebd8ada1bf275ac2f10bbe1c0c37e89bb0aae12b427d86cd10e621d443b8bf910721d346e98bcd0a561aaa58bc6c50d8e024c4e386a3049a175c4e088eb125222a41c38267076e0f0413189b313622c5c4be82f10bbe09fc74889b50b9a105475a89c50e0626ec25684fb0d9a21cc43a887717f21ff441c874d1846374c21483d9020e2df423186ab029e2dcc295876309122f3275ac6c70126175c4e083451d561f8c5618e1918de3af2757c6cb0c1a171a748c41d0b992c5e13386c50d8e024c4e386a31d22024c36386c5138e1a8c13383b7078226c475889bd1d6a271438189bb0bae270413184ad09f63abc36380930bae27042e88ebf108e1ffc58b84289d7f1b1c04985d7138217442d18b8d1d7b18b431289be9d6b1b1c04985d7138217444d986411c32220c42185a319b63abc4da4eb18bd6) (ReplayFast.packedGroup 6 0x3bfc5244f1b940227cc29f89f69e330ef41dd80089dfb0fa42ce40d1861a03425cfcb9f035113ee27d84f11df93c5e19b833904c60882123c24707093c564f6835513550e7e1cf8d169e27281c25689f29e23269c5a889e89e1f263c5218a3113ae26a44b9818f05d2006a786c985141628244f08dcd133d3c2e6e888829e0b3c144d64f09861e0aaa783c49d0d493c165008a11132628d4515858312ed3c0e4fc8a0909ee25ba5bccee916f113ee4f984fb140d3c064cf818f13093bfe4e1839513d93bf627a89f694a3294416d82df13013bee36489be9df3126424e85cc9def2c5c77ac1c700113bce521867714953bc67728a0c9ddf0d546374eed843a0cea58bcb1700113bae0e582c29dd329642d14ac58c822b12773c27f12953b96521853f144d3b8e15882ab062a02aa770c70f13d93b7e36e8e6313322d444e44edd9cc63b4c4cc40b98172229a61ac6dd0db230d431889d7159e27aa76dc6310d5d30ae61589a89db31ffc4334d179a2e277276bc2f905551ab635a82310d593b564b48985199a2782769c355139132d665a89409da327ac1c489c099233b444db4be397c6262a491c6f71017248c648880a9da30e244f04ecf8c46099431442ed85aa0bb44b04ecd837605fa765c19702fd3b2632087449d8f29343634ec593920e544d84ec3842618a2760c1cb05953afe514897509e6283a485ca37147e292c4858a5918493af636489c49d73274c1c789e69d6f27541c789e896e32dc44d14eb5976a277a757c30f05593aae4de82d51349085610a86289d530504453479b9cc61e6a74eca2d142626bc4f88b2512f1047608d811d056139ee17c82ae9cd30d2c3cdcbdf0f360caa731c34b068a266a6e9c9d3159e279a6c4c02d005213aa584c9d91476291c5208b091355360631880869a5334a44d74d7588d6103a6abc32d13b1352e3f4842c9a1f28fc3188a44995f0cfc19643c980f20f22617c6c911992e1e5c3899895cb2b9467d4a5386220ab2526ca4d13860b3c4f64a4d949a294a605ca371426280c5258a45116228b2600c8f50db5242e4858a4a97fb279c1aa89a497c709fc4f34adb91ea2b6c51a4bcd8d9226f25c6c09316fb012c5afc6c913852d661338b17842e05fa570c3c10786002256dca3d0c5e290a56cc26b04c61892540c3c7078a0022533c493092e2e42493c0db01ba0454057490185ee0aaa45cc3131cc521de18982aa90db012c52347dd8dd60d94397479f9c8e25ba366ca610db2278429f89e48d8f012c4d546c5809634da2ebc14102760cea1c1c05700b20e0a28bc0df191600fa1cec18f05c6078a1cdc39b073a296a24fc1a506160aca0a6c14d0b1204bc06642018ade15ac07ec0091045024e524804b81261b1c02540d180b639dc73d408983322a02025c0fd0d8a271c044804b136d02262ba85771199012e36289c70bae270407e8089083a107c4da88cd09ea03441c383c3077226c44d9804b137600b44dc8703138a0d1429b8e0d184222244de874d0b0a3aac4be40d1811210744da84f50bae27042ee86c5138e03444e28201083a26d420a86fd0e222d8c33a86970b7a26ec61089bf095a26f45f68361110908062eb89c101a22714044841d136a13d42ee86c5138e26cc4dc86fd0a6e00b433a86970b7a30844df89bd0c621614546897d034238ac4cb40d18d8a271c3818705009626ea044c6c5138e034438289c5011213ac01489b9040202ec74585cd0dfa1c441ef83e3037e05e41c383af07ba26ec65789b1055613c46a28997195200fc6e1809701bd080636289c701a21c144e28089137214dc275802902e2175c4e088eb125222a44b080c109f204841dc86fd0cea1a5c4df863117da220c4428819109e133c30c86170132027c224844708961cdc3998a5b04022dca044c5d713821b144e380d10e0a27142768089137a1744320849f12c226e429b86d91106210c56d87470b4a1b340508181059a1fb44cb449f8a0e142c4dd88b11369022626d808885cf06fc59540d78b8a17342f581cc811313b42eb89c10d8a271c0688705138a03f436589b910ae14dc04485070a1626ec4da85850bba12b401f80d7119a0ee437e86750d2e352c4df40d78d8a271c42b89b901a21c144e285d70d961a846e085cd185e0f7c1ee83e302f226c415580d7132e32a404b8dc281131c144e289b90a6e215c04483b9119a1a846a287110a2d02262768705138a1bf438886970a2e26fc2f48c1f0b920fd404440d18d8a271c2eb89c10d9626cc02589bb01a2140c28389b512c20b842ee82e717fa26f443687c110ae16144be83231082265c6ba83550fb9034602589bb0bae27044d986c5138e03f4275802913721e7c43b89bd0ba222e405d88a71d16127c38185cd01a2035401c89c502f20abc4be86411646265a45cc04b1376175c4e086c5138e258417084f9120221b43818ac316b2271243bc04b1376175c4e086c5138e17a46a285c910ea3a2c0bc89bf017616dc381896107ea271427c88738a6e307a3cfc02902e202c42eb89c10d9626d42ee84f505ce26f42c2897d0f3e02ec4b0832315c2210405089968f3f175c4e089b50bba26cc27a897d05e21b3443b874d10e62b344368ac3155209fc173804b13761b144e380fd125222a44538e8b0e0637042e689c5070e06cc29b85471c0a2fd40ef8b510f3d)) (q (ReplayFast.packedGroup 6 0x40860e28eb09f3327541c489be9b63055c4b34a5f821610c22ecca5f148217645184a5f91fa36c44c845d18ba240844ff4a4f93fe101451945dd940e297c51145d18ba2177216dc2db149d354e6a98f98a07b0d043ac4e6d84fe39b281dc5e71fb940e62fa88d8a06f0ffc2ea80191bd140d602589d8a0670c246b550318dfe28f26e5cdcb102d40be6be83d8a05b289451189a31b462622815cf1314193ee67dc8a06a053050437e502780ea01e446d8c609b3f24946cf89208bb317644c74c058c8226a2176c2ed180a257a641c31719051186230845b0b0d30f661e86ea9e7f26ec4b08f3f13650d361a68c8917e940961888df883830f140e045dd8bba27e2811c04b13fe2904810c5d31465407e4ef89b51bee260a80ec9a31352205c4ce4c0f82c2303a80dca3b146618dc523501983863ac280bc04b148140560aa83d6a027288c4fc8ce112dd01461aa8050a02327bc4c98a3513b626b413f818f201f0cfc739500d85c625725b5c3551fa501465b58050a01717546ee4b71910622243e1874d16e20d5414c48d98d362362804ca8d19aa06a402c840ea00f07141838aeb189540164e589d70bc225fa74ace9511b9400e34d862aa00327844c289f31412395c4b44fff862a35aa7fec52b099d10d618984349ff7045c0b74ff9940e3b545064ff7916226f259dcb3b00113fd624c849d0b89375e5228a370ba6280a12fcdd70675096e12f825b0b8d3fce13082650b8d3ece7d98a349fe328c44b9898f001a27f27efcfdf14193fbe0be85cc9fdb27f433b89fa9a0f341c51b4c8580ae32127f5c31b1ad52d4e2028b529fd3084419c4fe793e2334c4ca48db9fba236c53e85c69fcb09ac352402b805600b42e44fe39426280c4d7899512f2003451b4fe18b92171413486a49fbf19dc5054d1f9a3e28b27e2cfc513c910d636a843503f13f762e48a790b893f6e24b84930b89126e2e3849b0b913f667a085c8870b3e8c1c2466b843619aa7ebca11146a28044d68993001a25da7eac5b7049216ca7e9c2cf16d93f4618e8c8a9293028414f490980ae015433948c7918e24244a487649f9f230c48389450ec93f361698bb69f9714246f24fab817a0c247d58cd09f93181c7de4dcf8a7e373a797cf2f06713f1e36489b49f8b277c4b2898113ce160c4cd4fc38e26292a7e0c0bf114d373e7888dcf13ce1b645a88f110c6e2692263c4c713e613cc4b344c789de13f44b44471888210fc23884c69f7f274450389e512da268c19f8b4e9f7b0c745884fbb93c225a416c89b69f73288c51389f714d228927dbca9911b62b427dac3071bc93ece51e89ad13de290c6e689929e1b3c345064fb18c5e31227d7c2cf05ae25ea1b7c6eb08f20dba7b7c9eb1ede279a7d6c6d70e590e161258384964302f45904fab91b60b1a7d4cbf9174535ee18d8d7a90ef069443b4fa7991222327d2cebd14953e8e02b80550cdd3e8602a81a70dc53e7e30083131bf13e765658b5d055a069c054805a9baf375c1104f539ea6292a7cdc39104ee0f627ccc4ad115e1ad27cbca0310fe271a7cac75116e600d40c581e69f271c1c5134f9182a616227c7c2770d5d3e3644186cc9f171454338c60b0ce13e265ed89969f0f145430286d49f0b18046ea4f838a1e226a7c0c71513593dfe5ea8bb483830c140e04f7d8dfe276a406c00910193dee23984c68903122424086b2995f0e34657475781461d5a7bcc0a3099d3dde5238f5f14651e6e147879a9caf13f472b410b8102042a740c1451d01377e1b98dde993f0da464f4d0385ca340a085c00f02153a0603a8e808a2f35ec28b400d89ee0032288c2fb0a21032627980c8873f0c9c1cf4f6587a63d92526c28f149908062b6820095470c5c5514f758102020c1ed4f738caa16d27b8c14f0b1130a629e8c289ebf19542d98f5f0b693dbe4f289e913be253e317894e87cf0f9c0fd4ed7834a3b5a7b6c1a115713dae23a85b29ed3144c70e4f67830201f27b2cf5905b2257a7b1c7af10d13d860d08a8c9ebf35d4198cecf066218a27aecc9d0b1d3d6e18e8d7a9eb30b3c169896491c328244cf8a0d11c226123cfc79f13493d5e4f88f53135d3d5608780aa9ea7391c4bc4f5198fa284a7a7cf2714893d366e585a49e9728b47a4c6c913753b6676c842e801700240054f478e4627c27a2c40514053d0e0c08b8e95f7101415682ab012e060457d4f4182f200aa79fc157019d3cf67748dce9e770b444d54d37868a2e8c62786de89ff028c27f43b9909621721dbc3b7077234da5bdc3451c320e245bd4f398cce067c2dc4f37944a055c4b84f35834a39ea1e4c07707913cce088805a870326ec4db899719be258211fc595047e0e02798c1370282037256ccdd30db21b745bf8641068a27aa35dc68d0c9e2b6431283310b7113fe04e801c89f313fc27c8a06837706ec35d4117822a045c1564f2f84c60cda796c939080a36ca69fc38f1a7d371e04280810b1d154e2a98a591b8d3cae4e88bdf134538161cb8e049e530ef41dd8d369cdb00d40f34e338102020c1ec4e1187a61caa13cc2791c211f5e11e87d69c0b3814736450195c62b0c7194125824a25a428089f29d673acc1624f278d922702548c84d15213a861a28ea09e4b02a41594f23933e0b544db4f1d825e3c72790c34b06553c7e17582f512bd3c7609380cc9dff) (ReplayFast.packedGroup 6 0x1fcc3fb877f1b1a1d640a980e7013e038c06780c705ba02da6c6c6351b1942061878dc520ff072474a507d8ab62ed26a4c5a905fa3522572c4050bb613cc2568ae514d12f3e18a8bcf19a204dc7fd5077895a175472b8cfb10021fec3a688611cca1bcc7045071896626e48389076a0f3281450a88b1143d41c62fa83131f9627d42d48a1b0daa141427686ff20e133be2568ceea0e3281450f8aa3184137c620e8bbf1ada12447f04ca19be2328268dccbd1a361722667c1c50bd6126c810802b188e333c7e04e798002024473c8523090e113a67ac15502020f6a52cc6d914b233d20f5cd450bce250c0bc81eb201140f636b8e8f8b520c4c17e870710453816104832a99df33bc2c74be1868640f22d4cbe10bda1c4c3838d9320f21c7c7698b650a1241fc2d48e05145516a6276907120f61b644418843103216a42ad8a131e8a13322d4ca0513ea285c4b58c11080a025c74785a8a0f7292c2ad8a1ea0e3243c2ad906e97c33b4c38985ed1b2613b483c871f0e422f8450389e114222d944b481570b1220cc561907f20e12f8676987130bda364c83c871f0e4241ec5f085091c0b17b45b2871f1da6288c6c9907920fe28946128af520e52f862f687211da641e46c9870709da2f844f88b650a1225e47a28cc782ae331a5f0c5ed0e423b4c38f90791b261c4c83d84ed17c22aa440c8833110616242c386d908be17b43908ed30e3e41e46c9871320f6206444186dd046e13b45548833196a20543ce888b16ca41fc837907d0a4211246128611120e230c4f38e050de941fe2f684d919e541f679b89e897c317b43908ed30e3e41e46c9871320f613b45b28509099a41f420289e712de2f8450b507d93be259c4fa8be182ae382c2c4809710662f84156507b89da28ac4f78a3516ca14244bb8a0102ae1624677ccef1069325664a8a4aa0f31c7c3898aa2a0ef1b245104f4b8ff633ea721c0471026390a6a4c713104717b45b2803b0e3e3b4c3908f4b15463e946a489f1142625e4279815720ee2b3c36c89dd0c5a243c3458625043a208a83bca131106221c40c8839099a163c7a284a1177d352639087530bda2d9448d871f15463b4c0ab86c9136e2fa44dc84f30b1220cc56187b90db214843168d49193541d636489dc9e971c7c7a55073940e177453e84cc9a931a2c6a45071941230945054ec593661b244f84b7996f232664d98c991389345e19c8335027a39325bcc9b7137a26fc4be89b5138a326c2ed840516f10e7e68b839f1d89326e64d89c4921f243c525506f942e287c31b8a18a0db382c268906b9402101451a490b8a6e242a834c9b9072a278a769ced3034233e435c8942998f331c2c44fc389f21a4481d4ed38bda00aa716c6c9145936e644b80ce97872f0c76988ec97d326ec2ad89b88ea71b244d9402f805e024a304c6431c5900be40c8a1308423d14304802f0ea628b4266853f1f851d4e38f802f8c1210847a28a37108629146eb802f145a1c545f48a4a805f210c50987fb095a10c4549802f108606040c78191132a36e44e385a30f8620644ac88d70c5a190452584cd0a5614f43758753067a2eac01946098842210c834906b1bae1824525506b942613bc7ae5069942613bc38f8a2c8c13284c27b897909da10847a28a37148a190467a86091329365619e88191086134426682970a5636546845067817a249a82ec72113e136760c785d50c8236727c8c7c3169e284a641c717149532062998f90989b282450b852d14452bc67a082aa95472d8c50f8a2b0a5a284253ec4c713ee13dc4b6451d934a285c28e8a22886f10dc01f44b38bea401a18bcf4309a10a0e5788a55076629f20ddc05b11463132044c50b03760a0c0448c8302c200e42fb905d162506ee0448039062e320c0b08283037600b2141c283007217dc20d84410966016c0d18285154506ee0cc81bb00110a0e18b80a902ca32020e1c4bd08762cbc2ce40898a160c5c01c85f703860224453841b0882124457640898bee0c5c01c808900dd070e0e1828303f109ce139838b1b093f4e2f485b289eb284c7a284f51fa62882832c81b1fdf13345094fd3932a375c5018a37148a3f4c29684cd10362fe43fe8e0916de19d420a88231fde18927e9ca2d0e2a024a27aca03142613d42778a491ebb1c545164e9d9c922e0e18989af14260c1c4e3831d12f2028418c89f1059a28845c18a2d0e2a292c1aa85371fa52e0e4d789f112f2284c48c88d70af6055c723852d169213cc5258e9d19da207c55487130aba1f243a68833148a33fc7cd8b831eb9418e1aa827f1c9e0f52830c9b10e8a265a82fc6f70df2051a82ec5eb1fb93d165098f45146d416e5278a0ea0b338647508883131a262c4c1884314d1415e16c8974a0ab069c2da50538bd6375281bc631172a40dc2d15051910a2fe444188430b9e2e8c4c885eb0bee28cc53489fe9c53191c7144e639cc62662827c9cd1f76006c4cf48e191c22732826ca11139a26dc50689850dbf0d145cd8c890dbd412e0e48e231715047608e8ee2a0930e2416782baa08f02845b646638cc61b0a27cc5e50b8913c627c896909e225b2822cc91190d410e0be81cc990f281c4f0899f190e25a2820ca01129e28d25d6c107175908f611e8220877318bc33d820917460ee4543503f813e133a655ccab108a2e521d1c67b0745))) (q (q (ReplayFast.packedGroup 6 0x68c1e78e5f04d610d42e550a3a146281a730c83510662064561906d1cc2383284cc11d0e59425e50d9079142d41c64fe8c3114610f4619c8335027a0f42236c46d19d137be28e8def0fe514764b7851d13cd37be6f79071135221944d05071880a37bc26a89e310ca27aa6f7cbc112e5135605081571bde135275accdf155220cc5928eb4a0a326844f18a15164a25aa814c3c30782009a77ec8630b0d3b2e4d4895f1346266c6d3899c9d7f28b44f88a451b4f12b421b4b5f90723382597c365066922ae7c888828cdb284c5038a05205601a20b6cb5b1b75045e08b816c8c3f13dc70584cd0a8e027c04c88aa8b37087419c45938a62369c631441399d2189a0cbc1970b263b2a0e3c1c71926171a0e1c9790cee25c20b5c12509da187c278804b00e2283c50e8ebf15ba05ac6918a41082628cc0e1859b0312173451d86750c5e1c444f68703148e41446dd459b839216fc81480c0882717a442082e717161c44191416b80e205ac2f48b8b171905ae038816b03872c4c2e481bf007505ae524807102d62e445af416b8bde17dc4c8803b1482173c75f8add00e219d477e8a470e3a05ac21d84bd0922001c2cd84130385166e2cd86ea882702fc5c641c39d5a009c3368249192505ae2098b2f08ee070c375813502d53bf65198a1d141e190429b8dbb1836220c44284a110862fe421d8ba307ea104c59789ed0b56015c77e8181192d3afe03884e50ad615bc2b680271fba202c0e385ef0d363f941658b8c89e313c475f4f51804e073477c41ab849206aa48dcff51fb922662f58df88ce71a5c6c481888c3f1074092c12512ea283c27b89fe80e711bc674861e80a701cc18585f50daa13b4391870b213219cc32b8059117217d43168053200e025c7a88aa3099e206444180890db23af2339c07321320c2c1558899049219ca044c6d9149501ce04490990c5a0dcc44f85f507ba3a8c19e830b0daa13b4391870b1546142401e80730302246c8529071214e425c50990a98ab6281a853c9f70ab6280a852ca371446156c50b5097880a133440d881914ea220c68486db0ba6290a48dc91b148a25e45108a13140628b44328a3692372a8c48d90970db6220c443881910721b244de89b520e6161c5d0902aa12f290c5008a35143e28444328a2a8113022424fc5f51f79022684b833d0112426424f889f2149230e46288c2a14b21b431690230db6220c421804b1466416c2d150a3a056161a850c1bf02fd0eb61d68334a13f1a6484ec69b004d127e02b805506e602a424f8672a137171c24d86a4a1330dd484bc30b055642560cc8070a12726e429689ba87cf19dc52041f38be20a1c0f94073861617d41f3407180de01cc03880268c3f187c2e2509188d2188a673c52b0db12ede0e285f11b692a960c782d1176e2a94673508f941e14dc50e46938d261a440134ad588362b5222ec45d184542362f881cc9f57285c2ea89869e2f0bec6684d238d1e348a725c1790399362649b862a9adf1e7443e4d5d9aba18943118ceb00b233a26aec6570cb233a4675862a9a7715dc2ba80269a1718048034cef895a14c460d4c7f8bc22b343fe8ba918fe10b2651cb4f175626ca1e3c3c7004d2ec603c83d0952f055c677493f880a259a154c2fd05590476389893f06d604743c382a9152e0ab40558f55079a0ce410e8bb0952f0aa408e87870e261bfc38b893f06d60c4c17e86d1152e0ac47718f55079a0ce47978621043a38ea54bc36b0fae30fc19c8d17118204f402b83cd07a218ac03c845285530aa408e87870cce19541b5893f1eaa0ce478b8841034205f43688a9715190aa670d81a1176104761b582a9023a05ec5d8493f86d60c5415682ab015223040bd87150dfe24fa617ce49157e1f5a5d8c07300e201bc004493f8a1a01cc03785791b1123061b588c0919b179c2d948c19c9630fa453cca308e121ae3eb82aa90cb14b46708857960a30c241dc9bf14d226f2417c64118c520363708d0b19f510de0ab84fd0b1d07be5b2850d179e0a9405e81ef086e13aa404c6551ab9164e11d81f481fb135c375402b8a5a33b2013c6c500130024367802a801720d440c8b488013164c004802d114e13ac07e856d105e2034432893f10d614b42ab800b004e1bfc41d88570b1205240ab80dd1011215e296800b106a20cc40c8ac31c1638345a88097067a0ab469d480d8e1603f600488a7118203f442b82c70b271b44015c0090055002e004800b10d503f636480fc84032b8c3e08bb080171b14100800b0e3e13b400486c51b121c1c2bc420189da0024362802d004e1a9c4668201105e13bc40686d108e1080627680090d8a362410088cd0b26203427b88091f5630ba2c9c4ed00121b146c4802d004e1b442c98440919b13b40048d89114e230416388cd1ade1b241004d6f89da00243628d89004e229c417857909e61c2c6b78808996332c42914d358be62ef2411c82318530c4c2d4422f9a6a0e541eb83d9045e3e6c256858d1852163a303c6d50c0e1cb2845c7071f492b762818adc90e306bc43881f0a1131074589508788e212442205085942614fc5255083a0d6133278dc9df133a15ec4b387f30dfe27d45008f1b16922bd45a847f3940626744ef896713ea1dfe29680e78ab62c9205bc031095a14b467085210a4620d441b844708921e0c3fd8bf912a6) (ReplayFast.packedGroup 6 0x14dc8314863955e0e1c0ae8b7110c63f8c4708b2918da0d540508b6d17862d3c29b8b7f0f82286c4c387e31ac931b64d48e6312f63b9c4d24863870e2dc40b88a8d217a0604316865710c614ac6738883111220643e1874d1c6631b447388a5135226844cf899d17ea187a636c2a1003627325b8ca43135a264c80889db04fe2a3419f81811ce529ce1b8853914e61e02570c355169d2abe5578965201a257a557caaf05d20b944c04aaf93360bbc4bd4a8b92d6257c4b18537003505764f0896513be13dc0ae492393ca25b44e8833f01422abc5a7484997aa3832334c9e113ca337c4b244c9948627bc4bb8a2b1b4e28020aec9e112ca266c0ae89e288ab0d545a8888310321f0c03e8380882318c467741af948625dc4d68a2b1d6a2842079c0710432124a03dc071109237042088c6d004e03cc0e4807a81e721246e0841101e61c2438386ff0e160c7c0d785e7157e2a3426c8fd88823138c2bb8922835f3c145948aa30dfa318433a887315b63c3436c8fc511062214421881917f23ee45d1907081e7212438486ff0a9e2a8c3838dc109921c2c01e80710bea161454281bf200e065c20884d909c61d847248c6d18c219d454582cd051a115433481f508f206040d7805b15c203cc19d4ae1a03a3dbc5708a43147a41045154ae196e230d2424c0710df22b8442481bf0ec12b86540841f1721212637c88490e121bfc55186fb0e0e1c2c038831f157e3c147018ae107863d6620f80c109d5380e5528edf1106221c40c87c310720e048398ecb1eb2131c75c88e11c4a380a424c6cf1091434e8698a0aa1b3349c50950d78ab63ad23f9c7f313e53d962f38f811ab719542d98f731ebe35d408e8d5a9eb33d947ac899aa1ab1bfc85550d392e228645a489a6a1a301c42c290cf837e336a7c0cf8121532a1403850a59376411637f8e2ca05b1564690501d93c2267c4e6833f15ce41127c0c41d1e0f16140384eb9939e27344b18b4913313a7e74f8f069c6b112471a4e0392de25744b28ca712bd374e202893f13ea2d244ce4c3ba15228125dcc99712fa26dc4b0800d13692a964dc8a1713ea261c4d0896b154a2812464c9e3071e273a28ed0a50a3a2822462c997137a23244be48c193462ee44cd47b38a1217cc20e872d0dee1b5427581511d1602ec18f448784fe1a9c4ce85e12039115e31785d51746218442185a50302217c4268c3912ae115c364885d11161bd42438a87009623143db8ac31b9a159428c855b0a3e30943d98209065a0cf461d8dd31712249447388c09ba7254448888c0987724a447588c197c2296a3d9c62f0baa2e8c43088430b4a06044ab86c910be213454381fd0096167c17987b31182276438a89d091830dac70d8339021e23023d9ca47138a28ac2828b030be641ac50842f39b9a26846e68c3b072e0e6447389250baa18bc5d1885f109a2a1c61c844914b61ecc179818d030a083261dc5d50c5e2e8c430804b1b9a26ac42f884d187221744458ac31086073c37a89a10c1e167c28c855b184a3e048164c198c1a2ca44fc870918321c5451a4c1992de279c1778031146209fc50b8a371876282429b8dd318320e1c1ca8d971379306629b896f05de09fc83189a511d20cf460c8e0c9ba7279c4e98eb91ba60d1460c4c3b946e1b5c4f38a3104fe2b6c5178d071db638ac43089a50f5207940d98a99179921ce4c78983131625744c289871326263420284f710e524fe49f896890c730ec1e7859d00ee13123a5c74b1b4d21464318e088f271e4c42846ab8cea1652122c6ab1c1107ee18981a520a607ec1228e02901b1ea43fd8bf91019430686086d4a19b20840384e03834a380a453c8a708e213ac03b80c09fb714242ff8bbf083a351424884709e4b14b44c34db19b62277a198c3311fb6123a373c1a520a6228c3738f24a1970de445150c984860a2204ac0b10129431e14486c28ccf02a417d82ac8ae7199c82a45718ae215ca862c0711ec214246a2841d0d4211c2704c5e11c11430e18a8513157d4306282872c8e931784177827f068a0e3c3a48b0c9987193c66145738ae6009a7a5cf4b10691f4e3c987d2844f0c1411350bf8e3e1c8c5228b5713e142f62d985b50662220485dc48f092e18927f3c21d0b6632342478bae99a327c41aa862d0c9e227c5228a6111121d347f3838718b2044477640a7819a033c04780a695ff3d042df85b483df0c2466882a515fe07ba85cc137026a0b2a85bc50f0e592ec603b8bb0a16b1b244dc43fd8e6e0ff43ac4c8d8c4a125c3144c5d8d323172474cc8d11d201c42cd821d1eaa0ab417e813c91d301e410d833504d6124e4748624827b0cd419c83d1027a36f401385750d3a1b4c27584930c5532366468363061e1f5c15683ad067242ce08780f4a163003450342a186aa0a82857c27f0baa077a856c717210f38244f8506580ee01e41e744f5935e1a9c2bd84f5140642ac2f98fff0a12107401d90870b8913d64d786a713e2108425684ef215a2d942e785f50bce265451b8f4520ca29d45fc8a69184628fc31684f4a15b13bc256842113e200f44bc8da7106a20cc41b87a90ff62fe48568f45116942b64d789f10d4e179c406899520a60c4c0d286671c05203613f85e1184618b440650ab97063f2a305c71713e110d61898fca834716a47ff860b156e3a8c0e287ed0282)) (q (ReplayFast.packedGroup 6 0x1ec05681f5098e002c0608005019219d47ef81c7140a30ec85188351066210c3dc8521088a188c5448e750c5a39ac2e387611412173c5e58984819330ec26381c7214620c444586f50d920e1c4db830303920b0a002c07100f602b40fa84c700160304002896b0192071e38b8aa2819327d450d80c90a3a261a064c4ad19be2aa4419858f02a6161c2af856110361ff45fc893d11fe22ec2f08cfb080203243fb89528193011c3a1867f0d590016038807b015a07d400583d3018214742ad852d098e05c40e3858111be247444e897312ba2ed42568835106620dc40c87b917f21d5c2668d2b0a420fe420080050e66201c0648b728b03156c29680a11692207c55487891066161c5da898f05d200c406580b10d92270465f8b18838f14b42ad81c712ce260c174880b19d9071e0e3881f15521f244198ff1176a404c4b38b451305147618c822f80e22a1426c8e4883eb131c0b8892511ce22944d4895f1342267c4ce89af095a14b42ad8ce110ca20d44198837134a20643dc8bf9099a133c29083f90802027c04c80050e66201c5b980c912f606be3008580819317846c686ad0cfa113a005c0ad018201ec005899b1352257c4d089a3133e26744d784ad09e614b43bf8da71f0220d441b880d12f5002e05680c100f601c40fa84c70fe6002c0d7851d0f9e032436484b3136d03263bf8405143622ec47f893d13c625ac25682e502ae0284268881f15521e243a68833019208bc2c680b117d206f45cb41af80f6030405681f50fe606bc7c086ae8017284c510897921b2002c75f41af835e1b3450941af9546131c43181af0ab619a483d41af835e21c44b28eb513d521c65928b511efe25ca431caa313c230ec5088e6f21451f3e3f984c71fc614743e789e112d230ec4c28e5714191f3e3bf896b001a261a3bfc52d0ab637ba357cf650f9e01ec05681f50fe601c40c08f410d5e173c2e48bff093613642738fe50daa311c18f46af8d5e284c5108979148a27c44388b488d5f2abc26386af13c225944f189eb0a5a435a357c6af143625cc3bf8a0c8d5f218c4b48fdf0d5e2612431c4ad10c602844b5895d038614b42ad8efd1c11218e558886290e32aa4419881b159a12b421b8b0d1e49218e26790d30a5a19dc4b589870d5f38247b18b0c83eb02b4060807b13ca25b45038a1513ee289c0508a7d0bf228ac0fa89890bc209fc006851d1eca347c2f38a8d03022c343d387a9155221842688b1b0d5d07d60fa80c1015a01ec5038a2d12da028453e8a2713ee00f40388f81189a17742e984d110361b2453a89bb0b4e0c1c0de818110e205fa0fac0c1015a01ec5038a2d12da028453e8a2713ee01c42678923103629d40fa86c91f0226ec28e85dd1f7206f42e985a7043a29b20fac0c1140e29f44b680a1099e206c56680ad13ca289c4fb898903ea1784586880b83021f3e2f38a8c8bf32d8c5fd40ad818201ec056807102e21c4c55187210f9e17e44f2896d140e28545158b51014229f45ad45f982e21c4c3e78aa3098e17e44f08969142630ec5ec8a108bf305c438987cf15461b342fc89ef12ee41ec59246cd9ea627c22fcc1710e261f3c2fc855b0cd3278c723896a8bf31c4c3f984c702e21f3c55190510d9a19a40e38b491a5613343ab8ac916a217e42c08a8d11be0fe443e8887155e060439d879d1072006c3c785230b12053c07746cd8e26153c5518815155220643ce88331106148429185891dbe1b3436e844501c20524316833d175e047c19c8dcf02f617e437147cf9546249447388a51336257c4d089a3133e26744d789ad09e6156c460883510662064561861f06ae1b72146ca2d142628840158978844735bc29141f592da27dc4c490b11445071e2638cdf099a065e49f896e81831c8c060413d8676384c19a40c18182138c2b7891b0bea1c7c060856b0ade009c27284e300e240ec40582230d36311c4394137990a0e146bc40c1826e141403d807110c6030438f87150daa0b3418f8585037e1d845c1813d1fca1a947f981c70302238419a87ce827b01c409b850501821b5418f81bf00f62e0c01e81970b0a0b3438a871f10c640e414681f5030205ec470813d0f9f05743e78ebc91c3321474b82468f9f31f485a85371e9e3b7c82788831516210c3e18ae1179a26742e986411a110306282813710c601ec03881710b9e17b42f385f5154a2abc38a80c10b7a139c4398493043a0e7c0ae8c0111c214dc76f8f0f1106222440c87a90f861d346cf87cf17ea2de4471895d0c3e260a5bccaa5155e238429b8c1920c609fc5dc864119422662439c71500f63f8c4398c190d922ee2060c5f500f6179c7f185ed0b9e218c03884eb018236f403a8141178617340be833b09261b245bc4bc3955e2a9433a86a51dda0e7c0ae8bc3180340445214bc3955e238463685371e1e418c5b8c6c912f9218e03b8f58826f01ec03881c9096604dc2f685e716e20e1c4318f19083e31745c886750e2a3f8c56d887318022f0c7d94c01934e266c4d489a108ae26925e1c5cf178627844b289df001a338a5e1c355180238ac4418dd114612dc603881c91c45218e03881c920ca1b4416384e7017e2e441358026826f12cc55780710392141403d871f0e2a2e2c24d85c709ce19d4623838711b6394c1358fe5026e05745b8886312e625a44b5895f12ba) (q (ReplayFast.packedGroup 6 0x21cc72449278d92236c4dd47b39fd61cb2366c8d90ce511c634c84708d0b066c7664673804e1a6449545978a062c7a173c8950ce5035e17380d68b03148c29080ff07e229aa2bcc37905590fae03180650d0904e657e829881b7127c06d82cd062a0c6c09c84e10bce27ac4d48a0d02321bfc3848a8d14863b941f1c18104db2c545a841399462138408c8b2904d904662f98aed0e121bfc3d940db893e2834038850d1ad62afc4fe8a311652101406d80bb09ce04e42e6817902fa09b457882af023216542708a391462283437f870914862b6c79e8a2684db27f45068405131e286c00589a90a5a1b3209cce8b09c1036e6b589fd141a143455f8a31080a127c594803f0daa236c4e0892701b603740548a59027213ac20f85bd04da0f8c79886fd0b010f8e5188a0d14363fec079871515b6290c7748dba84db0fa41f1816107d63b8c01387d704d904e62cb81391bc23be4385857894b3170457884eb07d2165c6f044e18096290452286c91382138446dc309113b02f474444e1913a012c5208005148a1b244e084e10096290417e8a0d113a27f44b984f711b6254e420807091b7012c5208a450e461b244e084b305fa283444e89fd14622ca457d833d06ea290c7788c1d14b113864b9889d13fa291436489c100962904259898f00620bf42708a0d09ee27ac1778a6f144e236c0ab807900ea072c1358fb70fda02c40c080cd0f022ffc571895294df291436489c100962904259898f05fa13841c38a0d113a27f44b984f70af614145818abf0b9e1c545188a4315f60cf452c889d13fa1014177803109ee253446588831112210c3c187a90ff61d3439a837114de390a52cca0d1c1a286a46dca450d9227040258a4109c2236c1e780bf10522a624a9c89d13fa28c45948a9291b7012c84c8a4089c3291436489c10096290427088db09b62b42270c4e1148a1b244e0889d009629040028a7116060bf42f3904b1d29138652286c91382012c52084e111b62c0c2e08dc491b7227402580051481138652286c913821384623802c828b051446d489d913a254c52249a58a6223561aa8b5115ee2352452c41d215122760258a410be6142444e88a510ea1c2436a89a90dfe01248628ada914b0a3c0258a41141a227437f870b0e12290c4f58a271c8e25cc2f9887511ea3d6c3d98d44913b012c52086ff0e161c244d28a4313d6289c44187c3113a263c452828f06aa0b8c46a8299146206043d98942914b012c52087090a1226a445282fd00921b4418a841d114d229650d804b1482323c452489d8842012c520889d086a26a24d2c04b14821bfc3848a431de21b624a9c04b14821b244e089238be6246e20e88e1971601c2452c8a5131e28c45068709144e230469a89fc918314b420285db169922964d48a0d06263f2c3848a270a5a41c440c88830dfe318c521489d9436318c4418819114a0c7444e48a5943627f463188831032379428a889d92e62d24506487386321cb21f0cb4107c23a8a438c6930b95218e3918d04901b1414538480b8a1e00f23fbc4f514591f3e5098a3f0f9e29123f9c3071c911f3e5168979140628dc57289948ec3178413f862f1b96368a1b0c6a700e20014286824700161c5c37f857b02e21cb43b085e7157e2a346ad82cd1e822ffc24d85c90cea1a9420a824d0f9e29144d790d9132a271c5098a211406235c48c895913e2178413f84ef095a0d8440d87c50fce20dc3ab8d2b12762e048168bb48f9f3b1463e8f270bce2a347a08bff0cea3f1c85a855b0a5a2ed441b8bf91c122dc23b0c76118fa1d843e789df13c627ac4f3852d0ab62f023e7c761165215ec3e7852b0a5a313450d89f51342261c83484ef080a2e140c7827f1ce60cf46ca86eb10c233723e7cf270af61b244da8be9178226f23bfc18f09de379a3b0cb29135e43644ca8a1314063d1451b86cd89de37aa357c6c9136a27047fb89c48d5b29145258a03146e13bc6104669817615bc275458d804e157e05d84ea848f001403883090abe2c8401f400b800a127c0e38715000a00fc2af81c70016091c3848f88848f001401f855f048e25f438486c91329091e002803f0abe01c438f858d0cd226dc4d989b9138a14dc17180c90e12418c4de8387073e179c3568a8d048e05ec088833a8cd3001401f855f0e3e163436486688d5b179c5468f4102f6345c5ff46698e12284c51089f1149614dc1aa80c916a228dc44185e7151a1f0c7b3458d93821c242c0c6c91489157e286830920cd071e005803f000a268c4c489e5038e0c244dd855f154628ac2c08a270e0e38b22c0c35505c603245a88a231106179c3e18c571519157e002803f1312071c18490a483eb2ec424941c793462794002850d1b26249c55f8a27017a288c4dd80c9208a28aa064ca631b3a220a005c0050e2e0c6c3908723154628ac5888a27134626242e785e70bba288c3208a58800b01c4060800b000a25b45038a1513ee268c0508a7d0a3a2624174800d1446179c5468f4102f6172426c86d50e2e0f941ef8a2b066a370c4e8400580f600145098071015a07d451089791692206444190d9148a002c0648a3f17da320a064c4c700f600145098071015a07d4510897916922aa441990d91406291425685871032220c064907b011230845ef862d146e27742f38fe681931c5c005400580e2) (ReplayFast.packedGroup 6 0x1b72056c6d7015a326c48786d711ea1c1c45649d5817e365a4b1c56b0ade009a056c6d7115a23d44b1842111b62744056496392c623d44e9c5ef1235274617e85a8921f1b2448749cf8c2214824e6c0bf167601c24e5c3051731272652b8070933318fc31b8fce92c727ec31b89f8915b012c80d43b187620ecc013445f827603d2073c9b71b7626e205bca0b1b762862035c5870b12117c035406595d60b0a028c0650be6039c45689db17b202dc5c28b7f0db2220c3e180511362019481989630be6273428787231f6a2c0c4e48999170e0a82456c71500ca17cc073c9d1177a273402889b100ca40cc4b180b7059a0bf41838999170e3ae40508ab0816f019402889b1139a2f6443f8963016e1bfc38a871713ba274463f89c91332039c4e740b7816e277438480650be601444d880b713ba1c2c4e489cf13b621fc4b189cd13a213cc4568b03133225fe05085f8915b142403240b780ca01444d88b850dda02dc28481098be62f4a05bc9db00ca01444d8887f12c617cc4e68bd90a1e3e0c5818723059a266476e904680cb01444d88b8513ae27345ec89cb11b6258c27b80650a0a1fcc4bf80b70bce1c8c38a8b031392276c5fd88851dbd02de4e58b8513ae274c2e989cd080a01945ec8ddd0211019602889b10966272c03289d313a22f544bf4065970a275c5dc89dd13a2272c4e680511362236c4b184f717b222b44968d0b12fe401403289db180227544e7855b016e359c5da406593a2273c5c289d7177227744e589cd0ab601925dcc709139601444d88b8513ae27345ec89d109de1bfc4ed88b113a6179c46d870b12c627246d38833106e2b0c5fd8bb912fd31fe2f382fd18333db403844718be6236c284841d1ada00ec2384bd5970a275c2ea8051136227345ec8405095a13bc266881b0ffa33ec60c405180a217cc4e58b8517aa27442fa897f0bce274c4e686c913ba273c4608b7f1ef931b6284841d0e46229c01d83191c910146636805091df323c7ed83190075014683a8b8518fe276c4e488ef12c6275c4e68bd90e1227442798cdd13a62dfc61080511396118c4cc4cdd939a273c38489d1170a31fc4ed88ef13ae337443a8697139632f45ff894300ca05e42ab8d5d0df933764e6896313a213cc4e48b8513ae2f644ea8c350c62307c443805107ea20e44cc8bf31b4e00ec7ed89ca91df23bc5b2899891df23bc63f89da91df2e144eb88ef13a632fc4e480c9093e25fa477c8ef197f0c6c58848ef851e27345ec89c91dba0b3c36e81391106060440c85b70b6a0fd431688ef09da1332477cbd9170a0a3c76e86dd11121d344428bf9139a27245b580a3059e04e44eb88ad11de3f444bf818b0d922f5413f8b0d13ba27445c08391193a313408c89ca970b1c844e4871f0e0e32fc4ee89630d922e142f68e1d13612e16286871f12c632fc5c24cc583d62ffa65fc9d10e26276c4e6903d1c8e266265dcda7190b2fec41b4c839e161b6263fc6ff20e931b6385907498af0e4c0a583d897b32f644e64c4d8bc2308a60ec1790351306646d896297b32f6429689ce9803179c7af4bfb85de00c45668c7f198a2d5a44bc4d1112e032a5ecc9d10e2a276c29b89ce97ab1c2483a4bc383022d5a032c4ef0a5a2ed441a883310322b0c3dc8064978320bc5ea8da68c0f0c1c3034bb99dbe1b6456c81a50c5a18042da464589de174c202864504fa22d442f88169763174c322818d1a11118e2848ad7007617cc84441098e2a276a032c8ad0a5a133c36e8109099a1b64231892d046e2dcc401878b0a46148404883f101de0194095812317da18442c489d71062222c37a89dd0e0e40d2032c5230a4239e40778065089d2e5e2b780bb15b92e1639089c88ac315846fe4b798bd60a0c59c4b7182fa1892304c09d0539066e2ea827f1702041c5d687630c12308a098c19b214104b609681311aad0e6e39d87370ece0e6c7024b5b8c6219dc6774b599b72133a539ca2b095a290a2c0c0110b01027e04f8a7289ab13cc26a44578cee115a586c2e320c50ee62ea83b896131c4c69f42e78d2e0b9a029cc2900a50a8617282a0950330a46a448e58d2e188a2fec2ef0bf9226e521899313de2c3450046c5930e14dc4c2469d96b638322bbc4190a1613aa1dac3b51d11136e6478246876b012c26d8071017a21042bb84e709ca02fc4ba8a0f1356226c05089d9076a0494278871113da0b9419f829b0f7e1f0c3a788830d3a0e1c1608a81065612dc0fe817f033600ec22085af08751a7638686fd0e061a7458443b58142287436289ed0e0a0ed452388551b860ba44c8489b856a0efc472813c8d8b0b940508a1d067e389414d8a470f8e2ad45a48703145115de44d82468aeb13ac2bb857501e5014616c80a100a11a7634f869d0d892d362968f70964328844e38a1313e214dc167826c962b2c544bc4b1b81b625ca58ac96712da296467248ab90fe25e45258a130a6e2c544f886d906aa22aa58ac303191d29f62638a7d140d2bf64be8cbb13692bee13f8af095ef05241ed4af1989e205a572ca2b13de055c4bb4ae190de2e8c4ef4aa5a09a278247cc8f912ca260416e89b29527290c51389d712e627ac7688d3d14352a2e80f89ca950b06840bf4a6f942228144e6896913c234f45034a6b843a068462c8b5907a129664b6855b12d524ae85f897890e7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x220c40c8c311415063629886d90ab62d7c4434101816e04043858ef2820302dc3858100829700c4256853117da220c44387fb107210bc67d8cb719c2371c1f7854f082d040605b85e70bea17cc2e7814b0cee1a0c3408b1b13fa263c50d8723129a232c4868d0715b6347c2988c630ab613f42048101110e210c0c688390e6a158464087648297179c05b85f30e46302a05bc5e70be6173c0a58709016e3bcc0a5870909c2179c0a587091a0e173c2f980b70cee288421187091406220c421857d94d2284a211c709184a14dc50940b78e12341c56d8a3d016e220c42185a313f61014505414b8bce2b6c2fa85f30b9e052c51c8a3d145e27ec4c68a1913d2289457d882e8297179c56d85f50be6173c211814b0afa28ac4c48a2313ca03244d1457d8afa1fbe3f788070fea23d42988a170ec22682403c9e30a6227ba3f7c7ef13ce27bc4ef8e3d13351fbe13f87ef0feb28d4500876113591fbe47a877795e22fb2211c9fd131e28c450d8a27118228320a5c5e70be617d42e7867b08f228ac4c48a231546177480540a780620bbc13f900b184a100c2028883110a2224421878317f21d346f48c231b92063421187410eb21ddc52d814b014d11e623c857d9326260c4c588b1130911e656d8479143e28d450088c1142111e65b1847913ce278c4ef88c113c1153e2ae87f488f309fc23c854f05de1d2c47b89f5116627e44178883110a22244218bf90e9a37a46118e65111a37240c0818d067a32745c4839315f9153e4b7896b12ce20bc242c4ad189e313223cc27f062a256c441888510fa2224421881917f21e743a688c31846205c78989f513f237a40c0818d08f22e3c836447984fe205c47b8c230afa236c2918afd05ae2e0467a8c9c88c328bc4898a19178227a2205ca4b14260dce29b8a2082032b6c51c8a431a6637a2000cc7d0002281450d840b17da040450c883506e5102e284800113ea288450d8a05130e22fc442888717f220e41b98d81143104062768001143614244fa89870bc222fc256850d12d600c43fd843107ea141436b909718fa102a000c8bf18fa1414286850909da00043f783f5020225e452c893f12e625a45da896f10662b0c205c6d90c5a2332080c10109c1102641a8460820313b4284850d0a0a31f445f80010fde0fd40808f450812220c36c862d1b211026509850d10322d2459889ae820312b42ad8069106a20cc40c87fb15861ee436e86d917da20bc11b8647067a0054291852102020fc42048939081510262568b491c16025c154892512f6011c01885e1100e10bc242844e80031b5c2a789fd214e280c4c189f312ce00042048835106620645618b491c161b744ce80971801102615a85890812055c665400193e627f460f8000881316240ab89df0b0e128449a88b311ee0fd441d88191692382c4ce809705520abc19e83631cee0604706805110fa1e74290844508f218b420486771965102641d8843081217542d2483b904a220c5f6882f081100063f788f713fa429c4598935140627cc4b384cd102a2aa440c888b0f3a20cc4418c450a4614842c385610dba1b64714847d0d5208dc5b986f50f16200c1d0844f000203ba3f7c7ef12d240ac50689850cda17847a547ef899a206c55487fd10662c5423089951a9e2912230c55b19c213821b9cc7d0a1a14142848b1509da22fc4c38a1b13ea17842568373184e33ea1b9c5050a1227d436b909707ea31f436785b30c5a1b6427685090a0a31f445f88831032221c41c866d0a1a2c5441d86d7099e133404b83f505521cb436783728813156c290806919c211841f8847d08121fbc227483b9076337c4d789a1133a12b403448bf8a12091c2828a27117e1904599850d16630bf44a948bf8a0a31f436b850d0a1213b445f8d1f142a1cb436c88831032281c0b684cd20e6025c53d83f50552179c1b9c5b306e6227a45fc505144e31f436c888517f22cc44c485e11ae6220c40c8903117e2504286896d140e285430f8c7f82e201c263ec50516c5300619e82a897b719dc61c4bd98bee2d025eac971144a27ec4d38e6f1b4d2f467f98bd10d852f4e66a85b70b6605e435c8bfe9773179c8624b8592fa26d470489b292170c7c4cb899b1f5e25ec5ed895f133634d44ce80310e121c1c4d089a31352055c27e85e1133e14b47658835107a1e0c3d4874d019a2ea415b8e649077286c58d8b491351208652589f1146e2e1452247538cee3bea334cb7f21862dfc5b285cf0e2a1c8c384875311b619a47d2882114263d144858a208cd3236c5b285050e1207d434d86990b7a19a4013482191b62dfc5b285f50ea6173c18a872301b62f3463e88210a6e42d2410c6410e121b644418885108620645fc88210d9226d44be883b174619d40fa482193be10146848f4309a507d6038821d03ea20825ccca4b146e3d145108ac58a6e37723a9c05116fe1c545b2872301b61c242fa88db0ea6292c4f88a37138e2b144ca475396fe2d9446d87230ea6236c38a80510b9e036c36489bd136a27144db8ab10c8210147744b87821e117a5c2c0c913292dfe2bd800a967726744cd897b135a178469b4b2384d63aa2558c6411c31295e7108eee93bb0bbc66949db92f6261c4c28e2512b9275e4fa899d13e638944b3461f8a6e187a487c6ed09c123d64fc898313be2c8c4ce48ad9b36) (ReplayFast.packedGroup 6 0x121c2f0899510e6143400241d983b242ac4ca41d983ae26bc51f8a4506e6220c4218da3146e1cb46bd88ee83af0dcc4438839110a2fe44418783108628fc5228069084626542308a370c5e175424e8a4b090a37a41878723090e3b6c50181d903ae28b4525895911ae24645098c95021a2c3c2768515029a25e224ec715148a28841478a2d142614b438b84f488c3108c4ca8373110a2fe451f8a4500d2118450185e1093a13248568a2c899301a451f8373110a2fe4211899508c2280c38a849d948a178424e4487890e291224eca4b0c621214391848790de28b2242ca45174627c2230c4230faa109601d85ff1be1108e18984230c023062211c31306e6220c4218a3f148a28dc7e5857d1405105e38a842514250dce5098a3f06e6105c2118425945a436451f8a4500d2109451b8461140613bc7c08485132a25e465d860a890b127c5b2836088f30fd4466446180d2291451f8a2d21b2109451b90ab084e14546b58d451fb6107406a8fe1093a13aa213c03b1fb51096516894f140642ac4ca8425135e37343054425851e1c5c3fb4423945a29146bb8a4a882f28fc1b985e7146e29143178a2d144217d44ca88c10be6280a1b9c37307350fde27b83f686e728fc522863106e61b621cdc715149509ee38589e4838f0ec474182c282a71bfc50f41018faa26ba05bc6310eed01ee2db817919a901a603d80b70cea2bb4391807b0e2e0404034870b1815040603d80b7197e19d403d87170e4635142cf810100d229f43858a3f1232235c4ac8a031a3e292c64a8979142619ec33c84ad17da220c442888710322fe441c8bb50b1e049c0a987630eba20b42b48b49183e151c1fa8b7304f639fa053c9e913f628946d3897080f702dc33a807b0b8a136436a407b820202dc33a84230cf6071c1cd80a70e122a8c03885c71ada06fc0bc807b12862b6c594847920e6102e55488191066220c36c84c8814f02dc33a8aed016e19d405389431e82171a053c10100d2108c1cd81c712f22e0c4ca8a030bc2292c68789f112b2235c48c86790cf6341c410840b014d0e6e0e382cd020201a405b86750e2a2bb420b83130dfe27c44bc8d1f07361f3a20bc6ff0cea02dc03481c715da1c5421182cd020226bc4f889791a3e0e6c683862f1406375c27e8a1307ef02845a9439b9f02351465e89950b8e280c20a81b309fa178401884ad085e07ae54e8ba8838f19d40808d6d063a0c541b083150cea35b40e38b7f0e59071e33a8d6d063a0c5421180b702021c240e389ef13ca277c4c086310bc207ac3f741c78e1219d46b6831d062a108c05b8101038e28ac50089ad13261d8451a81eb83d6171a0e3c709062a0c7433a8d6d038e108c08086310e120c5418e86751ada236c33c82cd082e014476e8425084e228449088e3130e260c4be897b0a6212b4777879b176622b4650888510fa1854105812301da03a4457874f07360fdc23344278c6209fc52b83d51812121a212c051071225f483084851369108e0808069147e27a4384842311b60c7418a898d134e1bfc51e8913082e3e645864423820201a451f8709016e108c81889e90cea244c5768bd4884725c40808069147e1c2451280490dfe0f8451e846308c227ea20bc675016e29dc204c0710b8a171c20f8ef4820301a458d8a450e12289c37f8a43020226a438589eb1c8e2832080c0b702022c0c27682fd163601a45228709144e1c2c4f581570cea1bfc5218a1b0a62142450689fd081230d44418887103220e426684cf07de163c2128427012e0abc79a81810bfa263a204ce55077e137c568410180d2291433a8a390dfe290c50d8709144e14c408083870dfa155c204883315861ee44e786d888132c6c3848a270e1627ac0ab858909e62832080c069148a1c2c4f58b1b0e12289c0ab89c105b204041ec82511436253448684090ab2157403388590d0d102658d89c100d2291438589eb05b21bfc5218709144e055c08083d7067a286c2988a0d09e616244198ac308122b6c36c440990ee036c01d83e18e122ee2080ca3900d229143848a270dfe290c50d853101b61f8c5618c2514622a7c19e887700762ee2034c6ed09c219dc20480b70cee01a451281010ea6070e2828b0282033f7c33b8101147a070c29b8a1883871bb46948fdf0dda070c33b8069144a040451e8c1710c501a620b8d050a3a02dc33a8677020228f437681c31fbe13cc0348d290af6028420b8d0507c202b4477894317fe05e480443e182da2862034c677082e341405b8423007a0c3c034898d07c23bea211c0b7082e34141878bbc80d302dc37681c3082e341418786d509da19dc0808a3d1fda33242f0803108461ff441b8069143109ee2f0827b0c92205a211c67719923fb405b84171a0a0c3c36a84ed0cea319421744178af6040437683d30e59040608086770813236c77d410182023f7c38b8d050cee1bb40e187151a3e3cdc2ad852d09e61624592883d1a521d3408e8efb1d6e12cc732898c8203286c33b8a18816f040405b8fde862f2b8c55483170b4d02de08086ed0bce341c2f980b70d9213843778677143227ec4df88db0386219438a8a2487df14b4838410182021bfc05b4101816e1c5451f8a450bce341c31785f3140617d44ca8a211a3e230450940b78bce2b6c2f980b7020228f43858a2f13f61c8c68f89130db2)) (q (ReplayFast.packedGroup 6 0x298c7a3405380a63a74047408995021cb2029c509051a1c5c047828d1426292c211860101121c844d7813700a63752211ca4b140628b451b872111622912146c4ed145a108c14688351032284c0478f811e8a349c7f744238a1a108a146c50d140625e44d78a2d21b22a0475f408989da10944e386d7192a284c3008fbd12f202841698a21051a382c0c088190b6a220c3168088884b0a3c18384da83e72e3417f81c503e50c660258a1c853f2b0c1a5820f0dba012c847429b9222233c52e422b8d1a1892107c29b041e0294561834b0dae28dc3a284250c820e6a107c34b014a083c115829b8e121b5c5518d3884572b0c36b85050849083e3e08ac30bce1b54166874517ca2a52081c319191502960528ac30206278c39186d715462f7a081c0a515860d2c08189e10dae1b743918aa282072b0c1a58e0c814b2b0c5a880a50dae03c638f8aa2814b2b0c5a887b7071e2c1c0818a6108ca3c84115854f0f820d2c14d801101221d7c3ad8b730f421ed43ba878b041e298c0788299059a0b8c17280a517ee1b1463e8c8b142d03c60ba80f10325083e5068b4f163503c65a88103071e243c7778cc1041e1f84031867f111603c428d8b4685370a6c14f82e305ca004c0ba8b1b0ebe298c25e454f92722b0c5ef85371279145625285590b0d13d6603807089bf15745a644bd8f42064a1f8c7410eb61e4439d83f117cd0d7e3af875b0fb21d54736835e884b325436e8a4a877b02f46cb40b99dd602e4162437383ae0dca1cfc3b12101075e2ff891b027e3fac2ff8c6c827f17fc09f80e7191e246c18f40e781ce04fc21240e782021cb42ff810103ae04fc47c808f097a0e7c1de81a10b6a18b436489c1138a26cc4be8c991d4a039a1dec5ff0202075c1de44bd8bfe04fc01d850f097a04040eb8acb14d601c225ec4bd081a110a0ebd0b7160504fe08081d70bfe1cb46b6841d172e1a6463941018bfe04fc08083bb9ee6195444085b305a342ec314410183ae040209fc7d502031c54213408f827e023c2ff8101026e0b442da85b3081a137c44083ba89bf023c09f85ff05a216d4238c1a100e10b46168808f027e040409b8655028b1ecc2134101827e040476989ae820341743898a4b027e023c21082d106aa32545a888831f2225e40808f96827f265451b84df135e0b4427a89f1027e1c4c5258c9511a904fe09b8a4509be26bc4ca84f513e20b8c04785f3146e063c168841d0a1211c457685c91a861a6414681b314f242bc05d87a709d61f040a2813f194e3bb402844f5932a28dc26f89af05a21c8438b8a45149632542ea86411905137e1b9808e89130a2402c8412890b179c6ad408f811e284a1f1c39f201d023e24284df13e2265404782d111b6271c16b8489192a292c2f38b65151a0f8c4d744df8912023c264c31b093b143455f4489932a2cb41688485192a3d1451b8a2d140613bc04788db0d5a208c6f589ae890b0b4451690d90e2604dc7b28713148a0b445168717140628dc7a289950bc213bc6f584f4811f023c38b8484890f18b467c44858846023c39089af011e0c3c1688c95142628b44a986ac88c3000455f4423851e0012129c34b16d9023e1688995011e1c4c5258a2d14262a047ab408f92f227c41778a2d02ae284c501803109fa256446b8919148a04dc2f084ad08463d9451b8f451cae33ec3fc88010ff62b8c55487890f5e1d344308bb106e203340678f1d17522d5c7329087011e094c0c284891a39108e13f85e1145a13f45258c950e96190451b84178bce32ea066c15705de0332168c2d107371c7c52242d194420e6c51b8715082e292c50985370bce284c21186a7073628dc1688a03132a16cc2da83f5030219a44bc892b09ee22d43d344238e4627c41cd8a370e2a292c1688a03132a18b42f390c3144225e450984f70a6e2fec68944178d4e105c1688668882f25e438a8a4b0e4627c44d7835505a2280c50980a109ee1a74510439b87360b4450189950bc21b5c2cf8b9914250b4616884170e3e1c543918820882f26bc1b9cfff08c50b464ca871f148a1c8c4f8827f026e143c2f9871514962afc16682d1135e2c0c4e384170c5a195c6508051159629ac1b986211fe638ea20bc5f30b6a06841dec41d1a350b4639189f10e2a292c1aa82d110fe25e47c88a131106383451042d18a1e17cc38a8a4b0e4627c41aa8abf059a265438f8a4504fe271c1688051073e32845f28e7285a31c7c09b85f30e2a292c4ca89c705a21c8c4108b21030216d4668807087771894314849708a50dce19a8d1707a2099c2e341d9866a0ef41dd802682031c7c390870713e204043838355059e28b43899085027206046a286b919f1075e28a85ff157e10746f88fe101aa3fd42bb4137948a28fc1b988831086075c4d7813703b2280c85589951b4628dc2ff841683b30dcc52281d9132a178409b888517f201a421190871eb9108e38b813683b307641b98883108628fc522857d146d076609b8601082d04de0ec8505147e2914525863103ae26bc1b988890e9a220c4218a210846280c2308485146e17fc7e888ab1af63e5c4ca8b2113e22e6c6b6841d172e060403880511c9a172409b8c66890b14145228da30ce22652230ca4b135e25e439189f106aa3e42211c42116fd076651f8a45149618c40eb8373110a2fe403481d91406) (ReplayFast.packedGroup 6 0xabc15882cd061e0c5419e8931123a3dd404987e712aa2fe481e81bb129903160258951039e025c09b891d0076031c2768093018a0c3c39186d5084a17cc49a40c58012255481e894d037621a43a688610f521e0c041807f010224c417780c51eea38cc19e8b8912520e5415b895903ca1c240734093809625440048713023a0b444a6892d126206ec17788690e9a38cc049839a85a30dd478440c78096254400480c703762534389903d12a906ee0218061008a017c020805d118e1a9c03481ba818f04dc48e809700fe02044308783019e031c16682dd05de02c4155892912620f7455d41bb810602143598da10c5a18bc2e785b5128904de004804b12a2010c030804500be010402e88c70106021418a8d6b0b5224d449c894d00d2178435a8861108629a44a285e71571024e19e83751eea24c202cc0a90ae606ea004c093026e2554004805905a2023c0418085061e40f439186d5129a13b416f8835106e1fec5fc86b70c5a19044a2843d119a0fd46d942df89da250463e8dc685a3016416889510e460b7a168c5df0bc6253470b893480b3023c09b800912aa020c030805f00ba01140208085008601644a0903d129a0b7c1688fcf0c8211e435b42d19272073c049813712aa002402c82d1126a109481e894d128224c429f8cbb16ca2472168d03d05a10b7e09b8955001240f44a681cf0baa17844a2893505a33ffc21340e78d4e17542f089451fb624d202cc0091262024c0e787090e3e25340ee80590baa17844a280e71269077616682ef0daa144c48e405980121c7c4a6870912b224c4049813712aa0b7c7ba8e33067a0d141c38395125a24a41548f691eaa0cda004c13712aa020c030805f00ba01140208085008601644a680091f9e19042ea86b7026e25544928059129a010c022805d00be018402080091f9e175432082d0801307740478059129a002409b8955124a024c041808505e216d433a862d127a1acc42f8ac314c2318c498872312810bc600480930b6a01cc31541dd81260774175c1b10b8d077600480930c4216d20d8c17d00e10166004805919fa251202cc925026e25540498db5036606b402c893106aa06c202cc04b00b106c656687e705c63dd20d6c18f010601fc0ee82e305d624c402cc72112a100264928093039e018402f805d008a0104021888100123f3c0d681b102f2016412482f1129a1a2c20985ca85e304dc4aa80930106021432085d50b8e19d435882d19ba22182004c181026e2554492808301020024498835505c62b9c1ed420f8c9e0bc46af4009839e220404982d10012357c4a64009924a073c44082d1026e25540498083010a012c4a888cd00f618b42e3849b0cea1a6c00486b310be2b0c10786db125a0cf41d642d18b620b4217ac6c912510bc6345862708d633a46794137839e024c09b8945011e0eec32a85b31ee6047419841378096254438b8931026e0b5c26d41378096254438b8931026e25342ea82f10e2a250416f8f75067a0bd449e42df8126020c03f87e50fce1ea45fc82de85eb047449680830102021417a862d0d6e218443487a90e9a34441ec818107370e2423f42f5823a24b404080850dd614ac37f802f0ab60e3c2c58d7d1c650bc6049804b12a21c5c4988137129a17542cf81cf010602146cf8acd0f521f9c4308f750d6e368419e862d0cea1bac2e2846d0c450b7e6d08b0b03c904de389808e8127024c25e8950812711941cd82cd0126073c17882f505be0bac498891d125224941ba8ddf055630dc3eb8829026e16f46b444bd88ca0e6c25e84db92521c5c49882ef11b6247225ec2d70e2e24c2232c043008a017402f80610082024c7e785cf010625542328941009625442f685f3129a24d4320881708f3217c561882f127911964aa808f0086011402e805f00c201040498fcf0736173c04180850bda17cc4a686410d6e218442f87fb158611e42328723124a0b8c4984479926a13b479644658db60cf4166872312620bbc16b8e19123a24a44968b890cce30bc621439b8086011402e805f00c201040498fcf0b9e020c0408085009625442f685f3129a24d41cd846508f2255432084250e461c24498802f0d6e218442f88690f522b0c3a68d110db60f640c0833d072a11fe5c4892888cb0e6c0e7804b12a217cc49a85ed129a010c022805d00be018402080931f9e173c6cf87a910c211944aa84798e2a10964a084ef12710e6e02589510bda2534021804500ba017c030804101263f3c2e781cf010602041cd8d9f0f5a2b343d488390fce2184232842512a90e6e02589510bda2534021804500ba017c030804101263f3c2e7808300fe02141cd81b303ca1eb456687a910721f9c43084791b5a255223cc0830102109638b89310dfe1c541ec8da1196a1bcc017439b809625442f989350bda25342e7807f010a10943d687a90ffe218421784150735109602589510086011402e805f00c201040498fcf0b9e10946884465810602146d644258b9e17cc0c084250da20aba212c9351e5a025c3fc8aa91b6e24e2211c0bf1d590e6e23f8da0826f173475682c68127179c047c04b12a1014e049802f805e42ac047402f80a6023c0178601026e2e0c38f872321810a363168478826f1c54029402f80a61c541cd8137005e26ba09bc053101a023a017ca03149628dc029802f1106))) (q (q (ReplayFast.packedGroup 6 0x23ac3d4883911b61fcc46f803b11c6245c1ce84a10bb62efc47b4137826e238c2fa81d511ee077620e89c883ab245401289030042241c45888fa826f1a9c012813711e61c2c48c810903ba237c46d88eb0e1607520eec8f7122a00844838641004a240c0c688fe821317cc7f5810918d904de01089070baa24543208025120609fc47f8c63110a2fe45d188170cea35b447b40258042241c011801f004a1c2438f87150e46141448c890d122a23cc0ee88e30baa04dc2f9866911ee23ec46f84f7080a0bbc0f5842c83bb1fcc03d41378042241c06488e7160601ea010c5e7004204dc48d82fd048d04de09b891511d61bfc0ea413791d60754383870b026e23ac0ee88e70bce23cc5a8835511061ea43e181e111c63ef446f8bab11f50786479890d00420b34011801f039e2ea408c85e111ed07760108ed300921b241f0891883ab1b2448c4021804223fa03dc6c911d5008655f85051206179c58888df11f613b464788f7003e008403d81d51036207c3fe878903ba239c05080cb05a60ba44758d0b11c5077600f80251da624342f084ad11c60e9421541d58a5a2d2426688e707ea3b4c5f9890d0bc2238a03dc5e711f62afc28289030a5a2c4446f84ed191e008c00f807b11d607543fc880115521ebc5a484cd11ce0fd45f985b711c6060416e81e283ab23ec481852d157e13b447b85e7003e00942168cb707ea24342db87130e4216a40c0891511e61154473407b957e141448184ed191e23dc2f3801f004a342c0ea842d196e0fd448688cd0b521ae403d8c1483ab342c47185e711f62afc28289030a5a2c4446f84ed003e00843fc880115521e245a484cf019a239c04b88f31da61c2c5938001122906ee0258910835b165410e823e826f1c2447f8531120503162f4841d0b923d042db408f838a3a8c17c8aea810b0f0c63c8c6081070874038408180ea01dc0ec83d080ff286c3898a1c80bf017c4e24061905e27e202fc92f137901762fa86970b8e01160df807080871c2c020c6c9005d0026042804b12a200244908041128214143f982f480830024490804b12a2010428e89308083021402089550012248402589510bea010c553892506aa031449e404387a615ec4aa80850dda012c4a8850d123a24e40448e471249010604280091242012c4a8808300c2017c02e8045010201040218713129a023c38b8e49126213b449c807f124a0474496838f1f023f2c259849f1f9e24d4494891d080a174c16c8db30fd20f6203fc04b12a2023c00489210e2e24e4724893100fe0b94286891c80ff023c00489210096254472484ed0e26253403f806100be017402280810082010c7c08fcb093e3f3c49a891d080a174c0508db319e2033a047c085001224840258951060e0bd2042c04b12a2256404286ff12a9021609b893112b2012c4a88709128224f4298808f0e0e0212047c04b12a2002449082cd06262494727808e810b253449e804b12a2256438489410a62002449085f5035a02145768934810b24f4025895112b21c244a08531129a06b449c8009124217d40408085116213bc4a2858f1d6220cc561895b0c5a039a0d6c04b12a21c244a080091242020c030805f00ba01140208085008619d434b88c70c621acc43388391b8e13b4724413792b2012c385895081cf0ca403840c7a12a1fb2062c081010a156c2988d830db9024e1ba8900811f0d547ba4009811e0024021804500ba017c0308041018a3f3c0498181118e039c09b85d5129a1c4c4aa89990e262554390903d1262031c492413780860184022805f008201744638083010a34443d387a915c621846f489550e262534034862f0d61039e0218061008a017c020805d0012231c0628fcf01260604041808501ce173c2f6894d00d218bc7a686b081cf0b34021804500ba017c0308041018a3f3c04981810012231c36a81bb09da250407387a70f5a2b8c41c8cb5026e37a44aa86ff127a156c4ac4137859a073c2ea85db129a24d42d487211f0e2aba073c2cd0086011402e805f00c201040628fcf01ce17540ea894d035a16a449240e781260604041807f03c206cc16686d509da010c022805d00be018402080c51f9e024c0c08009118e073c03f80850b92171c24d84150cea039c21789351ad6247417482dd05de2494494839f1261039e04180850ff21fec57188611bd21ad44aa87131299031604981810012020c03f808501ce24d402589510bce04dc4a680690bc2031468881e1059a06cc36a85c909da105476c8da0837707746d54137809625440dd8093030204da0ddced3124a0b8c3908930826f3b4c492871312aa1c84498835515ce3dd2073c093039e1074073808f0bd23f0c2e48075026d039e2f48181039e039c4a88cbd0b9209a409bc91b1c95039e4a685e90bbe020c03f85c90b8a06cc33a81e1018b3d8c6d04093811e03144aa8713129a0024049892500860184022805f0082017446381bb10c2210c6d189450bce16dc2da86650e26073c20786ff03ad03160048093124a010c030804500be010402e88c7018a031c49880e712821c84004804300c2011402f804100ba231c0418085129a01a4359885f15861ef449e40e780860184022805f0082017400488c7018a36ac063c35505c638047ba40c580c2017c02e8045008218b46c38998812700240258951018a) (ReplayFast.packedGroup 6 0x287c0d180f1134231f453840f193c6068c5518709005e070c0788a1b016e285c50f8a6311061f0c1aa8a05169e25aa078c0f1034510d638f8a1a885b1bfc02041a3940a068c24f896a8387144c21641a3886a287c21f81c3134210d450f811d0d9601fc2408313016e285c38b86ff13c600bc54b89f5034642d221ac1c31342145c21a89f48a2f070c4d085171852286a28bc0b7142e145c36b850520f1145e0e18a711341120627684f715ae27d20e1c1c309da13cc50a8709005e10b636487f31371105e05089e30e8e38fa0e1c0a1016e285c365841713ea30445548833085a278c0e18a1f00fe369c21fc715142910b605b8a170142105c4fa8c110e2e070c50f4417882e287c38b8417143e028405b8a1713c60b945b0881f15521f243a6883311a2278c17286cb00fe22ec38a90d51f9628542b0830702ae26e48348f9b0b1e177c21244178142133c0e1c8191106070c3908b5113c5070e05b8a1716d2286a05bc0b713c6070c385802f1a1642d20e1c0b713c61c2c3908717143e00bc36489b90bce0c0c00086d4816f070c0178707082e05244d080b713ea1f5401d85ff0e121bfc21686d309020fd421f44819176070c01786ff143e1c2450a8707143605244d080b713ea1f544b58417130e2a8c50284f3085a0bf44dc84cd05de09fc0ab881f15521d344198ccd1b92315c7cd858f06ae109221fcfd50b66110c21f8b3f0cdd10fe2d98443087e195c6b1442d816e323c4fa44178292268405b89f50bfe070c017870707a62b5c0d28735087216da05bc421029226840e1802f0e0e286c3848a150dfe0f4c5028aa309de00844c380b7082e25aa05bc5e7038600bc3838a1b07a61bfc0a489a1084200844c3827f143e1c245518a150bc202dc50c842d0b6635d4472442d862a196432b80730d2e2ffc7ce8d8880431cd4010803c841f35fc2c741498de6070c01787071436083c4b5850d1fa2261c13f86ef13720b3c37f8a1f06aa1c2450a88bb140a2a8c5a8813916d62c344418885110e22240c081830316025c051809d07220e4c40c8bf910721d34216842507b6161c0a484810a2e18b436885b48de7070c0178709142a1c1c147820f12d614347e88a0509de27d41e98118841f070c0178709142a1bfc1078a1e8ddf070c0178709142a1bfc50f88db12d6083e7238a048387070c36488db1371070e85a86ed041e1bcc38f8a1b140a287c2f386ef130e25ac0eb89f509ee2fec44287370c5a29840e147378dda083c379871f1436281450f85e70dde261c4b581d713ea13dc5fd87c50b6a060415081c383862682399c881173d1bce4b58a1507a6083c376872d140a287c7238a8113411bbe37683d30dde1bcc4d08733007a2a0439ac60103f51cce379802113411bce3008fbd140a18041078a1f0dda0f4c4b58e470d9228544dc871f060e4302377d0b506c226847c5896b041e287c1838f83140a391c50a43618c020c4c5de420f87a6083c08e88c900a21c5438986cb00fe1bb47c0898706c227d43778f6500d11bbe50a8e0910ba21a4364888b0e9a26e45a38e6511b62962107c6ed07a6083c1b0cf810e2604fa107cf810d960d8403f40cf8bca083a066c15705de033473380ce8c2b18540dc46e3841208142de46cd913625da362cc2b16751ae65c289c08d2b01e434a90c68d6b2fe470446b1833239ea356c6990c551a764c089df0bc227aa343c9f71312178451346638d722bfa1e3c0550cc6090c37143c5878a0f1a338cb1d0d261f4401343e780d20f9a31eca3b134e0b544df4627815a1b621f3c3e71475070605e81c11bfd187e31f863d05a118563d2839c8c1732a44c88f3b138517f60d0876c8bc721ac31245df86a640522e5c3a505a10a6e1cd82d08013002414d43f1801232b200fc01f00120fc21afc00906bd01ae00f800900d516f6004801f1c69066e004801f0335160600f80090b01162e0048be087fb002400f83fc8afb002400f8d2e8ae7007c004861e8ad3002400f8a8e8a9f007c0048de28a7b007c0048d1c8a37007c5d644ff803e00246a944db803e002481b44bd80121ce224ac0091f2911fe00f8009115d11e6004801f09fd11b600f8009197111ae00f80091c710436004801f0219039600f800901c9119600f80091965006600f80090031007600f8009003904a600f812888ab00246c5443d801214f21d0c009003e0e82217c01f128d10b600f80091a41109600f8c9c8827007c39f43e9803e1cf21e8c01f0e6d0eee00f873a874b007c399439f803e002452d439d803e00243b3439b8012007c3b14331803e00243a14329803e00243ae4067803e002403342f580121d02178c0090ebd011e004804685bf00243ad42dd80121d62168c00916e50ade00f8009169507ae33a86f483c718ac24a849283c317dc36641d598ba42720ddc3e901bd04de57f85c880f710746a285e90d423a9c7ee401f803e06ea012c5f703b9008e41985868043179c812401f91fe007c37f8919004223dc2f986c9123623aa010c01f0dfe246401088df11b601ea010c01f0dfe246401289030ab61c4c4868021120e219447d401f804a240c0108907003e143428488df11ee245447d88b1121a1c8481e88f31c8e239a00fc915026e243438389190e4223cc81e88e711fe00944818021120e008c00f85310ab62d443648883110e)) (q (ReplayFast.packedGroup 6 0x9ec6108a230d4e0f82000c6d70dda1a9c3968537042a00044418819037641cc18b8f488377132410a800111062064421830f0a6e27dc51185dd0ba6308432084d309da16ac04b8a71030200fc0dd82b2842b14dc4fb8215082f288c2ee8ba4842b13244d1853713ee25b453e8a7b1842133c0b68a23103e206431686310bce1f2444188cd144a16d47958d7503022ebc10a8fcd035212cc4dd40018a6e1b643208a230c5a1b7419e86ed0d4e27dc7c2830f13121a1c20b896d1082179c55f88cd00020fd468d8eaf082a025c0fb4417861e14dc36c8641093a288a18bc3171a16262218bc9f714fa25b435381cf0bce0c0c4f28bfb110a3eb413d8b6303f21b72181c3030e16118213dca1514fa25b44d1897f04f50c1e2f3828d9ec201c20a2c715004104262258447040a172a081c1090e5900860108a4b1d7a248c08188db0206051414684b31fad0a365008a1112ee13dc0108103028a41ac51a82fd13a212cc1468b29060e060439186cd062e1e9a183c10305fa1fb2146ca43142228ac55188570519095e38f8668828b051412b8ed3000a008452588db1d79095e12b8d0b0205095e12b80210bce0c1c588831b0e590c1e52181451402264c2f08a1104ae28ac2778a7312ee00c41838bf90ffa2414218841507ea32f446686751cb50c1e5218257004205145008837051b28ac5088aa320f62ed212bc021028a292c33485050bce095c5818ebc84af051400241f789ee2aac2684145804205142ff8bbd1496075c1838ebc828b0084284803713de17fc5de871f1456422c43f82fd12ee26b450880c507ea2a8c83d84d4820700847d240378e461c8408181448043008401b8fff0e161c1c14690331f16105c12b81f6882f1a5c2e385c508360c6624982d984c2410a01bc707051a008438480370093118c5de80491fb500de385870915ca25dc4f78707148600844d6803702310a362f9802083ef01a47d940218e0e290c5008021082e28d42e98709145625dc27e8a7315462844841906b103629d43fe8a6919f628f402e899280430c643848a2b1486280450881f71326008402e8a35147a01a44a741f794021c245158a1109de2a8c5218a73039e178414685870aae236c0fb8a35210641ac40d8a7517f21ff45348c231c1210a451e862d0cea10540c48c6116e23aea0fbca010e1229cc5158a4315462844277828d0b0e155c2c781550006137c28a85e1039e234c2f382d903f626b451e8069201213fc0b8886110321f0c26784cd127610041fc81f6851b28042f08835106e20645fc84cd21060a346114417948600844c98a010e1228ac4bb84fd0e1627bc2f38aa319750c6638589ee85b33b4c52185e70e1627bc010899314021c245158aa3142213bc65d8b6512ed008638582d9135a3b4c01042d98c023ef44bb870b13de342c4e282d9000628443848a2b005609d60c08a8c84af35ec08c403785ca073c21087091456000c5518a1109e62c940508b490ab215745ac881f1f9600dc3a683070ea227147cd839a848719847b541fb8bce1a5c6309027197a2ffc63d8ce90c4622543158e6b19d639540e641118222117a0fcc33d068a0aa402883bf15de2e1c56841a5834a17d455381fb0b6e10e401041f7813a028c2e54129806209cc09480cc83df2b84437898282a70c1401482c682531df41ce40f183ee090c0fc40b78632000e001815300061c2c0f78a1b01e2261c4f1827f016e285c32080030e121b5c13a8a1511762814551895b110a221c4448bf910721d345d18c23095604a421a896a82530bbc5dd84171b9236141ab82dd04ae04a221ac0030e1228540f78a1b016e285c50288b113ea03c44c389e301923ffc4d044179f4e1b6a13ac0b701e23eac50d81ef8e0e000e0f78a15086a000c4d0843f082e287a001c02f0d9226e446d896b03de285413a800300a203c44c380b70e462e2423189e30e2a06044fa8749143d09d60f78a150e4609d221fc00300a203c44c380b7142e3eac1bec6411e163b2213ac33d0006105c1be89e3005e287c00188c903de28540788987016e285c38f8a1b06d20bbc226896a800707bc50a871f0006268420b8a1f03de28540788987016e285c50d80c91b5d000e017827500050da63208e14854f0cf41b486ab18a5000e05b80f103de2854001872313c6105c50f8987142e10fc19e8369054e237410e85950a0a19d436a871f0b9e3b9c50d42a7816e03c40f78a150e4610fc15387ed089b07bc50a80f10e3e0dcc334443f855a0aac3eb8339010242ca001c1ef142a36bc00189a1016e285c50c841720de287c0f78a15005e03c44c3871f143601a47d58c4910be140413ac2fd2169000e50c81ef142a10d405b8a17082e287c193802f01e2261c45d8fab0cee368c2a9883f14ea2b8c425888510be2a1c5ed8bed18de3b6c6d4845906ba09d423e82d10f62200c10680030899105e21f81ef940a01fe017807f2169068e28d8c2280ff15ec03f81a306061c8450f80f1016e000484b86d50be627d20d1c57b00fe287c46d896b09e62a8c20b89a105fa16a4396407f8af600bc0d1811d00fe1c5c0f7407f8d9601fc240871713c512064b580f1130e02dc50b81c308c627d20e1c4f3080a41da0d1c9a10346248c4fa41a381e2261c05b8a170b06236c4b540f181e21bfc25990b5005d03c60d18aa30e46) (q (ReplayFast.packedGroup 6 0x5be38f8000814f00dc5bf8000806f000c36b80010a1e1c240b780370e3e060c27085ff0a6e065c76f86d917da18b40538f10832f0004384802f0dae05bc287871f03ae00dc7da81831f162f1444187c30d9226cc4b083551945060e56b837282df000438f88a5000205740b7850f0e1217cc20e872312362ef47f0831f1626035458f416f800205742f9841d0e46246c5de8aed0b920c7c34c8b9714f10576287870915ae1c7c1b94133802a004426940dd9eaa166a053cfe700e1018602a83671c823fa202fc79d0a45002e76981a480030374005800100be017403080ad114a1c2c38380a702330c4c11740a7898e14fc36b840b02ba13346e9879e80c3017c2fa81dd00be06bc038405f80161c2c005806101ba00ec08c800300021c1c02f8069035a179c053405f8016018406e803b02321c1c00186ed00021a5c09986d10bce057402f818315ea0fba02fc60f0dae23e4263853f1652057402f818311062214443888910322fe441c874d099a0c5c28a84df0ad23e6c0ab81968267002c34b80610266171426e816f18c1029e099800b03c6029c34b81fb09ba17120f1c00b00c2037401d81190e0e0004263800313d625cc4bf83e11215029e005806101ba00ec08c870700d2000c00081e3014e0f8478d40a7898e14fc25680a71aee18c44438cef1072178421b895c814f029c4b88c851319078e4ef869d082227a2099c133083e002c0f1869705d6124a0f1c00b00c2037401d81190e0e1b5418f8003000201a45dc81ad8dae14fc0568b290c4e102c44283ef17f207ba099c06101ba1b5418f86d7001600ec08c870711f200042e285c91a8619d434b86a10dee29e40be8f6109d6175c0568b2902ba014482c8a92823317cc284841d0e0e229a06ec00b01ba3ffc383870b004a046206ec00b0542000435380dd00c2002c001853f0e1604cc2f385f50da20c3c0ae869718c2060c2ab888310fa221c40c879d107208542908bb5088a260c57c86df219a0142099c00b01ba04cc34b8c611a763fcc0f141339f7a1a9c034800b0e160004001813316ca2c4466281ac8267002c38586a10d46009c1b081330d4e01a400080dd000614fc5b28b11059a0e0454681ac87031a9c03486d70302220419d805100361b121b0c00b0d461a84013803f0a1a2d9405d80d918d2417a06ec00b0df235b406e8fbd01ba002c37c85c700161c1c03086f901ba05bc03480db0e16000c00082671c96250c5b281ad965202b467788f482df17142e38ebb02fa107c24940dd80161c1c06d86f90e16018400180010a7e1b5c2f385f50da21b3c0ae803f1e620c3c0c18883111220643a6821501ba01441a28b9b151630c44c540dd810624240b780dd00e2117c0d6859a8107020c31241838a7e383436c8183067a18b42f1431783de19044fc8e0913150c3e2fa85e700d2189c62785cf0bce0c3a030c8db00c10c3e05681ee80c3002c0a1870b00160c2425982b5000600041878e5500a235b42638060861f1a840a883c51b2d0c2669682fd096637141da907e855314fc4248bb485431c1c06d41bb96362eec4f5418398c61b745a88c0517f905764f589e71162277a030caaf13b6275c36b815d1dba14fc76f8883110e222440c878310721d340308ac9099a151c26f855907f204a44af801b1a561d5c2be40618a7e01846928bd680c314fc2748355164a17e4441887d027225744b3809d10321e740c581830a8e1604266400b801601842f6891b0016091c00589d100c1040e2ed877e80ff222c37a4061801606ec17e8001005e1b5c29f84b311b6022453e807f0006040c0308e610e5a161c840838707ba1bd415484e10d52025c0b6407f800200bc2ad807e8377002c36b8089048d040e36b83030e59002e000807f0002002c08181ba84f7024407f80ee837706ec2f38001005e156c005853f0d9226d427784cd07ea16cc3168c63110e20e45da89c115020e047e48bd2820700bc2ad853f1552206441988830d9226d45da89c115021c840814215936a30c44de40618a7e2244447889310322b0c41c83ef176a01820ddc1bb0016000401786d70e421aba0ddc001001601fc017853f179a3f1c6188819110600bc29f882f0d9227045408103932e2d444d9400b8dae002c2848721020505260be84928017009400581d70be610746a286630b91002e0128001005e1b5c28481031502000c364899712fa26f44d289b2800306ec0178f490292000400581bb03ae1b5c5bc872c837706ec4d181490002000c5b182150e163d6c4f2896d14f625fc5b584ed1f6a26ea10ac00b037600043858118837700040a4800b0faa109c0008361029300042f980010a122d8c511800b144e190400086d702061c2c43a86d913ca01a44428bf9189200944c440898a12040a005c0010a12181438386d70e42002c3038989177a0bf44d1830914f625b463b89e500062d8c274888310321f0c26982a107ea06040c78ddb14461b042dd400b8e0e3d240174001800600040058a2680031c844f280011346022453e8a7b0bf2000a044c0010292289c3838927005d0006044800300023e4a044c6d7011105264f286a70dae268c0a48a2314c6220c42181bb0e5905264d189e50292002e000800a83771a9c5118fb9019201744c440018a6e27dc20b80010bce2d92000c001145a14dc4fb8a7d007a) (ReplayFast.packedGroup 6 0x1aca02ec721000a1c2c017805d0e4627cc5038c5b130a28342f08043141602dc5ad81838e2e008202ec5f30e4232fc6364043800a03340c1805d000a010c06640618436013c039900280bb05f4099870704da017434b8d6d219a01c401f8bc9151201841f08e3084db05f40108001026627845518005019a267c1aa82cf0272060402e86971e02250c50441f9885a03320bec6ff026504d608e802e826700bc002811d8d920332088c17d0222319a060c7070675001608e8021000203044f083a91cba248c09a8004818304cc08e80210a0a1c7c0008361018205743348a0d0966261417e8d7104fe076455f87ed14121f5c32082a68183236c49180c082670f4c08e802106c212cc0008985154604cc4cf82e316a222243a6826d06e606047808a0d19862822099c11d004204cc81e872c82670474010800109661c2438583bf154627843838a0d06ce22243a68373133e04cc0fc8ff886e700044f08a0706aa236c76a436780022d4436e81f9133d0d8608e802106c20004384870b13c2281c50584b3130a02dc3838a0d00d21ef44428bf91c12248c4f94361896604740108001130a00bc1b083670e3e248c00089f3141628347ef86690c62178413f8969174638ac6298861133e0cf43d482fd17860aaa1b3c02f0042000450580b71546281c61d88db124625a44f983670002281c46d8a7d12d2055c5eb8355207a267a1b0c11d004200bc00080b713c21c8c72e8923000225a45038a0b13e60d841b3ca0d0c6206321b0c0010e42278208ec923023a091a1afc47f059e0f6c7cd835105350d6e02889d8867700bc524431f8896111c2e5431d8cf63e3a036c64f00d901662f4805909e90c6e1d78c60862f071462e83b116710c56194882c86270d6c1f8430f83423942185c41f10e10c1e17b82c285d701c410e8c8c83b301c40e4821d18ba0762150c5990f0d043e0878e1a853b063c857411182220cea148c473212108be32582dc842b2e4403841359576327c22f8a64822f0bdc1d883ed022e04d475941fb807e05a20f7c5a505221b6a0f1c393073d07762b8873083af044419a41c387d21e620dcc6f91a8906b61858df8834b1a2c361416f819a012c4e14101868210942c740cd837225f40808961035a26cc0d289b503ae270406685e7137a26dc00089c5028a070c4dd40cd936e07740eb89c1037225f40808961034a26d401881ad136605bc09088a9000213dc4e28145023a26ec4d881e30f0a1f9c41b80cd199a369c3bd83410879078e0d289b503ae27040008145137612b4080896109ee06b44d981b912fa09fc2f0803117f22b343fe8bfb102e2d5c21885a1137907760eb89c1037225f40808961034a26d401881ad11f226cc4cb831f0daa26dc2768505014226ec79f85830f0a2fec4de41a5835a06e408085f3177a0c7c0d28713207a27120d2c101035a06e42f98bbd063e06bc024416f835a06bc4db81dd137a075c0b789c5137626cc4e081b912fa04044b081a5136a070e0e186ff138d06960eb85f3034a19cc34d8d6c834b06e44be89bd02020694231899683bb075c0b789c5137626cc4e08101037225f44b085e7136e13cc8498cbb136a1bfc09f41b9837227040ebc71302de27120dcc9b7000227140dc8717136506e60dc8119132d06e60d789bb020225840ab89b71f0226f427980a1114a26d4256840521262ba20d7c16f028906b64db80011ac106964e089bf00d23732080c9b70002271437f89c7034a040438989c1028a26ec6b589b5095a13bc8498be90b0e2c1410a41a5893a04064db8001138a1bfc4db89b900020514849831b1366271438989c1063a25f413f8315132e0b344dd80c31152271c5f481ad136a04044de818f0baa06e40d283270c12075c1a88353053a06bc265840705a20d7c3c587a70f5a1ee441c852309be03ba0d7c9b700022714389831d028a0c6c1668315138e2fa40d689b5020226f44d989c112fa09fc4cb818f037206940eb833d0d9606bc2ea85a71372271c4db8001028a2fa4849883f0f3a148c070859b00e1075e4db8001138a1c4c08088c4834b26dc000814517d2424c18e897d06360b340d289c4837326cc4cb83e3136106be4e089bf07ce37320d6c6d7028a424c210871313821b5c0a289bb176a20d441b881917f21ae40348485042906964dd86ed0e2627043e28acd0f8e2ad441c89b3034a073c4db8bb5136a04044de90af03662a6a0d2c9bb0bce17cc10a89b68123148c29080910896111c2be416f800226da099cf17133d004e323845c801f003c00981e6814f129c2bf858b07ad00de22385350a41000e38f8a0c800300043918003014e00dc0b780010cd214140d686d70e1200bc29b81d71106221444488190f522fe43a681a513f23c0c4b784cd20da0fe404c8a711462279c4fc853702662ca44c58be305de00c45ab8ba902e615cc1e88e0717ea1e8c33f83950371069629b816f006e06bc4ef89eb034a30820d7c03702de029c0008709005e14dc5388b29026615ec0d7896713fa260c320827f05de31246118dc90cfe19f45628407095e203c408839b05ba0e645fa41af8a6e05bc20281af099a13dc4b941d78a6e029c01b816f000219a40d68e0d0c4e2b6419e88e9117201c20d7c4050a6e2e920d6c0a7006e0c1a0d2c96509ee277a0cbc4050bb6168a0c1c7090081))))) (q (q (q (ReplayFast.packedGroup 6 0x21f43a7832b03fa124a021c64f04550106000870f13da1a344ff8a290e02291c65280410dfa39544ec8a0f068a1b744418819099a0fd435d905a808300043808a47056a1c3c4f686ed119e155c69d86fb0382093478b899113563c5436e8bd705c601044418155029e1f8c41987c30a86161c251839b06520b443ed8347074e09e2020c00115861c3465286dc805f0efc020802f1d8101061df8043066e0cf402e804103fa014402580690cea34ec72a4043877e01740218111008205ec09d8e2f162d01a60008a47147629fc519404384be010c0eb405d877e365a028c3bf005e0b2c0288c6700e101461df802f058a0b2c0288069049619bc23b8c47038a022402e85b680d30144017806901130efc16282cb0b7e072c1f2802080d30efc01782cb038a0efc01782c5188e01742da4051877e00bc0348c4700a101a601783bf1d810176151873280a31a3c27c85e51caa12647408e26805f0efc02083bf005e010c13284e51ca9010e12f822100aa117a017c3bf0082085c01740418bae04f2017c02f0ae2054472a402f877e04441bd8d3b1caa00043478e8b0e6204ec56940218002077437e401380020774630400b800221b2002c001119e276451d80ed01d20c7a001c72900030004001870b005e236c08e400180060174001872100061b2c0098003030601043768043084240ac5068969140e22dc53e8001000a014405b866d031a20d441986410c92191c3fd8ac31412363c16f8f9f0fe226142f08ac08003000c38b80030a3a01a40108001141a267c005802f0086000c0028051130a1b242f080cd06fa0c0c50440698e42000a026cf4d10dd010e001804300ba27ca021c00b00061c8400187230e2e0222020c7230005004e385833a80171c2c001c069001602dc37f80210002000c4f0400b809a0334020804d0dfe127c0214003809a033400280510712000c0058013000214c4506899f161a2612034c135009b002c491824680071c1c001802f0e260084000800b000a014436480cd133e278414f838f11b61f8c6434043804202940008fba8017010c0a2800a809302a42bc400b80861bfc0218049009a19d438980691ada3d942fa80a70d9e1b4405b8013098e00bc2ad90010a5a002c41a883310321ee42678521012e11141578c2f0c55013633a871300d201342e3841f029201c2024c0430e26000c06485e716ca012414640c982660464053c0430e2628c406d846313fa2834202801313d62ca4064898f016e14b41f78b1b0062004c27e88cb13d60014028881b103e2aa43fe87890e9a20cc67d814d04e606ec251839f02520e240534133808604cc0a2c8db03f104fe296907c8267046402184630026131c0028051016e1bfc017855b200214b4005883111162d1c4b289df10ca279a060c6190dc6185a021c043000604fc2fa803f01822f3c09940c1827e17d42f38e8f004200040098005016e14c406080db1412190455240c1827e17d4060413f80420004009800500a22d9409f89e112d232447dd8d3d016d04fe5b281339d1e000c184872c818323e4052c0210002000c0028051192229ba021c0031ffe17cc0ae8048802704fc09980c30086000c4d1898913ca004c513800500a202940178d650fca1f0c7df404380061b2c06080430675030606081448027000c009415d8e263a3a0a2c00500062794099813f1312030c0a28c8f13ee179c5038a7d000200843898a2717f61f144a98fbe828b000c511800500a22794052802f071e04cc09f898905de05144d1833f031e39cc13f8a2700271c4c0094145814a00bc08e80030b52289c09980c308c6288c052802f027e26244f285dd12ae289403887ed16ce1f5c62e8dc515322c8c24940438086281a09fc0a5005e12cc08e40a58dfe0292099c00312da236c066842d014b000c009c0210002281a001c1450002000c009880d133d004e001814500022784384802f002625a428987f30239004e0a2800500a21c2401780a50fc617d41a2838f01860b941ea826f0d9206bc3f9880b1739000e00280510e1200bc0a2800113c22614009899f014a1f8c6b28002802705140008985000a01444f083450e1200bc1c788b7051e05744f9825712d20bbc018871f141a0da413f834d0bc21d241ea87e50fc61f9c3d48ac317f22ea4567801302e606543d080b70a760bc2064cb1b05de263a060c2fd023902360bd823c80870004021405d8002060a005c5870b1212b46d84005800a00040be8020800b001406680410016010e37f8020801701744f08043141602dc00581330e12281c3838069141a18c43de8cef110a27cc5fc8ba3114a2612005c00b000a033436586c90181002e00280cd0016267c06489850b9e1b5c02e89e10086282c3658a0d1dde1b24441888706761f0c41c8709011a281c5518181027e28242da85b71f460e1423b805b0482062c4f98da7093e25a20c5c1b90669002e064898500ba30a40058a0d141204fe2e988a513e503262e7805d039e03244cf903d141a17842ea89f3141204fc3ea8709009103260e7805d13c2010c5058005019a0a3c0c580c90c6e3c04506808d0e3e1f0c7c6418b80ba27841aa8005019a0b5c2e786d7008622dc3658a090d920cec3848a0715462d4409c8885111206040c581db17f21d342da8b8107b60f54316815507221c1c0348a0d084a) (ReplayFast.packedGroup 6 0x14b4316813720a60b5c03880890c5a414c0a48e5903420fd42da84cd0bd2206c40f80a5166a2fe43a68244825701ac030862d0dda04ac0398071034233e419180c90372024c09941378112051427781370149054e1b58787011a090c08985508257054c09486ed00d6018431681a906b60894191811107ce032431a8195016e14ac14781490112051409e855b0462173c2f480a509de12b45da8835106620dc41888190f722fe444587570a4614841d186f5025616f2118c5b50b66220423a86e90aa2044c19c422580d6018437681a906b6179458e81b10ce2075c4ea41a9811205140d481d18a5a02da0d4c0b7025201ac03081530dda06c40d48089028a156c19b8633006e04443dc85e51066074448d80a483530a3c1128231046a18fc11b8635019204446aa85e50ce206a460e80bf00ca311c56f82cd070e39cc09a4337828a156c044812900d6018409e83370bca17a408883e7014a13bc5da8835106620c440c87b911161d5c29086f508920e8219bc13d025205142ad8337026a1bb40d88071070a0f7c032438580e22e2c2738c4682a71bb40a9838502650cde19f8336870b1bb4035806116f206c2141c1c52135054e03580610dda054c2f581b10506071433880bf158d0b2e09a814505960d6c0eb8cce85970e3c68c89cb00d9054e09a862d00d6018482980730bd602240a28385186606e40e28a550052054c165806d070e310468c835a870b1bb447881b086ab0cf41aa86eb01910ab615682ab1eaa023209bc5e91a8a107409b437d8c6a18cc168405f80be2052046c3391e5e023219ac075011a020203fc36b187e1eac7aa82ad05620be43eb406b8b3e077403f808902520cd41948145016e01ac277837c80d70514296833b0ab60d6c31d813d070a2054554888b0f3a20cc29085230362184422480e110f204d437a839700d50e16153837d814a0dee4e981b086cf0d9c0d8407f866a0cec0a2807f03e7156c05b407f825218e431d859f03ba0ca419a8089036207cc039871b00fd0d367518ab70be241944e6407f826a0cec1838145027a3a1c03680b70a5a2eec4198831069a01fa183c387071e3a8c78b813505ee41fc18341f383620cec0f98b0906f61efc3a7837d06550dee38d837a8703167c036822b014213445a28217046605220f9c33b1612184c0d881f306fb0cfc38d813486cf272c0a4810313a602920f9c33b06ce0dec0f9829912920b3444e806c86f7051409a8d19194e0dce03689cb02910d9e03f87be83e706040c781f302910d86174806c868f150481f429b8d9204620a7c155029e0a6a197c32b065e162c1a3434d8f72156c34086830c220d84299834c86c31a0434186110a4a03ac074829a869b14a416e834781d60e7a19bc38f066e223c37a86130c220cac3e98520866f1edc3dc82b706550cd62cf83290e020772192c6a109f212343878324865304a4088862f00c10c9682985e51f421a52191c1290c620442190c8d900250c2e1c680eb06590bae03882eb2052316216dc53715861ee46ec42d785b6046416b814880cb072403242678be20714185419b854a099c78b414b89fa052a06bd01901ad052e2f0814a803f0b5c0cd40118022007a048c0110121003e00784948613176c6f642f38cee0bca181c5d509b502061d6808081af408406b4015802a0ff217ec3110dcd0b8600a854e859f0bdc759426984d23a7a157c69115a90a9e2968c30850717ac14142a38d1e3052139c65920a909b6025813c84c33aac030425f9e46022212cc04b0291095e34988f081e300e42fb81c517b203c472f8c4a8003000431e424780023b1a120c0010c1508f600085d883e700040f9400980020022096c001025908ee0009022824b0004092416b800205aa115c00109e10886000905a842f000452741f9800217420f6c001202d0776000901a83b700047bb41d780023ca20e5c001076d07060008efe8377000478a41b980022df20d8c001171906be0008a4c832b00043ee418d80021b1a0c5c001123d060e00081ec82fb00046cc417b800223f20aec001166d05460008322829b00041924149800226420a2c001145104f600088ce826b00044f6413380021cba094c001147504760008320823300044e141118002290206dc0010e4d0336000872a8193000452340a780021cc2052c00113fd02260008a0e80e700044d5406d800225d2030c00114650146000860c809f00040168e10808302fc58c402d80da1a340208bc9009e29dc69d802d00c239548468188808301b4346862503620004380870d00a201043f5804b1452291c51989d9194a27fc5678883103230c4507406d8ca601b435f80731b6a24dc541406180c22c74013406d8d1a29dc35f8b1d00c2389a02ecd3b0df631aa028c00100963b82021c00105c2270c82b89ec80831c3402580010d1a193c3118a29008225d438789ed0e02055c5238ca500ba010c2f286c2808700043468701148e1c3c4f6804304b208ec69d82890dfa01b41c389ab1e2a0b9445640418d1a193c3118043008217ec387805100bb11a4245845280a3142c361825904760a2401c8441088610642474041800228a44ff804109de283a020c0010d1a010c0208701148e32940288d3b04c23052028c68d0c9e0144041835a80a3000434686fd0e1e0c9c1e48701148e27b41a283870dba)) (q (ReplayFast.packedGroup 6 0x163c09683f082e709042f5803919ad05be54f813082c3012c0d8824700e60d6c06481110c821d144418819014a02dc3888145054e0222065cc710a8a360a01cc0cb007101e60b782ed04f601ca01cc039036101160228c5c804714c47498022807300e403c804b014a0984123825f0e0a0444064871111620512098c711028901e6012824080df2b8c56181ee8073012c0d882470e0a091c38782410072022c69d40398c5a0444123824100f205bc03982d300da072c3888145019202dc631888517f23dec037826f050a04c423b8039014a12b462f86b282633184337406f848e090403c816f00e60b4c03681cb00de04c404580268263058460780bb04963ccc0a3406f848e090403c816f00e60b4c03681cb0116009c0b08c0f01760e0c0a3806f066604c2045c6a3203100e601c86030115048623984c480f318b412380cb03621c14388816f031a0b5406482d3022204f412380b708f60f4c0a28079014a0224089c4ad0a62318c44388391106206444284ef176a1d5c70584cd1a56151c2c7855d052a0a4c1fc842f02b20fc43ca8271074a07fc11c407980f201dc3508e368197091412340758e0a091a035c04b007700ec044405f8a7203a402f84cc807701d419482250226107c52a806b044a01d41948113083e032c25b85030b2e02f401d85e90881032e0a4806b044a01d419483230192044c03c862d014a032c090817307ea07740398d97016202f40368031034e0284092889683bb07746cb41a785de069a0eec149014a02f40368031024a02c41fa871d0f0e04d417781dd0fda0afc0f282b1012e225a0f2ce7102fe01c20eec5af070905ce05281490c5a16e40c08d97016202f40368031024a05cc2388072824320140908f3900e105ce17480a11a6104862a5840e8197052403a80a5065201ac08982250646032420f862d1a5a085424b849111c216fc09080b1017a0af4038806d024a2104018807305d20284065878115523ff40b983f5112d05ce1b7871d20c904862b584eb058e141c38e906505420532089c12900ea0444319863506520c8c064822500d618b40898121083a07742e784150b3e044466785c102920b0c1de80710e3a04d40a6827f1cb20fd40b941dd814a105466785b50b6605240c083f50bc20ef403681251a9a067c40081f70f5e02845ab807305ee04d20cfceeb033d0486035822500ea0ca419180c902261c0c38e83bd00e207245c882c30d4a099409041a78e3a04d20cfcfc10589044e03a806b044a0c8c064870302520ca47f28215022218cc31a862d083a0ec409a81d706b60e1c08880a52042052413f85e1022602fc05e82c1057a01c4013806d1082098c177807302fe0cfc0c0819e82270e1c1d881d706b6044420a80a52042044c0a485e1026a09fc2cf81a707ea07742e082c702e60a941184173859a05240528135027a01b4092814d0062353414788010f121ebc1b886e103ca0b7c0b98bea83bb039c2e341a7814a04440a485e104fe16e42d981810b820b1c1668b93033f0f543f287a90f861b8414c806d054a01ca089c111026a052413f8805166a16e40c081a700e60cfc0be8e7280eb08dc0ee823500ea067c03840758c5a08dc0ee806b044a081c2f28235048601d41448113052e170c85c82d18ade13642ce42978c5a08dc0ee85e501ce1722144c62d00d60894103823703ba08d435e80758bca090c03a88f105121b0c26084bf081e2fba121c69311e21f4401384bb21921b0a11ac237090e0772089c06b0e3201ac08984bb040e089431681dd00f21a442f290210d860f1c144411380d6164403581130e3207720cac5db1a99044e0358719044a044c1514121950a1a140a64113844a02fc090806b0c5a081c05b80c90a5604d4094813d048603ec0af81130c3e051c3c5838703ae34b41ad833b068a2b3c2358883110a21f440c884f11161d3c14b86f5065a065411a42438bca090c2aa42a38bca19c214bc08909a60fd45f7427b85a601b2122c70f036108de38c806a846b158c1cd422580d608940dc870d06750896035832301921c0c0d842078e4a01aa0f4c06b03ba1c6419441958a3e187413d412b816e14b42ab8d3b0a4614846a8824d01d616f2035c06b00c204ac19d862d032a081c2f28cf905461a3c2d984f903d2123411241e9878e1b0c0f48c1c840f04ac19d8dbf00d60184316820f040d08c62078b351879083e2f58c3300e1081e08c812b06760c8c064819500e601ac03080b7028a18b410385e91fa6022409b85b507ea14b40c084cd0e0a207c09a87c900fa0cf419f86eb04620d6a103c19504820464095833b064603240358061025202940a4811100e602dc3168089026e1c140a2852d095a18cc31a813d026a09fc11a820707260e44107867910a21452107c6330c6a053c1cd820f06a60df2103c27f0a5a178425682071c120e8c33c814f205e163a103c27f0a5a218442f886710d220643dc88390e9a1d5c69584cd099e137c28a83d505a2004414b839b036a081c3b5423584fe0e2419f8cc1117a1f9c30986b4832b01ac030812b067618b46df8195039b414c2f28cf905461a3c2d981a1039a13e4192825b0d86089621984c2832b04ac19d8dbf023201ac03080b70c5a0c8c08880c90e0a04d40ca838707120d6c3c387ab0226154423a81a99cb201c20cac1450112) (q (ReplayFast.packedGroup 6 0x20cc2c384a1163a272c0a4817d01d20d6c0eb8384806f0cec04481450a5a156c094813d0cbe35542f28bef02a60fd41ad84cd071e2054445874f0f3a1bd401b82b70d061a04197413b81fa014c02581450676022409d84ef014a274c0dc413b80a6012c0a28089016e14b419d855b00c203f409a81b1024201cc099cb2506ce01b2090c053028a0cec2ad80fd02423a1c0364121828a02242968135198e274c110411f829208cc11041158c7621ea07ec053026503e603881c917223a442e384e7156e014207bc6550c4a188c4408d751a81014e38c805281e714e47bc407f80620952029c07f00a603c60d880eb8bd2246a029c07f00a606c4069c0ab01a61a6c4b140d38156108c56e40ab883a0852046c13505ca06bc0be806d01e20522040c2330371014e03f80530096018419d813506b60e3c0888129004a052422b80b680a7014c03f8081064e00940f6804b026a04a403082f30291020603f836b01020f340468e1b055602ac0698b970b2e3bdc038408d81020f341b5808d066a03d2040c36b010201c203fc1e300fe19540258111067604d40758f5f06b617ac1c7814904fe03cc039833f05c639cc0c082311a8103ce7af85eb029219540798d75022a3b3c3118699004e18a40fe835b071e0cf41bb88bd043e046402082cd178e0f52079c655035103ae0a680f71aea03cc1c380eb038103de32a8baf00e103ce32a8d4117e220244408c8d01e6152c22940f38caa35045f88073026a0524171827f03020d54739407f80960cec09a81e301e60e1c0e0838f06b60db4402807f01f903ce02580610112085c052813503b20d6c0798073067e03dc1ad8073067e24cc0a440f781ee04944e581b081ef01cc0d889cb00da0284172881c81e707640f180f709da049407c8115000e0de41bb854b023e03cc74383ca823f15ac34c8451096a31d208ac6eb100a152c0388ec30426058207cc65d09ae20141bc80a902ce047c529803f01b204ec07c40f78096022410b823b0222029409a8115036201c40e482a500da03dc19e837901561ac40288149171609fc0d38031082a352c1ea40f780e21bac402854d033a325a079c0f30d36258c0138163017603dc0a340f38c4a0a4449b85cd01e6058c168411583c6197426b865b100a0de40d88071022a07240288c5d0b92171c09084e309b207540af859c822b01c40df819918ba05fc1588aa10242188410c811505a2060a0ecc1e3009605340d880fd83ea076407e808283eb075c34c8c0c829b0dac0a681f500e2087468b41d98962067e62c8070829b0dac0ec40fd8d361a640cf8027077a053405f8b7480ff0dac03f866701f9078e0f181e5809604a20f1c05303c607942708677009606e409a803b014a0d6c0f5838f029217845d1885f10ba1edc426888b0c322d1c102820b016e159403741eb8bd64084667826b050507960f1823b09c2012c09a803b014a0cec1ad8089042e01841f389570b46052441f88471116212c55a81b9168e30e44e581251742146405b41e3809600ec09480a5067604441f381e3016e07940f581f18bc207be783814883d701cc094833b07ce0224088803b026a04f40dc80711e0e03ac0b881c902920e1c0be8ba310c2217c43487c3109a1d3467f8df50c2e186418f81fd14da1822075c071199e07240758c4683cb07942e7828c83cb0dac19d813503723b5c038814903922e8c5428a9110bd078e025833b011204440528129007604d411d821700c2255c0a481e300e60fdc03689cb0371078e02581290222018419d83e7007608ec04482170b4620fc4258a8703fa2f6c4238ab5111604d44ab8149016e30fc1c386f5037214644e581250999020637588050a9a02020eec0710b0a301c0d080a902a20aaa075c2c3017a0532074c38f067e0a6473987bf04de222c0f586c280eb03ac65740638716369200ac0630cf60302002c35b01d203b4075884d027a00ec0948005041201d42128679073e005416e852f0ee5072e18a8566829f16242c385150956053a0dec2e302e70b941b940f1860a03c20b0cc8d08a50506229862a825b299c356408184223fa404080f4824706e419d4109833206f442a82c703e2050412e83ce81970b5c5288134818715741cf40798722078a03ac60f007604f430b81090c3101be1ad81290076185c09e80c1000a0d0c19640398a6e2f748364001848e09141208025036201d40d8804b0192044401c8247025a0ebc03c826103f219040008711016e03240528111028a33bc33a86fd018634ea000c04b0192044403c82610c8207e40d8812d048e0ebc05b80a500e604f412081cf07a600042a9806f10be1c440a284ad0a6220bc67788171bba21f433a867b0cf20a04201879d0dfa1eec25e85570736032c089c1230a45030e10d869f0c4901e612381b1025a0ebc0258241011601e401d8d3b18c101e60d880b7009603241238711028a14c4052811100e604f401c807901860f4c631888704be04dc41c8112825b06c412387110096044406481b102c20184123816f025a1924039835b053e20cc05b80a5027a00e403c80c307a60514298825f026e044e28a811282df0324039835b069605bc05b412d809605cc1238131009602dc05280790186091c1e9825f0a6212b443e874f11061f0c40c807306b60a7c419834b027a13bc1a485470552) (ReplayFast.packedGroup 6 0x157a002c0370e0200dc6df8035000a063405b804b0112046409a8001008614b400e8111027a001c094800906b60cfc1c48d151a06027400887cb0fc61fe44198d011bee018c1ea851502920e7413e847f0eaa1df42128033016a41240d980251656029420a84010855004619f852d15521edc3dc8075065608141058209056e156429e4009809604a401d8005031a02dc0448119026a0004021852d003a044409e8007064e012468a809d00221f2c3f1883310be137c28a800904fa0f541c882b900f20e743c6805708960eec0c382030ed61dba02bcbe7104a209c3e1884f00fa08a430d4011800a06340258119011204d40038aa90f82015c0084049816e00140c68007009604d40448001008614b41a880110f961f8c419885f09be04d408880b70a5a14541a88119064e002663f8129007614b400e813d00920c7c004805d09560fec68688190ee1017616e82f5073e1e4433d80ef0c2e1e4c2934049825200ec296801d027a167c69588151036207c425879d0f92182402484ab088e119c30b84010cea01666a280a480930b7417882f508fe0d7c03c839f0f421e4433d831d03261acc0e9857f19620aea004c129007604f41dd800905be09dc33d84ab0d650046193804b025200140c680b7011204d4000801d027a31fc55484cf099a34ac3dc80491a1a004202bc4cd00fa24ec1fa8181155a0522024caa90f7234ac26783bb063e1e3c5f34043809600dc3818144806b001c00280370caa1a5c4728d451aea2fc407b4007806e0014029804b000e1c040a28089031a044427780a509e6018409a8dbf011a009420e8119029208f40c7827f00861e9c3f1885f03be079c5c081b3036e00d40c4875100760e6c2528c228087063c1004007806e0014003800f9b7e0002003c03700a6012c002818d0e02022400387a70fc61fe4419885f1b7e044405b8145011214b409a801d001e007e2e7823d02ba272200ec0a306a63452007c119028a044405b80890a5a145426f80610dda003c3078697003a12ac3218cf70d6e09442b4401d827a0d7c00e80a51d2200940d9829d029100762028309095a191452f400f827a00ec0948cab00b20c7423f835f014a0e6c0ab800f002b00940a44007816e05142968061026a2aa407982a71a5613340528dbf00c200743e08ae30232001c17080150b4a0066012823c802b18b401d86970c4a07f40bb81b3036a171c2fb8148800f06441a8807c800b012c01b8015000a1c0c1158089028a13bc00380a4800b00540258089006e0014029822b028a02f478b819b09de0f1469d8577014900160258015011200dc0028703028a13bc052822b005a13b402e8697083a009474882e70aea0b645aa837f1ad210ec06a8048800b012c08c8015011204d401b801f00a6051427780a5083a0094065870102920d6c1c481290076018409e80b7022208f4002827f07720d0c1a080190fc6217c0d1401989da02dc57187b90b4616945ca812b09960ffc0c2801909d611b404a401f802a012c04480370e06051409d84ef0149005601b8dbf003e00dc00a8655021d00560258037003e02140888057023202dc0448703028a14b409a80e7102a206c40f8aa90086212c5fc874d1066032c0a484df0029021638180fc802b0d6c1c480e9025200ec6fb8341027a030400a8675084a351462680a48087012c0448037003e1c0c09a8145016e2aa441984df103e1d3408c805706b60e24296813d20a60bf438088a300da010c08880fb02ae0f5c7cd810080af021400fc0371b7e012c08c8037016e022402981450a5a018409a813d003e00b402e869702220d6c1c4810b0196052411e827f029e014420e8e9105ce06cc16c84451ad2189402b862d02a231842ab8d3b0a420934412882710561ea45fc874d0fbe068a0a8c3c908a5053e2e285c7083e0c62085c697039e042c0a6c41d16ed042e0168111016e14b403080a5042e08ec15384ad0c8a206c55488190ffa20cc5b784310b1e105408582e70c8611143b8401f806e1c0402581290076046405b808900a605142968061026a04f40888059014a04ec1ad8389029a052411e83b9195600141a0858b0186053c41b8831107a2fe4232874d0cf2007a061c5590185001613f835b071204a46fb88bd0fc6082c102800519b1053605b8059004a029209dc41d006e0dac012813b029a34ec1e086a3187e0b642e6414d8a160dac20e8d4709d602ec74585cd05b2392c19c90b31c3504ee0a882ac80b30a9c4228a68800f0314206800700b104ce17c83b482430be444c410f8d2e2394829862505b2304c6ba81a881fb197c0e640e7899a133c1fa809700e2301c8658e58810b00dc1b5808500e213d4372811b1cb211d45d3408586d61e1c03888a30cca13d40d081dd16ba02a4867815080bb0dac042805d1a8e009c07384d705d5039e1b58c5d00e205e4087859a80a71c0c01bc05301fa00dc05b81b101ce012c09a8089024201846aa8bb71102033a090c073067605142ad852d0265039e07e803700a6012c0a2808901ce13bc09d40e781fa00dc32881210bca039c0a34121816e012c09081b0828f1a2c60a413b9c2e0292074c15506860f5a01bc0fd00a604ec32f804b026e012c0298145011202dc296833b0ab604d407e813b0cbe06c401b8073164a01b46aa85e517de06041fa84cd1552)))) (q (q (ReplayFast.packedGroup 6 0x3c002401b80fa0522002c08d0e22023405b806900960444039813d00820f4c0a280070a6200141918c631106221c40c87c3107202240088cdf00da006c04280a4803714c46958cdf003a12b45da85470122163c2ae831305310016003808d016e012c02081450a6201a408886970112001418d855705b620cc5da8058800b012c020806900e6022400e808d0d2e001c05b81450a62044409e83d306b6001414f834b0036094c44188331c8a027440c8059012314c425684ef176a151c2c784cd0aba0fc40ac83f9030e070a046c04b00e6010403480750362001c021806d01220224050808d064602dc0b680eb024902361d480b701a602344ea909e8123012c03a81b1000e010c036807300820d6c04480a104a614dc05b408d80820224021806d024a02840b6862d0105010e5bc8042810f318c36c8537140d02162f480711a8a10742858b3d0d4234ec2c640798a6e088c36c4075801201a6034800100ea01e2040c17d02e501f678f836100e501d63928069000201d403cc04b026a06f403940758e1e012c03480011566096403982e900da0b3400385e500ea0d6c73e8065005101d60258073000e01d401d81290676051409e80410e8a02dc43e85310ab61e7415b8e690de2119203ac06900022acc03a407784160eea034c0690e1a001c03485e50096348c020818d016e0514298870f037609d409c4069800e01dc02581b1008201cc1518079037602dc04480690a6e411c03640698ade1794006850702c602ec0388585151a00fc0bc80d9182a02bc08d806880f31c9403bc007009606c40208073067605141518077016e14c42ad8079026a06ec5a88b6d027221f43ce852301fe022402782cb025202440a440798362001c15180bf00ee0ec46cb4075819e220467e40698d7a1672002c00502dd013e002804e805f0014017405d800a01a2010c0050041004e002801280af00144844053800a08fa005c005001501360028e98800700140014049800a0332020c005019100e600280a6805719341174019800a17dc0f083c30641005626085ef17a1001e002804b0056051404480610192001c08880731162029400c8005019219040a2853f0db2220c45880a51ba20052015c0390002001c015823d046608ea015c039000a00ac0004039800e00e411e8025047500e6002804b00c2032400381110c82022401c80b70a6e1b64441884300e637742d2847911da1c440dd4039800e012c0888039047a08ec0bd81b10316336a01cc1b1000a00ae025806100e6022400381110056220c42180c90c8201845e5811f0b4500ae00280c90c8236ec05b4009800a036a003c005009603240448009028a14fc0398061000e04d45a88883103200ac05b82a7006b348c052402b800a012c09a8009028a032403980890a7e2d44441881906f6029411084ef0999001e387800900960224015822100c206c40028145014a13bc064853f00e6001c0a4818f0bb630b2015c04b0012022438780730362001406481450a7e018470b8627110620643e183670701001e003803d038a095c1d98226803b0d742a480a316d90026386804b011201cc0308009001a06c400280c91396052401f80b702d214dc46a8134801b2e5c2f7869308110026386804b011201b419d80090536385c052807300c22edc00681488013012c01d8123009601b404489d3024a274c03980a1000a032401c80b6800f0a1c2f88b42800b001400380530362024c23880050e3a012c024800700a606c4020800501261f5c004835b06760c1c1ba801d006a0124020823d00960184003800500a606c40498181067600ec1f38b010de90076025814500a607cc19d4007809602240158049022201040a4805303620cec003804d028a007401d812901e202940438867107204fc05b404d80820014021c0eb03f5001e025808900e601b4020814900560124088833b000e051400e803b025203c4052808710c220645a480b680570014382804b005601b400281b106022272015c04b0112012c0398041029201840c78007009601cc020814905d200ac0a2404180860104002870503620c5c0f54043800a0a1c12285f10466010a020c04b00c200140888007028a014c02081b10676024c18b823307ce060401d823b009a0292024c71b0009010e17f89cb007a2d02020c01d00960cec02081eb03710106025833b003a0f9c094814502220184044894f0102029200ec04b000a1b5c02080570b3e06c402180490602007407b81db0d3216fc1d882c88093015c0258041028a022419d806d016e012c03981110ab614b40248b49014a2aa44198ce080af010402580730362012c044814900c2051400280570602007405281d102050076038801d0155015e0258089031e051403682e9005700ac05b4041808206c2029c705000900de18681650152037a01ac2f7006a00da024c6550bd235647e98f730d32103444084530c51010e00283650752067a020c317000900d601a83b1017100de17b80350762045c775828a806b1f5c646812d035500ce03880f9003b010484f4009800a0ea459740078e3a001601b8701000a001c01b800900a600d4008c089028a13bc052822b09da04dc20e80c500e217a46a285c90b62324c35082690b1900260028007006e014c01a84fb045613b420e85e91a8a17243508a7904d2) (ReplayFast.packedGroup 6 0x2c00a800906760d6c00980d502920064051808f026a01b41c78345006a32246374019802601c40e480ad015d004e00a800b001a00240258005016e0d6c19d83e700c2004c09a838f15620d14442887d00ba213c3a7820b040a02440374013800a012c004826d001a001c005801506b602dc030833b07ce028c0e3847b011214dc6dd8883110a21f4421884f08ca29a430c8c390aca156c0528209040a111c2de833104660d3c409823d095e3142004c00503c9001e03580058016012c00a826d0c1e004c0a480070012001437680b70d2e022429b801b00ca18b444f86d901f6220c442887d11121ea45fc879d0e9a006409a802d019609fc1c383c120520f0c1ec827908f638dc05285e1189a205c5d184a9008e0b7442d87970d1201fc040401b9b7e001200cc009012a001c03880c901a20372004c0150096002c0098149001204d413f8019000a0d6c6df81190196328200cc007000a18b46df8064801300540258007000a01640528711028a12b4009803f0d2e02dc6df814f001218b432b889f0b5a00dc00c855718c20f7c05540198046002a004c00700ca00160d8800d000600240518007000a02bc0384007801a004c00c8007003640a401381890936106c028402780160054025800d00c200640138711026a004c0a4801b070e001c1df80cb06d20cf41e1869705b2189419c805701e9006e0068019004e1c4400386970035009e00680191b7e00e400380190026025406c83af063631e462c8f50800f0054005804b00320184009814906b6001c0138711026a2ac4444874d173636fc08c4027802a002c02580a500c205144588088800f0034005804b002a0d6c00c86ed00c21904009823d0292183c0158711026a2ac41a28ea1110a22245fc874d18462e6c2418119004e01b4177800700c615a2013c6971d0a023c746802708360852015c01500160034025801900c2190405b81450a620d6c00981491b7e046436f81350d2e107474882e705b21114312859300ae11bc2ab805b0b2a318412483df0141006601580330361004e006803d0d2e00ec2f580a7011631ec06b8c0300d2004c6ae8019081d00ee0058015009600f4030803b0112010405288b1028a01142b6902918c100ee005801500960034030803d0d2e02dc01d80890a6e1b64441884310320104052823b044222c46108d0909a6051427680bd0302025c3888045011a15b404e805300aa0132020c03d0d2e053201ec03d01aa06c201ec03d0362071462e8040807b06c4119803d0067003401940418096075c05c403b802a002c025862d0c82083c0304035809600544ee81348057003400140218096002c00a806101120884562401d8b1e04142ae842e80130034004401583da003600a85e50042007400a85e509820034281841d004a3a6a00ec01d002a17946918021818201c200ec0490e4a012c0058089028a14fc00a801d00421de44418819099a0fd406980708043012c00a85e5008218b410380cf0d16051c0418936803b012c00a85e5008204dc05e86610169005600e870d002a06c200ec04b016e007409a804f0076018400a81190d920cec0108034803b091400ac00b0096018405b801d002a274c0528021011214dc38680750db205244418843032d0086025800b011205140438af5054d0056005804b003a04d40f48bb7009e052400a80a5044201f4025800b04da01842ed81e9009e15ec3258089016e14dc353806d017a0bbc01884cd013e206c01587fd09710076005804b00be022405b85370db2220c010801d01490086025884300be018404481970042052202fc04b001609b40f4801d044202945db81491b7e0cec34580610c96193431b862d01460f4c04480b70a6e1a9c39281c70106051423d835b054e156c277881510362aa440c805f08aa222c3ce87fd106600ac1d0880310a61bd429085890f2e0fac227815907e6065203ac04b017602e403a80bf04ce075a048c00b068a0c2a039c09100e500b634b802d003500a604a80a3018e2bcc0498028819b025406383a90fae033206cc3ab04360332000c13300010356090800081a70c3c00040d18bfa0002066ce1f0001032627a8000818f240400040c5957a0002060cf61000102f60b5800081772adc00040b99d46000205ac0d1000102be4208000815b0a9400040ab95420002054cc550001029e5f9800081470bdc00040a18556000204ec2b3000102561b1800081270684000409185f20002047c2fb0001023618880008103056c0938112802b18b400a80ac80fb3a1c0004075869a0002010c5f1004101ce0638000807b000417c89cb007a04240384069800217ac0d64065821e000201bc00109da00dc0b5403380020bdc0194059800217a434b827318f6304c2e2893708360502020cfa10001005626085ef0d160694679801504b61222010c08f0001007600085ef05ee01941578029059d003e00082f70769001e1c68df2800b000428889cb03f50006002804b00e604d400380810001001e007804b011201cc0348005004204640208135003a0cec05b853716d60284036809703763834444874d000e0444042850721a2052408e803f04fe2bdc06f4043a1a20522010c04b003a36fc19d401d80d200143768002803719ac010400f80d200e4002c00f000a0004025800700862de400d400f80ea)) (q (ReplayFast.packedGroup 5 0x3c1c53b817101262fb40448149019600e477b8883110a21f4444827f0af637ec40c8bf90f3a1d341c38c4d020e09e41ec84a905ea15cc3cc8080801f012c003800b016e000c00480150022000400c80a500260f4c0548711029205142988cef0cf219ec0074011802a012c00c80a503e2004a000c04b06b6001c00a8009001602dc025801b003202940098bed110a2fe40008cef028a005c09a8ba300850006004800b000e0054025801b17da006400986790cf6000408c8011026a1b7c0f740118096000c00d801307a601a40a48711001f0014001800d0096002400a800b016e02245f688871072220c40c8019014a004c0a28011095a2ed40a5801d1c150006001800b002a012c444874d11061ea400c80a500260ad400780011a5a04d40a483bd068a09fc036803500620bbc1c686148037002c05b804b0a6e022200cc04b016e000c00480150016004c04485370bd201ec0428d45083a02f435185c9183e0fd40538e4b0b6d004e05b800d002608ec0104013801a107400985cf139208f2009c0070016005400480050006012c13680b70032018404485370c4e306c6ee8883110a116c1ff884317f2213c6f48edb150e30e4127822d002605d42248327005e083408c87b500ce0bc420980b301c6026c3b44013800a002c05b8015000e0024009826d0096018404485370c4e220c4218de9003222145fc8edb045a213c543824f1bba0ffc60d845b111221f4210835b08ca383c105801b095e072c408812f01c9006e004800b04da005405b855d0219006600c80150096003400f4019816e002c0028009002a012c00680030112018429b86271106210c53480a50f9a19d420e801b0232008c1ad8019007215b40128add0dfa032c05885cd070e06cc15d4023800a00540258007001602dc13680090cea022403085370c4e220c421801b023237741ff8b9510fa1d3c33d8679004604d40488b7b07120e740768077065d008e02580030262001405b800b002a0024025808900c214dc3138883108629a4052841d103219d4011806d017a382c1a3809906062ddc0a44023800a005402580090006001c00580b704da022403085370c4e220c4218a69014a10746ee83ff1bd22e5443e879d111219ec012850b029204540c2846d025601e427580c30162039200dc0031a5a050c37e4019800602dc003800b018a0ebc07086fd0aae01e200bc7110005004e37680038362003400180170052004a00bc04b002e04d405b8019139601ca00cc00500960034005826d00120054030833b07ce052411e827f1f62115c4a5885f072e0e641ab8359109a16f461c40178026005c06640138096) (q (ReplayFast.packedGroup 1 0x4d400880190026006c7838bed02923ea444240018cea0014004804b001a000c0038015001609b405b800f026a004c0088001005e006405280710036) (ReplayFast.packedGroup 0 0x4800b0096001c00a8001001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477835 : (runProg 6 (evenMask 217) (s2477835,get4 s2477835 0) p2477835).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1340 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h58 h59 h105 h107 h113 h115 h122 h128
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u106 := (R u121 (R u107 (R u105 Z2093 105) 107) 121)
  have u109 := (R u121 (R u107 (R u105 Z2102 105) 107) 121)
  have u97 := (R u121 (R u107 (R u105 Z2104 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2106 105) 107) 121)
  have good : Claims4 f s2477835 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3660,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1008,Z4111,Z1008,Z1008⟩,Z1704,Z2688⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3875,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1184,(R u7 Z1967 7),Z2820⟩,⟨⟨(R u6 Z641 6),(R Z3962 u109 109),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1407,Z2243,(R u128 Z3292 128)⟩,⟨⟨Z845,Z4035,Z845,Z845⟩,Z1531,Z2446,Z3433⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3733,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1053 u69 69),(R Z4139 u109 109),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1799,Z2730⟩,⟨⟨Z437,Z3905,Z437,Z437⟩,(R Z1295 u58 58),Z2011,(R u115 Z2849 115)⟩,⟨⟨Z686,Z3981,Z686,Z686⟩,Z1423,(R (R Z2297 u41 41) u61 61),(R u128 Z3308 128)⟩,⟨⟨Z880,(R Z4054 u109 109),Z880,Z880⟩,Z1549,Z2560,Z3495⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3776,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1093 70),Z4162,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1850,Z2764⟩,⟨⟨(R Z521 u73 73),Z3924,(R Z521 u73 73),(R Z521 u73 73)⟩,Z1365,Z2054,(R u128 Z2899 128)⟩,⟨⟨(R u71 Z729 71),Z3999,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1483,Z2342,Z3327⟩,⟨⟨Z929,Z4073,Z929,Z929⟩,Z1575,(R u115 Z2630 115),Z3564⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3828,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1148 71),(R u6 Z1923 6),Z2791⟩,⟨⟨Z580,Z3944,Z580,Z580⟩,Z1385,(R u107 Z2205 107),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z771,Z4017,Z771,Z771⟩,Z1506,Z2392,Z3380⟩,⟨⟨Z974,(R Z4091 u106 106),Z974,Z974⟩,(R u128 Z1622 128),Z2666,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3672,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1019,(R Z4116 u106 106),Z1019,Z1019⟩,Z1716,Z2692⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3879,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1210,(R u7 Z1978 7),(R Z2832 u51 51)⟩,⟨⟨(R u6 Z650 6),Z3969,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1411,(R u107 Z2257 107),(R u128 Z3296 128)⟩,⟨⟨Z854,Z4040,Z854,Z854⟩,Z1535,(R Z2458 u64 64),Z3439⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3739,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1063 6),Z4144,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1820,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z459,Z3909,Z459,Z459⟩,(R Z1316 u89 89),Z2023,Z2862⟩,⟨⟨(R u7 Z697 7),Z3985,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1431,(R (R Z2302 u41 41) u61 61),(R u128 Z3312 128)⟩,⟨⟨Z892,Z4059,Z892,Z892⟩,Z1561,(R (R Z2566 u49 49) u58 58),Z3510⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3783,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1102 70),Z4166,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1866,Z2768⟩,⟨⟨Z550,Z3930,Z550,Z550⟩,(R Z1373 u123 123),Z2062,(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z739,Z4005,Z739,Z739⟩,Z1487,Z2348,Z3335⟩,⟨⟨(R u115 Z939 115),Z4077,(R u115 Z939 115),(R u115 Z939 115)⟩,Z1581,(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3570⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3832,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1155 71),(R u70 Z1935 70),Z2800⟩,⟨⟨Z590,Z3948,Z590,Z590⟩,Z1389,(R u107 Z2214 107),(R u128 Z3200 128)⟩,⟨⟨Z784,(R Z4021 u106 106),Z784,Z784⟩,Z1513,(R Z2408 u43 43),Z3386⟩,⟨⟨Z978,Z4097,Z978,Z978⟩,(R u128 Z1629 128),(R u115 Z2676 115),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3690,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1035,(R Z4121 u106 106),Z1035,Z1035⟩,(R (R Z1743 u97 97) u106 106),Z2703⟩,⟨⟨(R u1 Z373 1),Z3883,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1280,(R u71 Z1994 71),(R u115 Z2838 115)⟩,⟨⟨(R u70 Z667 70),Z3973,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1415,Z2267,(R u128 Z3300 128)⟩,⟨⟨Z863,Z4045,Z863,Z863⟩,Z1539,(R u128 Z2464 128),Z3446⟩⟩,⟨⟨⟨Z161,Z3758,Z161,Z161⟩,⟨(R u6 Z1073 6),Z4149,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1825,Z2755⟩,⟨⟨Z474,Z3914,Z474,Z474⟩,(R (R Z1320 u89 89) u122 122),Z2035,Z2882⟩,⟨⟨(R u7 Z706 7),Z3989,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1456,Z2332,(R u128 Z3316 128)⟩,⟨⟨Z897,Z4063,Z897,Z897⟩,Z1565,Z2586,Z3517⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3808,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1120 7),Z1881,Z2781⟩,⟨⟨Z555,Z3934,Z555,Z555⟩,Z1377,(R (R Z2141 u41 41) u58 58),(R u128 Z3096 128)⟩,⟨⟨Z751,Z4009,Z751,Z751⟩,Z1492,(R (R Z2377 u106 106) u109 109),Z3351⟩,⟨⟨Z952,Z4082,Z952,Z952⟩,Z1585,Z2658,Z3591⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3861,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1167,(R u70 Z1944 70),Z2804⟩,⟨⟨(R Z602 u5 5),Z3952,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1393,Z2235,(R u59 Z3229 59)⟩,⟨⟨Z792,Z4027,Z792,Z792⟩,Z1518,Z2416,Z3405⟩,⟨⟨Z998,Z4101,Z998,Z998⟩,(R u1 Z1647 1),(R u115 Z2680 115),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3710,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1043,(R Z4135 u109 109),Z1043,Z1043⟩,(R u107 Z1777 107),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z425,Z3901,Z425,Z425⟩,(R (R Z1291 u25 25) u58 58),(R u71 Z2002 71),(R u115 Z2844 115)⟩,⟨⟨(R u70 Z676 70),Z3977,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1419,Z2278,(R u128 Z3304 128)⟩,⟨⟨Z873,Z4049,Z873,Z873⟩,Z1544,(R u128 Z2473 128),Z3472⟩⟩,⟨⟨⟨Z187,Z3762,Z187,Z187⟩,⟨Z1079,Z4158,Z1079,Z1079⟩,Z1840,Z2759⟩,⟨⟨Z506,(R Z3918 u106 106),Z506,Z506⟩,(R u59 Z1340 59),Z2043,(R u128 Z2887 128)⟩,⟨⟨(R u71 Z721 71),(R Z3993 u106 106),(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1479 u89 89) u125 125),Z2336,Z3320⟩,⟨⟨(R Z924 u51 51),(R Z4068 u109 109),(R Z924 u51 51),(R Z924 u51 51)⟩,Z1570,(R (R Z2592 u113 113) u122 122),Z3531⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3824,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1139 71),(R u6 Z1914 6),Z2786⟩,⟨⟨Z575,Z3938,Z575,Z575⟩,Z1381,(R u107 (R u105 Z2198 105) 107),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z760,Z4013,Z760,Z760⟩,Z1497,Z2384,Z3373⟩,⟨⟨Z963,Z4087,Z963,Z963⟩,(R Z1612 u64 64),Z2662,Z3603⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3866,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1174,Z1952,Z2809⟩,⟨⟨(R (R (R Z632 u69 69) u73 73) u109 109),Z3956,(R (R (R Z632 u69 69) u73 73) u109 109),(R (R (R Z632 u69 69) u73 73) u109 109)⟩,Z1403,Z2239,(R u128 Z3246 128)⟩,⟨⟨(R u65 Z821 65),Z4031,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1526,(R Z2432 u109 109),Z3422⟩,⟨⟨Z1002,Z4106,Z1002,Z1002⟩,Z1695,Z2684,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3661,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1011,Z4112,Z1011,Z1011⟩,Z1705,Z2689⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3876,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1194,(R u7 Z1968 7),Z2821⟩,⟨⟨(R u6 Z642 6),Z3963,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1408,(R u107 Z2254 107),(R u128 Z3293 128)⟩,⟨⟨Z847,Z4036,Z847,Z847⟩,Z1532,Z2450,Z3434⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3735,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1054 u69 69),Z4140,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1810,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z440,Z3906,Z440,Z440⟩,Z1306,Z2016,(R u115 Z2850 115)⟩,⟨⟨(R u7 Z688 7),Z3982,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1426,(R (R Z2299 u41 41) u61 61),(R u128 Z3309 128)⟩,⟨⟨Z882,Z4055,Z882,Z882⟩,Z1550,(R (R Z2562 u49 49) u58 58),Z3500⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3778,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u70 Z1095 70),Z4163,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1851,Z2765⟩,⟨⟨Z527,Z3925,Z527,Z527⟩,(R (R Z1370 u89 89) u123 123),Z2059,Z2908⟩,⟨⟨(R u71 Z730 71),Z4000,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1484,Z2343,Z3328⟩,⟨⟨(R u115 Z931 115),Z4074,(R u115 Z931 115),(R u115 Z931 115)⟩,Z1576,(R u115 Z2639 115),Z3566⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3829,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1150 71),(R u6 Z1924 6),Z2792⟩,⟨⟨Z584,Z3945,Z584,Z584⟩,Z1386,(R u107 (R u105 Z2207 105) 107),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z772,Z4018,Z772,Z772⟩,Z1508,Z2396,Z3382⟩,⟨⟨Z975,(R Z4093 u109 109),Z975,Z975⟩,(R u128 Z1623 128),Z2667,Z3615⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3674,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,⟨Z1022,(R Z4118 u106 106),Z1022,Z1022⟩,Z1718,Z2693⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3880,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1212,(R u71 Z1988 71),(R u115 Z2833 115)⟩,⟨⟨(R u6 Z653 6),Z3970,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1412,(R u107 Z2258 107),(R u128 Z3297 128)⟩,⟨⟨Z856,Z4041,Z856,Z856⟩,Z1536,(R Z2459 u64 64),Z3441⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3741,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u6 Z1067 6),Z4145,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1821,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R (R Z469 u73 73) u106 106),Z3910,(R (R Z469 u73 73) u106 106),(R (R Z469 u73 73) u106 106)⟩,(R (R Z1317 u89 89) u122 122),Z2025,Z2863⟩,⟨⟨(R u7 Z700 7),Z3986,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1450 u25 25) u61 61),Z2329,(R u128 Z3313 128)⟩,⟨⟨Z894,Z4060,Z894,Z894⟩,Z1562,(R Z2567 u58 58),Z3512⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3801,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1103 70),Z4167,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1869,Z2770⟩,⟨⟨Z551,Z3931,Z551,Z551⟩,(R (R Z1374 u89 89) u123 123),Z2132,Z3052⟩,⟨⟨Z745,Z4006,Z745,Z745⟩,Z1488,Z2369,Z3337⟩,⟨⟨(R u115 Z942 115),Z4078,(R u115 Z942 115),(R u115 Z942 115)⟩,Z1582,(R (R u115 Z2645 115) u123 123),Z3574⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3854,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1156 71),(R u70 Z1938 70),Z2801⟩,⟨⟨Z596,Z3949,Z596,Z596⟩,Z1390,(R (R u107 Z2221 107) u123 123),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z786,(R Z4023 u109 109),Z786,Z786⟩,Z1514,(R u107 Z2413 107),Z3388⟩,⟨⟨Z979,Z4098,Z979,Z979⟩,(R u128 Z1633 128),(R u115 Z2677 115),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3696,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1037,(R Z4122 u106 106),Z1037,Z1037⟩,(R (R Z1744 u97 97) u106 106),Z2704⟩,⟨⟨(R u1 Z379 1),Z3885,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1281,(R u71 Z1997 71),(R u115 Z2839 115)⟩,⟨⟨(R u70 Z668 70),Z3974,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1416,Z2268,(R u128 Z3301 128)⟩,⟨⟨Z868,Z4046,Z868,Z868⟩,Z1540,(R u128 Z2469 128),Z3456⟩⟩,⟨⟨⟨Z162,Z3759,Z162,Z162⟩,⟨(R u6 Z1074 6),Z4150,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1826,Z2756⟩,⟨⟨Z486,Z3915,Z486,Z486⟩,(R Z1321 u122 122),Z2038,(R Z2883 u64 64)⟩,⟨⟨(R u71 Z714 71),Z3990,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1462,Z2333,Z3317⟩,⟨⟨Z898,Z4064,Z898,Z898⟩,Z1566,(R (R Z2588 u113 113) u122 122),Z3519⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3818,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1127 7),(R (R (R Z1900 u69 69) u97 97) u109 109),Z2783⟩,⟨⟨Z556,Z3935,Z556,Z556⟩,Z1378,(R (R Z2142 u41 41) u58 58),(R u128 Z3097 128)⟩,⟨⟨Z752,Z4010,Z752,Z752⟩,Z1493,(R (R Z2378 u106 106) u109 109),Z3352⟩,⟨⟨Z955,Z4083,Z955,Z955⟩,Z1587,Z2659,Z3595⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3862,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1168,(R u70 Z1947 70),Z2805⟩,⟨⟨Z609,Z3953,Z609,Z609⟩,Z1394,Z2236,Z3231⟩,⟨⟨(R u1 Z795 1),Z4028,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1519,Z2418,Z3410⟩,⟨⟨Z999,(R Z4102 u106 106),Z999,Z999⟩,(R u1 Z1653 1),(R u115 Z2681 115),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3712,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1045,(R Z4136 u109 109),Z1045,Z1045⟩,(R u115 Z1778 115),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z428,Z3902,Z428,Z428⟩,(R (R Z1292 u25 25) u58 58),(R u71 Z2003 71),(R u115 Z2845 115)⟩,⟨⟨(R u70 Z677 70),Z3978,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1420,Z2280,(R u128 Z3305 128)⟩,⟨⟨Z875,Z4050,Z875,Z875⟩,Z1545,(R u128 Z2475 128),Z3479⟩⟩,⟨⟨⟨Z188,Z3763,Z188,Z188⟩,⟨(R u70 Z1086 70),Z4159,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1847,Z2760⟩,⟨⟨(R u107 Z507 107),(R Z3921 u109 109),(R u107 Z507 107),(R u107 Z507 107)⟩,(R Z1343 u25 25),Z2045,(R u128 Z2890 128)⟩,⟨⟨(R u71 Z723 71),(R Z3994 u106 106),(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1480 u89 89) u125 125),Z2339,Z3321⟩,⟨⟨Z925,Z4069,Z925,Z925⟩,Z1571,(R Z2593 u122 122),Z3545⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3825,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1142 71),(R u6 Z1918 6),Z2787⟩,⟨⟨Z577,Z3940,Z577,Z577⟩,Z1382,(R u107 (R u105 Z2200 105) 107),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z761,Z4014,Z761,Z761⟩,Z1499,Z2385,Z3375⟩,⟨⟨Z964,Z4088,Z964,Z964⟩,(R Z1613 u64 64),Z2663,Z3610⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3868,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1176,Z1958,Z2810⟩,⟨⟨Z633,(R Z3957 u106 106),Z633,Z633⟩,Z1404,Z2240,(R u128 Z3247 128)⟩,⟨⟨(R u65 Z824 65),Z4032,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1528,Z2435,Z3424⟩,⟨⟨Z1003,Z4108,Z1003,Z1003⟩,Z1698,Z2685,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3663,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1013,(R (R Z4114 u106 106) u109 109),Z1013,Z1013⟩,Z1707,Z2690⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3877,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1200,(R u7 Z1971 7),(R Z2829 u51 51)⟩,⟨⟨(R u6 Z644 6),Z3964,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1409,(R u107 Z2255 107),(R u128 Z3294 128)⟩,⟨⟨Z849,(R Z4037 u106 106),Z849,Z849⟩,Z1533,Z2453,Z3436⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3737,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1057,Z4142,Z1057,Z1057⟩,Z1811,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z443,Z3907,Z443,Z443⟩,Z1307,Z2019,Z2856⟩,⟨⟨(R u7 Z691 7),Z3983,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1427,(R Z2300 u61 61),(R u128 Z3310 128)⟩,⟨⟨Z886,Z4056,Z886,Z886⟩,Z1559,(R (R Z2563 u49 49) u58 58),Z3501⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3780,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1099 70),Z4164,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1852,Z2766⟩,⟨⟨Z548,Z3926,Z548,Z548⟩,(R (R Z1371 u89 89) u123 123),Z2060,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨(R u71 Z732 71),Z4001,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1485,Z2345,Z3331⟩,⟨⟨(R u115 Z933 115),Z4075,(R u115 Z933 115),(R u115 Z933 115)⟩,Z1578,(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3568⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3830,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1152 71),(R u6 Z1925 6),Z2796⟩,⟨⟨Z586,Z3946,Z586,Z586⟩,Z1387,(R u107 (R u105 Z2209 105) 107),(R u128 Z3198 128)⟩,⟨⟨Z777,Z4019,Z777,Z777⟩,Z1511,Z2398,Z3384⟩,⟨⟨Z976,Z4094,Z976,Z976⟩,(R u128 Z1626 128),(R u115 Z2674 115),Z3616⟩⟩⟩,⟨⟨⟨⟨Z35,Z3675,Z35,Z35⟩,⟨(R Z1025 u5 5),(R Z4119 u106 106),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1731,Z2699⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3881,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1213,(R u71 Z1991 71),Z2834⟩,⟨⟨Z656,Z3971,Z656,Z656⟩,Z1413,(R u107 Z2259 107),(R u128 Z3298 128)⟩,⟨⟨Z858,Z4043,Z858,Z858⟩,Z1537,(R Z2460 u64 64),Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3754,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1069 6),Z4146,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1823,Z2753⟩,⟨⟨(R (R Z471 u73 73) u106 106),Z3911,(R (R Z471 u73 73) u106 106),(R (R Z471 u73 73) u106 106)⟩,(R (R Z1318 u89 89) u122 122),Z2028,(R Z2880 u64 64)⟩,⟨⟨(R u7 Z701 7),Z3987,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1451 u25 25) u61 61),Z2330,(R u128 Z3314 128)⟩,⟨⟨Z895,Z4061,Z895,Z895⟩,Z1563,Z2580,Z3514⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3803,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1110,(R Z1874 u5 5),Z2771⟩,⟨⟨Z552,Z3932,Z552,Z552⟩,Z1375,(R (R Z2138 u41 41) u58 58),(R (R Z3078 u58 58) u64 64)⟩,⟨⟨Z746,Z4007,Z746,Z746⟩,Z1490,Z2371,Z3339⟩,⟨⟨Z945,(R Z4079 u106 106),Z945,Z945⟩,Z1583,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3575⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3859,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1158,(R u70 Z1940 70),Z2802⟩,⟨⟨Z599,Z3950,Z599,Z599⟩,Z1391,Z2223,Z3211⟩,⟨⟨Z787,Z4024,Z787,Z787⟩,Z1516,(R u107 Z2414 107),Z3390⟩,⟨⟨Z986,Z4099,Z986,Z986⟩,Z1634,(R u115 Z2678 115),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3707,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1039,(R Z4132 u109 109),Z1039,Z1039⟩,Z1746,Z2716⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3898,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1283,(R u71 Z1999 71),Z2840⟩,⟨⟨(R u70 Z670 70),Z3975,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1417,Z2269,(R u128 Z3302 128)⟩,⟨⟨Z870,Z4047,Z870,Z870⟩,Z1541,Z2470,Z3469⟩⟩,⟨⟨⟨Z163,Z3760,Z163,Z163⟩,⟨(R u6 Z1076 6),Z4151,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1834,Z2757⟩,⟨⟨(R Z496 u43 43),Z3916,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1322,Z2039,(R Z2884 u64 64)⟩,⟨⟨(R u71 Z717 71),Z3991,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1476 u89 89) u125 125),Z2334,Z3318⟩,⟨⟨Z900,Z4065,Z900,Z900⟩,Z1567,(R (R Z2589 u113 113) u122 122),Z3524⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3820,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1129 7),(R (R (R Z1904 u69 69) u97 97) u109 109),Z2784⟩,⟨⟨Z561,Z3936,Z561,Z561⟩,Z1379,(R Z2143 u58 58),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z755,Z4011,Z755,Z755⟩,Z1494,(R (R Z2380 u106 106) u109 109),Z3353⟩,⟨⟨Z960,Z4085,Z960,Z960⟩,(R Z1609 u64 64),Z2660,Z3596⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3863,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1170,(R u70 Z1949 70),Z2806⟩,⟨⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z3954,(R (R (R Z628 u69 69) u73 73) u109 109),(R (R (R Z628 u69 69) u73 73) u109 109)⟩,Z1395,Z2237,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u1 Z798 1),Z4029,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1520,(R u107 Z2425 107),Z3415⟩,⟨⟨Z1000,(R Z4104 u109 109),Z1000,Z1000⟩,Z1693,(R u115 Z2682 115),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3713,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1048,(R Z4137 u109 109),Z1048,Z1048⟩,(R u115 (R u107 Z1780 107) 115),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z431,Z3903,Z431,Z431⟩,(R (R Z1293 u25 25) u58 58),(R u71 Z2004 71),Z2846⟩,⟨⟨(R u70 Z679 70),Z3979,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1421,Z2285,(R u128 Z3306 128)⟩,⟨⟨Z876,Z4051,Z876,Z876⟩,Z1546,Z2483,Z3481⟩⟩,⟨⟨⟨Z189,Z3764,Z189,Z189⟩,⟨(R u70 Z1089 70),Z4160,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1848,Z2761⟩,⟨⟨(R u107 Z510 107),(R Z3922 u109 109),(R u107 Z510 107),(R u107 Z510 107)⟩,Z1354,Z2048,(R u128 Z2893 128)⟩,⟨⟨(R u71 Z726 71),(R Z3997 u109 109),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1481,Z2340,Z3323⟩,⟨⟨Z926,Z4070,Z926,Z926⟩,Z1572,(R u115 Z2626 115),Z3546⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3826,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1144 71),(R u6 Z1920 6),Z2788⟩,⟨⟨Z578,Z3942,Z578,Z578⟩,Z1383,(R u107 Z2201 107),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z763,Z4015,Z763,Z763⟩,Z1500,Z2386,Z3376⟩,⟨⟨Z972,Z4089,Z972,Z972⟩,(R u128 Z1617 128),Z2664,Z3611⟩⟩,⟨⟨⟨Z315,Z3873,Z315,Z315⟩,Z1178,(R u7 Z1962 7),Z2814⟩,⟨⟨(R u6 Z635 6),(R Z3958 u106 106),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1405,Z2241,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u65 Z830 65),Z4033,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1529,Z2440,Z3425⟩,⟨⟨Z1004,Z4109,Z1004,Z1004⟩,Z1699,Z2686,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3670,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1017,(R Z4115 u106 106),Z1017,Z1017⟩,Z1710,Z2691⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3878,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1207,(R u7 Z1973 7),(R Z2831 u51 51)⟩,⟨⟨(R u6 Z647 6),Z3965,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1410,(R u107 Z2256 107),(R u128 Z3295 128)⟩,⟨⟨Z850,(R Z4039 u109 109),Z850,Z850⟩,Z1534,(R Z2456 u64 64),Z3437⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3738,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u6 Z1060 6),Z4143,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1812,(R Z2749 u113 113)⟩,⟨⟨Z446,Z3908,Z446,Z446⟩,Z1312,Z2022,Z2859⟩,⟨⟨(R u7 Z695 7),Z3984,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1428,(R (R Z2301 u41 41) u61 61),(R u128 Z3311 128)⟩,⟨⟨Z889,Z4058,Z889,Z889⟩,Z1560,(R (R Z2565 u49 49) u58 58),Z3509⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3782,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1100 70),Z4165,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1860,Z2767⟩,⟨⟨Z549,Z3929,Z549,Z549⟩,(R (R Z1372 u89 89) u123 123),Z2061,(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z735,Z4002,Z735,Z735⟩,Z1486,Z2346,Z3333⟩,⟨⟨(R u115 Z937 115),Z4076,(R u115 Z937 115),(R u115 Z937 115)⟩,Z1579,(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3569⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3831,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1153 71),Z1926,Z2797⟩,⟨⟨Z587,Z3947,Z587,Z587⟩,Z1388,(R u107 (R u105 Z2211 105) 107),(R u128 Z3199 128)⟩,⟨⟨Z778,Z4020,Z778,Z778⟩,Z1512,(R Z2407 u43 43),Z3385⟩,⟨⟨Z977,Z4095,Z977,Z977⟩,(R u128 Z1628 128),(R u115 Z2675 115),Z3617⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3689,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z1027 u5 5),(R Z4120 u106 106),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R Z1741 u97 97) u106 106),Z2700⟩,⟨⟨(R u1 Z370 1),Z3882,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1269,(R u71 Z1993 71),(R u115 Z2837 115)⟩,⟨⟨(R u70 Z664 70),Z3972,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1414,Z2266,(R u128 Z3299 128)⟩,⟨⟨Z860,Z4044,Z860,Z860⟩,Z1538,(R Z2461 u64 64),Z3445⟩⟩,⟨⟨⟨Z141,Z3756,Z141,Z141⟩,⟨(R u6 Z1071 6),Z4148,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1824,Z2754⟩,⟨⟨(R (R Z472 u73 73) u106 106),Z3912,(R (R Z472 u73 73) u106 106),(R (R Z472 u73 73) u106 106)⟩,(R (R Z1319 u89 89) u122 122),Z2033,(R Z2881 u64 64)⟩,⟨⟨(R u7 Z704 7),Z3988,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1454 u25 25) u61 61),Z2331,(R u128 Z3315 128)⟩,⟨⟨Z896,Z4062,Z896,Z896⟩,Z1564,Z2583,Z3515⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3806,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1113 7),(R Z1875 u5 5),Z2780⟩,⟨⟨Z553,Z3933,Z553,Z553⟩,Z1376,(R (R Z2140 u41 41) u58 58),(R u128 Z3095 128)⟩,⟨⟨Z749,Z4008,Z749,Z749⟩,Z1491,(R (R Z2376 u106 106) u109 109),Z3341⟩,⟨⟨Z951,(R Z4081 u109 109),Z951,Z951⟩,Z1584,Z2647,Z3589⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3860,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1163,(R u70 Z1941 70),Z2803⟩,⟨⟨(R Z601 u5 5),Z3951,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1392,Z2234,(R u59 Z3228 59)⟩,⟨⟨Z789,Z4025,Z789,Z789⟩,Z1517,(R u107 Z2415 107),Z3403⟩,⟨⟨Z987,Z4100,Z987,Z987⟩,(R u1 Z1644 1),(R u115 Z2679 115),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3708,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1041,(R Z4133 u109 109),Z1041,Z1041⟩,(R (R Z1772 u43 43) u51 51),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z421,Z3900,Z421,Z421⟩,Z1286,(R u71 Z2000 71),(R u115 Z2843 115)⟩,⟨⟨(R u70 Z673 70),Z3976,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1418,(R Z2275 u106 106),(R u128 Z3303 128)⟩,⟨⟨Z872,Z4048,Z872,Z872⟩,Z1543,(R u128 Z2471 128),Z3470⟩⟩,⟨⟨⟨Z164,Z3761,Z164,Z164⟩,⟨(R u6 Z1077 6),Z4152,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1835,Z2758⟩,⟨⟨(R Z500 u43 43),(R Z3917 u106 106),(R Z500 u43 43),(R Z500 u43 43)⟩,Z1339,Z2042,(R Z2885 u64 64)⟩,⟨⟨(R u71 Z720 71),Z3992,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1477 u89 89) u125 125),Z2335,Z3319⟩,⟨⟨Z903,(R Z4066 u106 106),Z903,Z903⟩,Z1569,(R (R Z2591 u113 113) u122 122),Z3530⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3823,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1130 7),(R u6 Z1912 6),Z2785⟩,⟨⟨Z574,Z3937,Z574,Z574⟩,Z1380,(R u107 (R u105 Z2197 105) 107),Z3158⟩,⟨⟨Z758,Z4012,Z758,Z758⟩,Z1496,Z2382,Z3372⟩,⟨⟨Z962,Z4086,Z962,Z962⟩,(R Z1610 u64 64),Z2661,Z3602⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3864,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1172,(R u70 Z1950 70),Z2808⟩,⟨⟨(R (R (R Z631 u69 69) u73 73) u109 109),Z3955,(R (R (R Z631 u69 69) u73 73) u109 109),(R (R (R Z631 u69 69) u73 73) u109 109)⟩,Z1402,Z2238,(R u128 Z3245 128)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4030,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1525,(R u107 Z2427 107),Z3417⟩,⟨⟨Z1001,Z4105,Z1001,Z1001⟩,Z1694,(R u115 Z2683 115),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3715,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1051 u69 69),(R Z4138 u109 109),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u115 (R u107 Z1789 107) 115),Z2729⟩,⟨⟨Z434,Z3904,Z434,Z434⟩,(R (R Z1294 u25 25) u58 58),Z2005,Z2847⟩,⟨⟨Z682,Z3980,Z682,Z682⟩,Z1422,Z2291,(R u128 Z3307 128)⟩,⟨⟨Z878,(R Z4052 u106 106),Z878,Z878⟩,Z1547,Z2541,Z3491⟩⟩,⟨⟨⟨Z190,Z3775,Z190,Z190⟩,⟨(R u70 Z1091 70),Z4161,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1849,Z2762⟩,⟨⟨(R u107 Z519 107),Z3923,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1356,Z2051,(R u128 Z2896 128)⟩,⟨⟨(R u71 Z727 71),(R Z3998 u109 109),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1482,Z2341,Z3325⟩,⟨⟨(R u115 Z928 115),Z4072,(R u115 Z928 115),(R u115 Z928 115)⟩,Z1573,(R u115 Z2627 115),Z3563⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3827,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1146 71),(R u6 Z1921 6),Z2790⟩,⟨⟨Z579,Z3943,Z579,Z579⟩,Z1384,(R u107 Z2203 107),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z769,Z4016,Z769,Z769⟩,Z1505,Z2390,Z3378⟩,⟨⟨Z973,Z4090,Z973,Z973⟩,(R u128 Z1620 128),Z2665,Z3613⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3874,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1181,(R u7 Z1965 7),Z2815⟩,⟨⟨(R u6 Z638 6),(R Z3961 u109 109),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1406,Z2242,(R u128 Z3291 128)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4034,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1530,Z2444,Z3430⟩,⟨⟨Z1005,Z4110,Z1005,Z1005⟩,Z1701,Z2687,Z3658⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477835 ok2477835)
