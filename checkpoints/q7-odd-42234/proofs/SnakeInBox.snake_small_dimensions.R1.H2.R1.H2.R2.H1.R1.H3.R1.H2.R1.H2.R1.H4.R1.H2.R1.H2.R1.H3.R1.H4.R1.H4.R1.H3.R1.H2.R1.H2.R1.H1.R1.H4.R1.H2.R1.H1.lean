import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2477945 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131407411994831) (lf 155653) (lf 155653)) (node (lf 11611185315) (lf 3490127) (lf 11611185315) (lf 11611185315)) (node (lf 35738222026797) (lf 138553095848026) (lf 35738222026797) (lf 35738222026797)) (lf 1540282755513507910)) (node (node (lf 1302663) (lf 17114833147) (lf 1302663) (lf 1302663)) (node (lf 58827831861283) (lf 3473789) (lf 58827831861283) (lf 58827831861283)) (lf 9371810785588483047582) (lf 68725987057755)) (node (node (lf 7895918115861830975622) (lf 3162371) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1450033) (lf 14630469639) (lf 1450033) (lf 1450033)) (lf 118211393151171) (lf 61029808136231)) (node (node (lf 14832345243) (lf 3227943) (lf 14832345243) (lf 14832345243)) (node (lf 9076653869361651925158) (lf 117659019165736) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6241755205) (lf 138004616011947))) (node (node (node (lf 172037) (lf 62129722499121) (lf 172037) (lf 172037)) (node (lf 88859811084653856798556166) (lf 3375457) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16980091067) (lf 139653681234026) (lf 16980091067) (lf 16980091067)) (lf 1108004270018969750)) (node (node (lf 1204243) (lf 1711436585126035516) (lf 1204243) (lf 1204243)) (node (lf 1053944578930204834) (lf 1187973) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 12953575601) (lf 53332690034767)) (node (node (lf 84628054252200188107194376) (lf 3178765) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 132504104607917) (lf 10200743953) (lf 132504104607917) (lf 132504104607917)) (lf 99135754527527676485877768) (lf 1108013067185733798)) (node (node (lf 6375596055) (lf 3522863) (lf 6375596055) (lf 6375596055)) (node (lf 12953526455) (lf 128655075131446) (lf 12953526455) (lf 12953526455)) (lf 5436465223) (lf 13429788191944845393964))) (node (node (node (lf 1122313) (lf 8892402629997261095088) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 3457387) (lf 1384489) (lf 1384489)) (lf 69823350956087) (lf 136903762043081)) (node (node (lf 10268876947) (lf 1720444884026638398) (lf 10268876947) (lf 10268876947)) (node (lf 11611234469) (lf 14630821978) (lf 11611234469) (lf 11611234469)) (lf 1613893) (lf 122610245099727)) (node (node (lf 50031738724379) (lf 3277077) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416606357) (lf 786449) (lf 12416606357) (lf 12416606357)) (lf 8560262138234951729288) (lf 15638257865)) (node (node (lf 53328528793625) (lf 3277117) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115288604825) (lf 109964048269376) (lf 106115288604825) (lf 106115288604825)) (lf 14966972615) (lf 16980484301))) (node (node (node (lf 1286289) (lf 16577650871) (lf 1286289) (lf 1286289)) (node (lf 128104447402149) (lf 3309941) (lf 128104447402149) (lf 128104447402149)) (lf 106115691372719) (lf 1558297154224209946)) (node (node (lf 47830836371475) (lf 9408965512754617893054) (lf 47830836371475) (lf 47830836371475)) (node (lf 4228243499) (lf 1105937) (lf 4228243499) (lf 4228243499)) (lf 47834058006599) (lf 12986944728738600517664)) (node (node (lf 981871590655615122) (lf 3522845) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11437260579666835849238) (lf 102264782405656) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 129207314784459) (lf 132506789159081)) (node (node (lf 2617548835) (lf 3162439) (lf 2617548835) (lf 2617548835)) (node (lf 105016045559963) (lf 136352864600136) (lf 105016045559963) (lf 105016045559963)) (lf 132505178579145) (lf 69826438324303)))) (node (node (node (node (lf 1204357) (lf 140203773452495) (lf 1204357) (lf 1204357)) (node (lf 11611218085) (lf 3408215) (lf 11611218085) (lf 11611218085)) (node (lf 68723570860061) (lf 16107044960) (lf 68723570860061) (lf 68723570860061)) (lf 12617996333166656798742)) (node (node (lf 1695903) (lf 17114816747) (lf 1695903) (lf 1695903)) (node (lf 102816082665643) (lf 3383707) (lf 102816082665643) (lf 102816082665643)) (lf 35738356228129) (lf 68725987057741)) (node (node (lf 1253401) (lf 3227907) (lf 1253401) (lf 1253401)) (node (lf 35737416605737) (lf 15435874311) (lf 35737416605737) (lf 35737416605737)) (lf 7896134315035445444742) (lf 13208364209916567142438)) (node (node (lf 12684861589) (lf 3408169) (lf 12684861589) (lf 12684861589)) (node (lf 9076653868811560468630) (lf 128654135607336) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 13758980293) (lf 1071986469458493610))) (node (node (node (lf 1220741) (lf 13577312605488510795824) (lf 1220741) (lf 1220741)) (node (lf 100617059377319) (lf 3490145) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953559197) (lf 138555109113976) (lf 12953559197) (lf 12953559197)) (lf 66526963769431)) (node (node (lf 1234000593027235859) (lf 139105067180221) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 3020251173) (lf 11275378728) (lf 3020251173) (lf 3020251173)) (lf 12953559201) (lf 69825498701911)) (node (node (lf 119309428007063) (lf 3293453) (lf 119309428007063) (lf 119309428007063)) (node (lf 8855301943827497320592) (lf 12214255633) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128106595147973) (lf 66528037642343)) (node (node (lf 10805829783) (lf 3309873) (lf 10805829783) (lf 10805829783)) (node (lf 106115288719529) (lf 139650191573046) (lf 106115288719529) (lf 106115288719529)) (lf 6375989323) (lf 132507057873101))) (node (node (node (lf 6198790635083801870468) (lf 16779231410) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31338833174537) (lf 3342701) (lf 31338833174537) (lf 31338833174537)) (lf 34638576148511) (lf 14564270233)) (node (node (lf 1220755) (lf 17114783983) (lf 1220755) (lf 1220755)) (node (lf 12685025453) (lf 15436128358) (lf 12685025453) (lf 12685025453)) (lf 13490495683) (lf 140202699612319)) (node (node (lf 10404368998033204142098) (lf 3277079) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12685090981) (lf 15704342545) (lf 12685090981) (lf 12685090981)) (lf 58829979623499) (lf 132506789404841)) (node (node (lf 53330676293661) (lf 3375425) (lf 53330676293661) (lf 53330676293661)) (node (lf 9150449853405433495704) (lf 126456722931776) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 1712209) (lf 62129856929895))) (node (node (node (lf 1679517) (lf 8121032761) (lf 1679517) (lf 1679517)) (node (lf 128104984289417) (lf 3408249) (lf 128104984289417) (lf 128104984289417)) (lf 140200686117023) (lf 138003542139083)) (node (node (lf 84023517546408279781031942) (lf 17114800369) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 91277957943850287122169894) (lf 11274616839) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 56630687883331) (lf 15906709701)) (node (node (lf 2214830107) (lf 3178785) (lf 2214830107) (lf 2214830107)) (node (lf 11437260579666835849238) (lf 119856968712216) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 129207314768067) (lf 61030211084363)) (node (node (lf 11208532131) (lf 3375433) (lf 11208532131) (lf 11208532131)) (node (lf 105015911276699) (lf 14362083414) (lf 105015911276699) (lf 105015911276699)) (lf 1080978823225868432) (lf 110621361578709332567638062)))) (node (node (node (node (lf 1335431) (lf 9372026984762097385646) (lf 1335431) (lf 1335431)) (node (lf 25841275035683) (lf 3539287) (lf 25841275035683) (lf 25841275035683)) (node (lf 11658900734477227884572) (lf 128658296356966) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 122610110881943)) (node (node (lf 139273) (lf 16846250171) (lf 139273) (lf 139273)) (node (lf 129205167038635) (lf 3506559) (lf 129205167038635) (lf 129205167038635)) (lf 11806208975238779568176) (lf 14832853149)) (node (node (lf 31337759301641) (lf 3350935) (lf 31337759301641) (lf 31337759301641)) (node (lf 91880723694654925561987088) (lf 16107044871) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8486466157489704943750) (lf 131407277777063)) (node (node (lf 1302559) (lf 3522857) (lf 1302559) (lf 1302559)) (node (lf 66524816023607) (lf 139649252048936) (lf 66524816023607) (lf 66524816023607)) (lf 14832771277) (lf 68727060930667))) (node (node (node (lf 73735) (lf 16175194345) (lf 73735) (lf 73735)) (node (lf 127005338427555) (lf 3408231) (lf 127005338427555) (lf 127005338427555)) (lf 9298023808194401632412) (lf 66526426882073)) (node (node (lf 10403111059) (lf 1139548160517701820) (lf 10403111059) (lf 10403111059)) (node (lf 4094042157) (lf 12483338298) (lf 4094042157) (lf 4094042157)) (lf 4765294659) (lf 52232909938767)) (node (node (lf 6789122479188201341064) (lf 3244303) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1466531) (lf 12885426193) (lf 1466531) (lf 1466531)) (lf 128106595147913) (lf 66527500754985)) (node (node (lf 12819095707) (lf 3473719) (lf 12819095707) (lf 12819095707)) (node (lf 136901614297257) (lf 119859250413626) (lf 136901614297257) (lf 136901614297257)) (lf 7449862223) (lf 15906726061))) (node (node (node (lf 368657) (lf 16712130791) (lf 368657) (lf 368657)) (node (lf 89464347826477860678582308) (lf 3375473) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 69823216672815) (lf 1794139)) (node (node (lf 1286293) (lf 17114718399) (lf 1286293) (lf 1286293)) (node (lf 15906349229) (lf 16107217008) (lf 15906349229) (lf 15906349229)) (lf 13758963909) (lf 1004422578034032798)) (node (node (lf 102814874558611) (lf 3424537) (lf 102814874558611) (lf 102814874558611)) (node (lf 103366442500244) (lf 16643981329) (lf 103366442500244) (lf 103366442500244)) (lf 12175256455500821782594) (lf 16712081641)) (node (node (lf 87046201075363972919820304) (lf 3506497) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 33539064422427) (lf 138551351017536) (lf 33539064422427) (lf 33539064422427)) (lf 62128917192783) (lf 69826572574823))) (node (node (node (lf 385041) (lf 16712130745) (lf 385041) (lf 385041)) (node (lf 8560118005452542083208) (lf 3506553) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200551866543) (lf 138003676356763)) (node (node (lf 100615985504407) (lf 16980582593) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040468655) (lf 12482723847) (lf 16040468655) (lf 16040468655)) (lf 98531217821732469624815622) (lf 15839592644)) (node (node (lf 4093911069) (lf 3391779) (lf 4093911069) (lf 4093911069)) (node (lf 135802505339063) (lf 131951596797976) (lf 135802505339063) (lf 135802505339063)) (lf 1053962173263995074) (lf 1630363545496281162)) (node (node (lf 12013854883) (lf 3490121) (lf 12013854883) (lf 12013854883)) (node (lf 102816351084699) (lf 136353804124246) (lf 102816351084699) (lf 102816351084699)) (lf 14832672917) (lf 132507192090831)))) (node (node (node (node (lf 1597603) (lf 62129856946225) (lf 1597603) (lf 1597603)) (node (lf 56628003282983) (lf 3490139) (lf 56628003282983) (lf 56628003282983)) (node (lf 106115557187741) (lf 139653412798566) (lf 106115557187741) (lf 106115557187741)) (lf 122609976533143)) (node (node (lf 1187977) (lf 8389501021) (lf 1187977) (lf 1187977)) (node (lf 129205167022243) (lf 1089543) (lf 129205167022243) (lf 129205167022243)) (lf 11806208974138999439392) (lf 16980353181)) (node (node (lf 84628054144109948558278664) (lf 3514795) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 106114751783081) (lf 16912449543) (lf 106114751783081) (lf 106114751783081)) (lf 44535120453641) (lf 131407143297191)) (node (node (lf 6375612447) (lf 3309867) (lf 6375612447) (lf 6375612447)) (node (lf 35737953443865) (lf 117659958689846) (lf 35737953443865) (lf 35737953443865)) (lf 15906611405) (lf 68726792478765))) (node (node (node (lf 1122439) (lf 16175145169) (lf 1122439) (lf 1122439)) (node (lf 8486285992611741450374) (lf 3539303) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 35738356244511) (lf 66526426767385)) (node (node (lf 1220629) (lf 210015244632126) (lf 1220629) (lf 1220629)) (node (lf 7315365933) (lf 13422862408) (lf 7315365933) (lf 7315365933)) (lf 13356277955) (lf 69825364451359)) (node (node (lf 7969822190145161576584) (lf 3424531) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12282388627) (lf 14362001425) (lf 12282388627) (lf 12282388627)) (lf 128107668971721) (lf 62129453998121)) (node (node (lf 14966841503) (lf 3391803) (lf 14966841503) (lf 14966841503)) (node (lf 16711688377) (lf 131953878499386) (lf 16711688377) (lf 16711688377)) (lf 14966989007) (lf 16175177933))) (node (node (node (lf 630789) (lf 17114783959) (lf 630789) (lf 630789)) (node (lf 89464347826477860678565896) (lf 3482023) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691405495) (lf 52232909840411)) (node (node (lf 47830433718291) (lf 140204310388959) (lf 47830433718291) (lf 47830433718291)) (node (lf 3288719399) (lf 16912523388) (lf 3288719399) (lf 3288719399)) (lf 1630279) (lf 53332690051105)) (node (node (lf 120407194820755) (lf 3162395) (lf 120407194820755) (lf 120407194820755)) (node (lf 1499191) (lf 17046683665) (lf 1499191) (lf 1499191)) (lf 120410416455883) (lf 16712016041)) (node (node (lf 864779649745649808) (lf 3178821) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 11584834534455803985946) (lf 13422559304) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 62128917192777) (lf 69826572574767))) (node (node (node (lf 9961593105864873607174) (lf 16712016089) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 32438613270563) (lf 3375485) (lf 32438613270563) (lf 32438613270563)) (lf 7084410014100092207262) (lf 1126020867820175514)) (node (node (lf 118208171532435) (lf 139654890193088) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819226791) (lf 13422362631) (lf 12819226791) (lf 12819226791)) (lf 127007083520195) (lf 129757942939812)) (node (node (lf 85837127663781805736280084) (lf 3227941) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105015642841239) (lf 100066832859176) (lf 105015642841239) (lf 105015642841239)) (lf 7315497035) (lf 138004750246123)) (node (node (lf 24741763391523) (lf 3260747) (lf 24741763391523) (lf 24741763391523)) (node (lf 9224227824150619963546) (lf 126458467762266) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 14765555860) (lf 132507192058031))))) (node (node (node (node (node (lf 286725) (lf 131407411994799) (lf 286725) (lf 286725)) (node (lf 11611185315) (lf 3178833) (lf 11611185315) (lf 11611185315)) (node (lf 35738222026781) (lf 139652607492186) (lf 35738222026781) (lf 35738222026781)) (lf 12617996333166656798742)) (node (node (lf 1433735) (lf 16980599019) (lf 1433735) (lf 1433735)) (node (lf 10994520702001000833058) (lf 3506557) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9371806279240076607646) (lf 53332555816989)) (node (node (lf 7896026202252887867526) (lf 3187075) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737416622121) (lf 14630838362) (lf 35737416622121) (lf 35737416622121)) (lf 127007486173379) (lf 1612349146718330950)) (node (node (lf 10805813397) (lf 3260711) (lf 10805813397) (lf 10805813397)) (node (lf 9076653869361651925142) (lf 119858042454056) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7315497029) (lf 130307900137643))) (node (node (node (lf 303109) (lf 62129454063665) (lf 303109) (lf 303109)) (node (lf 88859811120685952352403462) (lf 3408225) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 139100906021037) (lf 136355548954736) (lf 139100906021037) (lf 139100906021037)) (lf 1108007568553853078)) (node (node (lf 1543675923) (lf 16980599021) (lf 1543675923) (lf 1543675923)) (node (lf 1053944579064422562) (lf 10200743941) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 12953575585) (lf 69825498701915)) (node (node (lf 88520954929301) (lf 3195149) (lf 88520954929301) (lf 88520954929301)) (node (lf 132504104607913) (lf 10201735192) (lf 132504104607913) (lf 132504104607913)) (lf 99135754527527676485861384) (lf 9076870068535266164902)) (node (node (lf 6375858207) (lf 3178801) (lf 6375858207) (lf 6375858207)) (node (lf 12416639145) (lf 131953610063926) (lf 12416639145) (lf 12416639145)) (lf 6376005711) (lf 13429788193594314162220))) (node (node (node (lf 40134926082057) (lf 2056439) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339370061863) (lf 3178861) (lf 31339370061863) (lf 31339370061863)) (lf 69823350956079) (lf 119311441666201)) (node (node (lf 10268876947) (lf 17114816751) (lf 10268876947) (lf 10268876947)) (node (lf 12684992683) (lf 786437) (lf 12684992683) (lf 12684992683)) (lf 1459208065340948484) (lf 140202699612375)) (node (node (lf 50031738740763) (lf 3162391) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685041829) (lf 1187936) (lf 12685041829) (lf 12685041829)) (lf 8560262142083443769480) (lf 15638257833)) (node (node (lf 53330676293663) (lf 3277119) (lf 53330676293663) (lf 53330676293663)) (node (lf 136902151184553) (lf 117660629778496) (lf 136902151184553) (lf 136902151184553)) (lf 16040714439) (lf 16980484269))) (node (node (node (lf 1417361) (lf 9372063017957162926262) (lf 1417361) (lf 1417361)) (node (lf 128105521160359) (lf 3342709) (lf 128105521160359) (lf 128105521160359)) (lf 106115691372703) (lf 122610379350219)) (node (node (lf 47832446984211) (lf 17114833145) (lf 47832446984211) (lf 47832446984211)) (node (lf 4228243495) (lf 1187975) (lf 4228243495) (lf 4228243495)) (lf 56630151028807) (lf 12986944728738600452128)) (node (node (lf 981886983952629915) (lf 3359007) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1396149973103861798) (lf 105563317338136) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 120410416439491) (lf 136904835670185)) (node (node (lf 2885984291) (lf 3227975) (lf 2885984291) (lf 2885984291)) (node (lf 138001528627387) (lf 138551887888456) (lf 138001528627387) (lf 138001528627387)) (lf 941365585509941392) (lf 69826438324271)))) (node (node (node (node (lf 1335429) (lf 140203773452463) (lf 1335429) (lf 1335429)) (node (lf 1384613) (lf 3424599) (lf 1384613) (lf 1384613)) (node (lf 68723839311917) (lf 16643981408) (lf 68723839311917) (lf 68723839311917)) (lf 1540282755446259734)) (node (node (lf 1695919) (lf 17114816731) (lf 1695919) (lf 1695919)) (node (lf 129204361732267) (lf 3408255) (lf 129204361732267) (lf 129204361732267)) (lf 35738356162593) (lf 68725987057693)) (node (node (lf 18143619768329) (lf 3252619) (lf 18143619768329) (lf 18143619768329)) (node (lf 62125695672361) (lf 15436144742) (lf 62125695672361) (lf 62125695672361)) (lf 8486430125394151096454) (lf 1612349146650951718)) (node (node (lf 14832345237) (lf 3424553) (lf 14832345237) (lf 14832345237)) (node (lf 1515577) (lf 131952670539816) (lf 1515577) (lf 1515577)) (lf 14832738507) (lf 1126029664986939562))) (node (node (node (lf 1351813) (lf 13577312605488242360368) (lf 1351813) (lf 1351813)) (node (lf 127005338443943) (lf 3514795) (lf 127005338443943) (lf 127005338443943)) (node (lf 16980123837) (lf 139654620758136) (lf 16980123837) (lf 16980123837)) (lf 53332287348761)) (node (node (lf 10134659219) (lf 16980484317) (lf 10134659219) (lf 10134659219)) (node (lf 4094009387) (lf 12214255621) (lf 4094009387) (lf 4094009387)) (lf 12953460897) (lf 53332690001951)) (node (node (lf 88520954912905) (lf 3326221) (lf 88520954912905) (lf 88520954912905)) (node (lf 8855301943827363070096) (lf 12215001142) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 119311039013063) (lf 62129454243913)) (node (node (lf 12819112095) (lf 3359031) (lf 12819112095) (lf 12819112095)) (node (lf 106115288719513) (lf 105565599039546) (lf 106115288719513) (lf 106115288719513)) (lf 7449731147) (lf 132507057873069))) (node (node (node (lf 7379382255801213173892) (lf 1024121) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57728185999399) (lf 3285391) (lf 57728185999399) (lf 57728185999399)) (lf 69823216705591) (lf 16711884953)) (node (node (lf 10537345173) (lf 17114783967) (lf 10537345173) (lf 10537345173)) (node (lf 15906250925) (lf 15704342533) (lf 15906250925) (lf 15906250925)) (lf 13758931139) (lf 140202699579599)) (node (node (lf 87421711769747) (lf 3326231) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416491669) (lf 15704662122) (lf 12416491669) (lf 12416491669)) (lf 50033081278531) (lf 136904835915977)) (node (node (lf 53330676293657) (lf 3408193) (lf 53330676293657) (lf 53330676293657)) (node (lf 1531963) (lf 128655746220096) (lf 1531963) (lf 1531963)) (lf 53331750412365) (lf 69826572574827))) (node (node (node (lf 1679533) (lf 1693419987324829752) (lf 1679533) (lf 1679533)) (node (lf 6789194545579406164104) (lf 3424633) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 105015911309487) (lf 121510733373595)) (node (node (lf 87421443301523) (lf 17114800321) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879702699) (lf 11275395112) (lf 11879702699) (lf 11879702699)) (lf 56630687948871) (lf 15906709669)) (node (node (lf 1946378261) (lf 3211553) (lf 1946378261) (lf 1946378261)) (node (lf 1396149973036613654) (lf 10201333784) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 981897982156300482) (lf 61030211084331)) (node (node (lf 11476967587) (lf 3408201) (lf 11476967587) (lf 11476967587)) (node (lf 105015911211163) (lf 126458199326806) (lf 105015911211163) (lf 105015911211163)) (lf 14832836805) (lf 110621361574202983892762670)))) (node (node (node (node (lf 1597575) (lf 9372022478413690945710) (lf 1597575) (lf 1597575)) (node (lf 30239321546787) (lf 3359067) (lf 30239321546787) (lf 30239321546787)) (node (lf 11658900736126696652828) (lf 131956831289446) (lf 11658900736126696652828) (lf 11658900736126696652828)) (lf 135804250415303)) (node (node (lf 270353) (lf 16846119099) (lf 270353) (lf 270353)) (node (lf 102816082649251) (lf 3539327) (lf 102816082649251) (lf 102816082649251)) (lf 11806208975238779568160) (lf 139103053766861)) (node (node (lf 48929945346057) (lf 3416479) (lf 48929945346057) (lf 48929945346057)) (node (lf 91882494582086001678942224) (lf 16107233392) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1646665) (lf 135805324288199)) (node (node (lf 2214846491) (lf 3162411) (lf 2214846491) (lf 2214846491)) (node (lf 31339772715033) (lf 102266795671606) (lf 31339772715033) (lf 31339772715033)) (lf 15906513101) (lf 62129722712141))) (node (node (node (lf 188423) (lf 132507192074417) (lf 188423) (lf 188423)) (node (lf 127005875298467) (lf 3424615) (lf 127005875298467) (lf 127005875298467)) (lf 1564735) (lf 66526963769417)) (node (node (lf 12013723795) (lf 2089087) (lf 12013723795) (lf 12013723795)) (node (lf 7315267629) (lf 12885426181) (lf 7315267629) (lf 7315267629)) (lf 5033730115) (lf 69825364451415)) (node (node (lf 7969714099905612644488) (lf 3260687) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1466515) (lf 12886089792) (lf 1466515) (lf 1466515)) (lf 128107668906181) (lf 57731273269289)) (node (node (lf 14966579355) (lf 3506487) (lf 14966579355) (lf 14966579355)) (node (lf 136901614297241) (lf 12483035194) (lf 136901614297241) (lf 136901614297241)) (lf 100949364644900102929465414) (lf 139104127639757))) (node (node (node (lf 630801) (lf 16712130775) (lf 630801) (lf 630801)) (node (lf 89464347790445215167578120) (lf 3408241) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 69823216672799) (lf 52233044189259)) (node (node (lf 1237015) (lf 17114587327) (lf 1237015) (lf 1237015)) (node (lf 8707709976289488486564) (lf 16643981317) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13758963909) (lf 1144036915530088606)) (node (node (lf 120407060603027) (lf 3473689) (lf 120407060603027) (lf 120407060603027)) (node (lf 101167016476820) (lf 16644186232) (lf 101167016476820) (lf 101167016476820)) (lf 12175328513094859710530) (lf 16175145161)) (node (node (lf 106113677910169) (lf 3522881) (lf 106113677910169) (lf 106113677910169)) (node (lf 34638576050203) (lf 139650862661696) (lf 34638576050203) (lf 34638576050203)) (lf 53331750395977) (lf 62129856897103))) (node (node (node (lf 647185) (lf 136905775456473) (lf 647185) (lf 647185)) (node (lf 8560118009301034123400) (lf 3539321) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200551866527) (lf 1126021967399051466)) (node (node (lf 118208171548823) (lf 16980517057) (lf 118208171548823) (lf 118208171548823)) (node (lf 11745452199) (lf 12483354682) (lf 11745452199) (lf 11745452199)) (lf 98531217821735768159698950) (lf 15839592612)) (node (node (lf 6241394717) (lf 3522851) (lf 6241394717) (lf 6241394717)) (node (lf 101717107859607) (lf 136349643374616) (lf 101717107859607) (lf 101717107859607)) (lf 1679437) (lf 1630363545496281130)) (node (node (lf 12013887651) (lf 3539273) (lf 12013887651) (lf 12013887651)) (node (lf 7010609527555859234970) (lf 138552827412566) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 14765719748) (lf 132507192090799)))) (node (node (node (node (lf 873787397950718084) (lf 62129856913489) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628540153895) (lf 3539291) (lf 56628540153895) (lf 56628540153895)) (node (lf 139101174472891) (lf 131957099724906) (lf 139101174472891) (lf 139101174472891)) (lf 1108007568621101254)) (node (node (lf 1319057) (lf 8389500989) (lf 1319057) (lf 1319057)) (node (lf 837765199746654370) (lf 139269) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691421881) (lf 1135028616763637916)) (node (node (lf 84628054252200188107210772) (lf 3547567) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 132504104607919) (lf 16912539772) (lf 132504104607919) (lf 132504104607919)) (lf 99135754527527676485877828) (lf 1108016365787996358)) (node (node (lf 2080595991) (lf 3326251) (lf 2080595991) (lf 2080595991)) (node (lf 66524816023593) (lf 119858981978166) (lf 66524816023593) (lf 66524816023593)) (lf 8707854109071898132676) (lf 68727060930637))) (node (node (node (lf 1237127) (lf 16175145137) (lf 1237127) (lf 1237127)) (node (lf 8486322021408760414342) (lf 3359083) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 69823350956091) (lf 14564384969)) (node (node (lf 15944596496403) (lf 210015244501054) (lf 15944596496403) (lf 15944596496403)) (node (lf 90673421238059478307651620) (lf 14362001413) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 13624713411) (lf 69825364418639)) (node (node (lf 7969822190145161560200) (lf 3178773) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12550824099) (lf 14362484822) (lf 12550824099) (lf 12550824099)) (lf 8560262142083443769540) (lf 66527500509225)) (node (node (lf 8191210140627843104918) (lf 3440955) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12416524441) (lf 136351925076026) (lf 12416524441) (lf 12416524441)) (lf 13893198023) (lf 16175177901))) (node (node (node (lf 368669) (lf 17114783927) (lf 368669) (lf 368669)) (node (lf 97318121824421) (lf 3506545) (lf 97318121824421) (lf 97318121824421)) (lf 106115691405487) (lf 1558297154291458122)) (node (node (lf 30238650343447) (lf 140204310388927) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228259887) (lf 17046683653) (lf 4228259887) (lf 4228259887)) (lf 43435608825923) (lf 53332689952801)) (node (node (lf 120409073901723) (lf 3195163) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638441930775) (lf 17046839422) (lf 34638441930775) (lf 34638441930775)) (lf 129206509478091) (lf 15638012073)) (node (node (lf 864779649745617040) (lf 3195205) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1414163272302936090) (lf 126457259802696) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 101553310987325458780586000) (lf 69826438324327))) (node (node (node (lf 1302673) (lf 16712016057) (lf 1302673) (lf 1302673)) (node (lf 58826892337187) (lf 3391869) (lf 58826892337187) (lf 58826892337187)) (lf 9371810785588751548590) (lf 1126021967331803290)) (node (node (lf 118209782145171) (lf 139654890127552) (lf 118209782145171) (lf 118209782145171)) (node (lf 16040452263) (lf 13422878792) (lf 16040452263) (lf 16040452263)) (lf 118211393167559) (lf 1892455)) (node (node (lf 10805813403) (lf 3309861) (lf 10805813403) (lf 10805813403)) (node (lf 105015642742935) (lf 102265856147496) (lf 105015642742935) (lf 105015642742935)) (lf 5436448837) (lf 131407546245323)) (node (node (lf 1315075282931302404) (lf 3342667) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 9224218816401005428890) (lf 128657491050586) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 120960776175764) (lf 140203907735759))))) (node (node (node (node (node (lf 548869) (lf 140203773485263) (lf 548869) (lf 548869)) (node (lf 1351843) (lf 3342673) (lf 1351843) (lf 1351843)) (node (lf 68723839311931) (lf 15435874400) (lf 68723839311931) (lf 68723839311931)) (lf 1540282755513507862)) (node (node (lf 1695879) (lf 16980599003) (lf 1695879) (lf 1695879)) (node (lf 10994736874783114616866) (lf 3539325) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1581121) (lf 68725718605901)) (node (node (lf 7896026205551489900678) (lf 3195139) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 62125695688745) (lf 786439) (lf 62125695688745) (lf 62125695688745)) (lf 127008023044291) (lf 1612349146718330918)) (node (node (lf 12684894365) (lf 3309863) (lf 12684894365) (lf 12684894365)) (node (lf 9076626847213796245654) (lf 11275075624) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7315628109) (lf 1126030764565946570))) (node (node (node (lf 565253) (lf 13577312605488510992464) (lf 565253) (lf 565253)) (node (lf 100616656707747) (lf 3440993) (lf 100616656707747) (lf 100616656707747)) (node (lf 139100906021021) (lf 138554572243056) (lf 139100906021021) (lf 139100906021021)) (lf 1777753)) (node (node (lf 1812111379) (lf 16980599005) (lf 1812111379) (lf 1812111379)) (node (lf 1417261) (lf 10201636888) (lf 1417261) (lf 1417261)) (lf 12953559225) (lf 53332690034719)) (node (node (lf 101715094462613) (lf 3244301) (lf 101715094462613) (lf 101715094462613)) (node (lf 7084346957107568115856) (lf 11274616849) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 114912455614661) (lf 1108016365720617126)) (node (node (lf 86441664369572614550798358) (lf 3211569) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12416639129) (lf 136351656640566) (lf 12416639129) (lf 12416639129)) (lf 7449747535) (lf 16175177963))) (node (node (node (lf 79790579942186610048679940) (lf 2023603) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663433) (lf 3244397) (lf 26940786663433) (lf 26940786663433)) (lf 69823350956063) (lf 136903762043033)) (node (node (lf 10537312403) (lf 17114816735) (lf 10537312403) (lf 10537312403)) (node (lf 15906218155) (lf 1089632) (lf 15906218155) (lf 15906218155)) (lf 112713432342723) (lf 122610245099679)) (node (node (lf 50031738707987) (lf 3211543) (lf 50031738707987) (lf 50031738707987)) (node (lf 12685041813) (lf 15435874321) (lf 12685041813) (lf 12685041813)) (lf 8560262142083443753096) (lf 136905372803303)) (node (node (lf 35736342732825) (lf 3309887) (lf 35736342732825) (lf 35736342732825)) (node (lf 136902151184537) (lf 119859653066816) (lf 136902151184537) (lf 136902151184537)) (lf 16040845519) (lf 9298240007368015970476))) (node (node (node (lf 1679505) (lf 2039929) (lf 1679505) (lf 1679505)) (node (lf 128104447402121) (lf 3252619) (lf 128104447402121) (lf 128104447402121)) (lf 140200686117047) (lf 138003676373211)) (node (node (lf 47832447049751) (lf 17114833137) (lf 47832447049751) (lf 47832447049751)) (node (lf 7449468967) (lf 10200743943) (lf 7449468967) (lf 7449468967)) (lf 56630687899719) (lf 12986944728738332016672)) (node (node (lf 981886983818403986) (lf 3440927) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1396149973103861782) (lf 109961363914776) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 129206509461699) (lf 9150666052579047833768)) (node (node (lf 2886000675) (lf 3260743) (lf 2886000675) (lf 2886000675)) (node (lf 103916399583387) (lf 139651399532616) (lf 103916399583387) (lf 103916399583387)) (lf 1080978823360118928) (lf 69826438291535)))) (node (node (node (node (lf 1597573) (lf 8855513644349823500462) (lf 1597573) (lf 1597573)) (node (lf 1417381) (lf 3473751) (lf 1417381) (lf 1417381)) (node (lf 68723839311901) (lf 16912449632) (lf 68723839311901) (lf 68723839311901)) (lf 122610110881991)) (node (node (lf 927837191354318982) (lf 17114816699) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102815948431523) (lf 3441023) (lf 102815948431523) (lf 102815948431523)) (lf 35738221944865) (lf 14832853197)) (node (node (lf 31338296188951) (lf 3285391) (lf 31338296188951) (lf 31338296188951)) (node (lf 62126769446957) (lf 15704342535) (lf 62126769446957) (lf 62126769446957)) (lf 8486466154191170060422) (lf 135805726957799)) (node (node (lf 14832607389) (lf 3457321) (lf 14832607389) (lf 14832607389)) (node (lf 35737953558569) (lf 136350717116456) (lf 35737953558569) (lf 35737953558569)) (lf 15906480331) (lf 1126030764498567338))) (node (node (node (lf 1613957) (lf 13577312604388730732592) (lf 1613957) (lf 1613957)) (node (lf 127005875314855) (lf 3539297) (lf 127005875314855) (lf 127005875314855)) (node (lf 16980091053) (lf 139654889193596) (lf 16980091053) (lf 16980091053)) (lf 66526426882121)) (node (node (lf 10403094675) (lf 16980484285) (lf 10403094675) (lf 10403094675)) (node (lf 7315234859) (lf 12214902838) (lf 7315234859) (lf 7315234859)) (lf 7121298999747529801888) (lf 69825498701903)) (node (node (lf 101715094446217) (lf 3162383) (lf 101715094446217) (lf 101715094446217)) (node (lf 1499315) (lf 12482723857) (lf 1499315) (lf 1499315)) (lf 128107132035271) (lf 62129454243881)) (node (node (lf 14966595743) (lf 3408183) (lf 14966595743) (lf 14966595743)) (node (lf 136902151184567) (lf 109963645616186) (lf 136902151184567) (lf 136902151184567)) (lf 6375989319) (lf 16980484331))) (node (node (node (lf 7379454313395251101828) (lf 24965513336) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57727112241161) (lf 3309935) (lf 57727112241161) (lf 57727112241161)) (lf 69823216705583) (lf 136903761928345)) (node (node (lf 10537345173) (lf 17114783935) (lf 10537345173) (lf 10537345173)) (node (lf 12684992677) (lf 15704563818) (lf 12684992677) (lf 12684992677)) (lf 13758931139) (lf 140202699579551)) (node (node (lf 102815008792731) (lf 3375385) (lf 102815008792731) (lf 102815008792731)) (node (lf 12684927125) (lf 16107044881) (lf 12684927125) (lf 12684927125)) (lf 58829979639883) (lf 136904835915945)) (node (node (lf 87045020344130017658339344) (lf 3440961) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 34638710399019) (lf 131954281152576) (lf 34638710399019) (lf 34638710399019)) (lf 53331750412361) (lf 62129856929871))) (node (node (node (lf 918828892453732484) (lf 16712130793) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123428) (lf 3449251) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 105015911309471) (lf 138003542139035)) (node (node (lf 100615582834835) (lf 17114734785) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879702695) (lf 12214255623) (lf 11879702695) (lf 11879702695)) (lf 98530627489893313900199942) (lf 15637979301)) (node (node (lf 4093878299) (lf 3277089) (lf 4093878299) (lf 4093878299)) (node (lf 105015777091751) (lf 126454038577176) (lf 105015777091751) (lf 105015777091751)) (lf 1053955576194228418) (lf 59930564976683)) (node (node (lf 12013838499) (lf 3424585) (lf 12013838499) (lf 12013838499)) (node (lf 138001528610987) (lf 128657222615126) (lf 138001528610987) (lf 138001528610987)) (lf 14832836757) (lf 132507192090855)))) (node (node (node (node (lf 1335443) (lf 1974385) (lf 1335443) (lf 1335443)) (node (lf 56627600613411) (lf 3391835) (lf 56627600613411) (lf 56627600613411)) (node (lf 12953559227) (lf 136354877866086) (lf 12953559227) (lf 12953559227)) (lf 119311441649815)) (node (node (lf 401425) (lf 9372081034554964132026) (lf 401425) (lf 401425)) (node (lf 129204361715875) (lf 57349) (lf 129204361715875) (lf 129204361715875)) (lf 11806208975238779502624) (lf 139103053766813)) (node (node (lf 48932092846103) (lf 3449251) (lf 48932092846103) (lf 48932092846103)) (node (lf 91882494649641645491191824) (lf 16643981319) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 48933703852103) (lf 135805324288167)) (node (node (lf 2214846487) (lf 3195179) (lf 2214846487) (lf 2214846487)) (node (lf 66524279136297) (lf 105565330604086) (lf 66524279136297) (lf 66524279136297)) (lf 14832738501) (lf 62129722712109))) (node (node (node (lf 319495) (lf 16175177961) (lf 319495) (lf 319495)) (node (lf 127005875364007) (lf 3457383) (lf 127005875364007) (lf 127005875364007)) (lf 35738356244535) (lf 53332287234073)) (node (node (lf 12013756563) (lf 69826438225983) (lf 12013756563) (lf 12013756563)) (node (lf 4094009381) (lf 12885991488) (lf 4094009381) (lf 4094009381)) (lf 5033746499) (lf 52232909938719)) (node (node (lf 7969822190145161576596) (lf 3293455) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12550856883) (lf 13422362641) (lf 12550856883) (lf 12550856883)) (lf 119310502109321) (lf 66528037642313)) (node (node (lf 12819095703) (lf 3522871) (lf 12819095703) (lf 12819095703)) (node (lf 12953526441) (lf 126456320278586) (lf 12953526441) (lf 12953526441)) (lf 14027448523) (lf 139104127639725))) (node (node (node (lf 237573) (lf 16712130743) (lf 237573) (lf 237573)) (node (lf 89464347826474012186542088) (lf 3441009) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 96111964126363120197550110) (lf 52233044189211)) (node (node (lf 17044108140563) (lf 140204578824383) (lf 17044108140563) (lf 17044108140563)) (node (lf 1433647) (lf 16644087928) (lf 1433647) (lf 1433647)) (lf 1646789) (lf 1144036915530023070)) (node (node (lf 120409073885339) (lf 3490073) (lf 120409073885339) (lf 120409073885339)) (node (lf 103366039732372) (lf 16912449553) (lf 103366039732372) (lf 103366039732372)) (lf 12175328519691929477186) (lf 16175145129)) (node (node (lf 106113677893785) (lf 3547567) (lf 106113677893785) (lf 106113677893785)) (node (lf 1414164371881812010) (lf 117661166649416) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 62127843418185) (lf 62129856897071))) (node (node (node (lf 385055) (lf 136905775456441) (lf 385055) (lf 385055)) (node (lf 8560118009301034107016) (lf 3187075) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200551833775) (lf 999920078253801626)) (node (node (lf 118209782161559) (lf 16712081601) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819226795) (lf 12885426183) (lf 12819226795) (lf 12819226795)) (lf 113812943986883) (lf 15570862244)) (node (node (lf 6241361941) (lf 3178789) (lf 6241361941) (lf 6241361941)) (node (lf 135802102669463) (lf 138548666662936) (lf 135802102669463) (lf 135802102669463)) (lf 5436448843) (lf 1630362445917274154)) (node (node (lf 801734203301724323) (lf 3162443) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 9224227824150620029098) (lf 139652339056726) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 14765719700) (lf 140203907735783)))) (node (node (node (node (lf 1089541) (lf 62129856913457) (lf 1089541) (lf 1089541)) (node (lf 56628540137507) (lf 3318163) (lf 56628540137507) (lf 56628540137507)) (node (lf 12685107373) (lf 136355146301546) (lf 12685107373) (lf 12685107373)) (lf 999917878962077846)) (node (node (lf 1450129) (lf 8389369917) (lf 1450129) (lf 1450129)) (node (lf 1053937981860438178) (lf 1187845) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12953575613) (lf 1826911)) (node (node (lf 84628054252196339615170568) (lf 3383707) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106114751766697) (lf 17046683655) (lf 106114751766697) (lf 106114751766697)) (lf 99135164195684672269221896) (lf 1108016365787996326)) (node (node (lf 4228112411) (lf 3440941) (lf 4228112411) (lf 4228112411)) (node (lf 66524816023577) (lf 12214599734) (lf 66524816023577) (lf 66524816023577)) (lf 1695823) (lf 68727060930605))) (node (node (node (lf 1368199) (lf 132506789224625) (lf 1368199) (lf 1368199)) (node (lf 8486322024707362447494) (lf 3391851) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 35738356211759) (lf 16711885015)) (node (node (lf 1243008891726479364) (lf 1720444884026638398) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 97318390292645) (lf 14362386518) (lf 97318390292645) (lf 97318390292645)) (lf 13624729795) (lf 69825364418591)) (node (node (lf 1269787) (lf 3195157) (lf 1269787) (lf 1269787)) (node (lf 12550824083) (lf 14630469649) (lf 12550824083) (lf 12550824083)) (lf 7969930299079227113608) (lf 16175145191)) (node (node (lf 1318945) (lf 3522875) (lf 1318945) (lf 1318945)) (node (lf 16711622825) (lf 138550948364346) (lf 16711622825) (lf 16711622825)) (lf 14966972619) (lf 139104396091597))) (node (node (node (lf 630813) (lf 16577781975) (lf 630813) (lf 630813)) (node (lf 101716168335525) (lf 3539313) (lf 101716168335525) (lf 101716168335525)) (lf 106115691405471) (lf 1558297154291458074)) (node (node (lf 47830836387863) (lf 140204310257855) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449485359) (lf 17046741118) (lf 7449485359) (lf 7449485359)) (lf 47833655337027) (lf 53332555800657)) (node (node (lf 120409073868947) (lf 3244315) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339772698647) (lf 92369177608216) (lf 31339772698647) (lf 31339772698647)) (lf 120410282221763) (lf 136905372803273)) (node (node (lf 864779649611399312) (lf 3260741) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1414164371814563866) (lf 128656283091016) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 101553901283135817486237712) (lf 61030076833871))) (node (node (node (lf 1433745) (lf 16711884985) (lf 1433745) (lf 1433745)) (node (lf 58827831877675) (lf 3416479) (lf 58827831877675) (lf 58827831877675)) (lf 9371810785588751548574) (lf 1810525)) (node (node (lf 118209782210711) (lf 139654621692096) (lf 118209782210711) (lf 118209782210711)) (node (lf 16040583343) (lf 14362001415) (lf 16040583343) (lf 16040583343)) (lf 127007486189767) (lf 61029942616135)) (node (node (lf 10537361557) (lf 3162407) (lf 10537361557) (lf 10537361557)) (node (lf 135802505322663) (lf 105564391079976) (lf 135802505322663) (lf 135802505322663)) (lf 6241787981) (lf 131407546245291)) (node (node (lf 11342749859) (lf 3359055) (lf 11342749859) (lf 11342749859)) (node (lf 9224227823600260169882) (lf 131956025983066) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1761367) (lf 140203907735727))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 140203773485231) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11611218085) (lf 3359063) (lf 11611218085) (lf 11611218085)) (node (lf 68723570860077) (lf 15704342624) (lf 68723570860077) (lf 68723570860077)) (lf 1540279456911376406)) (node (node (lf 1433759) (lf 16980598971) (lf 1433759) (lf 1433759)) (node (lf 96218878664867) (lf 3359103) (lf 96218878664867) (lf 96218878664867)) (lf 35738356260921) (lf 68725718605853)) (node (node (lf 7896026205551422750854) (lf 3219847) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 62126769446959) (lf 1106016) (lf 62126769446959) (lf 62126769446959)) (lf 127008023109831) (lf 1612345848116068390)) (node (node (lf 14832378013) (lf 3375401) (lf 14832378013) (lf 14832378013)) (node (lf 9076653869361651826838) (lf 126455112319016) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14027432139) (lf 1126030764565946538))) (node (node (node (lf 1122437) (lf 13577312605488510992432) (lf 1122437) (lf 1122437)) (node (lf 127004935774371) (lf 3473761) (lf 127004935774371) (lf 127004935774371)) (node (lf 12953559213) (lf 139654083887216) (lf 12953559213) (lf 12953559213)) (lf 53332287348809)) (node (node (lf 1812127763) (lf 16980598973) (lf 1812127763) (lf 1812127763)) (node (lf 3288703019) (lf 11274616837) (lf 3288703019) (lf 3288703019)) (lf 12953559217) (lf 53332690001999)) (node (node (lf 119307280507017) (lf 3260685) (lf 119307280507017) (lf 119307280507017)) (node (lf 8855234388183685070992) (lf 11275477032) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 119310502125765) (lf 1908841)) (node (node (lf 10805829787) (lf 3260721) (lf 10805829787) (lf 10805829787)) (node (lf 16711622839) (lf 138550679928886) (lf 16711622839) (lf 16711622839)) (lf 5302214727) (lf 139104396091627))) (node (node (node (lf 110512261243017) (lf 2056371) (lf 110512261243017) (lf 110512261243017)) (node (lf 57727649128487) (lf 3309933) (lf 57727649128487) (lf 57727649128487)) (lf 34638576148527) (lf 16711885001)) (node (node (lf 10537312403) (lf 17114816703) (lf 10537312403) (lf 10537312403)) (node (lf 11879686309) (lf 15435874309) (lf 11879686309) (lf 11879686309)) (lf 13490495683) (lf 140202699612367)) (node (node (lf 10404224882845128286226) (lf 3227927) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12013838485) (lf 15436226662) (lf 12013838485) (lf 12013838485)) (lf 1663051) (lf 132506789404873)) (node (node (lf 53328528777241) (lf 3350935) (lf 53328528777241) (lf 53328528777241)) (node (lf 136901614182553) (lf 12885688384) (lf 136901614182553) (lf 136901614182553)) (lf 8781650092566125297862) (lf 1957999))) (node (node (node (lf 1417373) (lf 8121032793) (lf 1417373) (lf 1417373)) (node (lf 128104447385737) (lf 3375481) (lf 128104447385737) (lf 128104447385737)) (lf 140200686117039) (lf 122610379350171)) (node (node (lf 84022336846697872777953286) (lf 17114833089) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7449600047) (lf 10201653272) (lf 7449600047) (lf 7449600047)) (lf 56630151012419) (lf 12986944727638820388896)) (node (node (lf 1286173) (lf 3522847) (lf 1286173) (lf 1286173)) (node (lf 1396146674501730326) (lf 117657945423896) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 129207314800843) (lf 1925227)) (node (node (lf 1306066984232058915) (lf 3342663) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 105015911276715) (lf 119861129461846) (lf 105015911276715) (lf 105015911276715)) (lf 1080978823360086160) (lf 69826438291503)))) (node (node (node (node (lf 1204359) (lf 9372026984762365821102) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 3490135) (lf 1368103) (lf 1368103)) (node (lf 11658630518499585654812) (lf 17046683744) (lf 11658630518499585654812) (lf 11658630518499585654812)) (lf 135804653084887)) (node (node (lf 1187857) (lf 16846250203) (lf 1187857) (lf 1187857)) (node (lf 129204227498147) (lf 3473791) (lf 129204227498147) (lf 129204227498147)) (lf 35737953509409) (lf 16980353243)) (node (node (lf 48930482233367) (lf 3326211) (lf 48930482233367) (lf 48930482233367)) (node (lf 62126769446953) (lf 15704580202) (lf 62126769446953) (lf 62126769446953)) (lf 8486466157489772093574) (lf 131407277777095)) (node (node (lf 8117414157133615939732) (lf 3506473) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35737953558553) (lf 138549740404776) (lf 35737953558553) (lf 35737953558553)) (lf 14027432133) (lf 1941613))) (node (node (node (lf 1105927) (lf 16175194349) (lf 1105927) (lf 1105927)) (node (lf 100617059360931) (lf 3359079) (lf 100617059360931) (lf 100617059360931)) (lf 16980091037) (lf 48934106505241)) (node (node (lf 12013707411) (lf 16980353213) (lf 12013707411) (lf 12013707411)) (node (lf 3288703013) (lf 12482723845) (lf 3288703013) (lf 3288703013)) (lf 1597507) (lf 69825498701855)) (node (node (lf 119309428007061) (lf 3211535) (lf 119309428007061) (lf 119309428007061)) (node (lf 1532083) (lf 12483436602) (lf 1532083) (lf 1532083)) (lf 128107668906183) (lf 66527500755017)) (node (node (lf 10671579287) (lf 3424567) (lf 10671579287) (lf 10671579287)) (node (lf 101717107875993) (lf 117660227125306) (lf 101717107875993) (lf 101717107875993)) (lf 7449731143) (lf 15906726093))) (node (node (node (lf 237585) (lf 17114800375) (lf 237585) (lf 237585)) (node (lf 89462576903014139050622984) (lf 3342703) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 69823216705567) (lf 1117012018962432152)) (node (node (lf 1253525) (lf 17114718431) (lf 1253525) (lf 1253525)) (node (lf 15906218149) (lf 16107044869) (lf 15906218149) (lf 15906218149)) (lf 1614019) (lf 1144036915530088654)) (node (node (lf 120407194837147) (lf 3408153) (lf 120407194837147) (lf 120407194837147)) (node (lf 103366442500260) (lf 16107315312) (lf 103366442500260) (lf 103366442500260)) (lf 58829979607107) (lf 128108608430249)) (node (node (lf 87046200935750735069642768) (lf 3473729) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 34638710399003) (lf 136352327729216) (lf 34638710399003) (lf 34638710399003)) (lf 62127843434569) (lf 62129856929839))) (node (node (node (lf 253969) (lf 16712130777) (lf 253969) (lf 253969)) (node (lf 8560081976655523119240) (lf 3473785) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200551866551) (lf 122610245001371)) (node (node (lf 118207768879251) (lf 16980582641) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819243183) (lf 12214919222) (lf 12819243183) (lf 12819243183)) (lf 98531217785703672605851654) (lf 15906414757)) (node (node (lf 6241361947) (lf 3359011) (lf 6241361947) (lf 6241361947)) (node (lf 105015777091735) (lf 128653061865496) (lf 105015777091735) (lf 105015777091735)) (lf 1053962173398221003) (lf 61030076604459)) (node (node (lf 11476983971) (lf 3457353) (lf 11476983971) (lf 11476983971)) (node (lf 138001528610971) (lf 131955757547606) (lf 138001528610971) (lf 138001528610971)) (lf 14564237461) (lf 140203907735787)))) (node (node (node (node (lf 1597587) (lf 62129856946257) (lf 1597587) (lf 1597587)) (node (lf 30239724216359) (lf 3440987) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115557187757) (lf 138553901154406) (lf 106115557187757) (lf 106115557187757)) (lf 135804653068487)) (node (node (lf 663569) (lf 2072701) (lf 663569) (lf 663569)) (node (lf 129205167055019) (lf 1105925) (lf 129205167055019) (lf 129205167055019)) (lf 11806208975238511067168) (lf 16980353229)) (node (node (lf 84626873552489231146975240) (lf 3482023) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 132503030849709) (lf 16644104312) (lf 132503030849709) (lf 132503030849709)) (lf 57729796874311) (lf 128108608413863)) (node (node (lf 4228128799) (lf 3260715) (lf 4228128799) (lf 4228128799)) (node (lf 66524279136281) (lf 109963377180726) (lf 66524279136281) (lf 66524279136281)) (lf 15906480325) (lf 68726792478797))) (node (node (node (lf 581639) (lf 16175177905) (lf 581639) (lf 581639)) (node (lf 6715398561535624495238) (lf 3506535) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 35738356244527) (lf 66526963769369)) (node (node (lf 801725406134829203) (lf 210015244632158) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 7315234853) (lf 13422362629) (lf 7315234853) (lf 7315234853)) (lf 1450199766641705027) (lf 69825364451407)) (node (node (lf 7969822186296669536392) (lf 3326223) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12282388643) (lf 13422960712) (lf 12282388643) (lf 12282388643)) (lf 128106595131529) (lf 66528037642281)) (node (node (lf 14966579351) (lf 3359035) (lf 14966579351) (lf 14966579351)) (node (lf 12953526425) (lf 128655343566906) (lf 12953526425) (lf 12953526425)) (lf 14027448519) (lf 16980517101))) (node (node (node (lf 368645) (lf 17114783975) (lf 368645) (lf 368645)) (node (lf 89464347826477860678582280) (lf 3457393) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 96114251527134608588390430) (lf 51133398212635)) (node (node (lf 30238247673875) (lf 140204578693311) (lf 30238247673875) (lf 30238247673875)) (node (lf 3288719403) (lf 16912449541) (lf 3288719403) (lf 3288719403)) (lf 1679557) (lf 1144036915261587614)) (node (node (lf 102815008776339) (lf 3522841) (lf 102815008776339) (lf 102815008776339)) (node (lf 103366442385556) (lf 16912621692) (lf 103366442385556) (lf 103366442385556)) (lf 113813212455107) (lf 16712016073)) (node (node (lf 725166411895472272) (lf 3424579) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1414164371881811994) (lf 119860189937736) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 62128917192781) (lf 69826572574799))) (node (node (node (lf 647215) (lf 136905775325369) (lf 647215) (lf 647215)) (node (lf 1400875) (lf 3219847) (lf 1400875) (lf 1400875)) (lf 140200551833759) (lf 1126021967399051418)) (node (node (lf 100615985488019) (lf 139654890193136) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040452267) (lf 12886007872) (lf 16040452267) (lf 16040452267)) (lf 118210990497987) (lf 15839297700)) (node (node (lf 6241624093) (lf 3195173) (lf 6241624093) (lf 6241624093)) (node (lf 105015642841255) (lf 139648178307096) (lf 105015642841255) (lf 105015642841255)) (lf 5167996997) (lf 1630363545428901930)) (node (node (lf 1351717) (lf 3195211) (lf 1351717) (lf 1351717)) (node (lf 9224227824150620029082) (lf 14630518874) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 14497120404) (lf 132507192058063)))) (node (node (node (node (lf 73733) (lf 62129856716849) (lf 73733) (lf 73733)) (node (lf 56628540203047) (lf 3342687) (lf 56628540203047) (lf 56628540203047)) (node (lf 12685107357) (lf 138554169589866) (lf 12685107357) (lf 12685107357)) (lf 1108007568621101206)) (node (node (lf 1712273) (lf 68726792364093) (lf 1712273) (lf 1712273)) (node (lf 1053944579064430763) (lf 1089553) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12953575609) (lf 53332690034775)) (node (node (lf 84628054252200188107210760) (lf 3227913) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 132503030833321) (lf 17046757502) (lf 132503030833321) (lf 132503030833321)) (lf 99135754527523827993837576) (lf 1071984270166769830)) (node (node (lf 4228112407) (lf 3457325) (lf 4228112407) (lf 4228112407)) (node (lf 66524279021593) (lf 126456051843126) (lf 66524279021593) (lf 66524279021593)) (lf 5436465227) (lf 13429734148749316948012))) (node (node (node (lf 1630343) (lf 16174948529) (lf 1630343) (lf 1630343)) (node (lf 8486322024707295297670) (lf 3441003) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 35738356211743) (lf 14564384921)) (node (node (lf 86321931657363) (lf 1720444884026638398) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686315) (lf 14630469637) (lf 11879686315) (lf 11879686315)) (lf 111063963566275) (lf 105785658223678075989245982)) (node (node (lf 32437673631771) (lf 3227925) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416606373) (lf 14630920282) (lf 12416606373) (lf 12416606373)) (lf 8560226109437932765320) (lf 16712016103)) (node (node (lf 35736342749209) (lf 3178813) (lf 35736342749209) (lf 35736342749209)) (node (lf 16711622809) (lf 139650460008506) (lf 16711622809) (lf 16711622809)) (lf 16040714443) (lf 139104396091565))) (node (node (node (lf 9887797121271134814212) (lf 16577781943) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 92919941079177) (lf 3277173) (lf 92919941079177) (lf 92919941079177)) (lf 140200686117051) (lf 1558296054712582170)) (node (node (lf 47832447000599) (lf 140203773386943) (lf 47832447000599) (lf 47832447000599)) (node (lf 3154468903) (lf 1187847) (lf 3154468903) (lf 3154468903)) (lf 56629748359235) (lf 12986944728738600517712)) (node (node (lf 837756402579759250) (lf 3277083) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34638307581975) (lf 100065759117336) (lf 34638307581975) (lf 34638307581975)) (lf 129206375243971) (lf 136905372803241)) (node (node (lf 1335331) (lf 3342661) (lf 1335331) (lf 1335331)) (node (lf 105016045559979) (lf 131954818023496) (lf 105016045559979) (lf 105016045559979)) (lf 101553901350691461298487312) (lf 61030076833839))) (node (node (node (lf 1695889) (lf 1121531562716496056) (lf 1695889) (lf 1695889)) (node (lf 58827831894059) (lf 3441021) (lf 58827831894059) (lf 58827831894059)) (lf 9371810785588751483038) (lf 53332555817037)) (node (node (lf 6715326495144419672198) (lf 138555110064320) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8781505959783715651750) (lf 14362402902) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127008023060679) (lf 61029942616103)) (node (node (lf 12684861595) (lf 3211559) (lf 12684861595) (lf 12684861595)) (node (lf 7010591510958326464662) (lf 109962437656616) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7315529805) (lf 138004616011979)) (node (node (lf 11342749859) (lf 3457359) (lf 11342749859) (lf 11342749859)) (node (lf 1548349) (lf 136354072559706) (lf 1548349) (lf 1548349)) (lf 52232775721031) (lf 140203773485287))))))
set_option maxRecDepth 524288 in
private def p2477945 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x13cc12c851f1993338c4c74cc795760a0c087810d0336034c1af821b042e2b1c6638cdf15a632ec55b8abb158e217402a8a9b004a007c0028001152a339c03c892f1262241c485895b13c6051c279851f13d224744db8a8707aa12346644ce7997a27a448e8a8719722acc47588f515b62b3c3eb88b899bf034c0cd810d021e085c10d8ac71576265c55b8cdf1536009400f8005152a01e4498890b13c621ac2798a7119cb147c671c91913e1337e087810d197a27bc662c91709e329bc4354283841e034c278828304362aac662873119a93316555810f021a034c662428389e2066c16f828307a6083c087810d01a6015454d800300022a545638cdf1556088c42f897f1302260c483890b121a256c4988949029201e407486b1198a33543938737159e1c7439087c70fea136456d8601118233865058a6d15193316011801f04b2263448b8a6f1989337e563820f021e043406980591536009400f8a9501be2aec42e8cc70e4e33645698cdd99762adc39c8acf0e3a1c843e387f509b22b6c45c8a87123a27a428e8cdd00f224b44818a030bbe072c47a8ab299bb17345614cd98e4e217439d8ab7199f13fc3904cc795762b1c54d80250046007c0028a9504b2263c48c89f1132e2adc65e851f00f213cc49889a794ca278a4cbc85d199513c60cd82df05060f4c107810f021a034c02b80551536000c0008a95048e265c0a484f11556333c55d89a7198e24745038cd700f224bc4838995050a331c48e8a87065a33641c2885b15b6336e3ed88b899b30e846684cd78d6213ac30049a795560b7c1078a9b00062a54563822310be2604485893100f216743588cd5153a2a5c435832d14ce0e2448e8a871176269a667caab05be083c06980571536000c0008a950bfa21840748945128e2524483890b121a26544988983050a01e4111859d0fba333c66accc315a5334e26c8702999f2a7454b886b065a299c1c4891d150e22e44d3cadb08ee11d404644f180aa066c00082df0506265c0a4824707a6043c08680d31536009400f8005152a037c10d8abb158e21744d38ad309e201e4498890b13c621ac2798a6f122e27bc28f8ccd956e332e27f8cc18c761882278c0df1576086c563885d048e0b7c107810f021a13c4565886b14ce29bc48e8917150e27bc65e8ab709fe332c39288bb0ffe2b6a278c0df0436091c107810f021a330448189e10a9a2aec563885d000a2a544358a6714de247448b89fd150e27bc65e8ab709e213fc66588bb15b633342d98ccf19a332e45594ccf958617444768ace999b1f1c3e687230e8e2b3a665c6a11585269e55d8ac710ba0a0c1e98a9b004a007c0028a9519762adc4d380791262242c4f184f30a3e27a448e8a87197233265598cc90d3a32aa4d3c05700aa2a6c0018cbd13d2247454389a719720a145598993120625a40e886a1199132f6012801f1979269e02a8a9b004a007c65c8ab31996269c486896d03a21734350852313d224745438cc991763322665c0571536009400f83150b9e148c4f4891d150e015c54d8ab3062a1f3462e8cc991d62b6a4cbc24705be083c087810d01a6015c54d8003152a25644ad895f1206241c486892f128a25fc4cb8079050a33045558cb7145e2474663ca67198b330c4358ad299870cb442a83a7070933064d18969048e043c08680d301be086c55d8ac719862adc65c805700aa2a6c012801f03a20c542e8852313d227b448e8915150e29546604cc3934625a465d8ad310d6299c535891d122a2a1c52a8cb91983015c02a8a9b1566074418a85d10f9a209462e879115b632fe4738ad6997b147c2d085229977217427f86410c4132e60e58ac2996f000c0008a9501d2088c27587dd0e050a0e02b8055000600040a3828312be292c4cb4cb5951228ba659c8450bea17dc1a88cb1831a16540364caf89ae17bc1aa8429195b109c0364cab8c7a187a16bc2d7050532a64fa8a7513b1329e37a86f30b2e1eec0364ca18b863282652c2270e9a1c82651c851109128ee5448a3a99430bf40464c9f8b1a0b140364c9d8f92301264dc251193328bc64bca89130d325623984710119324e07280e318ad32461b18705191f26c4646ca591469322e42c84730d9a2382644c15d0ced321e06f8364990b086c1b14c8391922122640c857109131fe349806c98fb0cec19e801a98f71e1c3c682d10b1a01b263cc807100a023263bc92f18eb017c491c907124531ce3e48704920324040034c718ad21e2a637c00700be240453a892098db299c635ca89135531a6517870298cf1ed43d9806c98cb159c631c6c70ce53186197841507ed317e4228c4c98bb112c45c4c5b89fe186a62cc4f50ac612fa62bc21d043e31560038079120a29dc4974c53925e01e2628c4bb0f09313e1138720989b08b43904c4b8dee22ac2fc4c49840a0ccc1a3801b188f133c2fb4c4583fa0d4a621c0cf0bed31066228bcd172a31041ca839707162df46218b62988b31145d18c13072221ac393872f0de213545ef4c4598820e2c1c8839b073a2de45af8c438416033c1a94c4190d61c9c39487350de213545ed4c3f89d61a9c2e885b2987b1c9c394872f0e622f7c5c58c3b89aa30e610586f4986f2e5461ac39b16f130ce31285f309aa30c66188be90c662f52618c6290c5a2f62617c029015a05f40af807b00d9) (ReplayFast.packedGroup 6 0x2a5437d8cd1155603a44a18945128e25244818907121624344b4895b126227940a481d11586072c6878ab283a32aec6838adb10a62a7454b8055153632e455981d10d4633b42ce8555045202342318d0099db2a6c0028a9500f21f9c4608a8d122a28cc382870b09da1cac6854cd18046007c1b189ab123a261c6768aa719a20952676ccf319722acc1e1875919d9344631e887e9a1f0eb44298a97065a330c68082f9047207a4686c49d069d325e64b8a86903b22e440e8d0b91ea2b3a668c72d159e23d46684d098e5a23a45674d0791d6334267cc8850ced104e55d8003021e04340cd80d300aa2a6c0008a9508262aac074886112862514481890712d2256c0a4884b19fa2b5c553832d19f2212448e8881150e2b6c65c81d11a0b1a8c45d4d038d3a187a680c32d07420e0a67fccc504a933f654e801d10962b5c19683a304160d3c216842f00da135c3e086f68827008c00f8413154e33f442e8ac70e62095467d898699fb104c5538cf919f724744d5836299f3008c00f898704aa33de398873b19ab33345634a4384160d3a209ca9d003a0d8c4d5891d14ce21ac3938cb91566212c56b820b076a10ac37983570f821f0c068806c80ef1f1c38e400381a6000c06f8aab041e3354069810d021e01dc00180df08261c9c5558aa7041e33dc42f8ac70e522b3c65c8ab30646290a67bcaab154e083c67ac0d319dd104e555820f19aa104c5558aa7041e10cc19683a306fd104e5558aa7041e104c563885f19dd104e54e801d065a0e8c677820b06a6216c1a78adb031226fc5678755194d000e0018077082533ce429872719722acc1e1887f11ea1904567872b156d104e3938aa7041e042465c84131565000e55d8077154e083c069800315562184677c32d07460e12001cabb00ee2a9c107810f021a066c09e80d306be000c569875919dd33c626c862099df06f40848a9d152e007465c8ab3078633b45638cbb009609cc18c8853153a2a5c43f87210942141c30681bb011933b64298025003e21fc32088eb11ea2b0c55b8adb159e17643e885231172015c4f44ce9877a21fa001c1091972000a66ec4cf0be532f63e487a080072aec553820f1566000c42e8859158e2b6c4df8acf0eaa104a521c3b5041609b24dfc7d110d622e4141ca6700af2a24543400395662a9c10780550002000c0a3895b120e24bc2098a9b152a0a0c3a18079043e2b1a001cab3154e083c00180570825260654b801d04160d3c19983310dea132400d4413953a2a5c00e84131876012a209c20b076a09c202bcaa700ae015454d8a9505061d0c563821f00f224b44818969134626fc52181d10622016402b80551096104c3ad875519d20f5455b8acf0f4226f42ec882d12362972141c743158e1d6c55b84e3197a1d544f48acf123a1f4c634400395662aec553820f153a2a5c02b8055153600740028003152a0b7c1da828319ba01e4496892f1262240c483890b12d226544c089e303a20a14110820b19d209b4138832300962b3c28987c909da21ac675c703196a299a674c75b0eaa2adc56785d90f9221ac4158ce794d629b452a4cdd954e21ac537891713de32f455b8cd98eb630ea663c6c30c4532de26a86f493f3138c381499393de2964537428385be015c54d8003152a0c444d18903125a25f44c9807904420a144fc87dd145e1c0c26c84e319822ada03bc20f01a601dc14180df155633545558727041e2a7454b87370e621cec5678ac7156e217c390871d09f213f43fc808d187e0e242318cd0987f2a5c00e89fd86720cdc00d49839536000c54a8079044624c44bfca6513010a0e03b820f0336034c55d828315a625fc107828315a6214c393810f01a6016454d8025003e2a541af821b042e337456342838e6233645634077841e034c03b80df15560a0c66a497f99862aaa391c91d136d155642a8a9d152e0eb41c3846308c20232141c10f021a008c00f8ceb00ee037c087810d0336015454d800300022a5416c8283028e256c483892f12fe21ac03c822314ce247465c855485070b6403b80df15560a0c087810d0336034c02a8a9b0006000454a872300f224b449789311206241c485896912b6260443581490446299c48e89b7140e2a1c673820f00aa2a6c55981d10d3e180438088b715b6216c23283a1070d1c8e0cd8723130615544fcc91d14ce21aa4c1c48b091a21ac533891d136e0f522aac2d90336016402b80551536001400089fd140e28bc66b814912b2256c4af8903120e24344b489a3128a25fc4fc81d1062a32dc3e98555187d1c8e16c8aab041e01540018001152a2b1c111885f12fa25fc481890712d2256c435814914ce29bc358891d122e281c5098a8713de180465e84d90b5e169c55b88b70cb62b6c4c1830f159e1d1c3fa87229307015454d8ab303a21a0465f40778506083c087810d0336034c02a8001152a331c55580e9128625144a389491206241c485890d12b624c44c189e5028e052466a8abb1556218454d8023003e2a5403b821900f233a4675c259198b33144c64ce9934625a44358a6714d629bc48e8915122e26dc4fe8a2513de32f455b8ce919cf122c6734ce980ae015454d81d1062a1a843e985d10dbe195c2d984d91981339e24683d499bf13542a2407795760094011801f000a000c54a8ac70446265c03b82d9156e)) (q (ReplayFast.packedGroup 6 0x1b54231838288272b4c55d89ff08262b6a4ffcd5b1a15104e4598625079621846618d0b05f211fc0dc861e86b72aec001819b01a62aac2098ab31ab20d6c4ff4cbf909632fa676c6ad0dca16962d288b698f3008c00f87270ec634724ffc433027a27fc569884b15ae239c6768adb08962aba4ffc13d00aa2a6c010801f00022a5442988f111d623d45618ad715b62b3c228844b155e051c4ad8907125e01e435687d70ba231e45438a8f123a245c4a68a2113fe04843718d510cfa1a0455b8abf1982224c26c86790a8e16ca6b8c4d90a3d35563128621158613fc6aa47bf8f7e01b26b1cc6b130d3566001819b01a6008400f8d6306ba3564090894d123a2a1c5618d7b00aa2a6c0008a95117622e435686a305ca34fa6accd51156e18946ac8c951977330427f8ac704362a9c65d83c310fd358e00180d31ac635c46bdcadb11ce23ac56b8d7990962b4a6bbc1211aeb29c46b9ca2b12a935c667d8393072e2a9c5698d6d90a6009400f863d195633a4310869d0e4e1d8c26c88bb156e33945484cfb8042007c0908cfb129935ae4298caa9ac7034c08a8d6b15b623ac64a4d5990a632526a8c6351585104e5558abb0006066c06980551536000454a84131aa2356440e843d086a2b6c0a3895b120e24bc03c8d3b9a862b4c42c8d3b11d22b5c5678ac30c6a174455b8cc11956136427f869d0d862b1c55f87d30d021b8c3858cb51441346612a830f131a346424b4d5995562aec09e8d631ab22b5c4258d6c9adf1c9c3988c3b154d35b6555838f1576356c55d8ad310a62b6c6b38aaa999b18d46664d63827a358c56d838f1ad7350c56988531acd35a63ed870a9ac70e3c6a18ad31ad22b5c6a38d629ad3214c69d8adb1acf32ac34e88bb1acb2a3448a89af06c5358e1b184931ac326ac6afca891391354655d84131556034c6a84d558c6a2ada65dccbb1aa9357648a8a6a92b329d44ac4d5b8c4a2164469861e9ab32aac1c78485152e007469d8adb1a862b4c4298ac30c6a2adc6608cab09ee1a740dc88bb08fa1204543888718fa0bd448e83fb13920ffc2494d5794d629b44e64d55958e1d8c10d8aa69aa3350c6a88ad29227244c51e87769aa3214c3128d509aa713542f94d51958618d455b8cbb158e086c6a7caa71a9b1d8c6744d438c6e2b0a69dc8e3192b2b0c31b8ad288272aac1c7800303360424010801f024225344a88955123a245448c8a87139a29c42098d3b1a862b5c21980551536000454a8493092e1014557814712b6241c497884b15a6325456d88bb11720b742d88078992b2a7454b8a9b152a3254474859d159e0c1c03c4d439a862aaa6a5c1b9090134ee2198951122a27344a6891d150e066c69d8ad708662a7454b80551536000454a8493092e101416c8aaf028e256c483892f00f2167464a8adb1a8322ec2d888b88827255448c8a7112a2245451289cd129a247454389ab033635046a18ad708262b6c6a4c44106c5104e242819b027a034c54e80551536000454a88591a8e124c21e8435155e051c197888d12b60fdc483841f125e01e44258ad311d22b3c56181dd0ba2104c37286a1157d351e1ff8405155e0cbc6a2c88d07ed350e12d8adb088222e424b8d3785ba34da12dc8e311ca2b4c567886b198a096a6a0c19b06be34ec56b8951122a27344a6891d150e04f402a8a9b00022a54249849707fe101416c8aaf028e0cbc4ad83f7120e2234448892f15b62b2c03c87e1117134ee4aa891914e2254448a89cd129a24745438d3a9a7f01e40a4892f1a7b29dc4ad4d3b892e0b6469b8d399a662b6a69bc0551536000454a88bb117216c403c892f120e256c0a48d358d462b0a699c8e311ca2b4c567886b061e096e3938735154e30ec55b400381a6043c00180df19722acc55581bd153a2a5c561825b08661194230846315b602343548d3115a622ec697ca8d122a282c1d6846515b61aa454e8a9708c2118c046801d093a180426c832d1a5d34c63548a9d152e007445d8a8d122a282c425860115ae1364215832d074234be1a8834f019203441068205003601b4696c4cf1a27155c25f425b9556344c5558ab31a562a74215832d074212b41a7837f11e60bb4163825b064d34ae4258ad69a5310841fb4d27866a0e0a692c4d71a4717e4690c34d0ded347e67e8aa69a3b09545534d1b931a124468cc917139d345e64687069a2b32343824d139a162b4a662c023003e0c3c39b8cc5049d342e42a832d074e0e0a679c91713190af636085670cf5000e55d81bd027a034c001843319e62b4c4298cb9156623ac56d82bd155e112c6808aaa9a0f132c2f94cf3800610cc55d813d01a6212c56b8cb91566239c56d8ced155e112c55588611a0133b64438c6099a31f0c0364c7991ea22dc3eb8ace857b0ee4197841518c212b41f9834f11220af417589e583d60a7240ec19b00aa000454a843b0882051c074895b14ee2512209ca9d152e1b0c44586770cf6188c0dd88e1097a162c2dd8c790ad9074653e8a7a80072aec001810d01a6104c56981d1158e20741b18aab19722acc4298a9d152e330c680823508c6023428386230b8a1cfc38d481d93ca2a9c011801f135626bc48e8915130e2a34127825519722acc683881d15b52796429874d1586072c559890d878634420e8c41315a62aec001810f021a066c06980550002) (ReplayFast.packedGroup 6 0x2a1c6858433092634e456d88e308de2b5c2028aae86b72aec00280d306b6043431e8823156623d45618acf10462acc1c58853004a007c65586210d3a21fc26c872713c62adc2ec851f0dca32ee6ad89ec93c71d2c3b18aa70726343c555482390a62a7454b838f07322aac5538d0b198608a4310861f0b8206e404645558972142a1adcabb0c7a0d6c55d800501a6278c55988f5159e23ac56d88f115ae2b0c4298a9d152e009400f8cab0c421a7426c85c110462adc2ec851d13da245451286df0cfa1a042f98abf09721b14285808d19762aac11a855499772a5c00e844b155e31f464ac8931091208e4298cab0c42170426c869d09fe208c56349e39576214c00280d30042007c4f18adb11c62b0c56b81cb0242254448a8a2519561a7436186e10d022afa4f1c35b0866034c2208d0b155513b63f288b686b72aec00280d313c62acc47588f515862b6c567863d06b62adc2ec8853004a007c65586210d3a136428e89ff13d10d6e4298cab19821a742e088bb150e2a3448e8915130e26bc276835b1555278e55d863d1576214c00280250042007c4f18adb11d22b0c56781cb024225444a98915122e27344f78497061e2a9c6748d4d0e4e31e655b85d90a452a6e2ec869d0dc92a561d3887e93c72aec429800501a6008400f8cab0d3a278a4ffc91d150e22ea4f1c8bb150e24744a6881d99720482002c81d000926463dc806c9317242c5394005800a3252485c255022b246c4c840059576045406980051566214c31288eb11ea35445618adb159e2adc6668cc109f632ac56384d90d3a208e3e888b7150e2a3448e8915130e28cc2768aab19761c2463c872d10fe0f0c55344ed875a155443f820f18f10d6e4298cbb06c5043e536898a800b00145558abb022a034c6bf810f13fe2b6a087ccc3074e214c312887f0e4e083c011801f06b62a9c12a8987123a2a1c68188ba800b036c55d8853022a043c31280d31536001454a882306be110421e8adb1a7635544748079158e2b0c56789310c6a242c55b89e309da353c011801f1a120c3c1298ce599321c1a411c8530c4a208c56d8d5511d22b1c5618acf0c6a2adc6a78023003e342410d8d189047214c4118d55158d208e429835b154e086c6b3435b8c4a000e3ac8ce88003000c0cd80d306b6037c555881d00022b4c4118d1f003e00840908955123229c44a98917131a10cc1968cfd154e2604107838910be2b1c398886a9303008c00f82550e4e1cec39b8ab7159e212c56b87b7120f135437848239046241c55947bf8f7a1efa483c90707160e7c4c08aa6998b216c65fc4651a0126061968a43085634aa4adc72f1ade2ada483c021003e04844a6891d150e32fc69f48238042007c1ce8121129a25444aa891d122a246454389cd14e221ac4258cc515ae2b6c4728acf19fa1cdc553400186b6037c55580d31afe0d6c06f8aab000620740cd80d31046000456d40559b0e13946728a36800334d41c58855153a2a5c47588e311d22acc56b8acf15860e64553832d1986342c107822d045211dc2378ac7011a2abc2ce8405000224745178d8719d201543238d8480ab1cac55b820b13020d4c0c4843105920b4413a85350df1000602a8a9b00022a544e48a21092a0c1c03c892f120e256c0a4869f1ab1208e069819b00060d6c06f8aab103a208a6c3c727041e08b43b18ac71b0b2adc2728706904734d41c5885510462acc47a8ac3159e1aa445d8a87123a288437285d9156e360e3238d478eae21fa411cd3507322a9c661882311761aa45614823845a2b1c107832d090a0e2c5438a8d123a24544e48a211466351c24a8d8315ae23bc5618acf0d521f4437288230e09360e1168ac710aa225c5468915141622cc56188fb0d521d7c6748647156e360627286009a8f0ffc5214d358042007c090894d12a2247448a8a87139a34d2693c4591a4d3516116871c9a870cd42378d44998b331424b4d359a6a2acc4758d3f95862b6c69cc6a9117534d609e8493092e331456d88e315ae351c202846f155d331602a8a9b00022a5445d88b90d761acc16e8d3e903b18ac56144138a3a2ada1adcd43082601540cd8001152a0d6c1ac80e9128a241c4ad8149028e2aec430800301a634d4219881d07160cb41c1481d88662aec430800301a6008400f812112aa24641968d0114e20e0c1c48ab310d60e8c107881d0e4e2a9c56d87310e7633145638ab7159e1fd469bc4ff0e3534d669a8d1f873e347a69ac021003e04844a6895112aa247448a8919150e27345388d37156634d465f8ada9a6b34d445d4d378926125c2028ad71a7234dc45c4d439a86104e1ad80d315a6104c6bfc4331a1535f645b8d1d80ae2882209cad300aa066c0008a9506b60d640748945120e256c0a48147128e242c4988abb0006034c2098d1c9af70be40464d6d8dce356e48a8a249a3b347454d8a951ab623c447588f515862b5c56d8acf0d461a043708a21123a2a1c45e87d70fb201e26adc86115660e645538d0b1ada2b6c4698caa9a3b008400f812112a224544e68a251986342c17c88611a3a11944788adb15862b5c3518d598d021b8268ec3cb1566124c2028ad711c611fc61fc1b91955104e56980550336000454a835b06b203a44a2890712b6052432881471576034c20983ad10c223ac6a88ab7198213dc65585c1187e))) (q (q (ReplayFast.packedGroup 6 0x216403e8ae300c62a8470e8849065e0ccc1988e1b00360a6c25d84bd0f0e1bc437b8cc10ffe387e10587649c3b220442c86c300fe01942b788491c372b8c55083330662006c26786f7097e18346244e19865a212270bc09b01320e2c1c8839d16562c8c07a863f0271385603080650d86239434d4e1381ea34c2708c0cf0791383e04f809d11562102706ca33122a2a3445b4e0b80fa018c00c878d10920cd414d4e09866e0a6a703c73f10213816320887e9c07072c3704e0184361c126ffc5d90dbd37f65468dfb94da26ba6fcca8d1bef29b45194df591061eb43c24df38136026407a83ab027137c607a81389bdf239c59949199b5e246452d4ded941e37ae51589b29bd304bc09480b69bcf026c04c838b073a379609c8b229ab7356c5354de3861e095a6f0c09b013201ec5718101020e0e9409d4ddf8dfa299a6eec0df0c09376e48e8a070c09376618788269baf10cc6858b2a9bab027404c83b11af1374e3e588b69ba31a3c3394dcf886622ea481c09d01320e2c1cb89029b9b238c5a94dcb84661c926e4c2330e41371e0e58c789b8b15b433d4dc3910e22145978b3f1b8310ec6824dbf91ca2d6a663c859198d274e54984931237246c4e94dbd89ca36ee3ed87029b731aa445b4db781be2c8a6dac8eb16b536ce1d3832d069d36c62ec88249b5f17644164dad8fb61c126d5c69d0ce536a606f8da7886a0d926d2c09b013201ec57180cf06a604c4199832d020d368e33e84c10bf1368619883330035367e08f8d9d93562a244a64d9b81720d4a6ccc8850ce5365e3e3871a920b29dc4824d958396126263bc1c9133731dc03c49119336154448889fa9b270ad415784989b23278c28d4c69951231a26c7c7db197d36360e1843f092d362e1de82749b1323945a749219242017a6c3c8e716b5240e139822d165524064818900857b223c15e4d8584fa0a0432e865b028205142a7854918dd22f621d88bc93eb29d44fa4d7f816603fa6bcc22d04e535be2c9858f0de1359e3fc82310e3935561d483809a1f141c6874d518032141438d87210ff208da6a7c043024134fe31e8bf49a7722044428c2b0d462ffa63fc69518fd34d621583509a6713f438d4d318c7e1882697c7470e3934ae21a84929a3f132437a4d19840e0c7413a49ef94b227ba687c7f70e3534263c786f09a07083c3924cfd841e0d8a676c44b1a7132fe22088b89967083c1c24aa7923a281c30049c38c9621fa4dbc05714f1015602a8ad2931b1aa44c1c4411175260627286a91a72245e670860088ab29b4505405580022a8c3258001154611540008aa3077e015222ac3bf08aa21fa37eca89140d11564228a9d003a033c6598351059a0d4a12dc30f04b101560698a9d152e007406787590eae013409b400180aa2b4c12d80df1556347c000400580f211544998a4b13850006000800500aa096c06f80dd122e1bf45598aab108a210c5698a9d003a0e844258ad708560d441a7895b81a2083403687c10d2e22c237ecaab10be2b1c42d8adb108a2b4c4258ad712b61bf44358aa714ce0e8c105891d069e26dc1ff8421155e10ec1eb495584161d54379491784b6037c555805515a6001406989171566255465f8ada92ab2acc54e8a971a0210cc2308463011a34c4561491784b6037c55580dd00aa2b4c0028021003e212c67e8ad7154e1bf456d8ac3039604844aa891914e221ac39b88e5159d1bf65618021003e072c3548121129a25444a98955123a245448b8919140e2a1c512898d14e2180469c88b719da21ac22189810dfa260a67bc729103b1394381425b9576015456980d3153a2a5c00e825b15562184196881d156634041d0846108c602344258ad708560d441a780d101920834102801b00da33562808d2c999b082c3aa87a50de5207612d8aab1576218402a8ad3000a034c010801f073a33f45538cf710d629c448c8955103916962d185a48827255c435891b14e5096e02a8ad3072e2aec00280d304b62acc6668ad711ce23cc56d8ac3159e104c42e8ac70fa21ca443589bf14ce0d7c48e8a2f0e09104e1cb841310d61ca439a8cd48827008400f8a6714de29c448e891712322a1c4f789550242104c45d844b155e221c67dc32f1091333602a8d7899730cbc20a834e8dff0ed419184ac8827009400f869d0db6187c311863b09b2104a12dc055157635e456b8cb900aa2b4c1cb80050042007c090895112aa245448c89cd14e221ac37f8adb04b634cc411c35f092d1bfe393801f004204844a6891d150e110467d88b9041e1bfc3e38ac710ba1c721adc079122224da02ac35b01be2aac00280d31046043402a4c798bb21b9202ac0551a16330c2198c79156623ac47a8ac315b62b3c3548d39150e247451086e50bb2191c55b4c7985f20cb443c838b021212141cc8aa7153a2a5c00e86470416012c1a9834f04ea17bc06882c90df201b43dc832880ab21541c5887f0e4e2a5c012801f1a16330c196843305f201545538399156623ac47a849d15862b6c567834f1a7207a45438239123a1d2c4f48c7880ab1c9c42a8025003e35343a68ab700aa2b1a4f1ca2f151227a2411c35b01be00140698ac31556215441181cb156623ac56d8d01086634bc69c48238042007c090894d123a2a1c4118ab311d62b6c6bf8d389047007c010812112a224544e6894d123a) (ReplayFast.packedGroup 6 0x1fb45ad8b4711de2d4c5a181930c662cdc49bc753120d064e3518adf013a026404788b7151a2a2c5438a6d14fa2a245198a6b142a288436f86e11cce21ac1c587050e06196c32e820f0b4212d42ba81930aa627ec4e3893700f20864593875504e5399e393872f1ccb1bc4731c4d5166d204e3db87c709122cfc04d80990cfa204c39e87f50de22d6c47788f316a62ccc5a186a309aa17c445b8b37151a2a1c3198a6d151229ac51086e103962c8c09d838b10d61cec1dd8b26902701f403f88e51025397610587430de9396621d88b89cab1f442728e53922e22da728c0df071e37742208e0b9bda0d92498c93100f13826272860690371cf437844898c4a2cfc04d809900c2019433e8b430d3617b4729881b026218fc324864b07162cec59b8b530d3e12245ad8d89125e21aa6fac3b7166524be5358a6d144a3942244c64b16a618fc59d869f0c922cdc08486250cfa12244978b4f0e6a356c70a492f8cfa189434f892f1a72067c45b82e70f8e2b7c0478e0f0e4e21ac5348a6714fa2a2450a8a070cb6197430085a7014e01e44998a4b11e62524599898301cd24be5468a8714da2a245058a6b1442180443585178a2e1b7a40dcb430c4a19f4591881b16a6191c31e8b371676238c4778b5b0d3e01f40318aa115c62d3c2ec86df144a288c5148a6d14fa28ac5058a151522377432d88b71ba62cac2a387c7169621544418e0b10921e3463e8e089037206c5ad8b230bd62d0c312867d1cb237d431d8b3b0d3e24bc5368a251ca939663128e5d167618ec72c8b369cbb29ac5368a250d3e395637081cb1bdd37d64328625166e193c6c48e5510d5206e59185eb1686189433e86a3103618ec59b8e5d145228ac5488df49cc31cec4354df58d4639845368a6b0cfa22dc3e38e5d144629f450a865b0a8e398c5a78dd31bea2d2a731ce0f0e4e21ac1cf8755164d398633e8a251cbb38543708b4f039623cc599481b96861a8c4328b230c4a2cec3278513125e29b45128a8d103524be04f8099141629ac30084d90a7e1c9c435839f0eb62c9a40dcd390d4622dc1738adf011e1b8436f81c10b4a01e4497892d14ee29d44fb8a03103629a45338a7d15122854503865b0c0215d425a85dd1ba6154a40dc6e103962ccc36f88b71cc22cac1cb886b11e6206c5a74e5381a6394c5ad8e5d09131a8c3128adf011e19f4084863f0c92192c59d8b3716a618145048a07141e29f45448a2b142a28845338a910cba385437086df1a7222dc5a78169032616943e382e71c1e01e4393893310d6292c244896d039939767298b5b0d46034c312807b15c619f45918e5d167604143028a07141e2a245158a211522398604e809b1a721b8421981cb166610ac1d084ac9cbb2c8c5ad85eb0c4a19f431d863d166e2d4c45788ab1cbe39745994e5f813a026c4798b4f0e6a38545128a2914da28ac5358a9110d622ec1c584330959397670b8e570e4e1cec37c820b164d396e68e86e09ca7189433e8e530c7618fc31e8b3716462d4c72cce551adb362447288e710d62d3c5998a6b0bb2072c6b64e5783961b846adcd5b10d5395670b8dee92070e7c4818b269b131cd46c44e5396761a7c4738b331676034c3128605140e2a24510862511ca1b7c3708b4f039617645918649166d394670a8d889c9f28ac5144dcd80f62b8c0678dcc923b24744668e3a9c9b005c0ae8dc49c9714f459b491d911a24744278cfa9c8b21e437a4e3f91ca38ba48ecb53123a223471d884511920fd41fb8e3f10961a3c5ab4e3f80fe01f403d806500c601840b08015002e0a742b58785115638ba71dc88d19f50fc62b48c7107e219ea71cc6f10e1e12fa48ec32f111a24746f3c84f109124764578e2916ad245633e869d122a2cec71c8e3f169e379c5a98e3b166624745958e471646234c5a18d0b0c5639140698ddb9bb6288248ece3b1bce2d4c71f8b4f122a2cec34e867d168624743158e499c8e2c8a48ecb331c8a288448e8a071c8e37745914e47813602641df864b1c55391604d80990dbe1b842ec81cb166e2c8c32383bf1c55390e0e58ddd1c8338f43704e3b9c72379c4758b529b6f36dc1b24de79c7638ba6f0c391073a379c5958b2301da033c6f04e3f9c762d5c71c88e91c5138f637e8a209c77245403f807b0d1e1b4271cc9151c6b01fc03d86d69c631f4445b4e27916e38866fc8708824b01ec57181251b9b02ac07f49159c4e2cac6e68b5b1c422d5c34e867d00fe01ec5a186d50cc619947188b5310a618f471a887f0716245271acb5b0e4e1d4471a87570e7e2d3c59b8b470bb21f4445b8e37904a332e54389af9512294248ac85307720ef41df8b33164e2c8c220898303962a1c546891d122a28844d786e106c60d9431a821b01a62cdc6658b469c6b2d3c03f807d0f1e1e445a5873f10221e12719c32f07ed38c66e68e211c5f212c5ab4e2d813602641c58397164618fc715c0cf027538a64258b529c4f21846e6807f00f61b543328e189c4b026c04c80f51c470ecc09c4e2180fe01ec34786d49c3b1f243814e158bb218cc36f4cf181a633c26e6c06100ca1b0c34d8e151b99246648c8a289c2b2194361806100ca1a6c4558e149c3703241aa4e158d860184032869b1102216470a861110922b8c55083330662386c624801b09761bda70ace1500c20194361869b1102)) (q (ReplayFast.packedGroup 6 0x3aa442088f50f8e2ccc6dc8a8d150e1bc45368a890be2282c51086090dc2034c0e58e749d531aa43d28b4b0fb6245c6dc4e8f8eba39f273cc8e916b524be187882c923b24540c98a7b168e24bc3e88b5b123a01f4475807b0f922d2c44787c7109e238423c8e0f865a1222497ccab14f6383c5a18b470cfa24ba725cb470e4e1cac73e8b36946b027c04c84d909ca392a497c92f1c8e2cdc59186270bb213943958a350e05383e53d8b470c8e2cdc3958cab09ca064c5a185d90c962c8c2f68625122a01f403d806300c219f451a887d10de1c0c3e387c90fa22d2c5ad888f123a23ac470847908620cb41a84a35945e28d45448a59144227a450685210c0e042c3734da195422b8c6d04a7b94f6064c4478851122a2124743832f0ad23a3c33d4dd58c8e24ba53dc73f1956064c33e8a7b11d223d45a18b5b16661aa46ea8a87151228847238b230c56380a6eacb4311d22d6c47a8b3310a234e44c68eaa9b2b0cd44244a7b90a22d2c7548e8516ae2d3c3c8867d168621fc1c58ead123a23ac5978b33080a228453d8a7d139639e47078b2b1baa0ecc5938b23061e3652756c3b911f53aa643c862510a232ac0c9867d1686192c5918ea911d223d45ad8b330d52072c3708a2914562a4445d89831d5710ec5958b2f11263862754c06500c63aa43e285eb0de13aa64778cab10f22d0c3128b4b10a201f403f8b4f11c62d6c40786a90f961c6c45b84d9122d3a9e1978e8e9d372a344a8ca6d12a132ae0c9868f195537ae74d8a8e93e337ac4f84cab99563a245a98ea18c7a2cea707c43511d62cca6e6c8f5166532ae0c98b431d122d4c48a8b3b10a6187c655807b15c6391c6e68b231afe17dc7078b5b11162122707c8531656383c2258c95165d383e429861f01a6186c5ab8e0f11ea2cac59981cb071e32545978405092635841b24e0f90a62d3c70788b9150e2a244e48ea107160ee41de8b33164e072c752c30f092d3a8643f86ed06a5383e5a787d10f962d1c5a58505111e3a1a655cb3b1d122d4c4298193122a18f4655861b1c1e3a845ad8ea391163862750c63d10a622cc1d388fb1c4b1d4443f4e0f90a618f41d688f5169e23ac5ad887f1c4a1cfc4978e0e9d3f29b44f64c5b8c76316a74ecdfb06c926d64ea89b49d3732343814e9989b23a5e06986229d2b005c0588dc49d27082c1354e91889610d46f7cdef16b53a3e03d80611d1b02d40af4e8b9326146a4fecaa115c627f2744ce851c5d3a1e5508ae31b422122742c68f03253a0e3e48b4a98b7217462d4e818c021c0c73fcc8d141939f604f809915c601fc2a18545098e144273dce71139d39e61c584930922072c1878b23078e2c9a6ffc6271bfd39de6d28b229ceb04cc5914e5f9aba21aa0c9c06100ca064c34d4e0f966e136403e807b15c601fc5a3850b0fa21cac00b80190e0603fc51983a7065a29b443f8a8d0eb222e411c8433070131f61978c4991222122535c73f0e3926ae31c886a925f1d5c66f448990aa21220c9c489167e24540c98c4916a622bc452892f169e383c39e87530eaa2394479872716862d1c59b8b2716b62ccc31986a3073621ac5358a6714da2a245468a07117639d46c08b3a925f24bc59b89ab16b631245a98489167e19f45a18cdf0e4e1d0463e8b46935722ac4528c4916a6122459f8915013e02645508ae311ce2d0c59984d519be14f4393875b09b22c9c1cd89ab16761a7c31486011adb377c43549ab89aa216427b861f0bee02ac00d884903da1bda497cc4916a61cd4452819309122cfc48a867d1cbe239c5a18b330c6624bc42c8e1711c2187c4358d6d0866034c5338b23151203d44d583651655397e6248815115e2cfc33e8e5f168539d6219807b00c2110421d8b2b165e218419a83f702c202c430f4e5f96b62d4c31986a31cbe23f266fc09f0132337a63ec7d1013e026435188b7151a2a1c5368a891466288470a8b3709aa334c29e4c4983262cfc4778b4f18fa2d2c62487270eae1cfc3ac8b37168e2c9c3e48b430bb2238c4788b5b16661a8c45b830f1ce72a3c4158e7194b2295a624ce7109122a8457188a511561bcc62488489ce3213c5ad8b3f10a62cec3598851168e064c63e8b4b11de2d3c455886d1ba61bc45a18a8d098213545368b3713da1cac735c6271ccf1394641c5d90a3531f603e806300fe019444187ad0f0e1e142b5801909760a6c378832f102721b4424419380fa018c5508ae300fe01940c9881316a622ac641888311c62044428873f0de21bcc73384cf0ad621243c58c7d0535320e03e807f11c6203a409c8ab03262d3c3e38b3f19062d1c4098b5b0cfa2d0c35188b7150e2a245108e15166e36263a08906902737bc2448881122a2d0c4098c83168e215c59f867d1b121bc43a0870f166e186c4974d898912220448a8b431026320c5a38857167e2a84571867d09aa133c59b8849125e186c30f870f01661bcc0f6801a925f36245a18b3b0d3e24bc6f0886a990701fc0c9807d0df620444408b4f09122cfc48a8ae30cfa2d0c4098c83166e39ac2aa8e6d16761a7c2728e6f9c2a38f43004e6d90b2186a735c8650de2387c37b4c8391022a8457184d50dee31246414e6986662122733c07f00ca00640f5856b0f15204e5508ae30c5218cc59d8b3710b213544248c490ded064e3e38b3f0cfa1edc40987670fde) (ReplayFast.packedGroup 6 0x286250acacd1429284e55c8a12941f2a945074a01959228024fbcaa913ed277655889dc93af2b044eb49d590be30fa279c88709e5271e4288ca4937b2a844ea4039953e271a013c027007100be54c802e803b00744de408d85d63b92026c0270099012601380488097009c0254045812200c4022401380260232008c0110119003e007808c80372c4c00d4a6195fe006a52fcaf700352966577801a94972c6c00d4a2b960e006a50ecb170035286658f801a942b2c3c00d4a1395f6006a507cae700352806585801a93ef2bac00d49dd95e6006a4ebcb0300352756571801a938f2b8400d40838106006a040c081003500fe01f801a807b00f400d40398072006a017c02f003526f654b801a810b021400d403b8076006a02fc9c700bd001e4e380069297271c4a54079943a01e2493ca4b124d243e525890e9373292c4ee490994ca24224bcca6512f1251e5328946927f299449f491f94ca247a4d0ca7713ed265653b899492ef29dc4bb493d94ee24f24beca7512f9250e53a8942896f29b425b40a994da02a20f3ca7d03cd267e53e8a14933b29f44dc4935951224d2499ca89126525ce5448a1285d32754174493993aa24e20d2c9d5034905e64ea817892e327544de495793aa255a2d9ca2b0b6525be5158a1892cf28ac50742bb94b20aea426ca5f10992596531884c92c7298442645b3940216ca25bc9d7096d0ba64d082e88577267c15d4961933a0aea0f3c97103cd24e64b981e6926b25bc0f341a592ce0692499c963034924ae4b281a482f325840bc40a9927202a203cc93500f1249e499807880bf24ac02f4925924a017a487c92700bd001e4878006921324240034caf805a32ba63dc89118f535460098d50992700cc6494c57806a315a761c03f1d850fc644783f09bc3385c6f04cf78f9233da61fc337187d3aee42f8ed29a530eac75d44f3865e34a218ac85f1c310c4e04a83148623025418941cd812607320e7c093039d02f601080bc83f702541884023804607ea074c03301d1039e01980e6844300d41104223806a088a277c03709e5130e01b84ee804b009426145db812e176a632c88f18c9011600f80448bbf025c2ef45dd812e17727a1c88919013d063ab8e0488fb214c23e4f3b877232e2772c09d1e75155601f85549aff00ec6bf45e7813e179a288c03f0a21142601f85088a1b00fc286450f807e143a285c03f0a15013601c804c9917223464545e9813e17a22f1c09f0bc5179604f85e4864f02741934325813a0c92195c09d0655076e04d81da809300e402441dd81360772025c03900950b5e15382d683af026c0eb4ca1807e328207fc03b01fd040601d8100820b00ec08241038076040a11ec03d047908de01e8236820f00ec0834329813a0ca20ecc09b03b108ee01e823a847f00f411f4239807a08e2638c88f18e13ae604d8ee4950f16245434eb79d723ada79fc75910fd3cf63188ddc9e770afc1944f398f5e1bca79bc5670ce53cd628387249e67159c40087849e63159c2e34f2f9a3a1b92520ca5914813cb6023813a9e57083c26c87209a1f21746874d3790ba34da794ca6700ae374a793c7830cf13c9642e8848947b29f451e4f2389a61be2790c7af0f0a16243784f1f83660fda78ec7a90f5601b278dc29107e924b649680789e33156c3c24f17858a0a7278ac5210a4612c426142e585ce0b941b14f138d5e22ea788c1eb07e924a602f8a1d12513c3e35986009e1b176471b8db894af295c52c8a269dbb074450449ed94da27b42904e979d2e0d9a482c905000d26961da8edc92470c4402f892313493c2e16d82d906c53c2614b83f493b729dc4ed4f0783e207bc1fa4f05853a0fd2781c4d90e353c066dc8eff9996209a77ecce11bb93bee326887e9df30b041fa4ef7843a1c1277ac8430c3d3bce2c687c49de31f6c45b4eef85320fd2702c8531c093bb6429887e9dd7083c1394ee989ee186a773c6c311c13b8e4298ee29dcb069c0bd81d6941729b45058604945f20944d7c9af145d3b8e3b18e049dc31d8c43f4edf8aca12fa76ec20b19713b6e0e88a529db3134c3784c7b87fa0fd40bf8c7a9daf1e3c41649918f7626424f0ca7513c13b5644787869da708b41c04a3394da28cc3824ed188960f5a705cc5d1172357e21d8b94987f08cc1c44a0781be382c765447d836a30fa23dc47d010e11ea1c3cd5f140d0dfe1c3884506fd351642f8d449d9f1af445d4ecd9c6e31726e4c85f1b913b2e06f862f0c0d3b266f588b89d8f0c3c21d84909d8b047408d81cb170a010c5ec4ec38a1216dc2e188409d831a6434b806c8d4f1a9c37285a10c011296252849d07013afe0dc847e9d7b17643e4872b0f22209275dc46301e20e0a75cc88b11262efa75bcc03111a2ec275acbb7080a2f2a759c38d1d6310d41b14c9184363242757c1ff0de535ee01e8d7a9d5700a401685f69d5318f42fa4e8f962e023273ac1b50c45375e427885917e124b653a892c950f12ec2b64a7b97fe191c5eb4a2991c2117c47f494980f2039c4998a4b12912476742891d169e2d0c6558a7b168e19f454386250c96191c5918b3709ca23a45ad86a911ea2ccc0e586e1144a28a45368a2b14162a443048d391306034c6eb4a87923a2d3c73c891d169e19f46558a7b16861d445a385fd1d1e2cdc2728627013e027404d80990d52)))) (q (q (q (ReplayFast.packedGroup 6 0x1b94345906ea1470c2c41650a184ae09541578312a13f0e640e58496a13b0854382493d927a02f2814c43b2051426e323907e923f247c4925099923628b284bd0790a353fd60fb8ff4a12b1374300509389aa423a848c0b90bf1423e31d85f2a11b18fc2fa508b85b6095a844c68f0be9421e4419042a0a341440e74d478c9a351a842c79b1049420e2c48678a10321546a34deb8fca138c6f584eca0ff13542fb507d86161e74413507b812e3d7283cc6fd13d141de4288855173d41d631e873f1dd934de3a58d36953f193454f4e2381ea19147114aa190a22a82839c973144141c621d88baa0df07044cd506d8b6e1792835c6471aa5414e8298672a0d323c45d350678f4a1bc2832c9052065418e19c88489c27218470950618e7a1edc37950598d06416282fc62702e717646ff81730dc941762ea87931049416e19b8848a0b3050432e50578086147a82ac1b3016d414e0d98678839b0734828c92712d915f6372857d0dc1413e11a8724a09b13047ee504b91e62ff2824c3d7208f26744e54fc5808614847e285229eef00dc0188f7715f141163a08d36a0871eb445850418f5a1bda81fc951144940f61228708a07732343845039984623cc5e75037978223cc5ef50358fb23df2819c44f089a314a818c43b205540be3248d52a05b161c2f1502b880a40a60e58492a04f18a45fa502581ea21841c150238336029c0a45021833e065c08f501f802227da80ec011143940565d2901516e5406e4ce83d69f5f1a247d750198fb6305280bc96b18a607342e686e4a02b1a743548fbd17e1404e31e864b16cd0086010801f00020472808c4d50df13ef64308fbca01f354c59a500d814e1812805c1970dc140263978b86a00f2144392500589b2146a801c7db180d400660487cb180d35966b288b89fff07bc14d4ffd97a610d45d44ffb90be03d432184ff0c413fe611985071fd13fde048809504b13eee4308fba9feb130437b4ff38fa22f227e5cfcb0ea21f445e64ff197961f2c5e64fef904e20941828f5c9fdb0a3c76a4feb81be2d727f4c013001e00f27f3c04304ad3f963d287649fc71dcc2bc87769fc31e947ed4fdf8f621bda7eec0430a453f6e39e86f29fb314143274fd78b7a2a1a7eac7ed0e353f4e3e58c5c9fa31cfc3a88fcf980a1f446044fcd8fa231727e5c73f17913f262ec86350dbd3f1e34e80d31ad53f1625884ee9f8717643e588249f832d14584899a9f7f18d402181cb023d3ef631f8fbb81ea187a7dcc8610c353ede10c821518a93ed631f85f29f6724847d8c67f1f5f174c36f4fad9ade178a7d5c30f09213ea612c825703c2088a7d3c9e113b13e961878a769f47086c6d64fa1983617645ee4f9f8e7e1d447c485d918253e7672786de9f3726ec50b8d8507a93e6626081f70de93e5e3008f959c7a37fa7c9cce1116d3e4648d8a929f1f13947404f8d8ea21bca7c5c21b17913e2639f875717b53e1e22583649f0b2a2c45b4f838b8614227c0c73f10a21c6a7bfc4cf097d3df6182882a9ef7113c226899a9ef3034c1c14c6f828a31ba7bbc5d90a413dd604b80930dc92cfe59f8013001e00444eb4a75861e29d20b4c973147636143b94147832a029c0b481469ee70cdc11c4f71839a243c4b644c3806e169c261800713cd3456537821b1a293dbe5f687ff17d53da67b48f6b17ee3db63598be89ed71a8c3548be69ed3303c5fa869f180534ee69d8c0a9ecf302c3408bfe9ecb1b2c36680129ec716e42e085429ec310d420284909ebf0a6463d4f5d8bae17444cd4f5b886a0f5a7acc84b14393d5e068842906a13d5606f86089ea73d4c5bc839f16bd3d4e1cb839516b93d461cf804304b13d3e607868118053d364c8806d1e97135c37b4f4985ee0bec0fa4f4784621c927a2c2991e3a1e1a772cf1d0f093b4e04585bd1c9b1e3453e829a8e8f1d1c38d4d5f8b8216f425f4d2b810202143684ca5807e00ec3104c9d96e22db475e8b64987f06dc0824c2f8b72179a58fc62f1bb92c5e603868117f52c1e58b8b06963710ec2258b94962f22ec5818d5e96272c0c5d18dd317412c3e3e48770961706cc0af4b079756260c5c94ad5801a223c48a8ad49607112c45d4aff8bb2010c29046cf8d9e171436a8087036e2044387862095f7171440886d3810e1b5a367c6d301121b3a57bc08501021b5a579c831106a1e12577c1b702012bae6f68366957b2af4573cae70c6618e45b54ae797b218dc5b24abd98162dcc31a8be095632af45584ae3993a301a570c3311091013604c804c95bb2b645bc838f16b92b661cc838d16bd2b5626785690bf21e1453e86790f5e30ba568c01505e60a6c031800e959b2da406f8b9a957b2af45f4863116d52b2600c81f30ad61e32562caa50d3617ca552c5f7031617ca48ac9150d1a2a92560c0fb07052af6314863716cd2ae6515862914c12ad64eb868114552ac66058bf10c562dca556c03f007a1c92554c38b077e0e9c5b88ba3039634aa552c6630d2229f40364aa18c8e2a7e3a5887e953310d41c68490952f133c544c569097d29f63c282c50f1929de0e58399093129d621a838d04360d8c6b0849094db314426b856b0f0929963158ddc937f1ca44df4a639126393200dcad10035298655e8a6094bf2ad452f4a59955a2962525cad9149528ae5628a2a943b2b5450e4a1995ba) (ReplayFast.packedGroup 6 0x468e31e8ca4a34305fc0af51178882445a579c009137a020c0428009065e211c3db91991d821a3c34b8699085a08342b58ca710762bcc15182d2a333002442388b121d20d1426b85f89a630024422803b007e188c6988cc10d3a283c6e38a12a32321ac4258a4b114a0cb452f839114b1256e0049190914b002401e803b137a10ac4529199065a0e141a783511086256a8ccc009114a239c50c88f1143a28ac479801b08560204041808514b246844ee84830896469c8cc88b10cfa468c8d491ad142a203c3e58c5d151a2a4422a8df71aba393c34789d70daa1a8c70a8a130012296450c8a1d007a00fc8d28351109246c438f885d0e4e1d3c55c89f7072a21aa8d8c009007600fc43185ed0c3946960048a2b007a00ec01f88450c461c945308ab9140245c44df8729234946be2f885ed0a7946b600488b1010a1e2c2c5868f0ad546a6160829aa347002447988e711e2287452c8a192342277422591a7085602040418483233222c4452834f06ae21148d491a2a3571c8450051a9801226f476085f11fbd468e0048a19003600f401f8083004e02144de8a15101e1f2c3928c5d14022a343948df70e0a086c4fb8ec1063a09aa8ccc8a511ce28644788a1d085646648d1834ea34f002450c8a2b0036020401e803b007e020c0428843110a220c4eb86d5142a203c35186230e4a374c5308ab914021ca44df8a8d08aa37dc8b891a586ba36b28d1c009114a239c50c88f1143a23cc2158083137a466416783510416334419381830959468600488a5085626f4197888719720d448d088b10f5a437c0be8cd0a3430024443832f010226f40c5868f02c20fec1608ec0914b002451588e7143223c450e88f3003610ac041838b076a0edc1d0849f13ee283c52c87370c6e21ac53380572346277419788a5110e0fd445887ad1e2d2296004832f09e602044de88a5234206040b083f518fe0b041aa51a3801200f401f844b19da31744df8a610f8e463c50051a1801202040c5868f13ae058435184f3160627728cfc84706a1466e0c081609d270ed474941a38b46068a8ccd19b00120cbc4ee832d14b2112c42291990f5a22cc0418085085e1edc068801b101e17d42fc8aad0c4a1bbc50089bf233b0e2c1ab519b801226f46685199801226f434c8cd0a32f217c392519590ae1c928c9c5d91d9946463128ab9108a32928c7c85d0e49463635486dea317037c08d51159122200c88a5189835e04028c3c6b31ba546163a48d44a30723bc52551818d3e18028bfc50b0c4545f606e917c834b050c21c81a4a2fb1ad43025177808645da35dc0fd071113b635d84eca297452c11c5005a00a186a8a5c2fb229545ee256883b11ed32ce0698cb2a2f31acc302517789be147a8bac0d308660e0a8b9c6b3117545c634f8604a2df1394878516d8ce645ae2e28784a2d3201436388e08333065c0cc88baa2cf0bbc1945165906223828b1ce7f0c0d458617c8238a2bf0bec11c515d83a2272a8adc7c9104d45666358c84a2af1cf437a515588420d528a9c30f22a31764415514f855e12428a6c63f0bed247e3a4871c808b247c0224e9d81a63a728a5c2f30f0d452617e8480a28f0a5c23883fca28b220c42451439aae124a8a0c6bb09c2180289fc887116144f63e588b8a2771d3443f5139823a36741b3513798d6288289ac2370e4944ce3f0892c88a7114c898c0db06c944be34785f8a25b1a8c45d865d086604f41fb49c1921e270224dc35309360d52895c4b30aa144a64da8366a0171aac805512781ca1812207c90f1382103a892c6c90ce5448e2728ecaa24310ac1aa511f882a0fd288ec63f01fd394e1c5826a9c8b1a744704c4b889e3c4a356cf0b105500b624b8171092100ae3eb86ad116d00a688c8a1c801b1aec729400b8d3e37fa004c00d001600247228a1d005a00a4015884b1896292a88dcdfb151a22ea88cc84b1495445e52c843b066a277288ac2970f0d444e0e386e6a22306f4098510f8e361c843fc823681e703cc0ec510d84e209d41768328a21702242855109861e2a62883c4e51c39441609d813703520762881c8f114bd3aae4718a4a9c8b3aac016802b1c8944064008e4ca1ff16f433c50fda132124a87dc1ad03b143e63548b06a1ef1ec43d7806ca1eb0efc879c0cf06a143c630390ef9cfe1c1a876c9e30a41122e10d80df09ca1ccc0218ecb141a28446798957136a095c08f848b06d143ae27484eb18a943a6216842f00d9439e0aa8678a1cb12e428850e387ee0b0c1fe50e1880a29d286fce3307f60bd478b50dd84161bca86dc30f0e6e20aa86cc40d038a126286bc88d08de0fd286ac20b0f621ebc1a78353031201b2869cb430022003c51550d1874e0e02864c0372191433e31e861aa19331d486450cd935e209a865c1af01fd43262d681a38346314a863c36505c60d9a658c5f5196217da656cf571959431637586ed0b3539364238e4ca187134484750c18022004c01d50bf8c4217042aa50bd8c7218bc5f8481b89ae206a85dc0970122148c59a50b98d6e22da85bc4c121210aa60f182a90509394e3eb84e11ca542d608f8957142142ce25e85bb0a1142c66fb881ca15f39c441250ad812e0254415444d889a42ae3ec88b899a31f0466850a98b5a1482853c8510e8a21fa852c39920613f1631a8fc4a0df176431a8fc91f5e)) (q (ReplayFast.packedGroup 6 0x2cac56f808f23f23a948fd8b2301ba010c49891fd860a084412b51fb813602641d28138a3f3034c56f809b0132023c06c80e1164624c409c87d9075622fc2218b329d4b240c0698de1168e064c3a18b271bca2b7c54e8905128a3a926f2c09b01323792752d1f1166e37845a381930e7a2d3c73e80571bea1d0c593872712062b7c047886b14de29cc679891b1d4a037402189310fb20c1445f82e304ad3a9659580d30136026459180e70272067c0ca83ab1d4a2cca6facde1168e064c39e8b4f0e862c9c393890301a647c459b8adf013602640478a9d01be03940718395164621ac09c8a6700ae31ac37e8df523d2425473e91f718a937d61ca82131a9237d28fbc4510fb222fa73ec6fd2281064e8f88b371bc22d1c48180d31cfa47dc533805710962d5c8fc86f10de6133c10289bd019217d48448192a3f3212c5ab87ad0f6e2d2c5a791e91ba547de425886b16ae1cd439d8b4f164e1edc86e4e7d8136026473e51f5827604e40558106920747d48f4860523e22cdc04f809d08aa259c5468a7112061cd45a788b70f8e21043db8e2e920737845a3809b013221ac1c589031c562c8a8fad1f51d1217ca8fac6ed1bc22d1c3a18b270e4e17f48f4860512ce29c473bc86b07160e7c73b51f390be21226f2c38b073e37928f8cde1168e47ae3a08cde9cfb0e2c09c8903164537862fe91eb23d2378453391ed23de39f459b51ef8dfa360273ec6fb0bfa39f43a984d5169e28d43e88c689bc337848f6c629168537868f485fd23d621ac4258b571bc22ccc4798b4f0fa23a042728e63146947ae37d809f013201fc393872f21ca2cda8f4c6a91685479e2ee86e49b33366459f51e5819e17d2872c54321ca15128f1c7af099a1e142e184be93cb11641d0806723c205f40c18c6107e612b444882eb13ca0d3a8f0c3a106a1477e2028b92a3bb10848edc32f07e947665c98bbf1f462eda8ebca93123612428eac38522c20e0a54cc4351532411e82383d4a3a7224414c878aa3970d4c1a7818923954746197834f239f107420f806ca39b0cc41a9834f0de61bd40c4859723970b440364a4f86b6293a855c33b067a296216dc2db215547263a68ce8a38f0ef41df804892df25bc54851c585fa120c044880ea38718bc7c751c18c7a17ca8dfc599031a01b28dec7930a921dc28ddc5f90dde0d528dcc749236f08ac38e51b596560044007801314b146ce0db80fea3630cc41999116a35f2f445de8eb1174d46b6199884506622ab4196832f1c9a12ec25e87251cba08da8d3caa3164224a23cfc05f14921e7a681c44b18ba0d8c3e38d02a1ff43fc33b519196460044009800f141d440e87b836306ca086c06f8b6ca1ef32145f54cad861a266a004c009195943a600490e8a18300248604cd18012334286ac00921ed3fe600490d4996300246584fe980123fe27afc0091fd13d360048f4c9e8b00247a24f1d80123d7a041c00901052bde0048af69dcb0024772491580122452040c009010100ee004803a810b0024042403d801200f2652c009194900fe004803e955b00245564ec180123b024c8c009132131ee0048c7a9a63002478e47bf80121efa63fc00918fd327e0048c9e994f0024653406d801201b2633c00918cd34ae0c6818107f12bce06885f492b70024579895b108e211401e803f010a26f43db87ad19a21f0400d8a150ada34ac50e911720d629845098d310bea17cc8c880cd0dd219cc507872113ae28ac3158a010d3e1cac3e48f8e9a6300245798d2b143a41ac509911714c2256c3d68a150f6e006c4de8cd1108a00f401f86251456176406885f909821ba43908a010e5613946c88e1c9a570024042895b0f5a1f042b689bd19a22bcc4238845007600fc88191911a62330426a8d2b0bf14646004808512b61eb43e0856d137a33445798847108a32942fa8d2b82fa19e46954d318012284c579895b0f6e006c8d387ad142a1e3c422803d007e18948c88a6f1ce234c42fc86e90e4228043e488250bb228aa698c00915e6256c3e087b70036469c312919114e2393c8818865010a1eb42b689bd19a2211c040817d019a19e4515864f0daa34c44738a5ea2070024579895b0f6e006c8d387ad142a26f46688845007a00ec01f862314c246b4509862d232229bc6468cf714021c843749102a35b13548ccc0d10bf1440e2fc85f3001200ec422803f0c462194066864e9ebb1acc45b4af39156256e0048845007600fc579801b233219f45159103143a469c4ad919114e2393c7ae8a610c46330434e8e1514253d760049103143a2bcc00d91a7233228ac4ad919114e2393c53386fd00ae021434b85e50d1e275c4de8ec1054a19f401d803f004e00bc01c801d0d3e45c470a86e10dbe284c0de8195235e468c50781cb038e377452f8f5d14b20cd447389dd089a28628d1c6490265440e88b910314c1445e00488452345440e00491990d32020434b88f103b2297c515808515e6179434789d70cfa006c01d803f004e1a7c8818a13235e191c2a1876313ee0c3c0998a0f039618ac3708a2d1236427c88b88e31431440e00491990d1e275c515869f0cfa2bcc00d8845007a00fc31385d91bfe289451384551ce2360450087210e4a1c9c3a687c7105627dc1879102a33326f48cc51ab8b1215aa8d3c009108a00f401f87270e5246aa8d2c30104dd) (ReplayFast.packedGroup 6 0x2ccc1878b270e862d1c3e887c916b62d2c42c88810f5a494a7e1c7391f85498642c8848a4931014884521d899e17e2092c84b16a60494894c759013a02646c550b7819e41361dd8352989f14246274d8b8416362a74dc20b1b6b0ed41a74d939d5202ac6b545178a2e18024fec85705c7223442441259c522c9c1718d93168e1c9c6ea8b370e722d3c4748b5b024a2cac47a8b3313da43241d9926093db2d0c4288dd5164e01f403d807f0c4a192c31e8b2316760e640e586a91b6a27f4284871b0f8e212445b8a911526393c48d86e1206227b26dacb271baa2cdc5918043167624745a1807b002e133c08085f91a1602e421981211d3634e2092c2e30e4e2c9c6c98b471baa2cdc39c8b4f11d22d6c1ac812510a201f403f904d0f8e3e0438e82370032142431e8db4824b24745a1869d0d522cec754863d1dda04946b5504d964e0b8c6ea8b370e722d3c4748b5b116e2a3422a8db50c4a192c31e8b231bba2cea6dacb2705c6364c5a38dd5166e1ce45a790c9077e49826c9c7310e662d4c51acdd5166d0b8e1718e2893db1a045978893167d16060f8823685c72c9c44b8b4300fa018c0328dd5166e391c59186350b0218f459d89ed168e1cfc4288a3509b21c8438d87c71b6a133c1718b2b046e07c40f488490de61de43e288e916b61aa477e8db885c71cfc428871b0f8e1c841078b431baa2cdc7238b230c6a010c6e489bd01420b8c5ad904d0d5236e45a78a8d15222a4c47a8951021e393c48d8b3303960e6409086e104aa364c92442e391d223ac5a78b3307320b8a6dacb270b0227b45a3873f10a228d426c871b0f8e18f459d8dd5166e225c5a1806300ca1bc485b8b4f0f8a3c343ff8b5a946b2c9c2c089ed168e18f459d8b431baa2cdc7238b230c6a010c51a8b4f11d22d6c6da851f098242da03bc20f00ed42de39f86f11c8e2c8c47a8b33105e0e645a181cb0e7e1bd40fb88511baa2cdc31a8043123a1c7410782550bf2263c6e6c0b91ae604826dacb430d52487251acb270b0227b45a388510e7e18f459d8b431baa2cdc7238b230c6a010c03e807b00fe176429089e91d3e015c52a892f104a2ccc3e38f810e3a142400b8019020208dc68588eb086634e45ad49ed8c7a2cec5a18dd5166e391c59186350086139451a8b4f0bb227b46da4a358c7a2cec51a8dcc9cf344a451c4a359baa2cdc7238b23123a39e45a183990396139431a80430d5242da2c0cb431baa2cdc5938e47164618d42c090c9168e28d45a7875111d23bb443f8b5b167623d442a86a909ca2ccc595898319c23d5251acb431baa2cdc7238b230c6a010c48e85d91b6a3a7c7ee8521098228d48e08b3a9b6b2d0c2ec8a55125e20946da8b32a1931cfc428887e9b6b1f446da42e39686176431a8043011e2a74171458187162d0c6ea8b37164e391c59186350086023c54e9261169e17641dc8b3305c7072c187892f14aa296c52e810f1d3e393c48d825704b23f7429086e70dca126424b90d905c60ad42c090c8a09b2d0c6ea8b370bb2391c5918635123a20947868a5516763a7c82691c0a4c323a46e68b5b16860e2c5938dd5166e2c8c021891d00fa01ec03f81cb074e2cac92f894d12a2015c4e69235130626348188b3f0d3a2cec597889310a63a9a92fcb431baa2cdc31a891d0242047c05c80df1d522cea481c90310fd497631491709383108445844119382104292dc0cf0bf1496614c8786a3db18948f691e4a4af08941c05255877619240678f2ca4a701f403188b10f0e1084570829aa4a30ffc6a1524f933e196a926c0db023d492e91b8676a4932d0c0478a9d0d121a2c4a0c90f128202f2527c42b16ad1fae52787ea9a5f215c3fa8d2ea48f0d9c6b18254a48b23c45ab524380f601fc424861b111e1b5285bcaa7129a27a409090b70a3d490615982b9093148fe2c2857f0dcd48f619690d0a47726d46a44a0b94162a328edc89323b548e643985f29467086c519523780f6018491b80150532057a91bc07d00c626f40ae829aa46b1a8c4c15233897a142a918c6471a9948be354862b190e37b47aa522d9baa2d4a915c3b11e7d48a64308d94a44f1acc6c052258e6e2c9a481c85310aa240a911c8911c6548861c88368a43f1d0c5934cad860e32b27b9c3831ee60dfa90ecaa713d1486e0698d0aa433330c24052178fb2114445c521581ba1af4302521387523aea908c15d241f224c33b520d840a0d52905c73904b7010c1cc825aa41322443c2520789823422753c6771d4e2122902c1f704a9168e2d185b11049480e2b48672989b1d0c62652018882321a8ffc1c10dc147f60608130a3f70acc24842638712098c1c151f982ba0fea8f6d1ed195547c63168f8e9cb7072c72d51eb82ba19e28f4c0b902413a9639591c29beb3c1c11b4de58f222d2a6f0c0b31091240e04d809900f647d20c9cde1168e064c31691eb166d064e6f08b4723e22cdc48180d303261c9c3a18b271bca21ac53889671bea47a484a4df583261c9c48180d31bc22d1c3a18b271bca21ac53391e903261c9c48180d31bc22d1c3a18b271bca21ac5378cf31bea1cf45a791f1166e015c752897f168e2cac42f80d315be2a748fd8b2301b2010c48491fd1f520c3c5998dcf1a013a968f88b371bc22d1c0c9873d169e39f402b87271206034c3a18b271bca21ac5378cf31bea))) (q (q (ReplayFast.packedGroup 6 0x238c451891d16961e3c5a18b4f0bb2290c428885310de2d1c7258d86948704442678e8680c3018c03280611486499c70f88f10f89290e03088f500c22d3c5218b4b248a36663c8812494873664521807d00c601fc6db88111c5a211c3c38e3583e626f419e829a9c5b04440308a431b32144c03f807d1b6e20447168b5b168e2d3c3e8872b0aaa2d0c2ec807b1092223c4418b3f16ae1a8c45b8a8d152237dc727881d149e2cec31292429c5b247403f884310a61e1c5368e35249536de0328d9900c201f4031807f0e7e21443798e2d002a368462488491b6e0a6c44787c70ad61e226dbcdb71092220c5ab4e2d840a26f26dbcb43169e17645218b5b00c2247403e807b00fe21244478b3f0daa1a046c98b3b0c4e36e468e918c9b33133c0884ce78976006403e806318a21e24448829a948723ac030cb531c5e239c5a9811100c601945ad80610dde499c70f8b4f16961f1439a87cb0856240c267838b1b420d3a030cb5316b62d0c319811110962d5c2158e85099e36844798b4f0e6a01845468d5d1bde21ac593838b1485293e35186810dbd0186215908716862d2c0308e771675240e5a186330f1e499c5a785d9104a160e673886a8223160c59d811100c60194378878f24ce387c5a78b4b0f8a240c5a987351b322d1c72e8e2d164e29bc7388a4e9b3304443789267169e240c5a987351686176470f8b4b0f1e160c59d87c9104a494c52a4903968604443789267169e176403180651c3e1f145a5878f0b0632ac4818b470e56238c6c3cb4f0f922d0c03e807b00fe2d6c4128a5314a228f402b87711ba6151c34e86a31b31240e031806502221bc49338e1f0f8a2d3c3c786f503ee160c59d8b431cba23c45938b330e720c3c6d78a55021e28bc5918645077e240a517c043073209622c1c1111686018c0328583168e1bc43c792671c3e2d3c5a587c50bb228bc72e8b270e72238c68bcb4f1a2e2d0a517cb4302221bc49338b4f0bb2387c5a5878f0b062d1c5a98735145e345e5ad87cb1c6e39da517c06300ca1bc49338e1f0f8a3a1437a8857110217e41a388488b0704445a186f10f1e499c70f8b4f169605ce2ec872b0f9228bc883411196861c9c6c38b3b0c4e04445a9891d0ea21d6439f8b4f164e2d1c272817316b6213c68b86f7040a36dc300817316b6213c03e8063141a1bf464691070b0638fc5a54db7968601f403d807f0d3a1a7c59f888b1d4d345e5a18b4f0bb2018c032878f1c3e2d2c3e2910711e237dc5998a55125d160e5a1862709ca17644f4852114a205cc5ad9107169622243c387c7207a20aa0b9c4e5168617643138adf011e2a7435487d118d2288452889e902e61b9441588250a42146c182830f0616160c021824518ea1c2480b8c8d032e2a3c45f41119b0e2cec393851310ca04443a1873d169e345c3758db716963a445ad81930c9e3a2492d4e9180fa018c42b87ff11121e1c0f58e3f98fa0a6a6dbcb2716862cec313809b013201f403d807f1c7e1e543c9879116ae37bc5378a6714e239c402b8c6b1c9e39dc5ad88571102410c34f8b3f1d462cac4248395065e0ccc1a3833f165e041c0988e911b6d410e5a185d90c4e2b7c0478a9d02e61b9449088e71666070c86d87cf0f9a24b273bc6a91ba538fe0928b57149e29546ae8def90d60e2c1cd839f072a2ccc5918b2b08560cb48794d178e4e361c0888743164e1cf45a78b431676189c03180650dee1e3c70f8b4b0f8a293c52a8d5d1ced293e5a185d9125e3f0c6f741119b0e2cec43287270a262d1c5278b4f0eca345c0888cb5220e2d2c37b8e1f8f1e1eb482141119686176459d84e50c4e027404c8a6713d221ac290838b04d6083c6d290f102222c8a68bca4f10ca144c70f4a4f9b0e2cec5a384e51686189c3938755164e293c595839510d6086c68b8a6e949f1c9c6c38b3b168e1d5452791ef1c7e2d6a751c85b1d4549ae3138d80a3df2d0c31386a910d647bc5334a4f964e0e2c1cd839f16662c8c19690f31096293a848c6a90c12338469c4d879b0e2d3c3a887550e7a2d4c593926721220e2c1cf839516462cac196886101ea49a437b81e923a942466c38b4f24ce1d4439e8b470eaa2c9c393807d0dee081411c90910bfa32ac92d5269865a218407a83a50709424693386f703ee2d0c5a986331646010c67f821b16562184591804316a62d0c31985fd195649a459981cb1bca29c46b99091024149a61968043168618cc1d083850702034c219846516b621ac5378a6714e233cc4f780571ae6095445c88bb023e1c0436d8520a4cf1e3c3db9042a4cb22244244d878bfa32ac6c391c116a5361e3938d8724a73574716cb430c663794599886b071617f46558e2d0be62cac31f832d16460e7c593820b0dee0d3c3c7842b208704945ab4de59c2e21aa6c3c865102a410c47e8d8720862ccc6f2878f0bfa32ac42c925311621bdc931c3431091494e8218865102a23fa6f2d25316b622044448de516ad494e5468b431b8638ba821cd870f1e2a3471785fd19560184441842b208501862fe8cab11ce2d6c5a1807d00f6018403f80651696374c351869d167e221467c8673116215b420d801702bd361e52a8b430bb217f46558727024a20944168b570f8e494c9318b4b0f96361a931c07d00c6220c3d6878720861bdc0f5841b0535494e3e385fd1956) (ReplayFast.packedGroup 6 0x19240c9406380c61bc2032c07b16a601fc04e8b27073e2c8c1ca8b2b0716026c04c80ed23f9018e209807b16a6027459381251676240c5a1806300ca499c70f86ef169e2d2c3e2809f11ce37bc5ad8a6700ae39da209c07b16a601fc04e8b27072a2cac196838b00c601941a786f30856499c70f87c4813b01fc1c58061166e027404c820b0eb609d2092c07b16a601fc0308b37072a0e7c5958b230c8637ca03fc061166e375403f8b33024a2d4c393890310d6299c02b841311ce38ba309c3a108ca0e02209c061166e1d045a38b430ea62d3c5ad87d1082636e459d412596a6018459b812516b613545a1841316761aa448186f1013e499c70f886b169e3ca45a5412580fe2ccc473812516ad104e2fe8cab00c2424c59b408f88960d8a03fc07f00f62d4a03fc90300fe2a346ae808f00c22cdc43584d5013f1bc437a9267041648945a7408f80c22cdc393875710d62d4a03fc90300c22cdc0478b2b00f62d4c2098cab146a2d5c620809f0e4e1d6c3a9874110d62c9c5a78b4714de29cc1878e71123601fc521409f946a2d5c62084131676018459b809f0132337c2a2853f0c2613dc7434cdf80c2398a620cb431102370c5ad441380f62d4c7178c41168601ec5a9808f1656240c0308b3709aa337c74285f90de21bd432480b924ce082c5918b4f164e072c06f87370826046a620c07b16a6023c595890300c22cdc393875b0ea61d044358b27169e2d1c537830f043639c4679825100fe07dc597c4d50ded290e45883ff084244245974a3580f638a2092c1250f1e0184732490380c22cdc481922c811f018459b808f0c4a240c5a989ed874e4202481cb430c6e47b4591408f865a01ec5a9808f1c5e018459b84d516862d4c2428e8512061bc4393875b0ea6496c4358b27169e2c8c539830f0396246c24c83ff1162220447e490380c22cdc26a8e85211e2cec5a192671c3e2d3c5a58e7716b604464408848811f018459b84d51686216c4308b5b1676212c5ab808f24ce387c5a78e771695023e42f8b4700c22cdc3788753169e12145a1884310b621845ad8a4316761aa43e88421117a2cba03fc78f1c3e3a0c413407b946a01865a1809f013a0184599808f24ce240c5a987510de6210447481f70f8e2d6c088807b1656215489483a7065a2c9c43f862500fe072c1cc8043123a2a346dc8ea0923b2544087811f1966095203fc9031c922d4a03dc0611666240c5a99129164e0e3403d8a8d12a22d0c7238b230396010c92f407b92062d4c047926711d22d6c04e809f0ea221043e38b4300c22ccc03e807b00fe39646dc88b711722cbc59d86a308822cfc595848f912648a2088c90316a644a45938733168e240c5a98851011e499c3a886f3040a44a42478b5711d22d6c48e806116660444289807d00fe133c4de80c91d5217d428489ed046e1c82481ce2f091f023c6df8c4116860184599808f11de2d4c933811100fa01ec03f8903091e299c02b8e851162108459790711cb21a7435187c7167e19cc67c8a87097648dc3c34903811e23bc5a99267120531065a180611666023c4778b5324ce01f403d807f110222144438b5b167e2cbc3519071151a357424789038e4e1cec86e8b26891f2d0c0308b330c66023c933886b07362554593408f80c22ccc0888513168601ec03f8b4f011e2d6c6208843091e2d4c4818b470aaa1cac3e88ce716ae22146e186d5151a37dc40e90cf1675339e0478b5b091e2d4c4818b47169e1f446208b4300c22ccc03e807b00fe36645a5888f11222cfc59786a30d0222f45488e4f1c8e3f24591448f9882023c5ad8b43169e17640308b330c661cd47178b4300fa01ec03f8883110a370c5a58b3f151a2a3c54887cb0d4635747388e4f10d620ac24786e4920731044218111099e023c48180610a2601f403d807f123a1cfc37988fb1106221440786d51f021c7428481e91b2626f2634c8a711f5310608884cf011e018447e8c4110a23a1a620cb4f011e2d6c5a387d10e56044403088fd099e2d0c2ec84c1188231a46738b3a98d3139428d8c6913d1339e4298e8698832d0c31a8e4895bf0cec4244a439162247447e408f8222133c5218b53109e023c5a588891d0d290e481808f1696290c5a38b4f0e6a2d0c319888900c2176408884c1099e368493088491676216c2728e8b1881290e444811100fa018c3ff8ce70f0e38d47a1408f92062d3c6cc8b571102023c74288b0811f2d3c4818d9916ae238c5a9873514861e4c3ca8b430c66018459985d907fe345c5a3808f164e2a763a190dc811f2d0c56f808f153a0c3c1cd886b14de29cc738891b21b612643e787cd18ef070c63b4d17968618cc6cc8b571102176408884c119ee2cec2678da124c133de39a8cf694872d0c0308b33169e17643198a43168e1f244128a551bee35748838de51675290e5a78d9916ae22044818e851162215c5a186330bb201846c38b331bca29bc9318e710de624bc90f4903968601845998b4f0bb20444260806300ca387c37487c51696290c5a986330e6a345c4408d8710b2379470b8a6f120627bc3e387c90a363c0c5a34d8782221cd45a186330bb2130459d8d87168e33de67b84e51b21361e08884cf10ae3a1a68bcb4f14862d4c39a8e1f16961e3c5a185d900c22ccc5ad8d170f962cec70b89029487018c0328e1f0f8a)) (q (ReplayFast.packedGroup 6 0x141c231846125854b3628287249283151c25f417597ca2ddc4d58a711c9e35cc3128b5915b6303c0e58b53024215f40ba8940a59706e42e282fd2593003c0098a18856b17140dc82fd0021096615a830904b14b1e07d8622a58b118c03f832d074211846db8384a587004495b52c1900620046db52bf8fee1fe46db52bd9322210295dc5691ebd4ae619683a31d754ade2828507001e00fa79ac2330022202479a52b58026003c0088a60a5670cb41d1928a9c3f1e4470f52b1846a3fa431152af814603a2956c40320f5171e2ab85c70b1e12fa955c737170d3b9e4458ee69aaf18dc39b8d5724ed43063fe87fb21814aa61398271058e0ca2953c889100a23826d2c32d07463692952c39f008621ac6ba811c99ff0e7c0218cfea5470b1c19352a191020c5294fc3251d854a761028352a53720244058db6a53308348e586f69ecb3d943114d579aae21aa94bc46f111a238294ac33306622862949c7d11d014a461768326a2671f8c899528f8756349a620c7db18814a360658350a51708b442f8384907720ec41a82d2a51310a4213806ca50f3aa48e081890b2e01b2942c6770ce605542b0806ca19f214c8674f1b9122108c78d47638ec6191c1d8887ea5070e8c19691caa5034a045b1839116bd4a061ce8397172949fe161829ea4fb1f6c7068daca4f723d45f752798f5e1cfc7c0871d1d1207bc3c65277861e427a7c1c71d1f061c8293ac2050ded0a5614a8010a4e70e847ab5271846608943b2512d8d0244b220cc419082e01b2937c741013d49b6212842300d9499e3ad8cb6a4c715244cd525f99a23d2a929c34f1c220d528fdc4e50d662f5a8a7c2b923f50ad615a914ea4970a341fa51bf8fe21fcc007406180c246fa8e3c061238d472e03091caa3a301848e851cd80c24732874c06121d1430603090c099a3018466850d580c243527fcc0611ff132c60308cb09fd301847f44f4d80c23d327a2c0611e893c760308f1c9dcb0184772401180c20042007c061001d004e03080129ecb01847b24ec180c23b024c8c061132131ee0308c7a9a63018469847bf80c21efa63fc06118fd32be0308cae993f018464f4ca780c2329a024c0610091012e030804a99430184650406d80c201b2633c06118cd466e1fd83f50362466a922c4fd0e3d37c61d78df0a4870184348868d00d948de34f8d80a467033c916c1870be948961ce863110d538263168e08a43f0e94004c0cf001148064408885180547f61678354a03b0184009901ca3e3223c3c24e8f80c21b1c3648e8ea3df01848f786cd0d96003a8f7c0610d9a1b2c0088f65143947b60308ec10f89478e030820b21ba1bd42cb91caa3bb309c2208bcca39f32d475051b9973a086c60251a9861e095c08789cd2491465622083649d931f443958ec8a31301848e7400980c243cc1a9800922d30b348a3c18d0861193616882cf06ad14ee030874b0a7e14ec3268048a277186c311864301fd44a6030806d18fe1574339501f80c2004c80f4d9380c2217c1c287211b261c72883c20b06a543e676d8824a1d716fc86bc67b198e19cc865c1811b85425e30f9081815603fa821c88d08e20fd417b88e09e3f06e478f503d89c61734290502d908a405e390871b1fff0bec11b4fc1a12e181a7dbcdf90e093d7e3c5878505ee0a6a7a8c0610022003c00989dc9e930bd414d4f3380c213546a986f10dea2a942cc82cf00d93b4e428913a9d4f28dc4b386270d523602750c21b0e661c1a748c4e50c5e2d0c745ce7f0c113a262dd84bd0ad53a1e00c85650539088612182d90441333e3a78cce9d0b03ec1c44e8383fe3d22732c08701161424731c0170201395e40588e09b8706bc6e14e4b8e7a1c72724c7410e39391e0aa83fa9af713ec30d47618ec235ea71fcd1d1a7138de07c80809c6b06d405b4e2f8b6a40b2716c44b06d538a626c8e809c3f39c44134d558452355270bc1c320f537ce11382709bdf08d438e4de58b8201fa6eac58b0ad9370e058815e9b7f0e3c21a902a9b6f018400790c09b4b08a41c041db83b2076c0c18047026d368617e880c9b3301840088013001e292a6c9c1b51941361e02382749af7011c1394d5185f601f6030807c891718bc2454d33890a43e268bc38f24012b264238ac896a718dc5a94ac186722b0267bc06102fa01b2245c38d0915339e01b90ea99bf00d47db4cab8c5a33da620c72f23e12d6e3e48ea496af155c8f141cd81260732563cac71f812d4e1ce8e5690371ee440d44c3896a130a5a7c5c51da52d2e39d8f50922b199448a4b4790ba35425a1c72b220d2cee3fc91b8966f223c8b44b339122451a0d1c09703452a7e4288a9e958321845604b2b910e4772593c88f1e652c8e3ff919494870cd486b4a3585e63ffa4dec5bb2465240e0f591a8882702c4865419380c200440078013140104960308011001e004c52f409f9a66026a04ec0b12311026e030800f002600445564099971a08b460a407f80c235ea03ec0111ebd01ee430884880cb21541d98d4680c7130437c406180fe01ec5a9809d164e01841cd8b3280c301ec5a9807f013a2c9c1cf8b230716049403082051b490186032807b16a601fc04e8b27072a2cac196838b00c22cdc03e89bd0992018c3a0823901322d6c232885b0701026603d8b5300c22cdc04e8b27024a2cec03f839f1646) (q (ReplayFast.packedGroup 6 0x19dc79b815f00ce3d2476a88d1210711fc9a884829e6f223c79b800e8ce319c444993cd11620f842118425210601b29e6c37d0ce2224c2198727099e4c549df815d07d2212446e80290ea21cfc3ac88552797296450c8a15003627dc50093c9a7064f1e6fc8cdaa78b224c9e1c3350911433618787c90f2243329e0c00f0b7a47ae44991eaa77f224c644939d0ce54ede9448e1b8666386a9a8c32d26a14e9e3b583d49a1b307c5d38c171f462e3a338d3b7274e3434241808b150e19c4376849d093e0d3c1ab88470a6619e29dec12704d547665da91d916f5343633886ed065a0e8468653bb88c21b049cb53938c3e4e4c7dc53b9976a1f445dc53b79116135c98a93a70a6619c43769289093e0d5a87bcb9921ee2e029dacc09180a301c5ce938317094e869448354a7170f5c5dd4671a7164e9c9d0847f01160df423d86ed099e020c06485f50ce24ece1b8939a8ce30ce44248671016e184436b53b197de4cbc3054ec989ca3b229d7c0c5016d4e2e9d393a108fe022c54386730cea2214299938b0be94eb66158c1d17c22fc460a8cdb09ca37e46dd402180422a8a9d5cc210f22309a9d0c8d327414ea65e18bc117922d0c5e653a781122a1c9b053a59796336c5e453a191164e8433b867303622a1c9d1c08b08f14e86445837d10b6212433b8673016a4e729cfc63d19494e7654384bb01094e6e1968352a73319d429985f4a72f003c995d32b1b314e56430861f0c3636dc9c9c0fb0a0200fa294c52927214dd69ba9070a6ef02249bb5391897214229c7c49f093a0d429c6cc1f0fb6305a9c5c87911f14e261dd8350a70f1d344289134a70b003c00d5383843631ca9c0c32d1a6914ce0568532a6ff01a40358430a6f70804169437d86fa4ddc376937aa6fb2f8c60f8c1717e630945ba8e91174d4dee03f801105ea0cc40fa4e9181be3a429bcc60d0a114dde0dc81b10cee19d44478a86a6eb3e44852537386760be49b8c29303e94dbe238847300214db66fc8fa2a6d722ec45c93410fa24d0a9b4c2fd05ea1e1a9b0c1b9036219d29aec84703e94d6e19b935101a20804036453382fa057a1bec08906fa022c2998483066e11fc37684d726a143fe6188be117e2189c605453386fa022c044801511161b1c632867321fe16ec2df815f00ce05f40bf829f11624d6c29985f4a6b7222c26086ed0bea4d749b0936310f24d6c9b48c2917c62fcc60f8c0d182e32ae2ec8caaa6d3212c60a8be1183a2fc4605936796864d964d78ebca6c7215c39281f110914d863aa873d26be0cdc4768478a6bf21240fa885b04794d764458cc724c218fc19b8d7ea6b7308c9acc84b18494d5e87488b0a6ab46e45c2535388ca23fa9a8d289269f0e841a75271985a307c93e8c1687d7212c615437d8116224c19d927121fe0fac37687550e7a0df29a6c3b721e54d2e615884b1859406680c8c1c98832f8c5f98c41183d4c8620a88f8a4e30cec449808b24e243fc1f58ca30dda1d649908848a693086c93e533f97c64cfc6125347877a0d3a9a2cc2d17e61aa46065343980a1aa45f55341984e2fbc3548c08a67f30b45f98c1f181a305c7538b42a67b2fbc6138c1318364cbc99dc7db1d014ce66138c1324fa306a997cc1309ca2f7a990c855047a07d21bec1f5047a0df44245271a65e0cec44980890dda43fc26a84d707d60f840aa884903ea01b438a927126420b4c18e8764a66f2fc43548c0aa04f303c8138c2aa6670804999533590c62122999c1f50e2a2122998cb9717462e845cf8ebd17394cbe19d8893119a2122996c42500d94cae425901ca6532174310532782aa214c44986770d8a003c80e918911624c964258d989dcb01b42b08ee4a6470cbc44987870f5234c4723d1891c8d4c8617c8480a63f06bc0588106a63b1a44754520382763cfc0264f4591223d12224c88f2405111e223844918a54c6e10583b506ad4c660e086e10342047a98bc2190fbe1c12964c011259145561979154a62b43fc5438678a6274a541aa53118fe21fcc6db530f898a14fc2c384bea61b01b4944928c9be707f46f9530b8b2a4a22984c75523c54c1e34f86290c014c163ff92eea60721241988333007d4c0611392d0a5ff1c6c3928743046d4bf607c8622a5f7130472e52f98e6a0e6c18792eaa5ef0ccc19892d6a40f39c44f78825240e146a97ac63f23c94bce31f92ed019e17d42ca8ec121d24bc61038356808b07240e58044938b238444088fe88af01e44e28456a5df222447052ed819e453270bce17092d4bae31985831b5d4ba63a1871c98df050463752e787363eaa972c6cd0d9601f296ac7411e654b1e5ba8c2515fe30327b2cf6525371b3436588d3119e026c36686cb253608d4963833725ae1c92963c23507124b5430c8f46a5370ce400782351d093d967b28015258e4a6c23a8477256d4a6e963833911c21c647424f659eca238494d89d525ae188a7b2c47508ee234479a92b7013602147b292e386f61c92970c337010135ee31d8d7aa5bf11d423b8012a5bb08a41bf48d58e9e13e462f46bb8d764b5423a88d5256e1c927b2c0130a023d92922c80924894b6e23b80f106fd247e3fa891ea5b315a48f852d78a0a00fa94dc0fd25354b5635d83891d0a4a6c966803a8d7711dc35d52cb856a4b2a969cd510e414b463a18720a59f03f42318388a587) (ReplayFast.packedGroup 6 0x9a40078807283e0a2c18c8ed500da17d456881531bd109a61be84d5054620ec294885b10b2215c3b288ff18ca222c08382690cee236414a802884d314cc0af85f502fe05ec134864e9bd3193c6f493bd016d14a641d82a318ca135426b888b06fa212447f94310d86233c29482951daa50643b28333007a020c013829b063a3a4aa18c88b0cee4c1429993d50ec933ae2728cea90770a8c632888b0dda20eca189433919619daa18c7ef1daa0a54a1894331e9920ee15187ef18ca0a544458849066600a2151c4d511161bb41be93150a6617d4151883b108a215c42c8765285b4134327483b8a66222c42494151d1a02d436186c702fe05ec327852911fe386498f883b0eca09a61e0813104d212b241dc8cf28510a8e445931506fa0a8c465883a9eb713945378f59991a3a8241dc849016a20ec1988a4a90770cc47ac42a389aa1d54026873d11164c5429985f50c4a04f437687270ce65054543884510b6216404588ed263e08f4327942d1e9a057c0ec801502620a8c1c5883b07fe50ec435884b14d22ef45e88ba7133a3d6aa1dcbbb17c22e3460a8bf1179e2e9427284351d420f5c4b88a38a8732ebc5cc8bc3086a43daa1bcb971b022e7aa1acc0718e63012a19d41f27cd50c6033815301060a6a7bacf75168150be5dd8b8d182a308c5e790e1174950b6543808b00ce054c14f81f5273950ae5e68435174550a604d8f47155950262b090e8815702ac01d428b911e509c2b082951daa0a2ca0454278f0a0bdc3c55425a8461f445d18b031771508e5da8b03173d50860438810a83f201c1458ed4a83b4f9ca0dc15901014b8619c92e0a8335064982c8572609506659386c9119e2c8c42b8ed505e6026aa0bc80b04561c92a0ac8e1282619caa07c207069d4cce19893330402503aa09c5bf150d5046423820103ea503e1618354a81b2eac2208b92852b0a5476a5405829e0564a02806ca8172f4c5e18db9178d5026036829b018e020aa03c67327f219e2a02cfed0101500e2998354a8032fcc60b8d8117c54ffe21a8ba6a7fb2fb460393e91a7108be1c18381007608bc6db53fb9f2240a29fcc1b30a654fde5b3862d16c94fd64308620a7e7112c5d253f1977a112c5d353ef977a305c60f8ba70fb631729f6c6751b86098a9f5cbbd08762f429f4cbb708762f2a9f3c00f02bd4f969f287d10f9630429f2cc130fb6306a9f1c3b906a14f8642e861aa7bf0cd48f943df90ba212419e833b19490df61ef837d0be2165437690829e631b1c4028f30a7b71b0c7365083865e420a9e9c89326d20a4476a878b0ace20429e4d32514394ece6158c1d171a305461193c91749120e5d0879117450f7e1be83df111e4da49d98482a777223c70753b3911e00641f48b4f0372004a241d3bb07be223c9b486ed06fa17c49d9847b0906480c422849aa767223c9d953cd9b722eba9d9d3b31c314f2e4319202a7770f7c447936906fa4f2c1f493bb109e3864427920327bd4f2e33188df23e14eee1be83df07d2490c34785f109aa223c9b4859527764f6c1ef888f1e6e4da437687ef1daa0b0c1aa8357108a127c9018478a7773cdc42b87430ffe2b849819134a4072124570833301013cde42d8e1887d3223c00b856907d10f7e26783df03720df433286ed09aa17c42f593cb27761cfc90186d71e6e0e9c9cd52038372214c36088490a1618841bc8d7f08f60f142519202a7774f2c1be83df03721bb42ca93bb0dae022c79b935108fd4eee9e5837d0d1e17c41ef86ed0b2a06e447c93bb276e126c198808309054f2e46983dea6ef020c23c4425908a0cc41998ca487bf133c1ef43e1831606341aa43df8dda0df42ca87270be21a3c1f083df084a1cfc3ac93cb26ee11ea9e5c6ed26a223ea212c5f109aa1bb42ca84250eca47149ea847a9e6f022479b51c587464e6a212c5f10dda1654212847b238a4edc24d884506622ab2212c5f10dda490c18a832d273619b41aa836d06de02dc161935d084a28721efc3e106fa17c437685950ea24f2c23d93b709360f7c423833127994f2e2ca93510d1e23e2212d2430d1e0cb49cd835506da0dc41b782c31c324d74336884b016e292a1f0c37d0d22222c1f0842527a64f2c42788491d1a19ec543808b27bf23ac23c53cba7960df434793dd8be213542ca93db8eca4f5447f53d9975e037c5b053d7983e2f8c5f98c17168630929ead28926354f2e445837d24861a3c37688570e7e212447f8467094212749e582d2a7a70df4212869111da222c1f0847901162a1c33d88cd1cd2057a9e5c33105454dde219849b26ee0cc49e54425911611d442d84249aaf0e746ab53d1874a4e6a212c425279f236c42453cda73a19ea9bbc33309353cde045848291bb186c30e88431b8619ea46dc33706720212338cc0d0c522fca212c3e1150e003c1f4c3df0cf50f8604481b1150e19ea1efc1810362057a1bec37d0ce2223c79b86ed26d20f7c2679377084a0f849e08085279a1d4439f88111daa0f9c40943e1884a223c9b48c89250a19dc042829107c20fa476a82d3189220cc3868810884b223c21288df11ba3b541f38848884b223c942867705220fa476a88db18910f7e8438423084a0f7c03685890f15420e8c483549e6f4ddc338888f26d21bb426b8f3721054f3600780289e6f4ddc338837d0dda135c469888f26d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a739ce73116d3a9e753881ca8f7329457b4eef86763bbaa3cc8930cf20f943c5424986760922a3bc6c9067a057459993c0a8eb4f9445b5473912619cc33b858902aa01b29b8cba108822f2a77fcdd30f963bfa118c33b26e208c40084423884622c2a38c28d03e9122e60c8b9117ca2fd45d48bd309162dda4f1ce6713c64f5aa36cc250f9630b28eed1dd1745492e5e48441173d3be6a1b8b9886fb01b420b924a84930a641fe40298492224c1be832f005216542f8924323123be484140298492224c014832f0dda135c424887523a100a612480290bde51b2a37c32f082a4d32a36c6ed09ae420a014c37d0492224c4e085f501920344197889309ae462403683f5051a00a2a2fd45f0ce504be1aa812f069d4dc69b88010a8d7224c8e9808528c747c4a12d4271021502ea1281008da7022c36953f3846a0e02124c249110a1a3ca0553dda65e2fba9e6d3e51c162a345478dfb1ce23e1c9984e3fa67e297c9f293cd151a2a3c5498dfb1bee39c448d9439276a476499893f7163638fa989d3ef1859283ea039315150e09a604485328493135c12487570eb21cfc376826926260ee49db935125120d5c1a780cf252a46c419889dd142628044fb8a6114b2283c51584e508960e4c917533397962e846088a7517114c4e12482691d231d4447d4e3f990e327252fcbbf1832309c5c88bd321c22ea2134c24914be1cfc1344a5f91c60922134c24911d609a2334cbad176a19a45dc49ff97ba4e0c5bf42698492222c42788490eb21d441344669975e2d845c98e91176d0a8e5e48435173d09a679b8e69066227dc4ee801b14b2297c50090e114950926134868f04d217ac2ca86ed04921cf43a087430be2490c151866928ca2f846118c0b0bb230ac5dd867d179e10ec46e885d084a0d541a988490586223ca3593f291bb302c87f8bf11c7e4632334c2a3049209a43a085f10e8617ac2ca86ed06fa1c9c334946325124d4487f89ff262519a692186910e821cf433e933310ba10941aa884905920b0c33486651dea237438b870f0a0e0bfca088aad01f2026a999d34b10962fcc6128c0d17c64fac3548e3f1bfd0a8e124873d04d217c42ca86ed11fe519413482490e7a23fc92185f10b2a1bb444593b726664462124c2a304d217ac2ca86ed09821c9c9ee87530eaa17c49218249177630546158b8d28ca2f3c21d9469084a0d541a982c328d62e9410d8eb31362323438287c71daa36b460e546b884a218470c86651dea03ec1b981f5143951a66058be1185643fc5f894431a7233846c05465a76e4e841988a1c8493490c124934b10961094a318bbd182e2e3c6068be317a24fac1aa863307360b0c4358a6700ae396466d87c71daa307aa31c4252741092687f934b1096305c5f98b8f181a2f8c27286a9280228344b389ef191a29c428f8707049221aaa20c7d11cb10a8e1be82690bd61354a3190ff0a1a17c42ca867d0dda1304a208bbb17c230545f884e505461d545c69465174a3d64a33c8ed179d3d667598f5913615196445885b22ca212474783370672020a759c21b1d650a8e60a8be109ca302c44587270eca17a461185d90a3627a44f78cb5144e2d0c37393d5183a2f3c79881cb054641345b9544186fa09a42f584d528c643fc445872727ba1d544258f37182e2fcc5c78ba717c63d6ca2053dda7ba09a2a31c85927b63b9c2e1850a9ccf305c5f98c25181a399c5f1546186662872a2fc60f109150c613b8a98a81722c426b90e884d309a426b888526ad46fe8388ff3116d09a61348727237e50c439e875528164d2ca2d934b28bb212c9f7cd0d1bf24fbaa2dcbbb183a2e3460a8ba50fb651667d18df918b94fde5db8c1f180e2f2c5c490a516dd42f69fb90bd0c622f52a2bcbad08762f02a24c8bb28924fa2a2ac07d1b6e0dfaa24c7db2891514e2e0850aa7931e444134db5a51236d2589cb1327922edaa28c3ff01720d52764c84b184a305c5f98be327e23b229f9cbbb183a2e346148c2b18462f3c5d287cb1cb23e449244e5f9cbe2a329d9cbbb27e64ecaa27c0b10075512e6718a5a9ffb3ff45df53ad9776512c9d6544d9096305aa25c43b179d51265da843b179150960db942493ff212ca208c0d17e64fc453386a913fd511e4f78fdca88b11045d55443a66e30aaa20c84b10d62e3c1ca8ba6a87f06bc311543b97764fcc9d65425835e19d29e5d425116d4f266e98bb8a37f1bb4a1884d722da4f2ca1f943b0fe646fc00893c8a87f09a447c53cba816135c13494310e7a223c41894050cee1b149e5540b89ae09a4376935111f14f36a058e59279a2ecaa1dc295287550f60c7806ca8774edc014417b82f63a328b6c88f0ace45b2a18c26911ed45ae447856722d53fce7f98bcca83304947a890712591449619683a3069d37a626b92888547211419883332406020c9954269911609a44588de905464ef40bf8e8d1092232c89253bd911619dc33c86c7150d37a6445826911624ef44678de923e14ef64458269116244963398de98b1243a2568cc05103a2f6246ccbeb1bba2db241dcbed1bba2dba294cbdf16e22e8c9978eca856720ac159882484d309a436482a31116449433b8589280a2324134888b24050a8e364808911162a1c339428b801e054ca0f806c84d3135426b86ed0546319441d8529108a215c42c876511fe) (ReplayFast.packedGroup 6 0x30543e88ba518ba2a3c73894dc9d9333ac5d28c151882308c3e88727091e2eec62e8a8d1bee38045c64ceb891e31049e987271d92212ca6f875b041647145f180cf16ea33ac4d5839d17a24d44346940729d3163437b4ceba92e33aaa6fc84b182e310461287d11d924f4c3938765181a539ca728a6700ae537c45b54e78c92310aa72cb750c6e5332a6fd49726893fe61058ff90ded5356076803aa97f18946218ab09d93310424793d30e4e212c60b8bbd184a2e9c3e88c5d151a37dc6ae870504362e3c3ad8ec917c64bb45ba8397135552e637587af239516b606583568b47168c2d68a551bee36eaa42c6230a5e187a675cc1717c630945f987d119d551ae3128fbb157931069e98c410f4a1bdc106848f040a3d7c2b0908b00d9516e7348a00a7df39a452c508b81a2539a2bdc35b140a15ea2efc219211515ee28f85210af6177a620cc41269507160e2899a9883123c3a987550e4e516c60b8c2927de525c9a28c40a8c70a0c4d5545b891e1d4c3aa87272866212c60a8c1d17c21f6ca4b8bf1103a32345479337116d50ce425945aa7a71ba4014448f891e23da857c5d9215d477645d88b723ba1f44925532b8cce183c2f951f9a7ca22e28bdc41722970b141fa50c58d3a308c6158c1d1ba62a3c73894de891f20d42474f09a90a30aa644d2430ced20f6784848f00521bdc102883d08e211cc86293c119114316631932a907b00a437b8205041a0cbc7848753091e452c8c488390b3620f4a198848907b46242ac820502ba056c1f28f370eaa08ec99587fd01060bfc2ae883d2189452e19794b707ea05740aa829d18c601b404188490aba12fc42c850e98c752fc6314f09805245ea695cbe309ca2fca488c5630cf5123e247802912221bda57bc33d23f124464e0820d18fd123e014848f12223c2457b8d2b22d6518c2b0866f0ad2287419e914b264f46241fb514ba6d206e480e4f098676474c14c94b90ac2159c76a820300da20440aa9369049134aea7193d314392bde488848f00520cbc37b820b041a08148a594e3189234ac8b594630ac2198c8c4806d1e123c7c99393c115ed34ae42594e327a651ac52585610ace0cec14c81f504063b54942806d10224da469553d3867a0574a698c890cf64f4c9b485610ace01b4a6a800ea9c715a425f91f10b86518aa5cd1d3053207d42b38ed505f62042488d34b091e4f941e580290e4e194437b820b29721a74a3a8a8d15162a3c6fb8d5d147a39c4a718c15171a308c6148c1d296a42743c88eff0ee21dcc41282d70b3e15d425a8910a9c7123c01486f704161d941068727248617e484780cf18665332a5cc0290dee0814106848f29c652e450e924329b1538e1058765040a08349f2872729c610cc45c8a8d1aba52e4a7294cd019e539e92185f8a9730cbc0ae94b91911539631292430cee19cc0aa806d0aba161c01f80270a79538e102820d065e534c42592430bf2292c33b86730aba33daa70c4f7097d537e60a8be1184653766148c1d29b73af460554d98cee19cc0aa855d00d9534e0ae94c51911316662c8084891f123ca6994cf0eaa00a4a6d94d9203a056c0dc81b70d8a092411c832f1c66537437b54d9a9b6123ca69875500520cbc37b8205047253640dc81b70d8a3c7ca6ec34906fe4cd2986c3b7261953560da94d4a03b003c80e54db891e00a437b820d29ad5366a6994cf2649535e9219284a9ab062c05b50ab866a42aaa69c7f3052e3b52784d3691e1153464de8622a2ff004c6db917ea99f159c3f891f0891f4d2c247869d0ea61c9ca6794d10d3a5134620c84b1881534660a8be1183a2fc43ed8e0d9c1a2072a67c48f0d3a1d4c3aa80290e4e0cbc9768abd299e30545c68c1d24fa086c03d8ba4a99f4bb434e94cd14ce015c45b94cf0fb65132a67c84b183d5336435884b171e0e7c5ba448fa6961d4c014848f298f45eca60c5f30bf2033c327448f8052532c8bd94c70cee19cc2fc848f2981532e197801502ba322406494b90d1a53261069082a98f45ec33b86730bf21bdc106820519ee1574500517ba4863ae610686f6891f1d4c01492ed157a1c9c24787551ea621ac75c8bdd17122e845b7821b19fe07dc37b4eb994ce015c66d843300524bb437b820d248619dc2fc8eb911f20d2c1a6917aa98b438c9214313925a268c18954c3859a490aa60c6f7041a081467b855d143952fe2b18084a97b158c00954bb970a301c7d18b9ca97319ec2c59189296f38cc1fd82f5053952d660a8dbb183952ce9248e7b125d52c6009815b0cf552be2ec8bd4a95b2c6c7fe54ab976e2efc5da8bab1b1e2e4a097d0e9025d52a65c08beb1c022e62a44d083065e0b04a4453ffa7fe2ef2a53c7ef18a1529601f803b0c39528e190841905a5528660c8b9118422f4c5d48bbf2706323c75953399716304c5d1821b26713a2e40e84e51d15527e43d84aca93b2eb45bf8bdb172e3acc5e0549b85ee0bcc8c7549982660f22a4bc8611c31525632591e4a9270ee41a7523d90aa48f29d4d3a9179552464298cfaa91f214467d548d911e51f2a45c88f284d500e8d094029aab210c4238d54a09f217c8275449a89222daa0bc857282d52268c483f4a90f22eca3f8dd323b900a62678028a90b2e942208bcea90728943704c37986e52061c8839516f951fe5e58983174151f6829916d284e)) (q (ReplayFast.packedGroup 6 0x98c47684330ea61d549e9888b0e4e54f4921868d1096305c5e88bbd171e2f8c606839b0c6621ac5338a7114e631ac6b9891b1d662e9ca288b75065a487aa28c1cb0086124c090820d065a5142a9ec6770bf206c4299553b8cee14cc2fc5539a6d21e1ca3bc9030ded4b6674787fd08e2222c96c9477067a5312a88c5672a2154de69894ceaa6b3acc5d2553390b23b9aa6bcb4529ae2cd2a62c66729894a5e42d9296aa5b2f446068ba717e654b45ba53e7a7ce004c6e25531a97a15b2a97c6c3111606d40d894d10cf554b60e5918a8623010c18854d190b25214a68552b88e23c74041547d8ad251f2a94c6c70d924c92845c0672115549e4228350aa4b03bc01d5523832a073aa90d4070bf1547e5468dfb1a2d274e4e98cdaaa3b24140d1551b85222bdaa8cc5690105545e16682c904d53c9e0aa8f271c8d54562f2853caa27081c036551194fa52aaa87c64d24855436606863716e9542632192ed2a12131c212550ba48617caa84d2ed205e4c2c9a65507853207d2a20cc2517a251045de5505830606141a84ee9908a3ba421251d38f52474aa38c33b28e1540e19d83faaa030bd41fb54ff85120fd2869c01321a553ee5ea86a917b1538604b80930dcd495e19b9256a5b33c7444792d9143a1eac69885692486439aa6bc09701222ce42728520a9a70e8c5d254b5883a081c197834ea577223c00c92baa3a715848e954ab911e535a71ac33d29a638d4007545d911e391c2b0878a9c8f0cbc723806ca5b33c7496c8a1c9e3b0cec78e543b867a534a275c7e509d61c0a9bdc28f26f550ce2b494e0a7db0cbc8c493ec99a73234669540b8126025424b501f801e407a996d3ed1e364cb29f6c88f07ee0fd40aa9358a7673c6c9414ac181a6046a117c3a1065a218427d84f7258a2b0411753ada5120cb422c89e507ea4d66148806ca66f00dc01a8706a507223c63f9284891f15842cd4263891e2214131934aa327034c68050c581a6047a131c48f110a224c4478843108e4f4c3939193182a30a460e8bbb0fb64d64611879104c61d6c5c693b31c3e2f3c1d094f729ce490c5b9908f0bf24cdca5f80b928ea3bfc93e8a8d048609141078951023a034c1c24e1f9cb20c3c70f8a8e84c7123c44291931852223c60e935918461e444498843108e4f4c39386510eca431410586f7275a0e8c89291c529f64a0ca7b842900c2163433a8dc30a66118c13153ad97c2305460e87db17762c54569884328762e9462e8ecd151a2a2c2e785d51bee28f4a5a87051dee1dcc3b884d909be083c13b85470aa2188c9ae84bf13f600ec0508006a6b3123c4499193110a223c421884727a61c9c3aa8753171a4d649d683a129ee3d5c92194f30bf201b47a680cf040a475450e8dc30aba3dfc33a861928154eb660a888f183a1f6c4498bbb110a30a45e793ad1cb22a345498df712361c14107926916e642946055359a86630a28c9c48f110a224c447884727a61c9c9ac94ab27ca51743ad83b5041653dc37b8353069e1f14030878f031216348c993ed151e39c44258c2517c620942ec8c0ca7db224c4478843108e47e4a3a84330d3a4fb28c9d3e510962ef46128be3174e464c606545da9564d6424788851126223c42393d30e4e1d94a2e83a129ee212ca739243181a423ca72934514ce015ca3a54aba6b2123c4428893111e211c9e987270eaa212ca2e938d074252aca7b92430be617e431280cf299953f69628382a9ef01ac94c54ab911e224c442945d0742210c4238a6700ae22dc45c869d086634041c08f571322370c37b820d040a490c036823929e619d42ae8082a6b3123c4428893111e4f4c39394f727ca4d643ad820b0dee1e3ca7d94ab151a2a3c6fb8d5d1ce2212c60b8c1f17a230945f18ba71c3a20941c8851510d553ee941937f22494d66442889327a61d949ac884b29ce4fac5e88b8f181a355c5ba54f987360e745ae54f7891e4f4c393875529ee1bdc3dd908b132153de4428893111e08344259243182e307c9f58bd1171e17cc66d839b29eb189472f54f3819217e2a77c0d119a153b6a7694eea9e30d342fc54ef841a31fc84354ed859a1eb410290e90ac23d7aa35d46b21fd50265348a6f147a39c43b88d239836301c7d08824891f348c24793d3281253b4458842b11f953b675c8c7ea9bf2ee462e8ba2a957382ca55540999a21f0c8454ec994822a3a763c6f7041a081463f8f5f2812421a691c48f0f6e4f4c3478d231161123e9a593d31d92537c247832d07463fe2675c56929c61124620c67b03024352247cec9091e33ac5dd8c291882308c5c694ed1526246ca77838b07422f3c2028ec6a9df53b4549891b1d9233ac620848f17760cb45c694df18464f4ca5c94e30dee08341028f5f143a158403680c502a60d4405b83ff085203b45e78b73061e10ec1cc8490a9db3b246758c41292e305461187d1288622daa6fcec919d630546208c230fa230a42478c1d0f22537c3ad8be104160cb41d191c5069e0ffca768a3103a228f445087710cfa151ca0354ed968653aea4b8bf0a9bf31046758c23185230743c88c151d921f445a88ad327a61c9c3b28b8d29ce302c5b9949717e2510ca5f8db91e0249f47408a8d060a085422a92150c0a537606c8ce69d9333ac6208c23091e4f4c764875b041653747ef86f721164352a6ecbe11776) (ReplayFast.packedGroup 6 0x30545d2876b191e4e0a286c2a127a6098c445954b0892319433b86730ac21434403901d02b2053ca8b450d8d7e17a43b2826311164f4c286554ba7a6490ca97c20d1fbd17a613193d3111617a2a8bca1d00da50761018fdea7b71124a0d8cf89d8f2f3c2198435138a216c5d24a3b94762942247c46708d24072195cbb517722edc3e4832a8543123c13186bf1d8e4f4c44582a12253402caa4432b97722dec6ec8baa85ff16fc2b642a1891e098c35f8ec711ce4f4c44593db19f219cca9795172aa22114466954b115a05fc21690e90dee0cac8948559040a08ec15082ff2839552e4588cd10dd6552aaa9c5f92116334469088b0aaa3222c9e9953d11c1553e609954d979a2e8c7598b8aaa8730445e58ba11d662e22a8bc48f27b633e413186bf1d8e222c33988e710b6545caa194bd10923a3446d80690ad954be9ed848f0d7e3b1c50f952eaa9705f41aa552f8eb64f4ca6054d1980e072c5b751c5841647129edc48f27a644ee63f8ee78f863ae250fc26311ce222c42c8ee72a5e287c67c86730a665344aa68dc31d2a104c0bf913b116226f437593db02520d5a50fc2632a5e216477388e70d261a54aa58765290a553474a8a1eaa9b2164773888b06f22122aa5c8ab18fe4f4c10486f6aa931a3ca9d513b90b252146e180b100d244ec27b856ca7472fac3e48bee9d2b02249d14a1f91162164a428a1f0c863a5407f554390b611d44e2552f90b254bc773551790b611dc4e254778112005c2b1815f0cf53b1e24787ad04c6222c9e98ec6a867421c67c82cd02fe01b2a16c5610f094f5e0928435236943ae75a9332a0170224043880c9ca70b1414f4dc59116170c8754d1587420e02247c48f0d7e50cc805880d010e394c3b287c727a6098c44587272a7637144258c17181a2e3c5f9862929ce3cdca668d15174d371642c8dc4a0171afc72987652866123c3e38263111602242e185bf21ae4f4c393953b0cf619f4348813d0a66057c2fb80a10c4a1924a668a6f14e235746468e4f1096309456b8b55182e30345c78c1f17e62dd470e9317213a339c355900b01ba07044954e53891e1afca19942d101a0bc417d80871b421d6c9e9826311161c9ca9d924304124474618884b184a305c6068be317e64f5c2ec84e5146e32346718a6f0a4221ac0208e52a23b098c44593d32a761a3492186910eb6216447f947710923a3433d89bd0ada53449ed8017223951de7de83a90096075ca8b84aca85b123c2e18263111616fc86b80890eb64f4ca9d867b0d22490c2998e8d041250b42fb5433a8ee1d6c2478263100e20143e393d311161c9ca198c4110962fcc60b8c0d1b322e3c314920310b62e9c1ca8d1510d5310662087b11fbe54d61608c70a867222ca19863b084a4982a3bc26327a61afc44585e90ec931062b4844918824aea2f4c5e9248632242fc86730ac233da2f4c2091fbd123e9e986bf04c6222c393916510962e9c6128c17181a123c60f85e90eb62e3c9c18c8d14de539ca7245e98d7e212c6128c0d17c617643198765091e307c60b8263111645945d393d30e4e14e45f993d709ca28dc646896714de5304765886b0d1a2dd41c880cf27aa2f4229cc7c927a6098c445872710b23b9ca97953d0d22490c10486f70f1e20949308a531d1a28f433d8547161d123e9e986bf04c6222c24787650a1b51ac29c953a891f098c44586bf27a61d6c28685e70bd2143ca358677091e54ea14ad4771da90a2e14a828b01053cc61da8ff88bd3098c41e88fe8a1b222c0458567243e1e348f8829b03e61ebc00c85e91e6249842864539a8d6354c33b85390a5e123aa35c691248643547ef82c11da9123e0a790d5152e123ca02483d90b23b9c41e952f08ce52148bf521f8ace29f28b2c85b26a6238209cc1ab036a04e26e2c68d0d2218ec50fc88b290a4f6c6e184f71b89252e18e84ac907b119ca978db68d7f1afc41e95490d7f487c60a82630d7e23b45e788cb0ea62f843618bf109ca2eec3aa8b8d11163d6470c8ba490631c1c51b89671b011daea9a8c148d7f098c472921f04c6222c35f8831174a30545dd875317c21d545c688ed0ed62f3c5f8891189ca3d62418c85b1062459423b901c9063216c23a91648ed7487c5dd8c2904c623b45e7840510621afc60a93d32a8630743aa8b8d11161c9c42c8ee7086654f4a97867d203a11d45d28eb3135a26c40e8899d191a22841ea876b1c011afe13187fb0b3a022c044921f185230549e98bbb0ea62f843aa8b8d11da2f3c35f8bf109ca24447ac8ba492230224445885b22ca54f4348884911b63a3448846bf979e302c5dd8be1111622cc32885fd10b23b9c219953d08f219f41ac946b1f7a2dcc0e583992056010c4e689d112a2393c090811f0dc24c6405186bf01d2252c50f55438ea6222c3f787a528a21bdca999540a43f487caa5883d84c61d4c9e9954304c6239441e554baa92487a41ec88b106a20f2a1dc88b08e650ec040554984c62394131888b2a8e551441e55478f7626440aa8c88aa8b222c3f787a50f0e0a44a55521f84c6239490f44f1991a13c2aa1c6c30fde2454a60521f84c6487c3a986c30d3a1d5439388ed109630c45c78bd1073621ac53386fd2801487e13188e527a6098c445921f22ca20d437b88590ea655061069243298154fe2c5867aa8a31fbc3d29538a43f))) (q (q (ReplayFast.packedGroup 6 0xc4a703c5bf1c0d562619794b6a54b1cec9524cff8c7233fa975c73525d54ac643092b0a2ef1ccc8bb50df865e437aa62c6652989528e03594a2a963224ca58548980d65222507c5f1141d3b964478ee4aaab217c6f74f3590b63cd2942c891250940b600c902ca1af1b0c86b4d33879634ca90fc88f243d54ae403952aaa372244a8d54ad8df655529f9c85f27e5391e4498e4698c7222c63153ad91224eb2a53c889294d4f069e0921087d30fa4224528785a24a1a48fc857123d4b3e43092cea3db16648f652378c4e48da72bc8571cad3a164308e84999f217466749e5865a27927f4c2351fd14e061e594aca6f31a3c2f94d5588c2355257bc89315ed3bbe4488eee8493224412452cb87424e0285ec86521794a762e09378989b217c626512b86624a723b1c8550ec53a1e0458e869383221c4e041a78aee44aa0bdc1a702f5237e46f92caa35712ec8d5406185a201826c3c3c11b0d561e0498095093156163d686f2ab071f4c62955818fbe55fe10f8704aafb1aa4778557b916623e2abcc7a5299d53b644287ad29da1bcaabbc3bf2add528660c94a10e5a2e42abac0b104164752ab9c8ad1e4643a246cc8d9173d55c610686f2aadf214c322887e8657309c1958c1292b325640a4556d97a6303c5bb8ffd17522e4476d902aaad7187c44787a510921bcc05981ed29493bce3788ef3097d55a61059125094e09d2ab3d5670e661cac5c5556797be1cb45bf5565a39a082c13a8271063208faab1cba71d662e3aab0cb9d1d662e12aafc20b224955763968e00aab7223c70c51cd840a473287bcbeb17de2e0439690f69b1710d40e580df071e36a44d98dfb1ae6273408f9277092e01045c783011b15556642291e2aaaf045452e5427a84e5546481878aaa97054c05b5517874e542e19691e29a8f0efc6a354e39d2a2382a59cb63086a2d7aa3bc84903da1bcaa2dc3c71a8d50866b08da9871e36a29e6ca85123636fa9b6d4e318114c4e166806ca5332e447c38b78852b10a40c59526808b011414a88850d1e21e42fa86770be605f40148c67141d432e00b82ff0cf5310607d91d486574f949b64295808a0cac9e98c051f3e305c8658c130eb22e1c14a888b109e2ed43938c4118221e4470c8b9f11d652cc5e44c4195c23104a2d4295808a0cac9e98c051f3e3e248658c1718322ed46098727052a30449f287911e1a3b345f58b9f23820e9c196868d2532490a14ad3d3211601143ab90cb111e368414a521b8866486a87bd4a9191e43da894d44b0a4138fe17c823e94bf30943e88c2c93ff0224a10432b808a4f4ca8b804510f6490c9e98045041a3f7c34687570656222c6d0884f15c2422c3ac954b21961c9c32688eb0192555ca3b86f70a1e1e3c7bf854710e627fca6d8c1e93ff2c3c3e48a3f054337dc15094a890e72ee45f78b8b17be4cbc5d18f5917990cae02293d32a2e1c9caa580450eb2432c9e98873111e4c4c423875724860834a7b86f707160ee41df878f14be38fc9f28d6b219e4db406984d929b64f3470e89af065521ce02293d321161d643ab954b21961c9c6d0829510e60e2c1dc83bf1c7d21ce9e9804513fe211443994f72a1527fe9e980452a2e011457090cb27a6422c3ab8da1052a1c9caa587592aa25554989868d2486083432680c92aae51dc37b850f0f1e3dfc2a39129161e28fc51e8df714a64ed49988ebd13fd44a66108bdd17da3c34603464d841a193437b4295a7a6435414a9128aaaf0204042808327cd545601f80852a2955569f287c9184155469a09338aa9701141d3832d27a653dc921951790f217ca868c32d10aa021c231823921a1538e5c28b9d21c22f1a9c2c0112709536e8758bb6a6db306c5c58ba326da537a876d0ed0e0552166618d0b041e10cc9e38c7299d739fc3844295808a4eec44787590eae01349e9884510ea21cc67594f729721bdc1028f5f0ace158414a806d010e020ca8280c502a647d408280b6a253223c37b94e3041a08147af8567052a39a4041429590220a5288ec1f701724e6a865c75100893b6e6b08eb29b8b37f41b44da190a618f42f4c5e90c3d35ee0e581209223005c07f45e98c3626f4763453997ea1f6c5f642a19bf637dc150450d977a2f8c5c78bd112222e9a150c81d2939011613187270d7e0a842868c23182a307402285e90eb62f846bd8c0b0bb214e48058dc5101a36846a882f1223935ee6148c150f922fc440e8df714aa536a2f4c6bf0542308c2868c1d008a30a43c893d3182a098c44587270eca2e342f4900b1af62164a428ec70a8e2c3c51f8df7292e4e0c5d24ec78ce6432c33d4d7b971a308c60e8c290f2230543e48bbb11162fc4a9d867d0d1a490c41e8bcf29ce08349a88b73174a037c1c9821b1cf24e0a41ec4051bb23b6c45045e985422e3435f87650a1a01149e982630e4e17a476388591af620f2763cc1d182a308c4458bf122ca2e9410d9383147226d4a738b73143f037c1c983668bd330a44459165285d011628693d30d7e098c44591290542098c35f850d1816308c2f4875b17c2176412088e7179e305460e87c917762d44569888b0e4e3b1c50f8bf121fe20742728a31146e37dc4ce8ce31c9e2954290882520ba0acc022878f0dce19f433b88b1027a0ffc9c545e98542098c35f850d0e4e222c5c688e7179e2eec60e8c231e6e) (ReplayFast.packedGroup 6 0x2f0c5ca8bc10c5613947aa8a0d13de2bfcaf48b7ca1d7238c474869d0d86233c334891520d643ac5de8c25181a2e9c5ba8bf317c6072c3158da90bb244dc37250eb8d86233c334891520d643ac6028be9173a2ecc5b58bd9086a0e3c9bec4e5140d43ae47486c32cb61a744678669122a41ac87588e90d86596c475869d119e19a448a906b080a012c9be8b6d16be29d4af48b5ca6fb4df46df838f139a37ec6d495e928714df60e58b971732176431786e5144a115477c50eb975e2ed45c98bad2cb22d82439c6471e6519a642788eb11c623a434e86c30d8e19a491895ea8cd30124b2e866926fa21ccac890eb0f92553c5e4565d8c8e1d5c83590e50d1a1792b2dcb71174630245f78bb9284350846df554f96da2e1c5f58bb5173e50849244d61aa9e35846df56598c56072c27285d91eaa4dde71e86e4a407480c9bb5657975e2e4c5bd8bad2c9e2d82b2ac3bd29694db65e6936d1795594e4d79152ab932f245b18bc317822df4b278b94ab2f565c60b4c9d993a2daa9ded3bd0bf15646334937d10e643ac3c8936d080a2b74150536d97922f1cae48bc290e721cc60942a1aace43ac3c882a116da2e1c6028bc9061e072c73d42a1a1d6559c9b682a114aa3af4ac88bc0aca302e408e4aff8c561cb457f564f89ca086c1c980df1cf23a828dbc3331945200e40191b6ac9b1424b0a564b845a0ec46c98ebaac932eb45dc873916f5591eb0c84bd2c295916401878cac87021c449832f2b693d1e00c80110a12202c7a35641877e2a7ab1fd50503b158f62388e56ac77021c040833d2b6958e66b38010ac6f2f442208ba6ac6b17042e2871aab6b56d41fe563385e20bb438e563185e60bdc38e562f85221eac3c3562d97be1f2c5ee4a63912605745319210aa7f0a341fd4a63aa7e298ab15d61500fe328438e42fd85fa203a764c7711d9222e201ec03d007e1c82b14c4fd0a75589e5ea8bd917be39dc5ee56258676328ab11c0130022580ab10c08b011252f4339561f8e421c6c17d880ea5a74b4ca14561d89f240b2800d001181d586e2208d64ac2b1c846a8871a938f1d344288509138e5852b0cc5bf0b761c6ab0bc71d0b861c82b0ac509007a1c82988d3111a621e228a5c32f2312452c3e256138e5a3762b04cc17185a30945e88b8f174e307cb048df927055846449950115ee0cec041560f84361f446b24289a4220a4c14494d901055836b0586f10b1a01b2b05c6f5059e1bc2b04d3e5197d50ee1068354a017022464584732876402ab03cacb161a2d244cd56058b321f12b01c03f0076188aa2ac47f28a958061148272abff086c5be55fd985a558cafdcdfd160d55b6ab68bbeaac32eccab08bc6aac72ef4ab18bd0abf31d7cab75501aa020feaa5dcc05170a1ccca5d53c7982e2f445c78be3271a307c5d387331c0211049e355f7912633eaafac0fd1b6d57ceaf8924b117557c6778947eabdf264437855ed8a8615042c785e4aa9f553c5dc544586ca3e1ca22556f878e55baaf5c04b2bd31d64af3c3bd2315577eaef8bcaabcb0f1c79f55e1abc2330aaf1cbad22a62deaaf0c07f1a15559eab38c13170e1ce45ed4dd58cf6375433b50c5a18a188aaefcc0729a23e8437255dda78e36eaaedc8b10b3649b2aecc6e51a3a3bc2aebc5bb0cf54d265e48b7d26922f2aaeac55d24d931fe34a8c7f19a2574e10486f2ab87186c4de8672aa37159c33c534784164d1a991d5c31831474e19788930532546c99187f10022056c1fd91d32311574623680f71a15546e3f982972645486619784212ba2546c78d803d0106020401d9218aba331fc4e087b31e4d573e3dc8ed8ab831f24ae055cb80d2572aae6cc2517c605cc60f55cb80ce1f12ae4c1731781541e19782052a0d571e033820d194d57168c4889300da0554ac445e18bc214faae1cbd3185a309c6108ba917224eaca5695c18e5a4e0c4d78dd8ab7f0efcadd55bd8eb20ef48f155bb865e46248e88351041a032c03655b98f5e391aadbc6f700521bca8a8c72b22a156d6871829c860f10f41838496ab671764656882aab6313a43814aff89ca2bfaad7cbdd0e662e22ad6c75120cd39ee4138e7b093156ae0e386e0ab53070c37255a7806e00cc01a90f0ab4b3664a95c47328752ccea95833d02ba2ccaa1dc15b0492021c364943b296315a4a58552b9126201c14b952b0ad21e32ad1c8bb116e10cc3e38f1c9df71d7477d55a18eb24372a30c20b0eb61bd48e691e3099251828c5c20b239a09d413882ed047d36760e5838f1b5236748c5559fa0463b42acec3310105566e5be9383172956666ee8ded1b51565e2868bf2ab2b083c91e52dd875e4b72ac9c8e3177956465cb8a7516fd562e00780130022284a9b4c7a526d1164e2c985e49e4f223c7934e1f8f96387a71ac8931c694dae459936a9ecb21747b255538976562a93cc85124f1310600a8c40a27744ecaa9539390c24e4a952c639254933fe39d8cfeab1f217404d54d9912653629c1c72d270556364059554a5e70eec97950d79116435aa56c815295952362b4948ca50f01849434dcb90be372a742c3391d09279620f89e49fdf42b47f74f279e4e01b2a43c8b3290d38d60ae8e34ab1712e47bf5569874255a24c0c6271301545601395148d77210c35d51a9871a46a2514c88d1451310619c8c40aaa72214aa94313812a)) (q (ReplayFast.packedGroup 6 0x2bca6084c107d22f845f88c1d1816308c60a84e50e5617646c88b4287d3222c0f886c329824c5426b84cf0982232c0578ae126ae0fa40a98cd087d3285400d8a2b07d22982061c6c70d8602bc44580c306ee4f4c7eb84cf09ae4c548f5815500da19bc101936f22961bca337ca15003628ac5308a1314024d9c52541ed983a308c614879103d9030e61786c3015e07c444588d311962b7c06184c11fae133c8f58a15003628ac5308a1d07d3284c6558a00818717e42f9864f019a030c66895912bb65754041866f2b690dde0f886c3298107b65f08bf1183a302c6118173182902be4458857015e1b0c0f6930506ee0fa456a8a3b0e7a51442f5956a95ab02bc0f683770d86026c51dd30510ae222c63286772a7a06c49e9962a86ef1ffc361888b2c7a5444645958e83db02bc361885703da1fd439e95331a1e4f9cb1541ed815e1b0c42b888b06ee59640f692430d1e28eca74960b1d8e17ac30f4a3b815e0ddcb2c888b10ae1b0c0f681f124861f1c39393d30e1e435c30d85470c4a17b4106864d0dee0e2c3c7940910d62f8460e8c0b184616062ec8771147620920f6c8490ce619dca0981ed016a54ec96b943e86ef222c42b8849015e1b0c0f8953306ee1604348868d0d1e375472b88ff0e864ba4113846912834adc38d4581aa66222c36186730cee44d4a9e81b12b1e4f4ca8c43778d86215c0f88a290d1e222c36186770ce6215c0f8963d2422056ca5e96032c4a00444048a28815f0ddc3ff8857015e2504348946b013654dc9c8858092830ddcb2c80af260a0fa43ff885711163194a9e85090b034f4c38d40af86ee3d0c3ff965910ae1b1c364891526c62b54284942927a602bc2fc409b91161ffc42b930503e2490c347921f1cae23fc234809a86ef596442b888b1e8e2504424858110ae222c3fa88e127ce1c744768377298d1606a71888b10ae21244a08f472cb207c472b94e90ce619ec3489243016a3a34b058089099e4e449708c4f0b021c82a74d619150e1bc4ae5960ca9c725047a3885703e2222c34786732982586454354c790ae2384a71962aa7cf215c044965c989f313c04049419e8e596442b81f111161c9c39e874310924f4ca7486910d1a1a3c72b96691baa202438793e708d225043c794c692831f1c34695d717c230746058c230bb220945298a3d2a822b849db877112820202aebc7c721fe1a3c34692432a822b849db92890dee020416584bf0a8e502443594cd0716074c2564dd5911607c472b885711c24d4c6ea858127ce3a34aeb8724acd307c4a74873d2ccb1a3c47f5663819e04c2a74d3d31116215c4248f472cb207c43398677016a54f4a9d88e103da599404042ff984a2e3c6ec8bd083db00640f694e905fd44d6339808b010e2a1ca9d4dd590ae222c04481b108ee375433d8019097a44d272bce5708ce23fa7a3cf470e7a4d8e42b9363099e598ab33cbc1172e44245bf53bd973a3ac45e34f4783e21b1c36493bd0d1e3d1cb30d3251d1d3d1e0f8869d277a19f4347866310ae1b1c3648f4711162124b3083330105598687f8f7f09b259845f08bf118163e5c6115661a1fe212c737cc25181a2fcc7378be2a77b4ef44679660a77b202c42b86c70d9207c444588492cca1424a1480af016a4ef2b32c4cf2981598642b86c70d92026ab2cc88b10ae33eab12c9fd2bab0cec4ad559199a222c4aea95daaa33215cb0c54b195be1bc4b05884923da536419e803ca70f07c447f536383e22ab6aa086f4854308ac97441f183e20a844e3c64725a907c6150888b03e21b0c31e8d6b219e141c28289c7155a10947a14aad9d8e15b46ea80691b85271e15086c3219e1414283863d109e222cb1289c714c632920f8c2a111d656440f887ff138e4d8c3638aad27223e029b1c7ff109e222c98294e307d21424591871b26c60be49c34aad83e2271c1508f430ffe213c44586c70d9224547a3809b0bf2501c0579518938f0a847a187ff109e222c56f8b33067a480c55693ef296107c6ac882a111d6213c44581f10e7e2124b2c9661099e598ca718dd52722593405a8721010e271c2c056638d8e1b24b265661867e1bd2b2fc32f2106107416083fa83e30a84427888b2cbe1cfc86484cf109217ac98a80b5007a07c4b0b93910e41597e15088e91116596439f960b0de2490c47185f90f8a1634a03565d911623840d88dd50cf612f438d54e39012538ab2dcc252cb62f32b2cc2a11116523a8facda123e9595e92184cf2a415646445831505414aa611692a89d4711d447042a19d460a82aa7cebd17114fbe36386c900254f5e32387571e6548b632595e48543213c150888b19f5480e4459202935f26bcb0952038d8e2014a884da183b2060c9164d8b9c7a3d52334ca3b0ee50a8642791370cd2011444582a10c7a3ccc6d042a18cd2011447488e311d60a845de8c2517a230345d38b7517e618ac6c542a1854219a402288729ea34f5c7a842a191d6012c15095e92b910a86474965b009623ac427888b2bd22b84aa782a11cd2480c59b850f152e4fbc4fb90e113b9480e7348ae11d2a143c54b92028543596caa78add29b61f24b2b8405054119a642791370cd1543e06185f6a26f192c8f280cf077e543c32583bf188600a443f50eba80e17d2334c8cf0d861a7447488eb0cd22454835804b21d62f245e68b63178e) (ReplayFast.packedGroup 6 0x490c3468d311fda178c42082bf05920b1c6388e1b01010f9622486730cee15840a78d3128090d76031812f2a8907b60978063015e222c425842306ba21642f4836f03da02241f292430bd654ba1aec0af025e212c211804500c607c444590ff29da3cdc5d3841717c6309460685d9182e2fcc27280b11cce3f044f489ef196a29bc383835d10d5108e0978063111652ac599920306fa56920f6c88b00c604bc057804510b22b840f685e903e245fc63282bd166e23fc34885ed1d1a4e3a0f6c68f27b607b220bc4c115590f9644584490cee142c0d78cc686fb1a3c3da842286df02bc097806316660114403808703e2222ca99846711fe07b6347954909ae50ccac2412f83da07c41b7812f11da308a097c1f106de2f840578c150d862fc427280631d1e201c60590ff0d3a1cac2ec8d81141a2454097436f83da23b40f688e703e21b0c87f869d015e212c60b8377280230f433e8a0d298227bc2608e6683db07c436190ff0d3a018c057888b03da1afc1b78be125b230545f88bcf177636043d290dd14223cdc5c689b50ed50de67d6884086df018c0f680af03e21afc47286c311160dbc42587a521ba305c5f98f370a190dbe36486c716664c920f6c1f103da23fa097c9ef025d07b634781f10d86018c05a81ed29810bde1d2838283db4f4ca7640b591961a3c364888b16664f0456f93ef12b60442058c7290e5e2f7a031c0b5015e07c4445806317c230746058c1507ca30a40f68859016223b461187c90e561e4475e8a5514a637dc51e8b0f0a8e19cc921868d0e062b8410684d9276e3dfcb0140b183da21640f883e5016a02bc44582f70bd2011447f80b1248617ac10687bb0df102c644580af10b217a431f86730cee26f43118413035e02c429990c1234254cc1b7837906a10bde1be81ed87ca07c403180af03da23b405781f100c60f940f686bf05ee105cae39242882f02d405781f1111619cc33b94c1226a283c2c48a87282617d404485b50c9e1564a0a8ae108f24e741d293d1065a55d21f2c063016a02bc0f8888b0d1e239467c8673137a105c42c95c30c4618fc20981af01620f94aa4905b27390f96445868f0ce633e40aa83e508de2caa20bcbe1182a308c3958c1d1816176434790ff17e213945a18a3719c604be28d84c12981018e05a80af111604bc921806310b2105c2f480450bd6582a28cc4d90a32431220bc06310b204bc3469243016a02bc445832f2312410c20b845f11da51bca99948907ea402c40685ed051a4e4c84b441780c60df6445812f0d1a21643479243016a02bc0f893870d7e551c56f837d2c06133cb05431f863e081c13a406383e202bc09792430d1e0bdc05a80452b8e43fc4258c17184a30345f995cd0e521e3c4f1820d00c50bde0f8812f0d1e1a3492180af11160bdc22f841711da452c197948907ea17c41608db50eca1be217bc12f0d1a490c34881f111160bdc2f585f1065e4624a44965f21060d44239846f263e081c0ec804d29310df60ae8a63219619ec2da8841057e0b2457b42f783e202d4057888b05ee1afcaa395410df10bde0f89665025f02d4057888b0ce619dc4de82f7025e2164ae186230c7e02c40d78db70826416c631412f825e23b41be80af03e204bc35f82f7111602d433b86731456283ca098a870b1202242da85f50c9e1564a0a8f371d29156642295c7018601b4192815310821bbca01437d815e07c409786bf111602d433b815514564efca39899102f7080c379412f85ee02bc44580b50ce626f433b812f10b2570c311863f035e36dc20994bd279d04be17b888b016a19dc33980af03e204bc473837d1456283ca09858922ca17d498f864f25124f549a683b7009a05ec098437d9116117c908815502b652f4337833b002215641be412f83e223fc0f882f7111602d433b8673015e1ff402294c1141e504c54384bb2112022409789c508f2236c088412f8c9e162444588451486054c9ce8205025d290e668806d11620b3437947fd816a0bdc44586770ce648440aa815b297a57541f28b2b119a04421f2c3e5193e22c217bc0af111602d433989bd0cee022c0438a870ffa119c53088592b86188c31f95330826354417b953b066a12945214a2b83e253023fec0af111602d433989bd0cee28ac3fe8a6110b2570c311863f2a6611d42094a6183e2222c05a867301162a1ca604a2b83e223fc045888b016a19cc54380872a7611c41448b2a862f070c65640b58d8e28ac34685e324861a4405a81f1015e1b2435f8a61062e4072530c0b5015e07c435f86c714561a342f192430d222394a9483178ffa0c5c95e4a3b819e0d5a515ca13016a1b2436386c3015e07c444586bf15aa40745158a0f262a133c26b85e314762644377815302fe298450e4ad5816a02bc0f886bf1426239436190ff0d921b1c34e888b2982283c98a84cf09ae178c4259401182e2f8c6cc89670e5e28ec53889910dde21ac0bf919c94c30cc41aa4a3b8ffa222c42088cb062e01b40a99477010528ae2fc85f30c9e0334af74a139116232c67d43e986760044149936f07e902d60f886c321fe02bc34e80b50cfa1a3c0f6884b06ef305c5f98be309ca39ba05ac8cb0169030e1dd91e2816b1b0c061888b06ee4c5426780af27a60fa450980b51091284e585866f2b9651da500c47525b90fa60f886c321fe)))) (q (q (q (ReplayFast.packedGroup 6 0x1a486050c5981e34fc312905120862f4c78b8f4716ee03440348e6f185a4306874887d06a141468218bd31e2e3d1c5bb80d100ce0cb494a8ba9099e422c2fc8aa51d82189469f8c2d1cde303a821cf171e8e2ddc5f280d1077223d47ab8c27065a4a545d484cf211617e4552867d0c4a18f469f8c0f1ed2037c6ed8dfe9e2f2114ade93d71e2e402e1dc8f569e2f215478b848a9d8f3fb460c80671d8d3fb63238fdf89aa2a927bec5fd17ca18d43a880d110a223d45e981cb1efa1bc486e86f3099e2e44102929514320e640218e691fbe2ea406f811f129a31ac37e8da922e23ada7efc75121ba214447a8067074e0d440bf80b701ee593495f808b253e3e027bec8f517a6072c2fe875101a21e3c3db8c2d1efa1bbc8458c031ed21a0473786e11752288c1d3832d03a20d441ff88a09efb034403486f52106133c5df929523960e9ca108ba89e8f48b478bc04d1d453b1e5f284e50c4e1bc486e86f30982135c2678b91009a0814036929514321ccc0688ea316ee072c1cc80430a3e27a44f986fd12ae48dc08f8c0301a6552a751c0d1077e192c919813a89172144429848a99370e3410d8c9b1c013a3e5fa8d3f10a647049e9887e9d1b0cbc1a891d101a20b3c0364e6f8bfa300c7b486811c8539b60318bb09ccf233c46881ba959339b431086cb0d9a02cc01d8db7100e2b2272bd0d50dee08341028f5f0b1601b271ac885141d385ea9a92ba9bab018c13193d3238136d61da94609b3310ac4584d95ac623c5a6c8c197032a0d926bdce5f116d34be97a8b7699f30e3c5b94cef80264e122f4cdb700fa17a2164c8070591331e1048ca699570aac2074a158026003c0088a14993f2df41cf8b62991707dc5174c65861e085c828849698c710149248c59a2ba2282627c4bd0a1130f62829302986b594c7004c338f76210259bc73d0e352cce5e48bdb22a62e1a595c20f234a125a48fc227123d2c2e107891e95ef072c18084968d871b0c6294ad5aac23012556c3bb04d92a5e007962294c707bc11b4a61984a290e3948704945707a411f4a1d805a385a509c2c10539278e10583bb069d0c361868795104d1b0e01686c285ef0cb417b49498f9e3df248ac22d25d10bde07882f691b71e54185882691972edc21a8ba091171cd439b8b7e901b072c5b247fd97662e7421a8bc68f6b544c65346ab8d56449a364c39118691b1e82e95b28d87502c6568c750802124235fc40118e919be39f96148bd333bc80f455980662522286c74d100511c6602872f17b10c5e2ec84e11b5e0c5c3724417865e27f2058c0b117b61cd460943e591ca4c921bec0870116215cb159304840720dc175878683e3011c8d1415f845a491204dc2351a5d018e03184d52116026c03180b5932224da04dc06309aa0f9405a815f2486026c10180c906fa07c21f4c06123f90df659992031c69080e1f280b502be026c921820303e30114b05415f816a0f944458c65089219cc33b8561211653cc036815f03e254eca0e808083e30f940f8888b02b60df49cb415f810e2ccc0af40b587ca02d41f4866324861a44445946b21aa3f7c403955087d302d41f2888b211617e4a0385612a5e01b205ac0b50d921b1c1f281f11666598205ac3e511161a3c89780b5280e15848458c6726ad0f9603184d507d2105c89d908b00c6222c1f280452c1a582c921867287cb215c1f2874115c207b4734803c88471d04b0543e9882e018c0f8888b09aa532c2ac908b0cde17a410186730d7e151c60e8c23182a30a45d287910a1a5832101c06309aa0cbc44592430d1a083420e842308e2080c84183e9002617b4a8a46bf882e018c26a908b0cde156444594cb065e19cc33b85f902b61afc035841d08e2080ca9846bf99ee163493a94d9223119be3478cd1138111c623894fe8bd3222c42d8d948407022c03184d511163164b058203051a0cec3ad935e8ab3018c26a888b10ae1d04a584423911611cc0ad90e2882f018c0f8888b0d8613542118c1d1846284ca738b73082e490c5f88f372c162e943ad874101be2e3460a938304360e4c73c441780c6135484581f1183a308c44585f9082e501c61483e50a8e3cdcb068791182a2e94286c75b161e2e3451f8df72705108e03184d50d861a740f8888b0846490c34794bf29ce3cdc286960a8a5f14bc7bf442380c61354361869d1116354c2fc8c330c9202e484594f315de105c509940708463314b06850d8e4e1d6ca668a670dfa11e64258bf316ea3cf45d3442387ca3cdc425928117e6305c5ba8bd12a5a30f46ba9224882f018c26a913a87cb215c3a094e886df070483d435d865e53120f6c4f9097d04be42b8110815f2e745af8d7b1729018e03181ed0fde02bc097835d008a222c3d295791f5a1e1c145c6f310820bac48141ed83e207b41ae80af025e0114031888b05160dbc348924321aa55c21b7c4490ce619dc2b0814f02b201b486a817b14390a2e031828b18ca201490f92428517018c0f881ed015e40741b7850f152e0a2c348924321aa507a145c0af025e0d74022888b00c607c40f6901d100e3c8433b828b2a750d760f6806303e22ccc901952b20390a2e14590d50dde054cace94028593216c75141ed825e018c05781f1111607b43f786bf06ba0b243d2957920ce571c79086f31daa529c644828b12050b2604483e50d22) (ReplayFast.packedGroup 6 0x4e662ca869aa72f22243c2539380ce1a6a9c7cb0718fa51fa9c3c1cb17554e1613f83d48d7f100c35f536f985a1a8c6005367a9a22f2a95ed2bd16e94d8e88e8120a6c32f1c5ce8b6b1b522eca95ecbd1257a2e9a98fcbc7170a4c7c5b5535f96d22f145c1931f87323b1297ecf4f18594b765f48bf30d022f9a95ecc2d268a4af296ccbaf257f547c4c652bdaa3e260a94acb75171e30345e88ba718022f8c5f981cb2232010c06f90b4a45f4e74a3d8081277e4e62887c4b9221d477e74f8fdca36f13649175079a0f2147a8a4cb9523be2e9a82ac3fb07ea06c48a44ffd9ffa4e04a064af3959a2f9a3a2cb9b08822f1207cc0f9040a1d148e68ca7066221f41f08af29fdb132427c8e5d221d03e647480f90e8a571c47a881b099e01b43788aa501a2422c50c882f0c4a18f443e864b0bf23da47c0867d00c213647468351065a2c1c5468a9108aa393c300837996ce2fa47018bc282b34e041b140f98e8a214401e8333109203e43a28851007a0cccade83790112021c0ac90a701ee08dc3908fed0a1105661bc8087011223a447780f90e8a214401e83332b7a571c4c8806d0de2134c2c485091faa1c8411b95d102b222521bcc0f90e8a214401e83332b7a571c47a871920aa0de44c8806d0de2134c9c88ec301160c9282ac71d2c2e1fe4007471990a22cdc3fb866e86f31d14428803d018a01a447488ef01f20cccade871906f20e9c1df8237020a022cb1880b702a2054c2b588951aa31e943c443798e32031403488e911de0cccade87452b8e214447a90c906a246240bf9147016e0de46a3809f020a0be49f943798a124a7404596190cea0c9444a87a51d8503e63a28851007a0ccc68791b720aa03e4b0a800f2c56354427f96332c620de43db89910f4a0314474929510fa18541a8817f016d4a564288745018a3fa4abb8333252a104c94f931d11294aee20288a0a53f107c1f95295816e187c0a986d481f31d1468783332b7a571c47a808701f20c9494a90a7208a3eb495e50558e8a214401e871d0e421fe495b80f9214e264482a50a78666052c9d750558e8a214431e9055214d4a5607c88510e3208dc97e81b91a15056619680f702b2342c05b9361018a16540365055884a3f6c6878205069600f482a9615001e13fc3fc963306f1415607c90550c3d49163af8ce8a46742fc2aa80892101487e6168a5f116d486e4ec89df125a017c2d7c5af0565480e3e387c911c2222460f4fcb94fe285c1ac8b07116e1a0432e813d10962f3c7e5920307fe462445084d71a11480e1ac8b07065e22ec21988b70f8e4d1c1f983f710862244a4395f31c9658c453151fd973a1a8c5cd51cf836e186a8d2c63d10a6000a8d0c9c900ae27346fd8b071f8e51128ced14b2101382e705940d1171459619d953ea2bb503c03650bf8c7a214c85f8d6aa29702240db913b8aaa433a893cd6b28a6188288cc0df0c5645c286bc64b2a1d431622a91228947388c2519024a04f27a437e92369e5b08340364ed9ab322ea2718c843003237ce0f48f829b0f21e43784d2f8f6e24da4a5c4d91f01138e26f84e318a91b5e34195aa8da3303c31b8d2f204d163e6048c051c62303a298c84311610986298804c82730cb41d9885521ea033c32590b710fe09841338381094a04e409d4511a1ea033c45790e909a217ea262c74d2c9504e609c963e895737646658e0a878358642b641c58922124c18181c4863b06dc11442739a8a31342318ca0847f01b46688ed881d7192407542298da2074e03186d681d7011c1e080eb0247033c09b40ef984630546398c1c81db018c13140eb8eb603ac1e0804701da03c4ab240ed81d619241e0804702463cb488c80ef1b6e13ec27a90d7002a03b411f84ab04e503be3249119218a03ac1e080470632361c13981fd0452144407784f70c32580a091c0eb0c920f0402380c10196048c8e680ab03a6150427a84f71b6e041c18c960083a702ac262928900da0c7489340eb8c920f04023874f1be608ac0758db709fa44642a084c9015503ae3a783c1008e37cc32480eb036a074c0408f2d09f2032c2a185410b1e4a244a5806c845708ac18c8272a26b2ff4604917117dd449e8938273095a0dec11f51278116021c18c827300fe12b288cc3c1008e3cb42a1854103aa163c94492f100d9144611f808b010e144286bc03b020e07f41128270a18b0f04aac45118a22426e00b8106a0a313e49875043908e3df675d822d1b253c5e1818437213d3b1e3a086f09433034484d8f1701a2019c5f28f4716ee410c5e990511d8e3df45d4838f218a0d549a382051722010c2fa867d1d82490c0c08c0f0c6a072c55284cf0dda1bbc50c80b711f6034c08f894d12a2289437086e70d3a3da42e4861b01f213648e78c19257e4adc865d6331081431676380d12183019c6584f7d81a20e9c54a939b06a21bb40c685fa9d8f41448218bd31e2e3d1c5bb8be501a201a4312863d181e072c7be8ba9238a0e9c5c883511d8e0e6402190e92312300c7b48c2d177e1a043708a25145a254448d811f243640aa7bed0c51e2e3d1c5bb8d3f01be410c5e9838f181e072c312905117ca019c03486511d8e0ef45c88043023e25346358da9177e3adc6248adf2b893b1e82890c121164f4c6078d3f20862f4c78b8f4716ee03441a986ef11f63df476350c181a2)) (q (ReplayFast.packedGroup 6 0x4c0078263114a0494013807d04e209bc1dd83012322125c0e590d289db00bc964824109d913ce01792c9114a0494120866f203a004c008800f072213b452c432985960ca2131c433005e4b2403188a50482004c008800f1d56292c44082631ea213b642d85e884c7003c13184f30f5a05840c089c084c70044007832f2b6a0584033841f1e0900e644187b3285900be869866f203a229409285e50022004c007803f00fa2bdc3e3802f1096292c917839110d61c9c38f801d03261cbcac5402f94ce015c45988a5024a098ca0c8af7273a29c472786fd0bca004c008800f007200bc6db807d130622ec52c90ab08661114221838906fe218442f83af256a08a40c991912afa13b43e881cb142a24b42be86e51e36280c2ee9283246e2cfa131c8a515ee4e7453380570f8e19bc09288b300260044007802700fa1aa435188b5256a275ca3991832b1e098c8da84810326363c3e88a1519de1e9c8f88ed50ac24cb414d8903057e09ba9cec66f2af52bde337901d264a229454b866f203a04942f280130022003c013807d116e2a345498d5d123648bc1c8844110d61c9c4ad820b216e09bc57b9190a45f229445980130022003c52c83a328aa1084aaf4a97824a22cc0098011001e1a7435486a3256a275c54b884510c221748da848103263aac525922f1cb2363c4ee93b3142948be3378a93123651aa8facc671161460e42280130022003c69c88bb256a1a74b0148a58cde40740098011001e212c4528a4a9f2719bc80e80110026003c01f807d0e4e1ca40c988570e413aae33794769b43086c6b24ab5a2f21acc7c9466f8cde434a4fbc6b31ca919be337958b0022003c00989f7007e009c55a87572bd92ad633786472b1519be6d092b50022003c00989f7003619bc0c9872b156a4b243e88ea6956b0044007801313ee006c33781930bb2368495a85e500c62cfc34f923708aa289436f8ab51d553b9e67992049ce71a8c6be8a4e9b430044009800f23e92ae6232837e93ef004c008800f23ea0044009800f007e009c4fb958b21a61d7447a8125157246d495a82290c8e23a42a092c90902134473989d71b42460c773922f273a210c33951838026004400780271b6e17c48d192bf23213b9e44786770bea4fb42994e738026004400789f72b161d74013803f0c8e434c47a812511d24b242a185c9157246d42f292351522393c527918293ef23d455c80130022003c01391f51dce4644325939f1ce627da9cfcee72322192c0078011002647d495a803f0e32064c2728ab9236a23d40928f5913ba310c26b95be9dcf0044009800f23ea3b9c95a51f590a64e7a773c8e9259223d40928ab9236a4afc8694e73878e47d2652c69f1c852ae66db807d198517960078011002618942f28ab9256a3294773958a994b4f5c2f24ab990a632922f2d01d0c4a0044009800f007e36dc55c93290bc92ae6739901d0c4a004c008800f01da2ae4a528ca510b21b52739d01d1ce6562c31990d29ce718940088013001e00fc0138e729dcf189c869466f90a2004c0078011007e19ba739c4d50a8117960088013001e2ae21a4c6b30fa239ca00ecd2f010a020404184d528fe4ad4869895b00763b9c00e806900d61f0411f8d890dee1c9c3ad8757032603b480f901d167e22944e08ab90d3e04944ee839b28f621ac5468a67283231ac4408eb3116229641a4885b23a9007677380850102020c26a947f256a006c869803f0072009c00e85e52a2a14fc31286470c921c9c3a0875b203a46440c980ed203e0e7c59f856b10d629bc5338c8d0dfa4c1c8b88cd709d2036406e8cdf18e628543d688830dee576ca134ee789aa3b9c760547fa11e18ec34b9514a8f7357422a8081010a020c314923710d6212cac58729149634bc6775197802642ac007801114b22cfc448803f1b6e01f48b988b708661f1c1bf919703261f4467787a50f0a46ac2b586f700d205841a483f6a8ef212c80e54738026004400788bb1a721a7495a88612c0551ae80e81250722018c964844121a6221434788fd0f6e22c41ff849303964bd48c853c78be6198c25f50e5a78e50fc87253c787f2214c92288faa57b1d44ad68f33217d46c643f875f11f5439660b83f90c7a214c95e90e5108e46c49f384cf15494af631e8c2d2c121d4479993c6a1cb303462488492bfa223c9b74a2b8bee1654754483f89b23d523b0c64b008e0f1c8fa8089010e439441f8761145609d21fcd2bd17e50fce1fc884707e550fe07c88faa867217430c81b72c29507eb1a9615036e4ca2851c79521454c2e2199594a39f4c2c2fb413b865a0cc46bf92d7239d03ce31e83bf1d46033c9d78137027623c407941ab877e0cb47119025035658fa7ffc8511f023ffc3904e85809215124eacc4d0a0a08b43a1885d2c2e2454742803d066e275474195f4a83b21141da91e2a377211406891baa82b17c41aa5413975e0d8c6fd8a8d1a714c9e4218845264d503e42a8a94a4572154915540d8a9a1f743b85409899e17e403086f6a80b2cf40318b58a8071aa434f8ba900c62e6a9f7cea9273217da9f3ce6915c233ec65284cf1cae33729edc6c9204f18cc4354f9d9f3a2a4257fd02715fd4f06187872b0bb2010c0e586e7144a289c0878e9f1ce2378c290870122a14efe3e893b78e563a9a9d7c8530c963a8c89b92ed23ca) (ReplayFast.packedGroup 6 0x186c2b286d498d33d2c9a84a33980a1ce45194a2fa322303c7e8873f180a1ce46fb810f102a2f1c1878a2f1c022e72517cbc710a6144c120804d03560cb41d38b6b145e07dc1a78c691091464639f88530a2609040268739021e20544758bc723222e740d5832d074e2dac02183991bc6083c1c088c724c146461208df71bf60d6456a8c7d2769460e44882992a0545fe76a8e890f1145765e48bd3260a2f2a452c46908ce2292046c33103fa02140fa808d04dd4556994943327c142f685e8bf116e618bc5f051238c4a4b5455e51018bea0fa48f650d38de61bc410690ab89ae01b209dc85d1e4a39a409d501f96ee1f2c5b7501dac6a5852755c74323c504ee09d8eaa9feb537c6134e098b1a3a247044fbb97b21a8c5f24f93844e07d27b1c45d07e93d4622e800e9e3710a4065931a9e0b30ac5f88ab517fd3bf638e9617101d3aae42e833125ae188273ac1b91ce93a3600796472201390e3e58c22807b00f404285971cb9020e4479406810302040414085876a3d5c944915c807b1d0c4228333066200f42678e5c81070214041800e9c3730ac5b98bff174a2eec5f886b31dfa2c0a704c77b0e35053e447814f0cf135b63fc87f7001d1d1e27e874699432ed45e48b9f1b522db2193c2bf064d2cfe197940696370e948124867967e32845e08e09179a35b44258bd1110213545e993811636219c43589bf0e6e2f2472e8b7c90cf212c5e88885178a22045e98ca117822f1c3518883172a18944338f3325aa1d6c9a44ca19c3632845e94e1b9c122f346b68e1b16362cfe5d58887167d386e39a8e8d10d52c6e58d8e09179a299c02b913d1796220c59f4e099c12212c5e88e1b1a5e2f0270dcb9510962f444438bab11022f4c4418bcb1c362f243978a9b1c85386e5ca884b17a2221c5d5888117a635b470d87c718ba2a346ae8eab1c8736dc5be4e1b90962f444408bd3110e3ff45d58d6d172a210c7218eab16fa1d2438e820f02b237ec5468e1a9d573984746c633178d390e4258bd1110e22045e98ffd14ce015c70dcd05178d38265e28885167d37c61418e609b6f1edc4aa4d7b83d208da6b6cb9529024a04423820b216d33be8b98ce122f1245e359891722e532864408b3f90962f4257bc84723ca4bb42ca80089573034c77a4a9b9f46323c2f44a97874652d476089c083b72f4c0318bc482bf11d423b815f001d06b60238fbb01ea37c40d681da94b3217448a89d5045a313465081b5070a14149704a4b9112018c52587870f0a3d240358e889497222403187af0f623a247a4878c91a71b3436588d2942b490ca9049dd916e0b9c45d49d78c521b824adc75b120d22d6359933a8cdf1ce467989ef1bc63cac28f46459032126230ec477001d1796045848087cb0e9c1a8403f807e0cbc21080c91c360d44106887d1d8217d2160c03f002e005447188f10d1e48448f594f324323f5a138cb6f174218ac721403f807e27042108cd10f820344746915510fa1bbc2fd42618b2e17ca0c9c0d118cd04965b68c13180a371c5ed407d8be617d42cb8cf6807f0cbc210888711561a3c8cd8ec105820d3ca0a887b0df100be31e84ff0e96316c013cf632bd9007691595e8803728bc7fa8fdc8027072c31a86e6802355dc32281ab24d203d413282610c39003e0078011002600fc013901f04e2064c03e92c9005e215c1f2801b1f2650a496987c70e82562c7558a4b114a049400e8a6f1ce2454c86943e58cde407403e83e5259101f6337901d264a01f4452812480fb003c03e8011002636dc13881930bca19bc80e8027203e0e6c00e8a6700ae256c3e3958f256a34e486945e5887622d200ec027203e19bc80e85e5002600440078e61003a562a4adce59117222d64ee843308822964855885f071109c613892c9114a22d44ad8a9721a5256e45a866f203a009c80f88a5024a0e6c39885e504e235ec96448b58026003c00888d314b201f44ad84331b6e22940928271259210ec4ee90ab0712218495a866f203a009c80f839b0e6217944358a6700ae1f6c45a8a15232e01f4009800f0022234c52c895b086636dc452812504e24b2421d89dd21560e243ed8a150f8e210c3e88cef2c5e3b9403493ec92b7004c007801111a62964337901d004e407c452812507361cc42f28271259221ac533805728e6434a2bdc0430af5234e337901d004e407c452812507361cc42f28271259221ac5338c6b043635222f4c3950436023a017c027203e19bc80e8db70026004403e800f073600bc09244f38f92584a138c66f203a09c499244ed843629bc64687310e0909c6009800f0022009c80f866f203a1cc42f288e7024a0e6c4358a6718d609c475989dd0dfa29bc646801d2b16256c0318b3f11ca434c00d923727064ad450a8859189109c6013901f0cde407439885e511ce04941cd886b14ce1bf40098011001e0074ac5895b00c62cfc37d8db700fa296442d838911a6434c91b917f256900be1c5839515722962013c4f3005e4b24337901d0bca082c27691b5004e211442b8859216e064c95a919101be098c933958a84c71cbc6b68e08804f01f40088013001e00fc968819309da46d410584f3114a0494337901d0bca3aac525895b003a42dcac591910e5e21ac5338a71004e1bf472787550036448c95a90d322fe072c54d402794e6246c10584f30022))) (q (q (ReplayFast.packedGroup 6 0x192c85b90f3188a081c04084cb218201b2091c33304165462083c0cf077e192c0268ea31c56048c0d490d701e6041c19984d721e64c4c1a950d782460efc3258e2b0352435c9768106ab6b192c621864b10aa0ecc43f86ed27a3033c9e855ab81ea42fa9e1c8912785569644488faa2ab018c5fe86811811407654588ba9d2314148aa4e8fa586118c390901d06f64ac2213c429095900766c1887f27a617cc92185f70582018c3a888fb1e7e1c9c00e80c9084e08349f2834f1b6632e437b8331008a0cac3c780810d3a4f1c58984d9151a2a3c6fb8e71276a20946918dbb1f3d007689b804b0582018c6108c2d18322f946078e9111ea4eac6138e351d7a29546fb801d1d1e2e44921868d270608349a88ba89d23018c43f82c11d214c8e92185f30bea4c542688cf68917018c99188452b7a0134245959d9d46192c882c0cf22094c8e0318be5226e012c031913716ee30645d482c12bd22e44991964f0ea234fc43f55958c8e4b22ac8cc052007400c60754c383921b929c4c3bd226e192c06791e5108a4e24a618352ab1f301c6088bdd1d4e2fb2ac5c8530c7a4912abdcef12af236ea71acc211c6a309aabcc69d09b2433aabacd7909424ae2ab5cd6d0e3d500e5ce94031731559632583c71da54ff6160806311f54b5e19892d6a6f344f49fe51c990a24722897c3b11da531161de8c44915b141438d42c1910a1a3c160912f115a53bc4584e3597ca05cc60c48ad85824de48978879115a0d3437c42c1858238d4844887d09ae43a434788851c6a22c43778356aac31b9471e8ddcaab30be411e55518fa2586aaa5cc2517a22dd4606919717c546ce4028807001d445e5fe86a32671006e2ec830f22a629540878e9f0035395e19991b29c0f552c3d6888310a623bc31e914511c6381c8e08aa5007e395a703c73f099e42fc0599117066e07cc07f878b0f0e021c703554b90a6561431e887f067e4512771c7592ade57a41de8ee2aa931a8c778554791c6308296bc32d06664b5c80b52638a9a498aaa2c509097a00647268848aa832d8431a8bb2906313944184aef87060e04577801504713dce00780f108c63dcaa9fcb7f170236045c34ed9977e2ddc76c8bd2aa7b112c6434dbd978a10ec5d840f797122dfc6de8b80816f02dc040403b81ee00eaa9dcba11796301c91a8bfaaa6f1accacc55358d7e314aa99c7532b9d54c62538840a2f71664030917aaa5b217c1c1535f90860fd255cd4490d3a4d7c55c8f68a55b10dc21c840125590f3618781cb0f9213cc73d8a5314ba28f448d8773079a49da8fac88323e954ae196934eaa53220c3d69415208154863e58eccaa3f10ec6e08f91213d246648c9196a1fb072c1c790fcaa330304826541986625062a8ac455144a002aa89c7691b5d1b0e21a89b11bf639c44e68daf1b1a1e4c361545fa8be2fc21b7c6e106de1b7a806c7c70f0a30724aec20b171909e618a8c1482930f5c1ea900d029225744af890904f2243a7cecf9d20e137b606f83931bba37b47c35511abd22e3a886c3bd04162a7413a82cb04164432013c0270c354e7639c939caa1f2b5464793b4aa0b2ecc5d58b6116f62eb456e93c0a6674ccc5db535fa63e1a8c9af480d901a2f029d9c70516654d263ab8d47108a1f0c9a4842f2765540ea139619235516b61058a9d19a222b42d6516389ca458a72dcbcd1cb641c2a7fc0df15d64462a41c91d290553ce26c8f58a9c72a34a6fcdfb0ed553461928840a9970cc41998080a98f10d47598f59135a26c46fd899d191a3e6c1ea95810d4a0a0427154c58cfa1972a5fc79504fa1dcaa58c8811e6d529606594a4a94f0c3c64d54a5874a0d42a0ad415116152663518dd2a91312e498141e183c2008a3e1c7c32ae14f6e39d93daa2a71ce48a954818f1e1dcaa3fc73f281d51ee73b8ccb1f8551de0698ab4a8e7465c0e586530dc951ae6658dd2a8ab0ec4a1ac7592a1550b64448f36a8533cb41a74d1b8e720e6418784050876346c12d5419908e0cbc1998f5f097602029d9c3bf25193e363d28f8c8a6b1d648c58f3f0dea14d4025539f8d3e56629ced1531996396287ed0fd232d4e064418e18a6931d5c11f533b92061e226fcc81d1bf23d72996d1df14494ca639f960ca64b224cb08950103e60cf619e8080a5a717040db800ea5a300647c152c990fe1d7447d4e6f8c5639ba95ac11f0242028c05e47f38fe21fcc00745e581121792945c32f07f54a0e6478e00959b1804303869f1599499e2ca85f6a183033486041238c960efc091522f8c96214caf24f4f8cfa3a3c7a7521fa2a62f4a90cc88506294846044808b08fd47c61878739125e1e3c00d4f959f2a48da62fcc5f25153b8e771804aa3d70fec1fa81b109011b36366800ea36b295c36f519b981e2f4c61391978bb2004a8bdc3f722f6060403640c7818e02028c8d21f182d434660c8bd317522e447598bbe9e970e9c8e6820b18d2215419691d5281e18f40804c6990aa0cb41d391d5010e06d411c923c98830cb45194a89899e1bd2519c6f50de6165c8e544a590f21292517d50503ad129639f885304821ce46fb9191181e3f4451783b914662e741968a89041e0e141c084a5258a0d3c1a882050dda02ac2808d5f0c352a2639f83b910a631041968c05181e3f44a1a87092972136463482050dda434404084bf1512) (ReplayFast.packedGroup 6 0x80a514c1572c7523563158d9c914b0cc477747d3865a5292274c32f253d0fc61f8833a88d30cb458d43398ffe4e5a0b2c8d501930cdc0b24081819202020a8c1510101052e0a5808082af055c04040fb81f6020205fc0bf01010306060808082bb057404040b381660202056c0ad0101059619c8080814302840404017802e05920b0c01702c1005600a8164884f00540b040ff802a03fa080c0150201096e5c38b6d17b6304c12d8bc884bf309412f8b8e87572e3c67f8be284cb0e649e0425f84b62f8a0f8cb75171e4a945f140cd8f5a03343d280c511fd04d66658db0819b03343d287ad018a30a46128c170e520af46008b5516322b5c86a81670f5e1e3c60683ab0f8e297c3ea87d304be2224930867d0cfe109c312863f0c762dd409a8be314de29c42ec8e711c9e20b418082650d3a1b2c37288a5037a07046298c75061607c45c742658f4a1eb452f88590f8e30949019353145211a41328d7f0c45109e444926110b20af43d78d5319ba2b24afe850b04ca1b2c95343ab981a30a439483ab154a130426a8be30bb236c43198a551d3e3574291886b026a01041c5842583aa38aa1d5cc0d18521ca4312863f0c7604d45f190af14dd097e3d287ad184a43543d787c714be222442c926104be1a749019353145211a4132861b0c4618fc6bf426591120af43d78e89149607cc3c6425f84be2a94267842484bf18946068c290c7e18ec09a8be314e2393c70a41f1876a109a066c7ad018a1e9447f87ad057a580460687a5018a2fcc61480cd16ea18c46008c25182e43543d7813514ce015c37e919122e23cf40698cc5174d04d66148729299a03449ea40cd8f5a1e9461280c51852305c39482bd1802435460696010ce2097c13281d5019a21ac1ca8f1a819b2fcc60b8b5515ae299c37e918119ae45c4a0084e901a6324c5388e4f14de33cc39480cd0c9213540f891a3026a17ec5c78041071619f42768257103e1b7a132c25f0f5a03146148671057a58043d28c25182e1ca486a8bd1072221ac53386fd280219247ef425f8f5a2e9c06287a50f5a23fc3d680c5185219c43d28bf3057a300460b8c2521aa07541d580cd04be30b452f8ab522d6034c324813484bf03340ea885b08ca0b2412f92a7001e03c469481bb25c2060490e425f8592216c444825f0b8216f47bf93ce84bf216c1d58229063a3dcc96d8d290262097c1328a8925c10b26444808b010e08a41644f1b9e362e3ab00cc01181a1a7c5f95191a6de4642afec33b189157b634f83fb08aa2894af2943717c5579634f85d900161b943409540abb72ff46018bf917ae4efc5f355d7886a43f2652cbb1275a2d843408ca4abab1a048cb55d1984a30b460b8c0117c62dd45f989f78c5e27daae7c75910e54ee645b91bf277157360918b70ab8b2e0cb078bf8ab8758dc61655b997d61cb45c05541981a2f440e58b74aa3336c46ec8bc09bc336c457c8fee82073784081543797b22f5c5b28b9717823be634088d98c5632921fdc8d9286e18146c080df16c90cce9ee8dfb08aa50e46c08ca0818b0fec19680c5109e0ccc29ac3bd041648b429a433387f60cc41998081065e0cb406282bd21aa1eb43d2878f01a2133c2fb85f90c4a192c323863d0cfa23acb2d93dd252a3be453f95c9257654145da53dd95ba2d8c5be83931729429e8538b98a1c32ecc5ce8bc716d656645f450a797e62fac5d78b8121c22f0a7a5d66717593be66fd845515aa5274a1c8ca10c4e13945664eef840a07d26f3d24916b921c674a92a687f703144448de6818b43543d78871065e4624adf83fb074e36cca5c8351018a3d2a3c1c72d125d0fee3d788711122462419790d518920fec9ee8e328bcb115456643fb90e20cbc6248ef90f5e22448c48eef292243542f283fb052e1e0c24081b5214e0204a8c951b81a2420aa8cc6ef0dd612fc439850e87f71ebc438889123120cbc86a83fb27bb06048dd4eef865e224414c82051dde4dcc8f54ef990e20cbc80590d490e30af486a87af0f4a21c40688a192a32402c1dc928927aa0cb46c183571e8e559c3778aa50c4a18f47b493cb151a11546fb88d91df254fc10d8e010e0e1f449ee55198f5a1e9447d549b98262ed45fc8b8716da2f24602830f2a3d51863518bf89e3f2e143518b8290ef2dac3518b6890e34354422887100c2062c1f083510dde21dc5524871908a43543d7887123961bbc8cc42bd8f62435414a8f1f0d22422c06882bd0dde17d4422887706a53c7e3d280630f5a23da15ec88f057a39a67348f1ea8bb526cb225063911e217c831905b01014ede401809ea75b55045d6516b8fa245ac6065313985a303460b8a5f22d72fcc9db8be29e4f2efc5d68bb3277e2eba78fcae101011df6396872b171a51845f0415382a602021b8d1cd018e0d4215ec88f0ad2595a14ad0d502aa223c3d88f270f0619ec3d88f270efa43540aa87af2312223c197950100c63c7c00782bd06e2546c2e08c49134a4eb414a83e11af60ee4375871f10c53c9eadc945c86e30cbc031916b18921ebc86a918927da3c9c0c5952706e2179219ec5f12876490a19dc33b06794c063248f32813f003c400809e988b17f434f8c452681479e98092fe8afb15f48f350d7807a2a72622c06317f9048e32580cf0bee4f5cada810702460efc3258c45108a3cfa622c0cf077e)) (q (ReplayFast.packedGroup 6 0x13644ae8c1d0f9622e45468dfb23c6030c1c5953d16e525765f88847111e2ffc3599173151a115430080c32179203e0fd844b1086211c390871b041e1f1c4ea8d648eff308c04f8be10e722e343958c1511661c9c0fd88430efe25745d288a9101e507c30d480f984630743e581fb18ba2a346fd844b1166210c42385070a0a203c974820f06c627561c591e2901f211c4078e8321ba0204880495d98462f8439c8b8d0e5630543938d45253e27542e182fc9153211c1058e5d21ba17bc26b835511520b443e2477f8e722e3439388471106223c6148bff0efe18fc6058f6716e61a8c7e48a2100ae478c58194d28eff1c9c3958c150e722e340fa88431006211c3bf86211dea141495b81b31283020405b477f90861dfc96089408eff02247488e3683eb211c0ff82270de61e040fa409f8e4e027c6268bf08efb06dc960409f8efa307444788b30e4e07ec1e58c230bfa3ccc26a86250c921bd470d809f182a1cb44ae409f920e1de486a877f09aa210c42381ed1c9237bc119809f01a24a3e01d8cab829602da626c63b1e651df661187670e4e3ccc26a89070c92582c37a91ed0bf2082c10280d106960124040806d0efa414460a422f8746410a0fdcc231776221c4468891112630a46158c1d17fe07ec5f891870d662a2c5488e4f189a1c9c1178be119563cca117cc4d0e4e08bc5d28bbb11223074611889317fe223461581fb17e2461c54684550d66144c39c8b8d251e2dcc85e8ddca51f211c0614c4d9776224460e8c2311262ffc4468c2b03f62fc48c38a911c9e2a2c35988871852313465592da989b31345dd8891183a308c4498bff111a30ac0fd8bf1230e2a3c73887cb110e30a43c888250d6608bc5d28a8d08aa4b545f0928f171a37645e793530a2a377497053539d964b86a378b72a51f2eec4488c1d1846224c5ff888d185607ec5f89187151e39c43e58c4d110e1acc96a8be118521e44412822f174a2a3422a88470e864b84765928ea5c31d0c96a8be1108e14546ee928f81862dca626c22f174a2eec4488c1d1846224c5ff888d185607ec5f891871522393c5468df715161acc4438c29182a3874272938317c22e34655875b1e6508be5dd8891183a308c4498bff111a30ac0fd8bf1230e2a3c7388a8b147a267c0e886b3110e30a43c887cb15a62d44626822f17c24b546a98f33182a19f43ad8b0f0ee619744508b8d0a920aac0b69613081d08be4488c1d11262ffc4468c2b17e2461c5478e71151a37dc22a86b3110e30a43c887cb1086144c5a18c15045e42f494787270e722e341d79042a51f209428a860b01a64a3c5e78dd925662e32117cbf1112230744498bff111a30ac8c38a8d1bee2d0c60a8a8f1ce2115435987cb0c023c1426c80d3045e4a7e60a88430e4e1ce494f4c4d9776224460e889317fe22346158bf1230e2a447278a8d1bee115454586b30f96221c61488430c4a180478284d9189a1c9c6558be116861ce460a929f81321c82655c625147a07443c887cb17fe2b4c5a8864916e6302c7b386e10dae22848de81cb19561dca626cbbb11262ffc4468c2b0d66224460e9187151a115431286011522393c5478e71151607444438c290f221f2c5698b511dfe20946268be10c922dcc6058f670bae1b8436b88a103960ac42074c4d912230744498bff111a30ac8c38a8f1ce2034c26c8a8d1bee2d0c60a822f845e31345c6422f910e30a44488c1d0f22223461587cb108637645e784591a0107ee5dd889317fe224460e888d1856221c6148c2303f64a7c117863b25b54a7e611845117c21cac39c929f182908be6118bbb110e30a44468c2b112230744498bff045e4b6e5f092a798b6302a94fc6fb112222344218b8d01321d0c4ea846b1df9316e3c887cb0d461236a358db0845f07ec6118bbb110e30a44488c1d0f22223461587cb10864b547998c150eb64a7c5c68827061e2f3c22c848d0d3a187c30d80fd045d1236421884724fa083c68a41fb9776224460e888d1856308c5d2848d0c7607ec6e98a8d1bee4b547998c150eb64e0c5c644518c760b5a0fdc48d0c762eec4498bff111a30ac611869d0d6e316c60a81fb05af1c9c79941fb9776224460e888d18561f2c4438c290f22210c94f8825104e2e944498bff162a2d44423869d0d72187c30d80d309b236ecaee8a3114723c2422084510346074451e89b500f2265458787731352194c16b82a703f6228410a83ff06ce4d341c98b72a53f29545288df700ae38746e984d90d3a186a246cbe1177622346158c23110e30a44488c1d0f221f2c4498bff253e22e45458a8f152207447388e4f18163d9c35185d9254e228441486e3091a2f3a94fcbe1177622346158891183a221c6118f09253e374c5478e7118164a9e61487911f8626945c6529f91262ffc446929598561a8c60551dd981a176461251a38e7e3e7c60251a1a416465c5c24ab991662ae28b5c733298d31961c68c64838b0e640e2510fa75a5412857c35923413f2e3548fca9fdb4f7494a476191ea1d827b9d16b18592b260318ac886ef30c41bb4f1b9166477212dd56704b50fee2fe83fa9ddf18acab04e8d80323a32737c0191fd93676064807a8efb1ca43be4cd7a57e39ba368c6d11855098e316826282b30d640ac4c938032443a54dc73115352c6e12093da949718cc63c420385e2) (q (ReplayFast.packedGroup 6 0x59c3458683177a2ec444282c118ce2124a3e94ca8a372ecc03188371761104639c892e810710445d591ff08222eac032851b0106192c1e290c88a370194115c3b91541020e5b08bb30d022ec41158b7b08222eac40a867d00ca2abc5968af1175a59249d68043164e2e4c1c98e39175e4f646cf851b176e1f1c78185f90172020c89c85690ace083c28490069e0701944288bb30d022ec44478eed909239ce26794ca9c730e4c02185d90cfa3aa48e080b909823f744f489f313de015c4ab8115144e048408e86d923ee22dc45d87d706be41bc1858256964f2eb403283ad20ea2ecc3408bb10cfa01944288baf1b3e2edc447906320b611242b48b4f164d367e3c8947a964f414c114422b88222eac5d9806507861d34ab28aa111e2012c5de8681176255d4032874d07862a84ab2804b045621448d28baf275a2ecc5c993d9007a146c3e387cb176e223c59395450e35146e3548a0b1b7110465d98411175a146c5b08d9f16f61d8c8d292d91725367e5d98b61102a01945508241009200bc5d792bf074e2e4a337cf030c01146eb2080648823144c03284110c96367c77644118a362ecc2ec8513090a2054032885116c2012c9d681cb08221d348d28baf0d524afc3728b9314420ec402b92a91cee14345db44118bb2144c40a8aaf165a2bc45bd96492bc624bc02187d9082228b44f9866f0a42486c78a441187320c3c0e5891b14ee490444f84108a372ecc2ec8513102a19f40328a5514b63a7c7278e731c722d840e586e50d3a1aa45d7863d2382433c26091c909b2592428d4e398a262ecc03295650c96013477683b31c721b940de8e2a9ddb0194742d565020d39ce2898bb300ca4eb43139565175e39b602680f29b3f0ecc864466f8d5e56a2262c1650989198ea658ca282e70e640218cf30cde3e649054065976a05cc5bd8d9f00ca0eb447a8bb327ae2ee47428bad16c24eb42ec8eed1cda18f447588f1177e2ef43e886631ce62ec2736ce6d17593bb66cf806511ea2ee41d693d7176a3bac4758f269b9b1d5c48340659756367c42a8dcd074e0cb40328751152a192c474938716c101966e68d9f074e21545da8bb900ca018caad8f270c7a0072032cbb9176637348878bbd02e601345d68d9f16f62ed45d880650d022efc7768baf275e2d849d68264a21f367c196885502e623bc8a282c100ca238c5df4eed8c4e13940318bb12302115451288e300161a045de4dcd9b3e191c4f64d9f82e62ed46cf8bb91dda4f5c5d58bb316f62e4c1c6872d04362eb4083910f275a2d8433e80432c9e072c6f18baf131e37347544eeda7ae2eb47768b611b3e2ee40b98b7b176a2ecc8ec863d1cdb2ebc7938aff1cd947661dc93d7175a367c5dc8bb30bb23bb49d68bb511d62efc7938eeb11e2198c5de8bb10d46293c68e93ca9ddb3a145d94d9f91d24f5c0b98b7b172623d45d5838d17663ff45df8bb504362eb408393ad0e662d84a098043039618f496d91d9257a034c6cf836882e70ef40b948378d02564a0b9c1730eb22ed49eb8bad1dd62ebc41b88e911ea2efc7fe8981176520de3ac8eeb175e20dc5d94eeb8c7a3bb241bcbb927ae2eb40b985fd0c4e20dc031884f11d6238c5d8922d2bd920de2fe8bb91e4e2ed20b9c759176a215491583b10ec648b431e8bad16c2012c5d98baf09ca4d4c5df86a9270e032426786f10f1e03145db8ef102e62a345dc8df7106e3bac6b45387976618f45d78bbf0d522ed45d684e50c4a21549cb8bb7228a21245de888f1e4e2ec45dc938511ea4e1a9cbcef1151a11546fb8609196635a29c2c6811c814d4e5d9922b0c4a2ed403188eb11d2238c5d88bb92bca4ba671e9236a5c342fc2fb4e418d3e390491b4d9b83ee366a96dca39191a26d454783691f8e2c1a742c8f517722ed44758e8527ae01340798f268cc7214c00e80451baa223c0628663253f509cadb4e85976a23ac5df864b078a4e2447a8bb117721a8c3e888b7151a11543ac8eed27ae3a128ffc8f117793a165d69237175d01965d88bb517722dec396830f0fa212148ff8a8f1ce220acaf185c90eae019432384d51d0947fe35193b8a20339b45df45b18b620b744964f93a9960d526a6c64110a63534024874b09fe009a767c23300753a462228ece9d071f6422188b89c731a743548fbd175d30ee35781990dc1275635791fe91531d0c1399212901f018c47c477fa1aa434a0fdc6f321a6083406885f50d32490c44a409f908e07fc7c94099813230ac4448727013e07ec6118c4d17c21ce4046cb8d11523974267884721ba030c72e91010096135c0408227011907ee3938c23182a1cac6268be0813f308c04c8c2b110230a44448c1d0f22018c39381fb1086203c60a94e9013e3d9c95d8bcf0efe257601e90dc813f026461588811852018c7b3880f182a027c5d280991856018c5ff8bf10e4e308c4ae8c0a888f24244828931088e4e124aeca831c9e29fc22a800b22322f849808b72901f308c393872b0e5a2f8461d8b8c813f308c04c8c2b11022224393884329d2027c3bfcb8d0e722f8426a89072c161bd40f682fdac0a17e4117c2050101027e393822e813322cc3938c231086211c04f8be10e561ce460a8b8d0efe203c6a28099253e410c2e18f83075e4e4425e8e390ef23bf417e8e650711203e5f881fb1846211c5d2844b101e) (ReplayFast.packedGroup 6 0x18c5fe868118264f6c5e681cb1c822fbca0482411ac22234a484d61979a2e8cae68d6100c950263ac8b8aa7b74f944758c26a7b3050463a53d5982e30943e48c1ea79f07bc44a4a5f94be305a9e0c057275b2e74607900118b94e9639f86f0a337466c5f24ca99952154a9d1c5d9149d4e1e1d8957511f54d4e06380b6a1732e4c496913321714cb644694b6a65341941068cb10bee39cc1a8506586a641941ab52e390964b6e26e8bd083b71a7c35481da9757224c6514a65874e2154aad801c8ebb191c3ae89ed17291d76323806317a60d645d58a8d1bee29945e1885324622df496d875d1e654b6e5e48bcd1fe655725d5c06317a64b6c5d54a6580c62f4c22a9329178e1aa497194e714ca2d8a994c45500c62f4c5e386a909aa4b8e1ac8bc917824b645b19389020d4b66272862f1ea9474e44993ed23a64b6296dd5f3160e22ec44795a308664fb496cc5610f521a3433c948d02b92eae78d8bd2919f2f44467884b179d233e07c8bc70c6a2df4021810917a2144c5e688fb0bb2018c5e289490f8e1ffc4678bcb0f22546452a8a5b1d3e393c29095e509b2433c5e1494997a22f1c0318bc50d022f342ec88510e7e18d45be804302122bd45598b311f02136429089eb13de3a7c0e8899f147a289c52a95e51f921b9c5e186a5038e4b5c7a189fd17962eac3c890a31292228493183d18cbe0f443ba43e5865a0f928bbc5d9265a5792832d4092995137626e8d879d8210b496c44dd89ba219e66880d1085e17e437784cf1f2513768bb80b9019e2d8c26e85f30dee1bc40fb820b06960d341a38b7d1b0e22c42988111179e219c6598bc10ea623f2659d2a5196633fa26ed177019e2d8c06880b913822eac57a8ab31662130426b84d5099e17bc9ab90e900da2f04a658081110a220410687c3069e077c5e28bd30e4e0e2c43d8bcf10ce18e44d583a314de299c5be89ef00ae010c7ee92a50a3e169406984d927ea2f0c26e917301b241928bbc9c115ea2acc2fa85f90c4a130426b84d5099e4d5c8748bc12996210c440919f11060d545e9838b10fa07dc10582050dda2f3c5be80a110ce398439d8fa914de299c5b18cf313de015c0218fdd19fe2d2c28f820f05b213643908bc928924e948bb82152a394b6634c8ec119a208348ff8355257b532c90dc4cf0ded47fe760820d0d3233442f886f69157221c19791ff1d8222ac10694150ded47fe19789c10f6e334447e91bb0221172e350867f0b961b7a8fbcb79172e454c5ca43fd91260ff21efc88d07bd47662ec8eee9b8b371491a4c8f991e32128c9c20904dd459e0be81aea1ef2fb49d190f6a19b43345a1510f8faa560a7d5c3991f5513ce3c884f28a5314a45f751018e9a351282dcdd9200f332c7ae4f138c8e503a222c4451e253ea61d290f29f3318f44298a948d9b1b2c3664f27877e270a781c433232645e275bc89327bd355642f92e299ab010c7d443a9865a02146aa88430752340492b80fd01f633540074ea38d8a1b040074e39aa7a38ae6fe8cec9bb733846dc4d9388c2118c0074d8b865a53f2693c861258a11a20f7c415065e27941d084591a4e0e040d783f305e607bc5098cb8835f362c0d784269b17513c0d7816099771eec49b4c778dbe1b842bf8c76994b364c1c04bb78e8603b25c9c6b9088a22ea593c2bd20c6385c3794823a32e04de0b98a26810738f488c406580ca04dc0418689aaca12a6b208106859b10fc0df849681070b341dc8bab077a471c1c581371726019404180f91771020e5b08bb303962dec0418065102a0c3c2548baf005e2eb4b2493ad0086465c5128a2d12a2043c48d811f1046378a254d2bf11b24402166c06515422eb407c8bb9176617649d68b61026e2e4c0418851059a2dec3a691c90c7a2ebc2548bbf231a1aa45128a2108aa015c7aa8db909b2365a254c08300c623ac5d888d917550b360328aa1275a2ecc5b0813717260b3403188e311d62ef45d58ca520ea2eba166c137172609040328aa1175a03e45dc8bb30bb2020c4288bbf0e7e3bac8e69017175e13648c686a91b1504de03283a70d1204dc2f790c883b33f7465d8fc8826f01941d38aa101e2012c5b0868901f20cb4041835127360b34a3f8625026e1d3495c8d792aea459a09bcbad17722ecc2ec81f709822decb248fdd09ae27cc4f79289022a289c8d08baa81e30e9c550832d2aca192c06790f5009a04dc7518e2b01e212a40ec46898d12192c621468980ca0e9c5508bad01f22ee41ac808310a22cb45788b610d12189431e8bb3175e2edc55785f901720344593808118ce08b45bd8e391a16034c73181911e063adc34f8ddb1f913c0e02186a91f922894510895100ae39f408e8d3913ba0e640024e3980ca03e45dc808308660dec71c847708c62efc5d58d391a3a465a71cc0652bc2140c99484be98cf0e9c1968381198606d47314aaf874e0cb44288233155d2ede03283a715422eb407c8bb91766176431e8baf0c4a0cb404185ed06a24e6c1ff818d059a490c7608bb1177a1a7c36f8a2303a222843c88bb70e7e1dfa593c32d19452abe1c08cc3106f06d40804689a8fe019228dcae10101020e0418bb901f20192041cbb30a362efc41b80830cfe2ec43448bbd155e0af41604aaf9766146c5df883701061a245de867f176222142b9867d26ad20de33e806510a2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x393c48d91a11e952b2e47d88cb877e0e2c32287d704f652343e388e317a62ddc8008851234a41147c08b910e3a2f9426c820f0c6a1ce402185d9103314846648de28f070efc5b787d704f630846038bcb0c8a0e9c1de8b89061e1e0c84f893911951e0e5b7827b1842301c0318bcb0c8a1f5c3e389d11c9e1e0c60f8b17232e41145ee478384f6551a322c7d704f64f6432288e327a919163eb827b27b219144758bb48c8b19143eb87c9291a09ec9ec8783109e270c47583c70766536a322c27b0fae4f643e4884f291a19147938b6e8c8b0cbc13d87d727b223aca09888d00c61f245fd8ae3177252340848645232e2f74323940f174223649308bec8f071f5c3e48b6f04f64f640318bb90c8a2b8c3c19413232e2f74427948d1d6a191c918940f26651e0e13d8d610fad19163eb827b27b223ac3eb827b27b22b8c03187c914460744516891b144e39c4512845516de1f545dc948d28264d9c3c188191596019475a8dbf0c8a29dc5d0838b2a162e22565c7d704f64f64571806317721f24512845528262b2c72d8bec95970cbc5b7806317f6213c315869f04e245c41d3846f1ef11e0e0318bfb15962c3445083ff1d6a102c206832f1cb64d1c5f68b890c5645f483d8782976b504c3eb827b27b22b8c0318bb918222fe43c8901f16da3d540e58beb0c561a7c46c86e1173e288c0e8899f2576228432e8bb507fe04f46a1501f8fae09ec9ec884f29213d56429948d1eaa3fc61de8d109eab1f5c3e48b871fe2504c3eb87910f9209ec9ec806317720e9c7aa8b9f18c601927f8c853291a34427aac27b0fae396c9ec4bb995c62c5c34087c917f11f5e13d8c2700c62ff4604948d1836238c61286812b9a23ac5e681cb0fae503c3128f5517de1a7c3708a2303a2267c32d865d0ed204f495d88a124a22ee27aad48d0fae0e9c13d8c27109e34423ebc27b184e23ac5e68c1b11c630940318bfd18121a04ae68ba30fae2ee446c8bef1cb70cbc6a6c88d24c124e6197888d1e491f86069813d016d1f5e5d18bcd285610146df89cb03a226749d388a084f722cc3eb95cd1eaa309413d8ba30fc22fbc80092bf28fd1f863eb8f55184a0b04a3588b3291a4f9442890010d4624e413d8ba318361f843f195cd02462d345678b111a224694478838b00923fc4a43802f007e2a345488a932c5a01946fd8e4f12363ec455484532a6924e63eb95cd02464f9445990010c6a18ac5ef8d4d17dd09ee3eb8f55184a0b04a3588b327ca523480086a311e23fc460d87e10fc657345a68acf162200fca0780650c4a18f4323843b1b82396c5f7962d151a2a4c341867f19de115480f80d301b242544968c532566330c48289211716083c13d81f912713d5644b88b30fae573409193e510a252343e392151fe24004a528bef268218ac1dc92d308aa3d545d1832d155e402c7c08c4121a6083426c86ef2c0a18242fc80d30102140c6c54f558fae5734459900117de18ac9a093e50f8e252c7aa52d3a91a4f9442892151fe20ee43eb95cd11664004a528bef0c564d043e38a25151a22ec21992d316263cec20a832f0e3a2eaca3586810dc206f44ae820d252212b2969c8b30fae225c9f28851242a3fc4a529341151a22ec21983b902463404196809d27e60cb480593e5291a0ee442888b30f8e3e04a748c41062a434c969820d2c0a19d49e754a5a91a4f9442892151fe24dc61dc8d10a42b22cc242889711f51f5e9f28851116652349b887d713860f1447d501f9d22338490a47d78f961f5c6034d639ac6378a3ebd4a51fe21f2c9f2948d203e1f5c4ae8b88a03f52349f28851294a3fc41dc864710fd1f5ea4693e510a222cc80f94a51fe20ee43e59371183e2d245658b0d0fae1f64b168739008652b44f78e9f14aa52dc513906f0d5234445f654b78e720c2c3ce8daea95b1f2c7d0962d291a4f9442894a51fe20ee443f86250f8e252c29054a5a6e222cc24288faa6e31f2c9f288b30f8e0b044788ff12002529480f9371220252343e582c111e23fc49f2885111664004a52901f26e251ac3518f130f962e24459901f20023fc49f2962d0c6a04dcaef5371aa762e849b88a93257e246c5f69277234a2e22a52d3e510a25246a468f269f6728945468fb2a2f342d48bc548d83461cfc9f2547f91e23fc27d9c6a30c6a0c2485c86d71f6551ae5fe87cb17f5507e7388410a8272f345e587c91791068ea0988e3034550565ef8c1310622fbaa09cc270e7e4f62a04c8f10fbd068e39f81a2a50f18bc677510581a633127a3cbc50d022f423efc3bf2b39068e3ab872727ca4f540d187df0eb201349ec8063109e4a1c571910518222e1c5fc8bc90f221a0418789191e8e2db2882c04d0f922e245e58b1727b62dbc7a3c64b077e3d1c88253db8c6a09929ecd4ad18314a1e0d193e51ac3358447594ac9ac323ac60c47df97b61f245ee41a3a7ca309c47595cd0eae2f7c3ac8b8b00864f549f28c271ac20b8c0328c090c6a018c5fe8681109e304c60d87df169a2b3c5888727179a072c1cc8e4117de0e9c9ed88471ae24754069811f129e25440e8899f139a289495d902b00261b843cb87990ed2068c9ec865e9ae3213c102912b0c7a36cc05c92870242231437b89530c3613044f78d70a7b74f9479b8c2685c7213c19a82e29ac357343ab8bdf27ca309c604863527aa) (ReplayFast.packedGroup 6 0x188486781b7210217dc26b8ea901fe24440598b9116ee2ea41c988ef0e3230b460c88f52ada28648c4833d27dd310637b84cf010127b65fa862f17ea2ea406f84e5043643c22dfc335175511ae3c3878b0b7e15aa17ed00710550bc61fa846d08d6003a096cc21184e303c0968c2d0f220bc45bb93d719920bf442889ec85fb2f946138b910e72176402186350106308461687911b62295474f852109b2148c2608df705fa1cfc60c8e351c0234fc5d48a651c324f3c62042fd81062f946108c27185a1e4439c8db114aa37dc17e8c191c6a38045fa8ba919c70e9c68842fda9d21bd49d2960b1efe0bf2664cc21184e30b43c88c0f0eb246945fa8e3512ba23ea178c3bf05e127b671a885317e90bc617893d7009a192c6108c27025a30b43c88c0f219238d40798bf485e304b46168c0f27ae3084ab28c270f2238d49178bf4825b303c613808305820bc460c89ed025a2e449eb91a517ca2fd47b48c358e5630d2096cc190582303c61380830e5a04b45fa8f6927ae2f9461ac4e50c4e3a02096cc2711e230d43ef875709aa3bac096914c986b2f4c60c872d0482192c6078be5009a30d45d495ab1f7a388c55290fa93db0bc460c82c1181e309c0418b7719922e444f68be511e231024f6c2f11832020c61382c116ee33246718d3f184e00fc47889ed2941338e0418c2705822ddc6648b911806303c57f869f17ca191c01f88f1181e27b409b4cc9a7ae46945f28bf51ed23a9240cc0dd01b23152178c73f0582020c4788bd3181e309c40c93d7234a55945f2804b17ea3da45bb85d903963bbc5d483b1220235e417892a89033303c6138b911032214448c8b7718823c4c5f24c4197a61ce490f8bb9919e296a40ccb9117a621446078c271032344401f9577238e3ff45bb802f24ee2f944a4c8cf13a120666078bf51ed200fc254813682cb022c9c8415f82be0ec40b28eba8a770eb4428853b2c5213e46c980c927e60e041c18ecf001d1f5e4758bca8c8b23ac5ca425d911a022c04382292c7904de5bb862b1db1020e32289c70d8652343eb864504ba04dc471806301062fb45ea8be917e64b745e187910bb220640258b67232e289c7388411221a2e0240cc8511e4d020e32289491d0a1b0c3eb825d026e25244718063159a50dc40c8bc5178e2e545b18083176920663eb86c3026e018c4a4825d11c62064566cc0d17c62e9cb008b752a82476240cc04b0d86523432281371292018ca1b8acd17ee2da440c910d17052b363e387d70c8a1b0c09b894911c6018ca1b8bb90c4e2ed4512845512962b325dcc9490fae04dc03186c30f8e5234322943700962e745b5862f17722834428910d02e62e125dcc94b1d952ed631395e4929304dc03186c304ba191442887d7291a1f1c48c910111c625245ec8bdd17822be455b8b3516ca2f545bf8bd717c61f3c31581cb061e0e6434f87910d021b845118a2d03a2267c48d88a10cba196c84f90d90816067493149498d861f1ca468645026e214448c910104ba1f5c4a48be9178e2dac5c2862f1f0205cc26c8a0d074e0cb418a88c70706034c3034ae390a224645b58b8514aa043c90581f713e30e9c62049498d861f1ca468645026e238c42889192202018c12e87d70bb225244f88b6f16ba2d9c5b48b750c4e57943c8941f144d25263618b630fae1b0c5be8739026e19143e389489597170438f49f18c6a1f5c2ec87c7291a1914880806304ba072c40c8b8117061a7c3728a2508aa018c5c1869f10a219ba40cc7d70c6a1764322948d0f8e010c1cc8818919f0e640218739039618d42ec8d7319c6393c0908fdd232e232e05c8da284f71ce413d871a90331ce44288f8104f7206438e41378d86097432288510fae09eca468bd317ca40045fa85d90c4e233c5c888cb12322ddc0e588fb05823da409b86e490331364107881892330ecc4e148cb84f62f944678b91009a1b0c5e98ba911961f7c5bb48cb871a1f5c39c830f2002097413d8bf50c4e17640e5804301be232c08f82c112a630b473893ab1b5d233e3618645291a5594025910c91972fd47b48eee8d871914a46895d291a1914428878304ba1f5c13d87c71f021c7426c820f0d860e2c1d688eb17ca40045bb8b9117ea2ea42ec86350e72010c06f836713e21482361d48d0c8a21443e387830e3a083c7c084d904ba1f5c13d90c911d618945f2900116ee2e445fa85d90e72010c29089e918d61bf436182330c0e034c685832d258a1274281808106a11e0e1e289c28d872fd450f8ba884bb5234322825d10a24dc21efcbcb17ba301c8cb8b6e84bb523432288511a225234565864510a21f1c456825d1ad62314a65926084bb18f4565864510a252343e388ad07be019438e820f1a6e232c03183bf0fae1e0c3e687cf0716034c1b9825d0156089c36188cf0907120c5c78b8316fe2e145bc84050d02575a241c30f06c22e9c5cd8483173a2e5c340873912310d86187843506c237ec4e68f6124ee3032361cb6b16422d8c5518ae516ca2d7c5ae94b3061e1ce4361836084bb18f4565864510a252343e388ad07be019469b871d1196018c1df87830fae3aa42fb867d0b2a1a6cae586f303ee09745718b7516c62d7c5ae8b178f22318a571c8cf15c630345f18b8f0c6a208a571c79115c5233e5e08b7d0e72233a571c405257629fc5418a85021e)) (q (ReplayFast.packedGroup 6 0x3c2b287850f12224451a890300d64d424c9c7130e822cd439f8b510e4e264c746884893271364048809729960cb42828b2916720e54316852113263982746cb51110639ae4258b549a7f2c047ae8afc98ff2ff47878bee87d70cb48f0431fa99602120ecc3b5197104de15e8eb5120d04b60ec831f239204dc0968c27063e303c0ec8c1918fe2fd43ac80c52b9e1bcc3788be503fe082426084cf09ae1cac0368e6b018e27bc2fa8a2707d63b048314c7fa34a076209bc1d9063e23d44778137078e46c446fc8450ec30f1c06790f323ca4e24245c5f721824e6209bc76103b20c7c47a8bd311de30b43af8c0f16ee47241de92452b16503c09b884317ea2ea42459421264652d45df47618ec204dc3b088df11de076418f88f5078e46c42fa85f70b2a1a6c860952691bf033c09bc1d90ebe0c7c47a958b281e04da3b0c1d9063e0fac44785f511be43ac2b080d100da1d7c8e483bd281e1d8463f48df87d60c7c2fa81d901a259548e994ab11be3b9218fcd3f03b20c7c3a688510c8e192c025863d077a03e409688fb0a1a00fc44192a9194604dca6583eb1d1934fe0ec8f79063f191c325804b03b257a418f81d90e330f0ca1a431f981e192c5bb8bd3039630643238be51a7e18f4312831f11de43ec6018f69246e38f438c50fb863e23bc0968879007e53b218fc8fb185a07643af951703b21d7c323864b00960ef418f8c0f0c4a34fc5f28b7717a6072c60c938518060fac31e8ba9091650845df928523a61b4c6a54e8d8ad2414c7465063981e300c97e800aa03f1e94adb50078f1e1bca62acb1515a63152800c8890fde1e1a7f9c38117493d562ec8f148913133c2444f3f87863cfa7a5c0631601381639d851e998f0cb4934916120491d8603188ef03b223d45e98c0f185a1d7c5d48e0517ea1d845bb94212caa2efa63fc75f2712012c18f43eb80c631fc66383eb0d1e30b2663c06301da3d2c0ec43eb998e018c7aa83eb025a490c15e82092b6d0fae03183ea9eab018c44b81d92695331e44b80632696018c66381d898ff3fcc63f868f1ea9331e9218691198d31fe03181d90eb231fca1f4ff380c61a3c7aa81d91ef31d644ae4f5580c64d2a7a7d115001d3d2e3ac80ec9e4f17c42f593289e271cf40764ed98e9203b22c8c63b25da423c2fb8aa50092020403684f70b213b3e82982290ce53aee378960b0f893ad63a080ec9d4b361c92d47b38ac21ecc3499478829f06340c4814f0ad202da64bce59192e482a73fc01908d51b3e442868f1161122606484888c3311048b94593810e4a8a29dce7f270514ae5fe86a31811149e3ab83b9239a149c06286f30de2083426984c928324a2430c806c8a4f1d5c1dc91cd13da43242958fff09f2149c3678ec68a571d5c4f683b9146608348648ea51d8e14ec295859310023e02752c7570772473426984c9251201b406383e49d0b2dc45e68ba31b522fba71acb7d172a2f247f98da09023204499d4e23a84a1e126b0c903011646aa69bc72d151a2a3c6fb8e71262e236c4cd4cab97162dc45d18ded17dd286671b8caa83b34f5c0ec49ed865a5874a65413796ee2fd45d48bd3181e3da466b8137007e30b2436c62b144a28b422a891b230245f48b88f1729b916462c8853c83b32e440ec8d3710da2ddc5f28c0f1ac22fd460c873313da215447a8c27025a2bfcaad8c0290db34dc5bb8c0f17ca07645fa862717222f4c0e5886d185a358460c8733270a27b460188551432556c0968da38ea235e64c890d29ac303e439f812d14321dfa436c8ef025a220c613803f17a634dc5bb8be5181e2e443d68a1921a6233c436873f136638648684d37ab6a041a664c0cf2651076602680f303b11b3e3d790d52512186606393e283b32e445f28b770086303c31a863d03b218649fa90cf01a61a743678bd30396242c4a88a250e3231e63a8940e8e33303c63c8c268d9f433c31e93f501fa214c1d688f511e2344461690c9181e2f9461385d90e4e04b434e863510a617f45c880c51e9e4f0c36f8a251d3e3f7453284c10daa1b3c37b808b0b7a4cea30cc1d917222f945bb8043181e18d442984d90c32130438c8c19217e1ccc069851f13e6255c4858bd3075a344426b86ed26a1242e0e58399023d1c660ec86190972130426c863d17222ddc07c80c917ca010c6078635184e04b439c906323e6147c44189ef25fa289c8cd83ad219118660ec863d23822a9430c8505019203e4096906323e6220c34d8599274918660ec8b770c7a214c1d3832d17ca2e4460c87331f32470433e8aa50bee13640218c0f0c6a2d6456d8b1d0ea247fca7b8c27025a2994616806d0bb2031460185730a421bdc4f78e9f040a289c52a8c6923aa3f2437394b70c321a9435081c718ea4e5416a8c5283b318f45bb8be517222ea41c981d909b2332460c821b0e322a9448587512bdd242e5c88c190e66010c6078635184e04b42ec80c50a421bdc4f981f712151c6666481d90e3248cc7544cc98c7a432407c812d1c0e3ab238cc1d909b22e445bb8ba9072618f442985f10e3223bc61688f501f2286460c93ef2bee55b238cc5f10cfa130431e8be516ee010c6078635184e1ce428f89ef144e466c1dc932883b318f46078be516ee18d44298b91219e188434e81b721023aa42fb867d09821c6461387390bb2076238cc63d10a6) (ReplayFast.packedGroup 6 0x20ac3e380830fa22d64a02888911d62d0459886810dc61a74470843324ee125c590838d00222ca2129c8eb1661093e5a68095012e401c41640c1818210b208bc1f704a50306120848501820e2c1cc838d16422ca442a8efb009a5672060c07704820304ac3940b07fe10142198b2d022e2ca422088e916b1045e1978db307ca48f468581e9047231a4055808b05e60bc41f9889302fa0582060c06f00e20144039804f00a601dc5638095012227344e4810f00ae03043938733166a191c4748b59022e503c0fb8b290436093a08bc06f00e20144039804f00a601dc5638f8d2c0e27c46c78b288183043c4a8806f00e20144039804f00a601dc56380950122024c7fb825703ee083c10d8b29065a0e9c661835301a602e408b899280ef0304120832d00ee28cc2548b50946701dc06094cb10962d5414dc4cf1d4901de060832d16520cbc596805100e6014c038804f00de01dcb038b2114662d546948b51153e0a6c59888e711e62d645a687cb089644f466590ac853701dc060832f165a0cb45948b2114662d546948b51153e0a6c04a8093086a125c4e68d5d224621aa694c095058223c44718b3d16622d64a8f8b40946703041968b29065e2cb4028807300a601c4027806f00ee581c04a8097104603e45a680830f2220a45288a3300ae2cc462e88eb16b12a7e06082410e4e1cec4f68b34946703041978b2d065a2ca421a8b2114ba246c93b8b40853703041968b2905360e4c590429b81820cb411f8b510716090454f8106847f0e541968b28818308fc0fb8077012a024404b829b166a03045a888510e7e28cc5a680830e7244847fb82530716083c43f87210c4a136489490ac9467030407c8b50885b23d459840c181822d6442b884b02222d52060c29b166a1cec11f81f700a201cc0298071009e01bc03b9607012a024445980c1169a1f2c8568a5514a2043c02b8ff704a644f41c58395041e10cc594885f0701030614d8b350e7608fc0fb80770e7a10b442180c11fee33cc4258a6f16aa21ac3db88870c4a07ea060c73d047e0e2c1ca839b073e2ca45988b21041a0814694930d1ada35bc3dc871b2a621bc41a884b9018110b6425881b16aa1edc6c39356853708fc76b829b03ee10b45a6874100a201cc0298071009e01bc03b96070e6e468442e8a331671468604a80910e421c6c10787c704a64486aab90ac9daf10b46c4878f05362d3427f8b3909fa08fc0fb805100e6014c038804f00de01dcb038095012e1cdc5198ed7021e29544164ed7812a02447fb825307160e541cd820f16522cc46c98380946736243c78b4d012a215c5ac8b410d523bfa14dc29b085b271c5a8429b9a5e39aa11fc077047e2d4414d835306aa0e2c1dc83ff1662561c4e78e7122410a6e11f8b5110a2090405c829b1642012451986251dae10b41dc887f1d1a1d2c59a442d80ee03e45a6842d14ba246c52a810f12a20254048809316620e6408b958728160ffc6d98b2906be46c412b4ed7847e2d4403b88ef007e46845a68b2d166210b41cc8a5d1236502c6588ed6a34310aca494a33847e2d4403b8a33224310b407c8b4c885b2054041842c94670a6c59080b9047e2d444288091012629544a8812102320e2c1c9839901a60d3c5948b31093a3402216c095012e20a4856878f0e4e1bca14dc23f16a20efc39f8a32847f39ac3e1823f053610b2658c3ff0856561c59847c387160e6c1a7842b166110b605c8091012610b45378a7113de35cc0908b210196334437b86f309821c9c3a090ba885b21ac7308737166a34bc5a6423f85361f0c590839f10962d54890835516620ffc216842f2b0e27346ae886b1cc21c9c11f8b348f870a6c3e18b310736212c5aa835507fe561c4e68d5d10d63984393957316691f0e1db83528537219414d8cb1166a212c5aa91230e82032c3e1823e996318e44c9429b8c4a212c5aa8355085a32c203bc241053646845aa807723b248544114f0f8c6618dc3148b351e1e2c8290ac095012e21441dc88eb01f221fc5a6862523c228945138e9f1ce220b43c78527274a47fe26090baa3c318945a08b591eea1aa431e8b38a3b347848ec8b50a3c346847354077a3422d5403b882390962d4203bd1d923422d5414d80f9169a2d044288b310482271c59a804d1d1a1dfc3ef806916420e6441180772b0e502c340840508662cf49f68b2ca3b303e45a68739138e2cd28d8cb4116622d5440a873911f62cd4459802f280a3be459c4fd5a7ae2cd276ac7a520ce1fb43c38ed50f12210c2c48e891fa9468614d87ad21f6466e6c389c0a1f756143e187ad0de2220ca1385891d824d5a831c8510f5a1bc4ac28883007e53b4a8140778536025404889cd139e043c738825700ee42b276bc4351dad3d764788b309e1f542459c4ed79b662ca2746cb410c6a189c59093af1671131e26385f68efb1414392861b0efa18824c9c0cf16410a6e393873f0e7a1d045a88b350536217c42e8b2916720e54316899285371cfc5a88741166a1cf4393829b132618cc5a0429b8e7e2d441cf829b1641264e5a68b51012a024404b8e6114de39c467989ef1fee148c0fb84c11dae1bda14dc9930e7e2d441c5839b072a2cc4594832d297234a47728711046608d4746800f06a60d44106841525120a6c2ad87889dcb1c9496083849d1b1c4411982350182))) (q (q (ReplayFast.packedGroup 6 0x3aa380c09116a200441de8b2481d72d34a028b5916821a0438080eb166202445a88b41280a0044592874d10a255946888b21167223648808b288e0302445a88b4100222c9404a807300e201bc029804f012e01443e387ff2c0e1e444148a5b1c9e53843128ed281d72d6404888eb16a1030631d8fde81232d040608b2900222c940498097012216b44258eef16aa2c8410580cf0f8502463808b350c6603ac0088b250122024c59c884b16aa082c6c392f516421f0c05c80d1024236dc6688953169a1bdc4f7873523fd1f0e6c385f909ae133c8748f928f671d6c105834f1a3e532a380c01119b22c92309c15100d903060608011164a06b610593d081830044592807701d62c8404980910182004459291c5017204846b98a71074601cc038806f00a6013c0288b35035a2964563872f135516b634f86a9280901de1d18076835b2c840088b25035a4ae495981b51cc6040405591c4835b2cd406080eb00222c94048807300e201bc0298093009e0144563872f29ae27cc4ab812101724712060c0c1164218dc5a040c1835a030459c41ad8c4a004459283a316823c3c31981ac81d70044592838b168203ac598839d07222c8459485ad0c4a18a43198b39035b06b459a45ad8b5a2d340758b3107222ca41c58011164a1d54a8545ad81d62cc41c88b29073a2c840088b2500e601c40378053009e01442d68613167211a49348433045a2b1c39487d1047e2a3c45c46138b5a03ac598839116522d041c58011164a024c04b86a90dca289c11f873500ee2cd22d6c0eb16620e44594832d073a2c845a0838b00222c94039807100de014c049804f012e01445ac940510b616b459c869f0dca289474f845522e2034c9598383158e11dc39494d72c7e49522d6c0eb16620e44594839d1642160e234926908ea4b947de40eb871600445928583169a212c5aa88e716b2184c5948397164203ac3e885ad1689184e0088b250bff082c216423f9ce227bc11f90ac8b07212c2ff40eb80222c940758b350e6a025404b882b14a2015c62e946f165908fe3e38011164a024404b87d1168a08b442f87251a8a13643a78521166901de3ad950a802300445a8823f167201dc060c629168101de11f8b3900222d442c1839b16620304049809716821aa43728a271ce201dc4258b4d0bff23cc5aa4077818201bc038805100e6013c0298077158e00445a88731012a025c3e8882a847f00445a88583073e2c841ca8b29047e0e2c03b824124d2331c0f487c31cd5160e0088b510bfe160c73545ff818201bc038805100e6013c0298077158e00445a88731012a02445a687d1215a2954528810f1bee357402b825710d6086c3128b29116e1c0c34e85ff09b23ee459c4583968201bc038805100e6013c0298077158e00445a887310b0633cc537886b0c4a18cc6c3900e8b0703040088b5100de01c40288073009e014c03b8ac70e62025404882571fee086c0fb8b29085a2cc42c18cb10842272459680570876370466d8b3d203e2d222c1c06f00e20144039804f00a601dc5638095012200445a8873104ae086c594832d1fee07dc049834f06aa0e9405c8b210c6e35dc435442d865a10ac9a740c196b203045a6842d11ca2d52216c0111045093e42d832d0c2503060088b511cd62d6406088e7166103060088b5116b22204037807100a201cc027805300ee2b1c398809501220e6c21682570182093a216c01116a20e6c037807100a201cc027805300ee2b1c398809719e6043c4e78a55196224bc3c782539b0e22c2060c01116a20e6c44b806f00e20144039804f00a601dc5638731012a024404b82571fee08540fb802312f229140608cb1139e39c44158cbd125d03065a0832d00222d441cd806f00e20144039804f00a601dc5638731012e54a41a79607074a1f2459090db0c6e160a008cb4127ae2cd40088b5511de2d34037807100a201cc027805300ee2b1c0608b3d280a23c4160868f0fa22cc49ce8b2d210e1ecc93640c1a7ae2cd4037807100a201cc027805300ee2b1c0088b5511de2d343968241012a025c08b8b2115fe030459c88f116624f6c467867d14b62744754882b196203448fa8082822f0134a0440c180222d541cc8f5c80234f5c0088b3901822d34037807100a201cc027805300ee2b1c44b824101262cd45a0842d277e4e14a0240118022043c3808e9f01822d34037807100a201cc027805300ee2b1c39688970482024404b811716b21f448568a511e82015c59a842d116e55e42904117968203045a6806f00e20144039804f00a601dc563872d112e090404a809711665014340882d085a53845138e711056045c129482d8022043c7a0870180de01c40288073009e014c03b8ac701822d34396809501220e2c1d38257049f086c594411780223a7c087885301822d34037807100a201cc027805300ee2b1c39688970482025404880970f8e020c4c98a271ce220b43c7824f166a10b485d852109821c0408b86f6849f004408780c1169a01bc038805100e6013c0298077158e1cb47a087570716093c0fb8ff6932722245a088b3280a1a0444b80950126025c37386e30d3a2384219842d132620b452e891b092e0e2c6c149938f1e3732216cb35009a3a32008c85301822d34037807100a201cc027805300ee2b1c39680950126025c4e68a2514aa) (ReplayFast.packedGroup 6 0xd401880370e76398467f851d94de07dc67989ef1bc6381458884c122ad0ebe09b8b15006a00c439d898b1cc109d604b8b090e8609d457283af2a1509d609b8b15073a09d409b8b15129a208a13ac2750bfa025c584885f122a1f1c02b8e591a7e3adc5784275812e2c2457e83a314b109b601980370c1245c4354851c826f04dc9eb8af8826f09d457e81370c4e2c1209bc137163a09d457e826d0d522c12136c27515fa182c2898033006e182450689ef04da2c1209bc60b0a2609d457e8033006e018c5808b05026e189c3018a0d13de09b61368f768c172c4404b80f9161114767a58b1c86c3288c36f4323919e263a13ac275074e0d8458c8aed11c60c8c58e436195da225c13a838b012e2c2401a803301f20efc1dc83bd16222b9457a8ae906462c7449c836115e10c8e13a83bd15d2025c58480f916220ee457a830f077e2b941c58035006611041b48dfb139a427c5824275812e41d4584426d812e2c24018803701f22c4439c85d915d24bec28e4097960a09b43058b15012e2bf431d8d531b0e0d22136c26d11be182c58a8af90c663ddc41489e884db182c58a882d162223cc1a4412b84160ed41918755239a09d4136890d263644943d98e3f009604ac37f490d8eaa082c2148ca691bf20b43058b150e4e1ca4397873116222be4574820b076a1ecc94487b91e4520b63058b1511be2c6441687270e521cbc3988b1115f22ba43db820b202120b657a860b162a20b45768391006a00cc01b8e790e0d20b646f8b1915ea182c58a809715fa00d4018890d125e2ba4398899311ca20b458849938c16237c58c88fd0f6e264c8cd8af09327182c58e8b15125e2ba4398832d012e2bf443088df16322bd401b843b2bba4514586492f812e2bf446f8b19041644944539496921b2bd458a839d07362b949798ae891bf182c0754823865a00c4019820b00ee471485b8af901722b9431c811c8e0332646f1460b8c162ba401a80370e022c6447788e311e200fc5888b1d15ea2bc43e8872d1c423962380c60b15d200d40188701163a23a44758b1115ea1cb44118ae5073220b66f18987105332d499b48238c16025c57e88531a8e39b2380cb05012e2bf442986fb0e022c0489b863d15ca208c6ea887b27a6490ca97801c9047025c57e863d10a600d401980371dd6503c1c583b915da2bd42208369136237ec64689cd1ad240c4586876398fa0192380c09715fa00d401986a30c7a1c04775940f07160ee45768af508823712380c035006e1c9c3a88b110fa2389a305c09715fa1bec2d6d4551dc5025e0198037012e2c042d68701163a1d8c09b884f0c162c1422a8a2511c623a458c8b110d0237fc3968af924622ba23b1cb15069216b43948b110e02239458e4209a022082476047018b5a025c5808035006600dc359860b141a32346b48b0d0e022c54394872f16222be4385c7a5126d1c0604b8b01006600dc359860b141a323401a8d69161a16b437d80c51b9a2be4ad0873315d116b604b8b01006a00cc01b813721de182a09bc69f1609025e04b8b15160a18a4ad38097162a2c143148063163a00dc01986a90c1200d45068c8d1ad22c34397813715f10d264258b1881d7212c58a409780c62c7401a8037160a1aa404b8a0d1422115464689b5151a35a458680eb162234e4219834915da23d457a9071278601921a4c063163a00d40198e2d23a60192075c035006e1f44385409780c62c7458286a9006600dc305409590aa2462049c62509aa310a048c153016d01ce5e38c09170a4d546f140718e4e1bc2037c2990522055c0a6855f00d9014e5fe88ef17fd014642887ff0e3a1c6c4448063109239347048e890f0e01ac51a404f8c4a472200fc011003e00c44cd401181222d440758011280a02543808b3900de01c40288073009e014c5638093012e2d042d6862b1eea57644118a211692015c6dc87d1169a23d459892bf08762ca49e18b2c847f0cd46244011812a08fc5aa8701167201bc038805100e6013c02980eb158e02445a88011164a024c04b8b410b5a3bbc340862b165239043b18b34812b2c8411f8b550e022ce4037807100a201cc027805301d62b1c0488b5100222c940498349012a2d64427945b16822cd43139384812b0d240488b510c96004459283c7047e02545a6875f11be270a04ac06f00e20144039804f00a603ac5638091012a2d421a4c09116a200445929389167908fe0488b5100222c941a48b3d047e4e24590423f8e022ce40488b5106922d042d688f1166250144778b4d00de01c40288073009e014c0758ac700222c9431592bf1eea2ca4513823f0ec61cac59a434981222d444778b4d00de01c40288073009e014c0758ac706922d6404ac0950e563f521a4c09111c62d4204ac701167201bc038805100e6013c02980eb158e025404b83488e030044592809116a20ef40488b5110a6004459287591a2103ae07588b300222c940488b510e9a21443808b3919d203e43128b4d168247842d68823144210cc02b92b91ba62ca45a4844b18fa2cb2380c011164a02445a8874d10a21c044868b308e031c0424280eb11660244a1f8b508e0303ac0088b2501222d4438088f11da62d045988625007e2cb421d8823234a2ce2411c093012e16b47978d3881d702445a88b5901d6238c5aa40eb96b202445a8870111d2)) (q (ReplayFast.packedGroup 6 0x56f45904009908a4794a3780cf24ce002259ec84f059e04b44298f69116e2a3422a8845167a43d4067864b239e525259ec84f10a60b3c7b4885510a24f5c1fd451190aa23bc478884f10a60b3c7b4812d10a23c6c5468dfb007e2cf45a4851126c22fa25a4cca117d5144654684550a2223bc6fd803f00ca21544298b3d1d0a2a4c48d8a8f1ce237dc42787f1025a4f5c3e88b410e5636c46c3881d0f1e2d9c298838f07fe40a25a2d19716cd2d064098bd4967b2114a4a88af21e9144616787f110a621444228bc3178a2f2491b911917822d8c323851096730abc1894b3592022482598c92d12412cb61c68c84964b1f44220838d1b412c869eb88512ace213c16787f1025a214c4fb8b2104362c924fbcb8117062e1c5c58b5d13ee2dfa594cbdb17d62fe45b680df0c5e2ad2592c6b323f62f5c5fe8b691d961f446754b21a7ae1fc4427812d10a6214458e87d117de57345ef932f01be0e4c021862f154e4ca44a69650963b086c7db88b69637037c1c983688023004462a479f80221e7a58cc0111ee100c601880111a6d21b6008886c903300c40088818962b00c40088c76962300c400890b8961b00440188fb2961300c4008910e888f00c40088446960b004401892628b63004401885b0800b00c400880048d7f004435f4b0180624ab21b7c03106dd052601880110291138e018801109c52bf6018801122d51fae00880310fd507160188011038915ee01880110af52be6008803118c928760188a1c862f004401883168d8f00c400886c68ab300442ac4af580620044ad949238022248a578c031002232b2207c011081d0c4e018831288af0044018845695db00c40088c6e95d700c4008913282d300c4008816895d300446734ae5806200448374a9f80623fba52cc031002240ca522c01100623dea0e6c031039928ce018907a800f00c4003490580622412507c01100623e6a484c031121124060188900933700c40088c52926300c40088930925b0044018892c86b700c4008835a924f00c4008892680f300c40088078921f00444874929802224a202fc01100bd249600889249327004463a4921802224824c7c01119bd237e01880111b0921d60088c5690df305c5f98be3271a2dd406f8e8a8ebb076c3ae41938d1e4d5c0c9908883b72f1c0ed8bc2859f210c422898f10de264c16882c5059e0d3c1aa88750772582c26788de932724bc437c98f1086490c437899b262a135c67b899290df263c9218843141e4c54437807c941f490c43785f293e7133c0a990d2933748e4378498f90a6210c42282bd2b6e263c921947d22da3b3c2b0806d01a208140488153063a32224c7c2bd125f0834adb481397824afc5b247f190aa210c42287f1174e24bc4c782c1102653b24c7c855173a21545cd885317321fc45d388ef109e04b43598851125e4f2c546845520ee48dc4c5d3d7172d24be42a87f1007e2e9a3f8c85510a6500c5ce892f1746213c0968b9920ee214442193d7172e189c4c58ba1018a263ca6787f117361e1491386810a8e493c504498f90a221544c58ba1018a24bc5d195ad27ae2e5c5ce8853173241dc427812d1086263c6d180d10d22264e43785f4931f189c5cd8a6d244e1f1c6ed498b90aa2e744298b9927ae2e5c83b884f025a21143ed8ea70e6656f45bc492f90aa214c5cc9077109e04b49eb8b97121b4efc5ce48df8102283c4278855108621148f5937323b520de399881c905b10547b14829870a20dc1c04823ab9a2e2c5fe862f0e9f1acc6f646ffab9a2fbc9cf8c0888ef330c91e847702011b3e02b8c6b160e4342305c74f276d182658986a328d5147620a9222898f1cc46094451a51a01b2193c2eb064d0d260678649026e4a2426885f684eb44f49a088ba84db0f541ee816d204504de075934c812f532c324809681d7532c04bc0cf098d00c609b8b1500620d2201bc20d1e4e1bda019d4cb06e100c60188af5006623cc5884033960a04dc58a8097161200cc6c48af90c6600c457a87351eee27a42158d8700ae421c36788e7161a2c04a4c8b1c80672c140188af5012e2c243c787b70f5a2c4458688e7163a1f2c01b92d5006618941368ce11ced00de09b8b1515f218cc39a8db128963dda01ac7351b6100ce57e809716121d046264031826e2c5401a803304ea2bb41c88367026e2c54582803704ea26c44da8cf314e600c458d8b1115f234bc1a44031806e04dc58a827515da0e4401a80310e6e378a01bc0eb16322ba401b8ae5026e2c5413a8aed0722025c5848035006200cc1b389b32246082c6b9811d01721f0a01bc137162a0d242288b1d00c62c0409b8b1504ea2bb41c88035006600dc9798b0515fa2bac9834451819e09d45768137162a00d40198441244226cc6fd8967151a2c1491a8b0101d62c64979908915fa189413640eb826e03aa1d7ca551bb109d613a8b1d026e2c5404b8b0910964a8458c4275960a04dc58a860b15fa025c58482750c6618dc57c8ffb15c909d609b8b150c162bf413a8ae9073600c401983af15ca242c6b98a710c1221ac2288af8875f04dc58a860b15fa09d4574839b012e2c2401a8031006e3fec57c873b1cc214741d7460b826e2c5413a8ae9006200cc582862904da1aa4508845512ae2a34485907110962b945788b19066a10847d44609812e2c2409b8b150736) (ReplayFast.packedGroup 6 0x924547913d05b60b8433493c884931f447388c8d104e0b646d6423181060922100c0d10f85076642f891480ff1ee437c407d83a601f426b918880fb0a240e9889305e24c540ae841d0aa201f4031809d11f211641d08f0706fd01f614481d311260bc498a815d02aa0cbc0a7807f052621240ec820104620d541a7808b0b8a17042f7807d0e3e127c6fa407d80521c54a38807c840307a410081eb00da476c2cb82b508b600a4565800e83b307f40ec4293912610741978063266901fe14481d311260bc498a815d083a018c0aa832f0b720a4c8ed905515be022c0a7807f00c6218c9b9820100da13442cb85090ac516e6197814f1126018c007848123d617142e08f07051a01b4424859710c6158e014871e8aa30cbc449806328de033c7d483550da607ac8f5441d9d460a240e9889305e24c540ae829323b6116c40742f19126490c3468667083a158a0e9c2891126074c36085bd05e21544921868d0cce158eb2f91650101154614494c10aa20a56102829485e3018c99042959d6a1bd20e9c893065e2124144814f001e074c995860f264a17cc20e924283a7053c0e9428980c60cbc0a78893051221242678d5f001e1b4c3078617278d0a26197814f11260a542b18289248619ac2dc4289865e224ca6c9621083a003c14482f08ac7224c19785630ce6490c2dcc4cf2c163dfc424871301d9158e14a8155065e053ca5e85630cd61574543828929b246242fc91db08b653dcb068bb71c210ff606f92a4852b0cbc0a78893191219ec20e9501297909267218c1c829f056c0448893059e16e414a833b21c60ff49218c8920a606dc0a7856d145216340f595b6829f224c0ad83f721c61584124814f00d90a5644985d1052a31c4a3e82912485174600c82cf0b72056cb2142cf859e57da2dcc15b08da11740dc920f1126322434688932cbe08348e88e110be22edc37a40f581ea28048f745519126057433c453d908e286224dc847251e3fa21f6c7990f2e2482111cc0b17e2510c34f806317fd08863c8881501322b4c490892d04fe08841f685d914a62f849e48a9f15e22e346da8bce82e322046158887177634ec5ff881501322b4c4ce8a3d04461dcc7f1877717c21e542a688b7151e2a447388e4f02e21a0c32b8a4507b905c62ec8fc90dc605c40a1814107df1b1c58c417187b60f740b88a4487db28f43c88772844728f44408d3b185602a460a94811b1104fe576813e84431e443348824827f291445f8a8b133a0f72054c815181602647788a8d1bee387422a927d041e1f2c4598bff108602a45f8813f171a06c45b98ab122323c1467a8ba483631d6c980413f9de22a346fb87cb102a02645f895b109d622cc84e9317027e058e26a94e6827f2fc45698b731562206478240a989b222cc42184d5189a18ec660875b0c3606dc5c686d5043616e45d2853d1c260122003c7cb102a02641078893015239c44138a41000e1dca054cbbb1086211c54788bd160622fc5e78ba508663452003c2d911262eec2ec8be10bae174461487cb102a026456981e504fa02a45468a8b152237ec6fb81d1147a393c3b88007096a36ec60a813f205e2dcc0b1868b146624844be82230442114a0b1cb7315a62284204912306dd04fe92184d50845001e3e58a3d0ee207444498bbb0ca2175c2e88c2915a6001c33e8551114227ec204805e81532c0c45f8ef1089e088c4bf8930800f224c5dd86510bb22f842eb85d10f962b4c51e87710aa240bc4fd89a116e6017c1ad800714b2035405d81c7027e02a4495414b8a0e14140a5808101a21fc4102870f0dea1bdc043871721aa22941f68e528297141c2828843108e126c0d8962b0e7e1d0c0a580fb2a4a185499485f70792135c37693a08297141424d81b1108e02dc1f7814b0bf2060433681628297126c283850509ae052c35d41b1908e38dc0d880b68937141c423820522561c3c1aa87c30936021c0da81b908fa0f8c9bf8ef50d7618fc3c0809f114a08cc1e4478180ce0a7c44487811fb623f23f8c0810bde1c3c0da81b91de91c3e007807f05ea229235dc06d041a1414421884720ca0d5484187c327420b0c1688a9d21a656dc39f87170e1e50448bf88950d76235c1e485118c7e549430f414b9086211c05b817f02960d54376962a878b07240e1895912410026004864b0a220b3c42a884523ca43d40678761031a17dc08384d10d35002642a884f0012214c28883f9167a213c00483c50fe204b44288b6316da2dac220898127ae204a59ec3c5109e002416787f1025a037c24593d70b1e335c315917108aa2a347e5458f81be2f1c5ec8441250d122e5fb8cd717890f16427851100120b3c4298f690fe204b45f492dd1786260c5488e4f078a2d9c1bc863516790f1628882cf108a042480990f5019e122ca4a40098a22163c5a88109078a404c0044b518b1e23d44298b670a22213c0968be9059e4b744288beb1ed22fbc5908b3da7ae2f52590c7d11afa3f222c7c58f11ea0b3c4288bf7109e214c9eb95da8b1f14443f8884f025a214447a8b3d14be163c7e791192b9a2c843e8864b16d9163e42782cf10a63da4096885510a2210c4228a0908aa267c54693cb0b1e10548964b3d909e0b3c09688f510a63da445b8a8d08aa1fc459e8625164244643178b4da7ae2f62590c51107722144422800916da)))) (q (q (q (ReplayFast.packedGroup 6 0x509c37b40218a8e008426a822f85260b62010c54705260b6426b8d8705b622044418847099e27040c780210ac623cc042822f17662f6429883a12782299a2b1c5470526361c16d88810042303c26e85470526361c16d88831382063c01080910ac636dc6038bb317b22e1421d839b1cc229a4533899d00ae3964838876f0cb20f722b1c2931b0e0b6c440886511f9063e3128d8723ca2b9a010c8650042063c87f8ae71b0e4bd20c7c6251b0e354a010c0910a8e063c010455189ee3dfa0bac65907ad00866c386510526270416c82db0982135426b84cf110622042cd92f5004223cc117831f074205d42988a6f14ce27bc02b85510e6a1764291856316ee010c5c845638ca21a8c30488b68aa3309c3048ff48a6308bc1c585310ac505d65ef8fbb17ca15445ee40219b0e4bd445388811106210c42382931382219426e88fd1b6e53e42dc8a6f14ce29c45398d5d19e627bc02b8d73123617140108fbb17ca41c45d6402180421cec2e88c21177e2ddc0e5804320ae3f74485812109b2146406980b90146188434e835502ea07dc13e8309080249044b045d18d46277445d8dc128924fa45b08fdb161a322a2e2cb911b822dea2dcc843108e2194435872721a61bcc0688371040a0f2429e85a30b72398480445b997b61cc45bf45a39a1e35b46f7800e8b37361c14982db11020b6426a89c110ca2fd47b48baf17aa166c26e88fd20e236dc5468b811aba0e6c730459b9b0e0a4c16d888117ea220c5f682d9099e23cc5f785519e5214c20c7c0910a8e17f434f818f1bf611546ae860109b23dfc6c394cb05260b6416d84d509ae154424288f3045e14c418f90370716158e7308b8a8aa3219445388811106361c14989c109ba23f46db8551071643cca7c455190862194435872703f61bcc32782051f52405ca4e8e612a7d14c66c3822f10ce0e2c1da82d910d61354445422fa99610ac69a822f069d14b62a494bf11be0ff632b80e0831f024434f8547151a063c97185fd10ca361c21588e7210e219c45889c105b223cc42384d509ae133c042934d0c9e17d405c808126b62c4c5f28b9116ee0ff45d4418f8a8e063c87484d70f820b6220ec5ab0b4e3a020c7c091031e19f4546869f0a8e219c84384850bfa219429888b1108e221c44088fd126e0b646db84cf083a2c1ca248fa90e7a193c0fd441d926e2f945c8839b1cc2299c37e86011b02136460c8b371fb61cf43fc8d6d040a434c39080c7251e08da0c7c485151a289450b80910d3e21942a3865d0dc21b7c09e81bd0396172420e8d870a5a43a44558b6120e22ddc44088b119a203440c7452d89ae1f042cd441d944a1a7c37081bd142e197409e841c89a313647bf441d9b0e3a9406784d70f8643a4106943c86bb38543198d5a81c3248452283dd04fe0a0449680e112010ad61eb83d50cae237a14ac1cb073a450c4d540918a8e024414a82b505e31a3c44282dba6ae135c16c42b5852a02442a382b505b3361c2fc80d121a61bdc106820500da02042cd8f7f107214b42db85e6856b024414a8d8713822ec426a84d7099e2f5c87493572996421c9008bfb056a01b4869820d0e4e1f0c1a780cf0bde0e2c5b489ab0c72299c53880571ae60b645fe8fd3227a2e6c1d08dbc85b31f0c06780b91b0e27047ed88f31b6e2ae215ac0911b0e135c874908717f60a549ab92010a6213545eb84cf13822ec4432816701a208042fa919f04160814376862507162e0c730873b14de299c7388057056a23cc26e8dbd17ee41c472c8cdb1ed61f1c5fc92f50a7a1c6c38e8fe907910ad65fd8abf17fa51ac6e988db227a41742d48a44852b0244149cd8710cd0a0e37785f88123212c0488c00829f532c65740918a8e053c048828310960af460f886500c64d2c149946d0ede26443dc80d12116133c37794cb21060d545de83ff02fe0f5433a899d0d3a4072149c86500c64d2c4258c0d05060af460f878f11722a345458a8f152611546ae8a3d1ce2246c3b98277052626443dd87b901a2422c72385f509aa133c3778bbd0c4a2f8ca65835306aa4e841c583ff17a239848148b8f209a2dd2149c86500c6212c6068c25006a2f8c6a984d5205e423c75a86250bf22fcc9a284790c0201dc14a8ebb09b2012498780808507212c15e8c1f0f1e2194031934b0b321a446068991184a51b489e8a8f1ce200d45f184d51d6a3aea048c2db0122053c43280632696212c3398675111e56dc60f820b040a0a4c37885f30bf21c9c7898625019e51b445c828329990a4e9e989f28123053c42588650d3a0b6c14995b704162e3c04882b501a20bc215ac86500c64d2c42585f50bf2189426a84d7099e2f8c03694cb1eae2f4445d839b1be10246102833f069617d42fc84d509ae133c03680910c2204a4327429385b6219403382f0829f2194031934b109610cc15a829305b2053c9f593f107423d5c178868d248608349a842f1ab6e434c10693d31e263ad40368c2f0b35053e03e814f06ba522c8b6800e85b30b64449867305b724bc92142d9856a10cc9f593f107423d5c16c88432b6e34041068dc3248619d216cc673006e490a15ac32f065a4fc2149c86500c64d2c425829300d2034484584cf0dde532c84193a127d50a4e031899111ed00962bb802485131f442d188b7151a2a2c6fb8a3d0e06169c58742498fa2) (ReplayFast.packedGroup 6 0x2f8c319839710d6299c37e911917e629c47278d7314de27bc679865120ca07dc10583ab171e083c10d82171696305c42e81cd0b521a949b7831786b6279c7e291dd0fea392a0e6d06504162e3c5ba8c0d15ae194436b8fb1062e2f440e6830906ef24fc4924317a0ca082c18b85f909ae133c2f386ed251200ca18bc85d181a19f436f91dd10361cf434d92d71ead0b56425802101462e9c06782d507160e54223906485ab0244328802110960294099960117e6033c5f18c0d0c66151c4358a6914ce267c37e9171260e0b5406984d925c63dfc1db94cb1eae44ac2f380b70bf204f4a6242d58042212c0528be3181a18cc4358a670dfa015c04886510266028c5d38865246a4d2c16a83172802215c1d44133819e453431f92f509ae133c994869b29960eec1f08187009a0814a928132862f033c42586510d3a580442c914d0c7e4bd426b84cf0c3e1a6ca659525040a0f8216ac8650042212c606809101462e9c0528be30c6621ac5338057246a4d2c53789ef019e194461291dd05aa1a74b008859229a18fc260900485ab00844258c0d0122028c5d380a517c618cc4358a6700ae48d45388e4f0dfa31ac5378e7115ae0d745258fb10cfa1a0c0e192f517e648dc98383170b4e2bd417287690fd5028e010884b014a2f8c6068633012219442a3800517a2028c61280e9019e4f442ac91c503ee58045c7839b061e21ac1ae8a6f14ce19f47388cf30dfa17e48a9825128021bb43e3820f10be1c72074cbd1181a18cc5ba9541073a21ac5388e4f232e194c52540a38042212c2a38091014a00145e8835917c630343198ad7032e2e3c1cd886b14de299c5388a7319e627bc37e8d731c9e246c1bb885b075217f42ac8b752a82010c48581210172028c07490570a46169c28c85750d3a1b340e686d705aa24ec49f8925125a408412c40e9898212cc01285f913b219f44a1931901d1156606783a50c7e4ca21d4cbe3181a18cc3288bf32c02500498383a38fea136459b43778042212c0528be3181a18cc2a38091000a2f444328197171e0e6c4358a711c9e35cc53386fd00ae19449a5936f172627746e08d05116e2ef421985ab125a24ec0e683a5065a4094add881b280107366068b752a82010c36b92b4832f1d54015c3a32a150016432832d10962f8c60686330ca212141d08f5700f6135c00291c507d6419420a81f7177a4ca42fc867d0056206c476934b26de065c5ba94e50c9e0eac5338861041e015c1c084331a09065e5f18c171bd604249768bf3280237e4720898114121f9c0cb899f20b20732015c86510960cb41d08f5700f6001426b912b0bf2166433e83eb082a2ef483281f7238a2e3c1ac8be3181a18cc3288c2523ba0ddc9a5936f06ba38541cf8a251446289c5108b7508aa267c738805725da197481a802b18962fcc0a2855922e10dde19683a11eae3314127820f07562dd497694d52c023dfc1bb871721a501ee7969350800b212c43280cf01720cb46068be30ca215cc26b860923ba001442d8cc508ca034c0f8820b224a1bdc03094c107522122002c84b184a21940678485065a0d64328934b000a26944548f31112a01ecae840059096033c5ba80b917c618cc56b8b8f03e253940218a6f14ce39c44f78057206a3c540158d0513b6067c52c80048c1301ac42580cf16ea02e419683a11eae264440d8f4d12aa305c0fb8b8f29ca32cc533885b10c21bf49b7926b17e5179e26b84cf251201b4a65943a88eb11d430e459b935a196480d447980c217e2075c021109602945f18043071616ac40f830f0a46148497184b1004a0e844ec8ba7125a408489840a58b361e3c425802109aa02443288c0d014a3ccc39386eb0ea61d043ad80cd27aa307c23c94e5019e03ac1aa80610bf511e65c78c17184a29bc5338e71191a015c17f938318e646445d3820f049d0296010884b181a166c26a80910ca2189431d864917e65804052847900ee2e3c2f395410c121cdc61285f901a22642304c0490f1e1354a668a6f14ce29c473886fd1c9e4c1c37284d90b9214fc3a9874105fe03349ea45e790962e3c432832d07423d5c86a8991183e309439b94cd14ce015c37e8e7722e244149a5447990962dd45f98ba708f20e5c06f8a1112ce255c4da8a7106ce21ac39385f90172047437a824d088f082c5c740a581221944010884b0c7658045f986490c4a30342cd85470cfa16642f680610d36059c0c0844726360fac7a980a4888f212c5ba8c0d17a2550446c89d7174e2894196845506aa4c1c8b88205033b13640698562814b212c0108b7517e6024498d8b8f07d62e9c23c80df1412284422a8967133e255c4da8a2514e219741b290c706ce1b7c435819d049a167c08e899b014a24f21e7c367028605141e78213088d16e60688eb900d9166e42580211b12305c4ad8b8f0e62135404885470b7201ac59782050b222fcc2cd80cf01022dd47bf863109b253342e8ca67181a1bf4983459b909601ac4ad84d50ca22cbc102859117e6362460b8b8f0e6217e42fb867d0c4a19246069601299a29a4533899f0dfa1974983917108f204f42cd45b98042135404885470dee212c6c48c1712b62e3c39884d50ca20834102806d0b2203445528bf30bf218943248181181a5804a668a670dfa4c1c8b884790b371364069832d0ac73dfc05b45319112)) (q (ReplayFast.packedGroup 6 0x13640698f7f1ffe0204680849d07d518761dc80090f8e020c38e877f18fa019c7ab8a35108e1e3230bcbd50e722fba1c3c2d50c9618f432386250146008430e812d11d2183cab38617070e0d2a30bd5670c1e018c004872716fe2e2c5c08b830c2e2ed434f832d144a212422a88c30cdd0e1e031864b0c7a191c31280090dc60cb442489fd118e0194685840501a60e1c39c8b71226a072c021839921690e1e3128b6514f62f7c5ea9171070e3e92371c6bb0e7250dc5ea46bb96e22fbc5fe8ef9174519b65b68bf91df22e7a333cbc10d762df230ec2d50c9618f432386250146151c30e86670cda2f0435dc73301f22f22336c6250c8e18f432586670e4e03e433586090d5219a41fd8455151a2c1c45b95f30f8e0314904466981f200241d3832d239a31a48ea8e63010219a41a846098c122f62335cbd50e662faa334c3a7065a002407c91d501a61aa43028455151a41c4032841f883e368a333c00916fa2e145bf8b5d170203e40e586a9257e2e1c5bc84e5270a0e9c1968b83272e556cad7461d916623ea1a5cbc10e722f3216bc6f10de6133c1028f83202e05946bd42d58e4e002443f838b01460b5c16a84cf0696559ca0783bf0772532c47d80630c1e184430b943716fe2f5c5cb8bc117aa1a0449c80651e86318c3c88bdc8c2f018c39c85d916fa2d745c18b79039618d434086e711b228b45c0891b127236fc032461180c600245b88bfd179a2e8c8aa88d917de24e409d8065118a10d46df861f1d3a2732307cbd9170a1ce4604434b85ae03e41a58bd9170a18263998c0486970b5c16a84cf00121c9c47a88e9281e21fc1df94cb01f204b41c58da301a217d41f086910302081405b80d30bce2a341a5924b1a0a2fe21a5c727001221fc1c5940f077e179c546834b136635cc2ef86091e3e260c5be46098e66086c5eb831917810d2e393940f001221fc1c5834b088e31f48fe95f28bcf25446fd835f088e177e5af8b97172a3efc5bc444786ce4654aff435fa4960d945cf434b80ca5274a2292990e662e7a18cd2351bfa352216ac72700120b5443f4317954a35e216ac72705971bd41a585f681471c9c0108c290146305c16582d5171e1ccc7998be285ab002400142cb804230a40518c170c4a191c31e864b17c634ac399872b171e309447a82cb11d20fe2165c00911ea2fcc60683b111d230b49a2898127d60cd46249397183d0b1e0cb95e8814700840518c28855f23a487241cd8596464a075c5fd159903a611392d0814b019c61982c7194d028e39380f9184a02445c7873910e62f8a048c20b23920ef472e85ef20c900864258091004202945f180a310d21cec39a872f171e309460b820b032e206c7ed87a51cba2e9c4c8803d183e133c0688bd10a9e1524a65904d21060d545de83ff086a03a4aa0849281d32e9c5e88bbd086a2b5c4e689cb1bf626748d783d507ae09f40f28aec8147008442580a517c6024416a80eb01a207345c780a3153a264401e80e91849028e4258021039a2e3c07580b90122303416a8b7501462e9c0528be30c660e5c4358a670dfa44645f98a711ae631ac02b8a6f1ce2012c3288c17062e036c1574317982e2dd4606836506ce046c219820f2a8204ac7498c2523220c0418c885911a6480c8a842af909600840518ba705aa2dd41cb80a517c63034319886b14de32345338c6b062603ac56b854701ae0abc14a85ab0e050c4e172957e855f212c01080a3174e0b545ba80d701d602945f18c0d0c660e5c4358a6700ae29bc64689ef15ae02442a38079149a0a54383870306be21d4682854f0966320c3f4429589b20a520e6c0eb0172008442580a517c6303431980a3174e0b545ba839710d629c46b98a6718d629bc64689ef19e62b5c048854700864a942d4812101b6035c0e581cd182e3a8464284d90bbe0a567bf84e303be02020e6c0db109630345f18633072e21ac53386fd2232015c53789ef10ca1bec0e6831706be34149a541cd90962f8c02182410c660e5c4358a6718d629bc4f78cf30756095c78582af06b60c4c4f385d91f8903ae04880211096303416a8b7501462e9c0528be30c660e5c4358a670dfa44645388e4f1ae631ac02b8a6f13de33cc56b8865039a111c36b8fb1052a2e3c02180eb182e16a430485e70756095c78582af1661182663593192042364406d86571265179e10b820f17e621740218ad7062e24b49a589d9116e3c543e38e4b23b916a62d3859f0a410a56425820b076a2f445a9867d0bf2135c267908329962ef41aa843507fe0a52075c021109602945f18c0d0c66028c5d382d516ea0e5c4358a711ae6299c6358a6f191a27bc67988650482010c10d8c851c020f2481e83ab06ce095c0cf85df01d6121459c4447839a00844258091181a0b545ba80a3174e02945f18633072e21ac53386fd22322fcc539891b14e2393c6b98c6b14de32344f788650ca21a742d486530d4a4dbc42c8447182e179c5c7821b1d423a641b345e790b2012c5ba8c0d17c6082c1da8bd12a82552c00987550a321c1c381820f0f8e09bc1808499092e0ffc2198355108e2382223cbf310b22f8c71d8447171e0ed4aa58b0b235d111e5f9885916ea2e9c12083c9062e0d9c069862311da136496343178df62fcc42c8c0d041e085c18b41cd8042212c0488c0d05aa2dd40518ba7014a) (ReplayFast.packedGroup 6 0x19f411186011dba4aea0eac1d305b61e3c0108c2915a6151c242895d10920cbca65832d13da4b5c5dd8f7f099e2f840268bf109b2582c37a8a15067e0d1c99485f90c4a19f42cc8c0b0446092c34d8601021207540b38a0908aa04c40e88a25213622843708faf0322101c58c42db9dda1bc20e9c021108a002442b885d10be30ac5f88ba503a60b6ca0e8b8d04460bc49a683b700c23c9c37842f196e6448c1c98ded1bba2eec50889b5190e10cc630917b0302434a16dc0210012217c5d2885d17e2215c6158bcf1e120b6c38a8b7285b719f4004802102924c045c690ff03ff0e340108be117e2302c11188dd131a167c5468dfb08aa0b6a0e9c0090042217c5d2885d17e2215c615854703a62f3c784834b151a37ec22a8d1716e605249808b8d17c243fc111838d05e1074e00481ff10ba21141b5837103a6129c26a84cf0102193c2fa44a78de2582c8dd806c83a70024010885d17e2217c5d28b7301be0b5489188571856151c03484d710361dfc2fc82311e0a501c0e9867286e34a2426b94f10de90dae067934d1bd217e21a5c98322e61a743398bfe85e3450416dd09501c50b562a382c483ff151c0ff82c59b0e0a4c16d41ff83fe0024010885d17e2215c615885f108a151c6148205239a1bd437984d509ae1e3c5f082c5019e0edc1aa9083179e0b448a3843102fe2eec33c8c0b1ece34cc4db92ba858b0e2c1028009171a006442f8ba510ba2fc45b991230792037c02194650172034489c806d041e0b1445241ff8032217c42e800903fe50740a4878083ff07fc14986f2849707b47ec40a380420b5456980a3112e1c9c2a38d87052608bc42682f105b6270426a8bff11062eec5f090dd21a630745c681670a921ccc4878099182a09f44798bcf04960c242008a9917490b5605187270a8e361c149822f007e0b6c26b84cf108e220c44090e921a607ec43e837084f30d2c5be417598161a743518d3b1ba22ffa051c727014600ac16a80a30e4e00842a38b8d02ea2f8439c873318463054125c81b2b8e01b4068885f065a092c26782791fb6081494785a32c9a35b40458b371d860c9425383ea84f3133c18a881b2b8e01b4068885f065a1bbc3d293d107c2420c2fa864f0b46021c947829f04664d72125c81b2b8e01b4068885f065a0c5c37a86f10bf2081403087d30c9e168c94782478a0a3dfa0bac02105aa2e34051872702ea0344483899118460264396827882eb008416a87271e6619245b9863b04462fc431284d501460cb42fc8175041a0814921819d0de1071e5128a2308aa267c30287e10cb9067633e802118160cb42a380610b320fac34d8bcf0302072c3708a2508aa18040ce860482eb13542fc901100c20d52051c72702ea052498080a28293033c1dd820b20c9028e01082d517c2028c0ba8727171a1ce43998c23182a206cae38149040a071c37884cf29964c3447c885710920b5c4628510838f05d4393802105aa2f845c687391846028c3998c152b8e052440d806d009a2e9437787a5062e422c9768c1d0c4a2ffc5f882230a9e15340e38bbb065e51bcadd89fd07164d2c784911b01c5071e976822317e2033c2fc818721163d9c6058be10e72308c5d281c7089610d4a33934a838f033c0e389b312ce393c28b41c781c60e2c125813101a60daa071c36306ca084c10b80e301ca00420a4cbe1171a1ccc60a87391846206c39395c700da059c0678ba515a61bd47ed908320ca133c3c78bbb07160edca658bcf24a60f8421a840502fe302c8f286250c7e04a45f88223016e05241b1820f048e50c44524149880a10d44d689b303a226744b38e4f25761aac84a8faf0d0205220bac02105aa2e943938b7302ea2e340e38be10e721ccc6118c151036571c03680d1049a1bd483284cf28ca0f22126c81b2b8e01b40688021040a093426786ef2996152c2fa864f10ba343c79290170bc614f495b8d6d2195152e102824d099e532c377881b2b8e01b406891231e4e490c0c083c9016e23b42a582d7020a386c0da93268a9721746878e37202e178c95b8d6d06362102126c81b2b8e01b406883170bf20604327885d25ae2d1c80b8615016d071e1c9802115a61c9c2a384d51e6618ec3128bf11816088c06f8ddd1422255c4da8c8706ce431c10d8213049a3054810811f023a108c37a81ed038e02e410285f90142490c05e8bff127624b42a5890082eb1c9c1058cb702e91c3e1f0869a82eb0b54105802116e62e94393854700961c3c72e912312ba135c2678bcf29961c4c5f887970cde571c653908306aa451c0bf8bbb07fe10d4acc8da90d3a26b433a899d02ea2ffa3cbc2d5004202643c0c02117e22e945b98bcf2996212442b934b0e2b4afc60547139cba133ca6587271e4a026472e84cf29963c9442e84d7153a082c3378b3b2b8e329c3d28d0f21060a7c007809f0a791c3e01082d517c2028c3938c150e56008460a918b07160ed41058c0b0c2f00845e78c2300fe19bc8418bbb174a072c30b8dbf1396074480392ba8cdf0344653407f89ae01fa30bcbcf1ece2274031901f26963c244e98c1c85ab002416a922d01220ef491894352bd50e1e004922d0786360c02580912ad257a216ac7270a8e0b5431286470c7a0e1c47a860f2ace187424e861717011276475812d0772473400486a91b722a3422a86010c0a))) (q (q (ReplayFast.packedGroup 6 0x14460a80a3083a01f45ff8ad30a8e037406c881915d2153c8068e80821b00842fb864916e618940fb807d17fe014460a80a30a8e0cf4069853f230213647bf81c7016e1b8409e810d0216197412a8115143514fe0518547141228344cf8c8d0cba1c1c09e84d90ac50cf6010807d17fe014460a80a30a8e45c48788a0d08aa13646468a250e0a1b7c3e385c90a7e1d4c3c280ee8587092c010807d17fe014460a8ba505862f8419e8b8d04361fa410682050b22302c5f887f10bee19245b9839329fd1fc60108bf10146151c067808116e62ac47bf80df09b243c23f4c021182a0cf45c6821b17fe028c2a387e9019e03445b986f707261e3c86a8991183a03bc611854f0a9a1f245188a39147a26d43b98367190a0b8406d80df01ae00445f881df0aa202023f4c5470dee1bd40308355299614bc2fb433d8eb630e2161c021174a092c2a382c500fa2ffc0288c150a260b0c2fe846b171a0524105864f154a0cf2298c06b272511ae2728ea1146e259c91b8c0a8587144c0108ba50496151c162807d00a2305456980a317e24bb45b982c308d62e341c9821b008614c43f481f7248e095406d80d7130e32d46358ea11c020c4c3e384e30f1a09dc49a47e98dee3f9437a45318a8e0144125802125da2dcc5c682c500fa30545698c1d03ce07dc37b85990a621a6a37cc3e10679079e021821b0726028c923825501b6035c4c48987196a31ac7508e0106261dbc0f384e28a63151c16286f70dea20d4ae5446b84160ed483280d1067b1bdc2cc869a858700841258bf125da2dcc2898ba50cfa151c1628c2900a230545e7838f058601a42cc8c0b067a3074235820b0df21d546118ebd14ae465a235c021174a2dcc5e7838f17e2151c162807d17fe014460a8b8d04360c649a58dd70042014460a854724c233eca658bbb29e63dfa19ec02100fa2ffc0288c150a8e1dfc3c286f704162e343b2821b0fde0c6461542c380422f3c12592ed16e62e9433e8547058a30a41618c1d2a5e01b460580d1067a082c37a90830eaa2eec61184052bad0cf6125802105863074a97806d031a03449768513157a302c5d28b73179e0e3c33e8547058a01f45ff8051182a2e341e4821b04ca0c64a938c23269633ec3d28530858700845e7824b25da2dcc5d282c3171a0f24021802100a2305410d8767071e19f42a382c5185201f45ff8ad30146302c34d806701a206040c69065225656240fb8bbb248e101406b8afc85871d9c1258547058a01f4105869b00ce1bd437b875523d9092e01084d509ae133c2f88f2717c2532c1c5833d07c2420ca32835500da2eec1ff806105860a94a65802100fa2ffc0288c15014621242358c1d0a9e15241258ba51e6e21846158bf10fb637e2125cbcf15a610d41ba8dd71856336c3ed8a8b1aca267410e824a86eb139421a937d1eb22dcc0a48b8c867b3c9c1c584cf2996008426a8be10be2135c03e8bff00a2305405181f7041a082c102806d171a21246058181016e034c1ba8ba504360d9c92389b30086259c5b992372a4a2fc203ec05101da0b5403e869124861a3410687e121a626440308ebb1ce60cf23f0c2bd2b6d01f616a802100c630ac02880ed182a028c2a386730d3a01f487594070c4a17e426a84cf17c2532c1bb8c1d0fb63e3ca2f4377857a4a7a03ec67321ce1dfc03e41ff861e544c8a9413b8042302c5f085471efe091c26c8bf121fe088c7cb405180a204ec43c854703fe0d2c1bb87bb9efe532a1bbcf2503fd096612c837725691e5e302860101b2130a0ffc1ff027601443a0864e83ff04ec325863f0c920b5401080510e862e3439e8c23062a2e943128c290f2e2f3c3dd80cf0bf24f4c2678f67299607fc424885726951eee0108c2917c2302c1118bf10c4a19f40ff8dff269628b442b8e3b123649245dd47978042302c5f085d904462fc456980cf0146151ca3783b71776419410686eb0dda509ca608a15183a19f45ff87911bfe145c5128a23144e1f3c22a899f1ce21aac82c90a316091e061968fa883ff11040ff413b8a8e0b1409d470d87764bc21a5c85d1879075604085f4827700840ea80510e822f843a18b8d06962dcc0219123062a04ec5d28bf10726037c38680b9023a253437e82231bb91c3699485f50bee0f242ca84cf0dda51921a5c02103aa014439e8c230e862e3461480a30a8e033c66483b7179e0d048f285f70e1a215c2ca86ed0dd230ac84187851776387c60e41d58e7e01420e9c62f01be074c5e38bc51b620d2c8b841d39b5226c47388db11bb22e12028c2d503aa074c2a380f901220b6c3c78873009a1c543c086250c962124a478ae1062a532c0329017099e1364b0586f5142a0d1c2fc91ed0f2e04b43ff80512c621e323cbc873012203e40518547116623ec7b4861d1956178c5468a8f08aa39c43008825295e2fa23c0c1d503a621fc1a0c84929960d04623471581e618f409d47138116021cb2645e3916e04b22a5cc4517dd145e2ec91b51b6114465b38bc31b8e2f52253d3dd18122f649de8b6b178e2e140218d6285fb54f41b18aa316c62da45ae820f042e4424187871d08021f1c50e82fc869739c450642f195da19720eac2d503a9092e57683d683ab00840e98c2905b61e3c0ea884900422f3c2a3832f29962eec7bf84cf0a0a136437a8bf1067e0d1c99485f90c4a) (ReplayFast.packedGroup 6 0x28c0d38e01146e259c0858bcd07724f5c60485290c7a23ac00e91170259042e051807d0106069c7008a39136a086c15b85c905aa01440858b7517a20e4c1b380d301be2fcc6b5869d11d649c2085c0a300fa020c0d38e011bee29542e4805100aa2dbc9eb8c9c80ab086c05180831c0228e44da839306ce037c0698a371c9e015444c879117da35ac9eb8c070d3a3f245ee40558146020c7008a39136a0e4c642821b06ce067c01080551bee295483e8825104e15d42cf8305125a25d4501892102164f5c691410b8b3e15d410d80a31c0228e44da839306ce037c010805501a6045451b8e4f146228f43b981e303ce0954089810b0bb610fc9eb869d1ad62f5221fc68b0dc1078e0f18022834f01f404185c905aa01440518c171822304c5b6879127ae30145ed85d9008618d46d88a551d3e115429085230b5212d401289d913c227d47e29119034d0ade2e482d500fa014405185dd0df2020c15b8c171822304c5b687911bb2294452d80571c9e10fc65f812c887f304c0318bf927ae3014aea8bda856f028c02882d50bba1be403e80830b920d6456c821b1c0228dc51c8967136a3acc6428d4900ca10fc21e812d27ae0adc294832f24c10ade7008df714aa28e408a821b06b22b641878de31bb2326c4158579056e167c00f870d23ba2f8a386cdf714aa28e448d93c921b22dba37cc07d00121d4437c87018c7a0d0468846f980fa01442e483590bba2b64474812d08821b1c6a48d651bf656445468d390a722faa363c359043646e45b692bf17d5177603e800900a21774062875105b5177603e82d50b920d6456c80510146151c06287851b9a1e2c3e385dd16ea305c6128be30436380402187008bbb09dc242824106b2185c032833d061e177230bc00919f517762028a988b93048c03e45a7826247922b1c62b07f50b7e5b68c0511de00245488a931c9e246c93b8b87234a48c45f593430c56049202cc0a3151a2a2c6fb899d0e0a1c0c1ea83d70b4e12d416f81e5028a050c4cd89a1120a01642a9453b9252291c3d0452f991e4e0a268cbd70d3e2f621bac6470c4a2fa45f3901317862f546d88a5701b90cf66098ba317164a0caa6431397f22fec5c183cd16d10b169a48116858757345ef863526790a565688be884971b5489d4249a3ee2e8a104c1c903861b1a0c2c1352a9103063ad9093018233441044131819e3b04457870c821b100c0a09049092503762ec947281b3086c18c407d804203645d2810d00a2305403e820b040a2e3410d80dd17c2135484787f10bf1037601080d9174a01f41058b8d00a23054086821b01ba2dcc1c981f715a6028c2a381e700863074923825501b6035c4c38cb518d63a8470083130f8e0a54141878481bb028c010902f23ca2f84312863f17e2088c418407d804203645d2810d00a2305406e84d509ae133c5f094cb00fa033c83293a121060e2c5e78bbb06ea42345f8407d81ba133ca65802109aa2f8426b84c1181603645d28547058a014460a80a316e62af403e8bf101be1394b278fc1171a17646118755030901f606e84cf2996008426a8be109ae01f42a382c518523d9c60580d9174a2ffc0288c15014604c40c28c23049203443bf9261183a316c615424986aa4e8484183ff179e575c5dd41858042302c61488150cde41949d0838b0c2d04c606e84cf2996008426a8be109ae01f42a382c518523d9c60580d9174a2ffc0288c1501461ba49308c2b0d462c846118755171a086c1c9927d063230745e7878527424a2441980d101024dec03640dd80fa00842a382c51852302c06c8ba5021a2ffc0288c15014617e406780d116e61bdc37a899121aa308c60e87c901ba2f84a608ebd18b629549a58df724c21c0c26894ca81bb423c3ad8bf1171a14ec88c40d98042014403e8547058a0434098818527a22dcc6148bff182a2b4c05185f90be6034431294970dee3cdc5f894c104461e3c4c890d5185601dc6118c1d27ca2ad445a8249171a49f406e80d9042a2ba20c2d3d116e630a47b38c0b17fe305426a84d717c22af49a88bcf03963904a754131865a008403e8bff00a23054051820d0416081416184d509ae133c125833d009a01b4a6a83a51f52061409842c385860814106810d0a8e17e42f9833d010214bc37842c3840a04340108051182a028c2a386eb0dde17e42f994971e6e0344040862517e2088c615877f13223dfc9f28e288497082c5c68b7317c2010c2608be11c323cdc4308c2b17e242f491384e520f104362a382c500fa092c161810d0a7f0cb437c410d85860cb41258547004201f45ff8051182a028c1068205181604345f0833d0bee189429f863f1f522fc41118061246e3e3c22a87c7151a3cdc3c28c2b1de2307229fd4970c9d107604587fb29a10cf6010807d17fe014460a80a30a8e033c0688081157a01b470c8f371efe218461584d90a1e2fc445a8b5718390436102820d04160b0c125802100a2305405185470b222fc4111810d019e03440408ab100da3cdca998f7f1856308c26c9292821b0834010820b040a092c2c8822317e2144c6058b8d05860cb433e8547058a30a403e8bff00a2305456980a30bee1894324841d16e601240ce810d042a086419e9171141211540e88a250dae1b7c3708575039607045e7892d07d6280c49083ff0bba1e74450433d8042)) (q (ReplayFast.packedGroup 6 0x42fa02ac39311660ecc0eb81190c7a17f4028884301460ee483a8d11265202e4223804306be01546068a5f182e477431a821b21da33c489c435f8086014431e93290172210c688907507260ecc18b81d70232211c05185471812304c31a821b2272034c77a90bf0c421a742e0835f2672021c44894b910221bda02ac051014615540328893112201546088c0518b62fe22aac39300a20f2c225855501061f447e7888f234618d4ae286a3149e3474a1145558896010c1c980a31aca31749aa821b042e2a347cf86351bf63a7c22985a9096b3f14251c9a71261111e1c981d700a22f8c5ef8f8900aa086c3e888911aca0f362258064876701441d7c8472b790d7e421835f0b82425a1afc50b0aaa24442f98ef5118a199436a4317a34a046408341d78232075cafc810683af562c08c88f527ba18f402888470ea223a407c812d1b460c5c068931d0982133c85f81131d52092c06980ff0cfa0f842ce80a103ee075c5bc8b8516fa3c7c2f38a8d1305075e9ee834103ae2e5c5ec8bd7178203645ed434196c62dac5af8b6d01b22da20ebd3dd0146010c0eb8b9d26aa491a0ebc04327ba028c2f38635144a27540eb8953129a33cc4f78c6b04aa415c1af84b5131e111c55541d7a7ba177c4858f8b248d046631e8051108e48ac02681d718f204620ebc1ab0766128a08cc1d702310bb631a8fdd13d227bc02b8a27149e46420ebc05110860eb4688863d0a8e069c99480d101fa075c03d84d70be6166437b8205069a03ec7bf8501258a003c91e82ed293d04661a0863d00a20ebc33e868b023230345ec8bc718120e9ca079075094a23ec6028a2514aa222427983de823301441a083af0cfa1a2c31e80a30e02020c1e695cd179a2f7c1d381a72652072c021863520ea23ec06980b90232304c462895319a6433a380c3412b4a01421e6c08300a20d041d7867d0d1618f442383a7281e41d479388fb14ca53dc462888d2c0a433c03284d907991a2e31e922b171e2d745bf8b8517162df41d3919720ea23ec5138b870b932224738954e875f0d0431e922b00a2028c1d3907511f6222446290cf09b20ebc5c78b7f170a2e2c5c48b8726ca38721d7c051068218f447d88890106503c05185c9181a2f646038bc718121e4425283ae8b93014431e834111f6231486784d91112020c1d391c109ae503c37691d100ca1ba483a93d31d52337404080a3079a57345e68bdf03960e6402186351ae10f3605183cd16c62dd45b48b6f0f221a0441e43cd814617245f18bc11f122f743c883990799172605185d9008618d400d90ed1791006e31a801a86830144440812d110e01944778883010618f44788885112e48ac02681ab0b921a2c5ae8b7f06822e12345c0a30d162acc5b18bc117962f145e380430c6a1a8c2a485d91ba62a345458e9f133e28f478a9059297e1be602f89de8d17028c0108e59061e2a3c7388dd9105625944b1868b1f42301a345c5791cb22a2c51e899d08760c3ca5f876d07aa100c02f91a71586547c55f45c991de0144440812d110e01944428883112e008456795cd00a62e2c5e68c1b1812547c2a481cb073210ec184810d087f017c4b243419e3e2e245c18b7d0c6a374c68e80dc85ab224403241a790863bd46618d0b0c4206e46f2410ba5d2002a03ec6a913024c2c41840518b920d0408582d500fa0144051843f16be2e9c5cf8b97034e23d45ce8b950c6a072c474800911ea2e743a8812d0b3e1c045cc459f93023a9c9c284331ffa1f6c5cd91d31741069e085843f00a217241a0804b00fa0b545d395e916f22e5c5cf8b5f1746167c09681a7121a2e620d3c10b00a210fc5cf8ba300fa17245af82d5174e0d045cb804b2bd22de42cf812d0146151c31e81a70c8b2e8499885dd94aa29446fb80572af5167e0318b9b173a1a04294d3db0c890cde19b88288a4f2dd460b8be317e658048e1443f9c1e01f21bbc0c901f647521a0d3d700f90b6e0408c691cc5044e8a590be8217042c1ac85c905aa01f402893d700965444085811300a20d6403e85c9009657a45c58b7f05b62df45c38b5d170a151c2ec81cb0c6a0d048cb80dd0dca19f46d58b82868300245138a2d1ce2246c75e8dbf0ec62e22182cea9238202e456090be85b701f41dc80090226042c1ac85c905aa014405185471b06012caf48b8f16fe2e2c5c285d905b618f4475812d034e33ec5c480650f22548216dcb8b16fe2e1c5c093bf056f23ac096411380fa23d408585c905aa01f40288113033f1d44439804b058e2d745c78b8716fa2e045c28b7f257e072c315812d270a018c5c1411380fa00243a8870082170d642e4807d0012014412082b7021623d43a888730e025722085c2b70b920b5403e80510146151c085811316ea2f4460b83930436067c5f980df06ce26c46468e0111d6297a0cfc3590c7a23ac0d3411382160adc12083590b9201f400480510a8e044c0628dcd2b92185c31e93e7284e0d0406890648227042c03e80510a8e067c08941a7801203143c288491c4627fc6bf85c30c41067e31e8009018a2b849f38c7d00ce3d7a089c10b0482172403e80510a8e044c6098b6d17d6149c5ed8c050c2e0ddc5fc91190d025452089c10b00fa002402880a30a8e23ac09680c50f0a1f1c57d861705b62c740228f68821701f404182b70b9209041ac800900a2) (q (ReplayFast.packedGroup 6 0x45ba04ac4c123bd0036080873f00a2003408080f9074e22cc02a8847012a503c08b88fb1eae08bc869806106e108be557805104ea03e41d38843108e151c9f1952b0bde020425f8c670a0608d46c592c5001e4a8c0d484ac822f0034a07862500aa040404a8aaf01f20e9c4598051108e151c441888511e2229c0418f6906a222dc2f78081151a2a4425f84551c9e136463f86010a222fa2080c00d074e014442385470202503c08b88a706a217bc1174117801a040404a83a7116601540288843108e473408b95bd18d2475447d8e6301563d5c03d835121a616641b84117801a0e9c08080a300aa503c31291cd012a22cc0288843108e151c47a81971b4601a406891d506a24624069809d031a019409c82d5022e2f545ec866917810b5660b8c0516da2e1c9ba8bc882731a7433a8f68822f025408b8b6717d22f0c5f993751701045ea078625022e1812080c7510201045e22a8831151a083c6e7923c8203045c00683a7116601540288843108e028c09c9137111e224c0228083267e563c34e86d30cca178cade93d3003a2bbc2fc8a8d151e18940dc8ebf258a37dc738933d1abe0a543c880811b620404a428bda827322cc08b800d00aa014442380a3024656f44fb81390b56020c7e887672bb60b5416f8bdf0fa22f6a16fc12311660b7c31a82ed2346176403e8bee85bf2d9cae693bf16d90b5625985771952009209cc8b300aa045c05181232ba23da42f18a8d152237dc72782952bb61a0409c8beb17b63e7c313918c82732a2c0e88a8d1bee115400683a700aa014442180a30e0a083c91e8cc318ce0cdc21980d301564ec41f283ff07c62284032879100b1045e00682d50272045a16ac055116601444428f69110e01944778883010600341d38843014623c48df8a8d1bee0a549d482c308760b7c382820f1986319c19b80ab114e0f9213ac3b10e9a410a006c00d04ea192c2d3810684eb003402881198c96211c3b08106801b01540068be9001a046416a8119001a09d460642d596d60144443806511de220c04182d511e22f1a16acd171bfa396208ccb9d001b22cc02880a302320b545af8b970c5600345d382fd174623d407c8b95173e072c2cf42fd908e56f45bc86a9277e367c5cf8ba10e7e22443bf806520164dd45ca400d95561aa402888ef110622144438ba31742020c5cd8065001a15242a78e77156a2a2c548899d133e28f47279059297e0ff46ff42d582321aa402a805105aa2d943158ddd08aa2a3417e88ef1106589a17ec2d5023209d45f142d582321aa402a80510146189c16a827516ea377422a8a8d19da22dc032889110de03e404142d58c4e1aa402880a311de220c44288870106019422588c1151a2a2c5478a9108aa28f47388e4f1bba4504355883b154657345b485490bb252fc82f83ef0dc9046602a8bd517322aec45980510146008408c8bf311de220c442888717de2fb40418f6917ce01942ec85491ba63b345458795133e259482c805e823301545ea8b9916ce01444238119178656f456e844117020b545f580f917de252493b42d5978611044598da101b214e44478be684eb015408c805104ea2d0442386a92b7a0b549ee80f903ae57240cf86c72476284216ac0511086211c05195bd27ba0b545ae8b632b9a367c2aa8441131a2dbc5b68a8d15262244447873f1bf6246c17e806485ab189c35492bf1bba2f345be84551b3e2a349c742759166211c5b58bd917d2163c5e395bd01be18bc5fb8add08824654728888f26fa37ec9a18c07151a03e413a411980a2210c02a88470a8e0ee447a95bd02322dac5ec8be9170a037c31783932c9e301439f91cd0c3a405c55a84d917ee281c44983cc8233014442395bd00aa04645b38bd517de2e0431a85d905aa28945468a4f17ce223c449808318ba019216ac0430726028c6fd8e9f1bee114c7ee85210b5212cc2bb802513b227844fa892d09de4c5c2a9411980a2211cade83b90a8e1aa408c8a8d08aa075c39f90c90c3a189424e41d78ac60fec3138b64823336e467682d50d85015618b81190c7a01442a380551106221c4408d87052608bc75481fb0e7e0d7a02ac3b3062e075c08c805101460154096806311122234475808300ca111ca87833d09061844189824904362e3caa78b7e86274f7452a8a531bf637dc0e895432ac61e44acd92bb0d020c4a308c0a316da2e1c5ed8bc917722cca241d3dd0146120c4d8949d235e550c3c88db114aa296c6fb870516da2e1c4678bc8890739c464693b2888f046418b83b30c7a015409688eb27ba0144446806503ae222404180631086028c37d88c3118a231c5358d6b041e034c253844706ce26c46fd8e71139a120c3088c248907111c9ee868b0906379c5ba468b96fa2f448ae87912a31111e9ee8b5f1746120c5ca405587660c5c0eb811900aa2d7c5cb8b7900862e8c5af88b30c7a014442180a3173a176431a85e7173e1f4487684d90c42186c34e81b71642420433e8ea880ab22cc1d9831703ae046402880550bce2e145c58b7f16ba22cc31e8843108e2e1c47d83b91a22111c2f994f70cfa490c78f8b2080ab0c5c0eb8055116615545b685e79d5a41d22aad5cd1166014405187d11c0232345478c5d0bc60194449887680ab22cc0eb805511f5111e31e93d30dda42fc08990811d520f849f7435fa33a) (ReplayFast.packedGroup 6 0x18947ab908b16e63d9c111819d171a0e2c5ff8ba50a9a153c06f8ddd141228444ce899f136a19741e780e2827f00340108bf100362f3c611876700a2210c446889318562ffca3781ef082a26945b98ba501be03ac3a984d5120e1bd44c88ab1040a034455a8cef0bf21f6c2198181182a36541f940eb804200345c68ba516e601444238be12c9e305440d873d049a19bc9d0401b8042003400d8bbb090a0034028888d110e23e200dc021001a308c00d8439086a10dc21d8c2b004200340318bff0a9a24c44a38051110230a45d28ad318163d9c07585fd0d3e06745f090ff027e282422a81d1144a045c3cc8b14833b00840068bff18161a7c3a984d5120e3ccc37a89910c4a192410280d116e606742fc40eb804200345d28197171a2fc42ac80eb034b1d4c62640eb801a00846058b7303963d9c2028bff17c22af402180e1129e25440e8899d144a045c370876d0cb20f6a070c1cb0732242c9578120803700840068c2300a2006c615806311022ffc614840500aa26ec4b88dfb08aa2a140708149171a302c08b878f126e2f8409f8bf10ab203ac3fa876a827f0034028802100c62ffc421869f24d6189c60a83a30c01045e7b392ba81d700840068149171a0f2c02888430c7e156457b8ba50ed60e2c67e8e4a81c30084006801b1856018c5ff8051110230a42028055133a272c6118b73181640ac6df8399174a065c5c640c38ea63cca02ac021001a2b4c1eb83d50282050c13f827d1609006e010800d18460384010800d00362e340288c0b110a030c614840500a90386010800d00a2302c45983cb0ece2b4c5ff88950a921a8c6e08897151626744cf905901c2100421f40e18042003456982b48187003402888470042221476c8c290186478c5b9838b2055006e006848500a20084459801b17fe221447c4055939627244ce805707aa1dbc45c401b801a00846058ad30a9a153c2a486a31b822a2c549899d133e246c82c801b16e6015406a80e104fa10041ea40e1924224b4575827f05d2084409f40d5801a01440108c0b108e070c24b849507160ffc87940558d463704545899f20b2267454985490a9e1534010800d15a60c0c1848b050386050c0d2865d01c219f497a8bf0803700340108c0b0d463704545899f20b22a4c48d899d0a92153c569951f03963c5c1848b051242050c0d283dd01aa0a04480400da7ae014442395bd01d60144006812d1112220403180550146006c5f98bed11d2020c5f78791045e0dd200dc00d025a23a4075864b00a20034096888d00ca2224440806300aa028c041801b2c02009411781db080a045c34f854b03962e0c5fd830f07321e4473d4117980e2fdc5c28c090f22194c41e402596d21a7c5b5401b801a04b4031805111022224446806501d6192c04182490c4a028c08b801b16ea2da45b58b6f004a573208bcb8f17162e145c18b89004b1a0408c401b80a2003409688890106018c440888d00ca03ac32582490c4a006c6128c01183e153c1178c0d014600848bb884d1372009200dc0a300a2003409688890106018c440888d00ca03ac32582490c4a3e3c08b81d30036301c604873f0f2223ac5e38ae31bb1006e0218117074e03ac312800d025a018c0288843108e028c00d8bfd0e7e1a0447589f1179a07dc1cc81cb2905006e028800d025a222404180630146176400d88250a2e296c34088eb119e2f1200dc0830f1e1e4400d87d6849318940518021156e2d945ec84d117c62dfc5ee8a7b17be1a043c881691442294437086d720fa07046f0422f801a0ada0e9c1d31825077e8b1881c83a730145fc8c110d021a7c08cc7910a2d045e006812d11d603ac325862500a20034096888d00ca220403180551fda4f740808119080a045c5b38b9917d22e0496e8dbf086a273487e8dfb17de03e4881411782320154006812d00a2223403280eb0c96220403186251fda0404444811717362e74a018b5f0d02072c9c286e1173e289c07c8e710106092208cc055001a04b4028888d00ca03ac325888100c618947f681011112210c0518bc703b657247a380f90e7e0b5c041965b0f1e145a08bc055001a04b4028888d00ca192c44080630c4a3fb40808889080a10d408b8bf726c2166c870411780ca10d4202864b27ba1894421942115462da45b786810d3e283c6fd845506660d8c300873f1e5504065cb8b6517aa2f64a108bc081d70144006812d111a0194444888100c60154475810102320ebc474965b03a603ac08b943683a72e645e18bf317022fb496e8b16822f0144006812d110201544468101023223ac0318889075e23a4b2d808300ca028c075811716d62e74603879103a5045e006812d11d6014444081010232018c02a888d11120ebc474965b01d6020c03280a3022e5724308840506263af499941178c4e0144006812d110201544468101023223ac0318889075e23a4b2d80831086028c39f82d711861e3c38d8db109b2179452a4101874e50d40288847074e210c006812d118e0e0c069923d041e22244748083281e23ac44680651102018c02a80a3009a1f7c39f93290a4e034416d81df040a36cc21882d102022adc5b28bd517b213445ed8b7f17822f5c436862b03963562080c0a302022d9c5f48bc31702006c5f7410181460404313811722de184208bcc45282904065b58c050c5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49243c78ba5120e15645f085d911b902360288021001a001c60e8c230292033c4478bff108e02345e7836b076e19f47938cc922564bb4312864918162fc41118be10eca04ec0e38dfe811b0144010800d000e30744448883184605245c68109111e2ffc4488bbb185630a4569843b080a0c3c60586a31b822a345458a9308aa07444ce899f1236045c1eb90592492124406a85790f3a05144c98ba5071625142ac8cc901ce2fc4312917080eb267c5044055872654f46fe8fd280371d0c0154007811a006c0068021000e1f2460a80550c4a4b5487f4055804200340288767003620540038231185622345dd80e31852018c7b38791108e01545b9807514f24aec4508bcf07fe4d3203ac075004200340288767003620540038231185622345dd80e31852018c7b38bff0f9e02341118c0b17e22b4c37e897322e2197482c80a983362c1203ac021001a038c02a8b7302922e340288767003620540038231185622345dd8c2900c63d9c5ff876f0f921e44605808d04462fc456984070616228453f8a8114f2115473882bb0e4645c430094b703f20f6c05384c280ab008400680510ece006c40a8007046230ac4468bbb01c630a40318f6717fe1f3c2d58791181602341118bf115a602a403a8407114229fc53c8a8308aa1c8c727917d2232015437081cb08ad02a682c90730dad01d6582836f1c7a45f2003c01b004200340718c290f220144605808d04462b4c423800700c622345ff8f67177615342a4816914f2288495d88a1179e0ffc2048407269a08845b98ab100ea0dba003c01b004200340718c290f220144605808d04462fc456980a3185639dc7868a8d15162a3c5f084551bee28f473884d50ee62094054889329ce001c5dd8b73156231cc14087968153006c010800d01c630a43c880511816028c0468bf1185639dc5478e71104a15d47808a8b147a1dcc1538f0d17c213544cf81d104461d9c5698bff112a3d9c05483cb1142197460a816d1cba103c82d8b8c81c7006c00680510042302c046822317e22b4c0518885110e22045ff8bbb185615342a785490f96461c5458a8f133a267c51e81711ce24164a5f876d11be291429688250dba33ba046c01b001a0144051802101c62f84605808d110a220469d813f1856374c3b4819c811b008400680e317c2006c60585d901da20543b380a30a8e02345e781850dea1bc4b0592ed040a082cb028b73157a2e342fc80430102091c7bf8c1509b21f24876408d803600840068c290f22014460580ed01c62f8440a8767014606946158063111a3d9c5dd92bb150239c475e81ff011a30520d2c7910f96316c6d88bff14a2224c02b8e591775061626784d70982006c010800d18521e440718be11816176402885fd108e028c944831f269a2e345b98abd1fba3a7c52a8ebd1b623f0c2d58c2b00c622345ff8f67177615240c2413f910230ac3e58c0b1a761232076c021001a038c00d805101da04fc0318881111a2ffc6148bbb0a9a15243c8800d004230a45ff8c150e862e345f085fd00a2211c6058f67034a061497691e509ae1bb43874185804200345f08c0b0bb22b4c0518b73157a06120d2c5d90bfa00840068ad30146189431f8b73030b06144f589ef1d3e07445138a5511423f24a5b88251b5e102435285b1124106160218fc51f4e3c5209fc021001a03b460a8743171a038c5f085fd003601440518c2b0f960614312863f18162dcc2ec81a51852221469d813e834b010c2ec879118b63f0c5ff8a5514a2224c74f8057177616a47e28c4b089a128a0c2c01b001a008461587cb01da30543a18b8d01c62f8402880a3030a2ffc442889327a630a45dd8c0b154a17cc3c8939d0bb21a345e78ecd00f62e920c2c00d004230ac0718be10036028c0c292a718510616328801b001a008461587cb01c62f8402880a3181634ec2ec813f9ba62a2c54781711ce21db441240ed804200340718be10036205402880a30df61d94076813f110230ac5ff87c9181655240c2819d95161db40b8413f804200345ff85490a9a006c3e480e317c201440518c290f2205246058f67157a3af462d851714a630ac35281d1111a22845dd8409080e0882071c01b001a014401085470c76313426a855125aa354c75a85f7182a038c04082050fd214fc5d240e3910230ac69d80a8803700340108c2301c606940ce8021001a2f84071801b179e308c3b38ad300a2210c0758c1502562e3409f806900d61ee426b8f4d21a64bb40fb80ed16e6079c5d281ef11da225209fc00d0042006c5e78051108e08bc010800d00362f3c028884725124d345b98c2301d604ac5c68c1517c2038c3b38ad310862e940f381f727420344337899100da03b437b8321195e133c1698081051a0a1c44a91ef0c36442c84b40eb801a0144423881b0e7a021494495c7269a01b406893a107d60932071c021001a006c5e78c230ece01444238bf1027e038c0ce81d3182a206c39e80852512571c9a6806d24e603aa0e9c00d00422fc402888470df604ac0e99289269a03ac117c3a11eae01ea0e9c021001a1bec0958b8d17c22fc402880a300d21ee486980ed21fe088c5ff8895106211ac107824f17490676010800d003640e2071c021001a04fc5dd8bf100362f3c6118ad300a2211c697875309aa241c65d953318523ccc4c8930d010a) (ReplayFast.packedGroup 6 0x28f43078a531bb10b5e147879103b604fc15d830f033e3da44748083000e1dc45208a3d27ae048c5408a5311424f240af86e30c1d051626a864702890b4e06286f282bf0ffc20283e500ca11bc6a191671a15049e3a688e907625634116912f02be4aa40258127220223441bf419f912e018c47d80f905ae225c03188fb0ebe066c12082d3033e500a16bc2cf00ca0b4ca01806303b604b421d8405112e23ec004869d05760e3407c8045268644dc10d8eb31aca26b46fd899d139a3b4409e82d70fb64fda16bc69d111e32243d5957085a70b4c9dd828e85a70b4c15d81db00c604b416780650876002434e82d7008a4d0c48c87db19b62a346fb83a7065a360c8e694fb23aa31a439988371cc6577484e931715762fa405086af09c50b5e0318897287d0b4e44b806311f61d7ca8b42c5980a0a1c5f542bb970a0a1c5c042b5800e3b22147cc0717da0a1e354869f025a018c029427d80120fc462441c780863c5c0e380e084a743e495d424d980a30245c289af27690926a8c8db116fd08be3d6842b1106094a110c3b7147507e67e781f90a5507fe6158be518322ddc5c88ba9043633fa0fcc7d128c1079e744850b0b861e120f1c5011dbd074e34b8ec10d1e220c1478e7e838f251c498409390ca2ac40498c30834f3b6c6df41a5888a3e446c6419da3820d7c754419b80120f1c4e141858c7a4704552869a82db0ee47a087592ade012cab4895d231503ae81a8ccb0899014e02980eb01db002463e405380a62f145fb88f511e223ac9eb8c0102da1cfcaed8bf90eb22e0c3938bd7025a2fec2ee80ec81d7014c5e28bf711ea23c447593d702da1cfcaed887b10f24ca4068812316d204b45fc875917ae2ff4004806501d62e6c70c807b034e225403587af09ae03f437b91c1040a19f42c58b2101461a7491e8461272903ae5c1839301d505b60298bc511e223d447593d717ae2fdc5fe8c01025a00243c18b690c6a05b443e863d17ce576c1c391cd1706367c5fd877f18fa10a4068806507ca2e6c5798fff08961364848416d80a62f1400483b910fd0516b0586f10a8a05146b787c4828b1bc42a285410f5e41b2029c05327ae2f5a029c5130246012c0a28053077a50d4af4405380a604b44748bfd028a2fe43958bf702462da431a81cb11c630040048b8300860e64132867d02da21e443d8cdd299606145cd819b17ce43349328bfa83370024a4b8d7106ed06161cc8043061e1cac10d832304ad05b60918b691706010c029812d11d22ff40a28bf90e562fdc4718c0102d22e6cb27821b17ce46a472d806482d327c40fb832324150516029812d17ee048c5b486350a26012c4748bfd0bb21214004873f221a2e0c021839902e609ec4a988d11186242c38a80d31a162bca08fc7c71c89045e10787c71c95014e09180531166121447d80f916d22fe42428053116623ec3a88bf7039604fc5c183991802002408f8b9b0e8a122c5f3863d1a22045ca65833f1511045e09f8b8304360e6400481171bf637dc759836900ca034c624862117f613646b44117827e2e0c1cc8053180200244e68a8d2062336c08b8064823f2fe45c188b3001221941d38a95065a34448e691d50c4a29ec5f38f6901a6010c272811f154e253209fc75900564f5c004922d00960244af44053890a2fdc01f8dbd027e2f9c69c8a8d1bee05143ac83bd0416014cab987b280a71d64105958517f62f9c432805317ae2d0c0488bf8828b121401f8dbd17ee04fc5f38d391526246c4328053170649dc1628b68827f00fc03288ef10ca014c8d28b8302762f5c09f80830246381a09fd39d17ed04ee6c3906a822f31245fd40ed97f62fdc5fe80830e721e446d840eb8896571206ac5d926ee49aa046c32f223d01660458087045101466f986f28043532c792400d8e7a3b52003c02100a200345698007183a220c4448891111e30a46158bbb17fe02345b980d5179e10ec202805901d641c454581d1133a0f5c1ea81410cae4aec3c78579055a362454e89250f3e2f845c6897903c6346a075cc1d111e2ffc444929480b300840068051000e30744488bbb111230ac06a8bcf111e2ffc60a80591b82302a02cc021001a01440038c1d11222eec4418c2901aa2f3c2028889185610ec4478bff0a8e2a2c02c899d0f8e1f441ea8c2304ee354206ac021001a01444238007183a220c0738b8d011a2dcc4478bff11222eec4448c2b1852302c7b386a301aa2e942258b03151a2a446fd84551c9e44645f8839301c60d9460a80d3132e2f840758fc91845039e79884d70109038e1c98c8481ab00340108051000e307444488831122210c423854707423d5c3bf90d500f601ac26b8ff90dee08140518381070a118c7a4931111ed028e51a87890e22457a046c021001a01440038c1d111e2ffc4448c2b1086211c0518149171a02343d2893717c2035439e8c1501c60edc6648c0b0c4a18fc3518bf128d220c42358433041e3fca071c021001a01440038c1d11222eec4448c2b179e10ec04680d50e7a30543d2893702922e344478bff181651a46e0855929c50356028800d0042001c60e8883011a2224423877f2b8e01a498688f8811b00840068051000e30744418149171a223c5ff8891177622246158c29108e308c046877f00d2019c9868c0b1ece2f3c6e0843b15162a4c0e8891b022e)) (q (ReplayFast.packedGroup 6 0x55f41d88a8d171e1ccc858427da7ae00a41578c171a5605a404a827307f22fcc5f18c0d0c4e09f4616800927d64244069802b074e0cb48e691d4855f0abc04a82732a8205a401483f917e64f5c5f18c0d0c4e4d145e88c2d0b7e01948388a911c9e1b9407c91dc855f05a4029809504e6550401483f916ea2fcc9eb8be3181a189c13e8bd1185a002401588fb074e0cb48e680f9171e47541cc804301a645e2139c27d001209cc48c8ba684e705a404a8bd1185a11040b48095181a00a45f993d717c630b447d80f91302305a04ac02927ae05a404a82af182d025647a802917e64f5c5f18c0d0c4e3de45c78095174e1cfc0b482bd00a630b40048c250e721e0c5ba911901be283455a89ef0f8e252c96340958e7e05a415e805300522fcc6168009075a23d443f8625012a09cc6a2822d0f8e51dc1bf40958e7e002443f80530c9630949eb8be3171e1ce4606873f001221fc31291dd02d230b40148bf316ea010c04a82d705ce13042448523108e27a402b86fd22e645d48b842e7a74a17e406890d485af17ac2f693a500c20f9215ec02917e64f5c5f18169185a0024606827d0f06012c5ba82bd182e23d48ee82d7270e2e3c04a93c3164d025661287390c4e307c73b947b151a025468442d784fa0e1c5d382bd182e002413e878316ea30340148bf302d230b45c7839307720b3c8e693f1236e3ffa15ec02927ae05a4157c8f51ee6309213ec02927ae05a43a8873f26263092014c0290ea255dc01488f5005209f401487511f3109f631e82ae805330949eb8be30c7a002413e8f3f171e1ce40268169185a30348ee82bd182e0b5c9d78b750052470433e8b2126de1a740af402989821ba401482ed00a50b5e004937104f90af60b485e6851f2a949f3427d91f605a60b4827d10e50a0e1798a6284fb1d5c0b4426583d208e20efca53147a001c587416991d205a20cdc043121505a6091819b171e2dd44758bd12a8205a41cc8c0d17c618d4612873923ba018c0298c1704ca2bfc33e8bf3060a47044a984c1288d05a639f819b009a2e3c5f18c0d00c6002447580f917a230948ee812316ea010c31a816907323fb413d88c30e29066e0ef8e5d00c646945f99601181a2f8c3ac819b16ea18d4475827c83bf018c8d28bf32c0230345f1875903362dd431a88eb099e09f48d287590336077a13ed40108aa2894606806300a623a45da8c2483bf018c5f988eb0eb200244748f83184a08b456641c589761bc20c5c3312419051e03692890316467a02ec2bd111e4a7a012c02511ea017401288970d3a051c7b493d702be0b3c0cf88472996133c845960b2c1a28520cfc2cf077200240af887f239a0e1c89b900b21a6067c04085ed0bde582cb068ef30cea02742998089010e362c28782371df9067e1dc93e306a60184141415f80121cfcafb8044828f23ac012405d804a002434e88eb1ed2223c15e87e104fa385c7344025833e014c0a38681112e4b7402e8a55139a076c09f82bb1ed223a416f830f00121a74091815f004a22749eb83990922183c2198dd90f8e4bbc041415f827e0aec0ed819f112e051c96e8123004a0e64029868115861ac435a86870d0a01744e68f6911d20b7c18787910f3a227c14789210922222449684370645051e02e8a2503b6067c7b488e905be051c14382e8828f076c02e8a7f033e014c52a8a17139a04fc15d8f6911d20b7c187800915862fa40af93d709a2183c00381230cbe00941cc90d90c5e051c95d8302828f067c02986b10d6a01744e681db027e0aec7b488e905be0c3c34e87910f3a226c147890f1242124424c831712be24b417382c5086e051c0ef415f8f364f5c26885d5082101760cf8f6911d20b7c09f82bb00a6076c004869d1bf60b5c44482fd0d3e1ad45618317058a0c4c58487c711c210cc02e8405081610340af80651326500c8dc8573163656fc012405d833e3da447482df03b604fc15d805305ae222434e800906261f1c4708433066e0c5c06287850a8e0bf435886b5058a1f54496896916121a7c561833d064201741af89cb038a0c2a1afc99f0cbe05041914321867a0c3c4c983210f36316219ec30f00b61e7462c8320866f067c7b482d7111204fc34e8317018a0c4c3e3878704ee0024470843300a60bf435886b511d20b7c16287d5125a25a4584869f1586076c15d830f0caa1a14343899308160c844e5899d07b20c8e30b80648643124424a8399039d0c4e17e869d033e3da409f82d7062e0314029869f1bee23a41898dcd05290c5e44480090e7e1ffc982837d1f0229ac7908e890f0a29f43c692791e924a5c11b431385be0aec396860f138e0b12185c12300490c0e71d806485fb0c4c0cf8f6911d20b7c09f82d706161ffcadc87671ede1f1c0298be90d421a9444b92dd1bee043c0ed82bb061e0bf4205815f090e500c10d8ef7087a0944011897713350bf618782fd14ee0c0a189c2d7033e3da41858807100a003c47482df027e1d9c7b788d1112e4b745f48dfb0576076c0048b2d28060bdc0af8b6705fa3e92185c19f1ed223a416f81db027e0aec44b92dd05ae222434e800911c210cc5f482fd24ee0c0e0918b6685fb274472782e9a7ae048c5a28bd485af067c7b488e905ae0b7e2a58c0885af067c02982d70d02194c0ed819f1ed223a409f82bb01060a3c3c8877127ae) (ReplayFast.packedGroup 6 0xe046c98433065a4b3c9348b69102a0f1c1f18a6700ae44f445c88bb17f607e42838ee487c72fdc0298bff0c6e0db44358c01073e0f8c216438187420cb41c041d38f5a074c102935709ae410208dc85725be140c39240db837e036c08d43ef9a4a46220c7cbd700a62ffc39a884b10d6063c60043e98c72353a1f1c20b17050f760a48b8287b3001c48943cf86da30021e6c84b18010f1e5fe805317fe1cdc39a872917062f5c6678bf880df0a5c148806f001e156c74386128767116c7a843af80a62ffc39d873117ae07cc5fc43a382a207b20f7c45903dd0c160298bff0e6e1cd45c18bd7076a0c121bec12b170507be68089e503de06bc28e437589ea34b20d4c3a1065a364c2568a2f0352021c6c5837f10be09920eacd0703a90dc64768c02826f014c5ff86250c6618dc5eb813716d10db6029884b17fd0dae60c806317f107ce26a8e5d00c107b61f983f710860dba04dcd6d24dd01863a084d50dea081404d8741120e07b43d289910f6e3ccc32486470c4a313426a89ed01a2422c2fc806103020d441c583c911da07cc42190df1c36212c5d38bf316ea037c5d38bf3181a30b413e8bbc83e7026c0f68741189a3ccc323864909aa27b4483899101a217e40308351079223b40c0908b0f4a1edc211836f1cde212405b8895020a1174274409b8e82241c0f6899110be0cb40f9836b0fea026c59b8747001e034427c928e83e7217c3a0890703da1e944c887b709aa108c0f9884906d6034484585f9112a06041b784e906da11b46b68e4a86df58c414e436b90be1d0448381ed046620bc72541ed8e82241c0f68cd109aa108c760919883db1d04799864713da07b47a188f683db1d0426a86f5040a108c48391ed2b9617e4b0681ed010108ae8e68081028907ce3a0885f194a13542118741120e08b411983151e661924024814501a20204828806c828b11e48cf413b8e82217c27f80fd01f61324b2384be82271f0c2f786f681ab1f3c4cd40b39112498442c88e10f0e0f9c3c387852a7207cc4de84cf0166188a057c8571c9500de09180d5028a4f5c5cb8b5f006e2e643178b9f09ca2de4399804302262e8c47a8b9d28062e549ee81cb154e28844a689e90dc202bc4659056822705141b593d7172e00dc5cc8ba9121a2e7a01bc14506d62ea409d8b9f01aa2de4091800902261d445d187d106de31f401b8b9527ba382c8a48ffd061e475a01bc14506de031408987511746048c1b593d7033a19f45cb8ba9173e2d7c1dc8037173a490c115436f86d62ea40a28b9f02261d4409d8ba701aa2de49eb8b970e661912089c14502464f5c1658113217e35fc069819d0be20024688838b07720dbc1f4957086df2e5433e812301aa0dac9eb8b9717522d7c9218b9d23fa072c31a85df207e1b82165c0091a2218f4165436b931604ec47480d516f205145cf8ba7173a018c5cd868102462d7c2948ba2827705145cf812301aa2de45af88ef17462e7409d8b9706d6018c5cd8aff1732361c0ce436b973a048c5af8b970c6a23bc5d18ba9028a2e7c1b5819d1732500c72a436b973a23bc5d18ba9028a2e7c0918b5f0cfa1a3c115d1fd164105160a2822b172e051483480f9174605140eb8b990012500c5ce85d902462d7c31a83b901aa2de439c804315561cfc8e688eb202e2ea426c852113d227bc74f80571cfa289c52a89dd296e2b9213dcb3f06d5075e1dc907482e705cc547414581f21cfc0a28ba720c6020c5d189c7172a048c5af8b9d01aa2de40eb8b96828b2e7406a812327ba2e545d1804916f22d7c00488970e7e05145cb80430c6a176413d87c703af2ee48fb40d581222e745cf81d701aa0f0c47a816d02d22e8c5cc8b9720d21a049df836f00a50356004923102462d7c1b88b990c56500c5ca81cb173e2e5c1ba88ef01aa2e8a1bac37117322e7c5cb81230096075c5d3868100a6018c5d493bf17461d7caf3437183ae19f409193d70339075e771812316be075c5ca81cb0012500c5cc862b0dc2289422a923107f5075e0918b5f078623d40b681691746500c5cc8b9703ae38f47e4436f80c62ea21b5c569111e11242fc8b4f09723b3ca2e800e86d329e44b98365800e196a1afc4d71d490d6ea7c8c9e867b087c21e8362866f0e7c7f343318ba61b6c35f849286432f240918b6d11c630140318bf9182e1a046028c170642189431a8bdb1f123cca190cc050396304c19086e10dce465c01291a317b618f47994321982628945118a27021e3a7c51e8e710642304404187910647001c3b84321980a03146e695a117b62e1c2ec91f08197032c65342fb94e2393c53380571875079e26b84cf09aa018c00480c5111221240f38ac8847b5864627423b847608f4aac82fb1e390c5e02491c7220d009e004874b0c8213fc4748026862723ac5e0430b874e00241bb8c69152a0cb462481e31b261b5491e861b137a028a182c7b31cba134c944424d980a30245c2872d180e020c3c8824c860741c45e341838306077217ecbcb179a2e545e4852f16f90bb60ab83f685d300246cb42bd857a073a173c7d9042e359216bc35b14090af6493896c855f0f0c3a6957484fb38ac7c342738bb6017c50241698012191c770409588aa3602014c09500522fcc9eb8be302d230b40048c0d268a189c13983f9055e305c695827d066a312460f938d272e))) (q (q (ReplayFast.packedGroup 6 0xfc66e801901da021c23e818d1ad606cc07f418d810e002467d8893154a00fc2fb80ed03de104c07fc69b0a62098414e86f7069a0fca053c3af03de029c9eb8ee3020e05f407f8089036e142c867417d8c7a002489340a782fa0cec31e83af01da07bc00481af015638dc05385f70bea0fc403386910d3206340208029265a092c045829d07e610cc2408f3f07fa127c68843fd875e07bc09680ed0e4e1d4404188b9151a37dc1e393b487e306bc05582e307c7532403641af82fa0cec4a0417d8c7a0ebc0be80ad289e029c970417d82fa002456f8893035e109c0d98d6a87bb1c4c11b43cf95160f364cf836481af249406b8908875f00fc01481ef012212a419780ed006e0ebc47583b9025a23d40418bab00820f1c5b583cd116e41d47b443cd95422f640148a8d08aa179c1be43c78d460a4c7c243af807e50fc04881ef0952012401f802900c6010444688e9075e07cc38a82718d0203b404181ef006e00941e386bb079a1e441388bec879b1aec1498a0914a60f143718248878f09e45e08bcb179a2d8c31a8118878b2d7488c8b80875f00fc47480ed0106223401481ef0122301c6048bc7170a0c3c0f984a916d6302402480370c1e2f649e48a5508aa1c541bec025163e2fa21bdc0c70a790dc636f86e10bb220321b6c8e300510cd647880288663238c09d43118bea17dc265869a860f399c8d942618b320982182c5f3158a16642c5878485f716642c5878885c718f451541efa78a0b8c0f782dd807e00a210ecb8117aa454c5f741ef801207bc10e417d82fa060475442a78b162b12149c99f04df1a041b2421d912e23ec0cb80090ea2338c10e419b8c6a066a10ec0090ea2246410e8335074e47348ea82db083e0d4210ec897001203e40f788fa84033c6403641ad89b24cbc8678bee831f01945dd413b825a30aa08fc54f0a922cd206dc5c516f9026e2fc87c309ae1bbc9ab40539e3a0cbc63d87a507de1e140378e32808301045d8805301360c141e7404180a62ffc04d8bc500820e441cd839d17362e0c0d68b6880830db4600805317fe2fdc02086330c6e2f5c5b48d87205d03061d2832d21d21f4ca14404181820db4600809b178a014c5ff8bf7008210ec4598abf01b621ac6c38a6714e229cc17d80571c9e246c72c90711a823da484992f517ae2da40e58013092e0cc416e899a81830db4600809b178a014c5ff8bf7008210ec459867d0276036c4358a6714e229cc02b8d731236111472c90711ed21b6497a8493092e2da41ff840108060b742d8893b1346030495a40db85261c9c1d790dd17050306843909317f62f5c89e83108083014c5ff80410799029e31d907e80830dc45d8804121d21f042b9842f07fe4804601805317fe2fdc04d8bc5157e03045b48637073a036c0538f371735036e0298bff10d61c9c86940c186e22ec4020835f21d1029e21a8a6914ce29cc4ce8c6b1236369c1ea83d70926124415380a7078901069008c0311ca2ff402094cb05362da408f8b8304160804668921a8083300c4728bfd2402014c5ff809b178a01045b489e317060e6c39b80c110d6361c09d40c1980648040208b6913c62e0c04d8bc514ce31ac7d48b9b1d6632045fc404191ca2ff40298bff17ee026c5e28abf0c6e0e740e5811f1706082c1aa91252a5202e45cd8bfb11aa10d45f380c114de299c5388a73191a31ac6b9891b1d62369c09080db060e125c10780d700820c041e3826f0e861d6c5fc8bd7043a138c70e40c18182063a08fc09b178a014c5ff839d17ee18dc39b886b14e6246c5388e4f14de39c404d8bc517ee072c0298bff0c6e2afc6ab8fa5086610d45808b9b0dca436c42d811e86e3014c04d8305884222aa16cca3316321b9209dcbf700a62ffc319809321262f5a09bc5d72109026e0298bff079a026c1178bfa8137026c09d8305080d026e1bd805317fe0f3404d8bf705b22e6c5f3842b026e0cb41f1934d16d10b660298bff0136024c5f38bf706da300416c8bb106e23dac6768a8d08aa35746ee886b16d20e541ee42d986da30040298bff0136024c5f38bf711e626944738bfd1706300c73b83951cbd04de53380571cee412a04dc3fd17fa026c182813a81372fdc5fe809b079e10ac09b837b05b229bc5338c8d00ae3f4c5d88887065e26945c193831e4a2fe21bdc3cf06e3239c60142d980a62ffc43583971b0e4bd45b4422d872a13c475041e9840a22941a78cb924fd04ee5fc805302762ffa04dcb9b07e2083c04d84d903d20b645fc837d0e0e32d4533822c85b30e8443085070a0a08cc11a92b70076362a116c3e316d23ef42e08d2683d3026c26c83f117360cb40298bff17fa07a41168bf90e5238746468a6f07c62da497a92ed0b2a02120f4c05317fe026c1f88b9b079a10b421581e9041a4a441b892c322c1026e1f88b9b10c2026c1168235079e10b421588f325460dc46c9846306f63a3c95886eb0dda16f416c4371865a0e8443084691a0212b407e8a2e81372fe45cd83f1041e026c2048bfd1c262da41f18a6f191a36b41b8440998e6323453783e31c262da204dc05317fe026c5fc813b86fa1ca45fe409b8e4e0fc45cd886100a62ffc6e4822d060a08d45c18bfd0e762f5c04d813b1cea34021bec05317fe2fe4398837c87e32e6c1f8840797fa0ff647983ce87e321841d0824f1806) (ReplayFast.packedGroup 6 0x48c5b54125865a0e9c0719567007e019400481a317162f340be95cd17be072c31a8043024a04b421d902907fe36cc0fb891d151a39649dc91f9277607e2092c0e303462f34ae681cb17be05f45c581252ace07bc2498433247a342c10780d31e6e066c44488c512a6020c0d6903a834701340d5812501c6559c0d18b7d17822d8c2ec86350086076c79b8889118a020c86784d921d9076e07184dd11f5068e1d3804d0356049401f80650012068c5bf8b5d0bb218d40e581db025a1f4472c8a911c9e1b9434e8f1f008a34420edc04d03562d745bf812500c6010447180290d02465c51385c91e6d068e1d3804d035604940719567007e0194004886502ee2d9455181b30276238c0148d1103b650b40d141db90ca00fc03281b30276018c020830f22a229545298df7133e427401f80650bb21a0412980070f361e7438181db0cbd07be01f806503cf10141b641b38fa24e720bbc30f007e0194432927714ee10ec202824a824b038c026803f00ca2f246028b8718262f6c2ec830f036607bc0d581e716da289452a839924ee072c31a801314ee3c5c20884390876490491f812502ee0dac3508ac683df27340f3c10f12a206cc5ed8b87180a2f24071804d03560e9c5b6825b0732072c31a804326c506ce071886503660c8409d41b3970e2f2401b838d007e019415180e318260c3c60281e7213e06ca0f3c03f215d038e026803f00ca23bc014875101c62f246028eeb11d20e2c0968f99006e42bc6df93af16d9038e3a880090c7a2a540f381ef170a00fc03288e9025a10ec3a88eeb071600dc8dc80e3200635920f3c8e9025a1d44775838b007e2df41d380371ffa038c10d81e7179507be3a88eeb077e00fc03288ef005218f4474812d087610143a88eeb0716002416590bf01a607bc5ae81cb2062274c4e68b8912a2038c54a85de83df23bc3a8803f00ca23a4096843b1dd60e2c1d3803701c6086c85793f703cf1f6c6b241a7807e019401b91031f0e3faca1c417dab9a0e645c540e386b2038c08393dc81c704b41ac8107007e42bc1ac819d0cfa038c5ae83410d22368a071c815007e0194225817d178e2f045be86350e66086c07180431aca26c44d987e70fca33cc727825504ae275459c417d91de00a41ac803f00ca36fc5c2860917b246e456a804313623b9c7c6411991d603fc1ac8119022a2e044448063007e0024062875905a61bc4a1391ab0b7a21c208cc0ff02fa04648d28b7e823323ac47188e90106018c0208359007e01940048029034e04646038ac3170a30240f3867d245a06720f3c7910e56101421a82532576175453f8a8114f237dc73887231dee387418683d703b7137c576411980521a0408c41a78b5a2df208cc029010600fc032811906b23b8a08ccb892ace2e2c2ec811882fb2f544748be917da018c01f806501062fbc39585d911d62f0c471802925ba04663c8825281ff23ac08c80ff0d3a086c1208359007e01940be88e3219e00a426c88e90106559c3848a391bee26d452a954d15aa527475e954282fb09041ac803f00ca2f0c0128435071a00a447790f6823303fc08a802506d903fe1208359007e03fc47588e9022a2fbc47190a6822b2224004863d03ce0a3a07fc36d04820d6407f8be9022a041c5b541158c12086c120803f00ca0d640848115090a23a4253411597b2010c1c981090c122f1c08a88f5010503fe01f806501fe05f40d381190e660c4a0bec17d00c6010447495cd052628c49c187d682fb00fc032840514ea23a4ae64119807e01940848393034e0c4c021811511d2020a08ac89700c60d640ce821b0e0a28e408a89b504aa0d9c0fb80d302fa42fc0c28599243503fe03180410d02090401f806506b22fb45ea866b020e2d9c0d3863501fe1f2408c40ffa4f62f0a076c0432141029e5e181db17962f245e68b6316b62f0201fc03f11ea029c01f88ef0052009407f83af01da07bc01b800917862f2416780630eba04b489b8bc12be22d8c546845525b10b3e01f82cf00810c5e91b82dd85262822167c8ef005203fc5e383af179203b45e588e9025a0a563ed83c6807f03fc05383af01da07bc0048295179a076c5e58bc9178e00fc014879126da48c43ae959b049a010214ac8f11e76082c0538029004a23ac09682cf077251bc9eb80ed0106029c1d781ef006e002400e8294859f23ac32382cf01da029c1d78029004a04b404181ef006e041c14ac9f71652559c58e427183d6284a126c2931461092e198802881ff219407f813b11d20ebc0f780090a6a219407f813b00c6010424288e30052029c1d780ed03de093409193d704e103fe16e93d7090a07bc01b824b151a03b40918df7075e029c02595e9062e020cab38295295200941fd862701fd0c5e0f783af090a00dc091804b2bd20cbc053800907f6325424281ef04962a346fb83af01da52ec09180a700820c5c3368bea862f37dc1d781ef01da52ec09184551166029c01b83f1246e14e418b43fb96822f621f8cdf708aa1ccc1e294ba862f12141d781ef014e00dc1978123035e0c5caf493d729520a5495f8813103a2db2125c3af03de029c07680252be506ce0918b6c835f03446d1418d8cd62e0207fc45507f5029e091863d014e133c2fb81ef001233ec72d889301fe425c6af86d481ff029c26780090c7a2a942fb8cfb1126)) (q (ReplayFast.packedGroup 6 0xbc00b887905a5005e4448063024600bc01f800920ca060c06880731b660d3c08a94cb0206005c18384cf060901ce4448009068a2122030c0cf0c960efc00489c30fbe00fc04b853721e60d4c8b485fa807304c4a4a402f805e01848d280090e7e4b5c01f90fb0c7a00e409788a303f500be0308865066200bc0488b811786009c03088ef17de00fc0328009116610ec039832d00622d9c90c92771ed2272402b88bd228a020a039c02f00c202445c0807300622d9a039cbc3004e23bc5f7803f00ca00dc1c6843b05ce0c3c0d288b3001249dca8f89cd139627240878dfb133a015c0ac8f8718ba44f46a0820f0f8e266c38e8d3d132a1d2c1368bd50552482a030c02f004e00fc032802903e601845ea8bc3004a00c407c840516ce2fbc31a8511145a246c7d280911701018639f80091f323fc4abb80f9001223ec03180411a2201840f98bc101f209e45e6804b0052009c00387151112020c5e587910b0101869ee8029004e1a0401b803f00ca101400380611b7e2d749248aa880c300fc03289cd139637ec4cf8da71f8e196a017c0f9005e018c01f800927fa223c57088492996013c34788fa809f15a4447905304f500be01f80310bfa009c0328041005e013c01b80f901221cfc03090630052596c0808bb5144a28b422a891b22320f149248b62809f00bc004832d01f221247a1888311f500be017803181e21a22017c027005e18ac31381f316c900be01788470082009c14385fd007e0194432809101f20184041804f006e01cc6ee883b078a2d8cae68b6500624e74014812f027501ce0208027050e17f401f806510ca284422a89b5144a2a3474288b702762204014868106e1013e07c80830e7e009c1438865009e342c0699171156a282409d8881052600a2027c03f001210cc463812d2422245c26c961e805f0c540178041004e0a1c2fe803f00ca00dc06f8b6316de03e437f8031005200e6004873f1b0e212404d94cb068e2a22018c4050f221a041b488a0805f02440048e190082009c8b88455144a28444da803f00ca219401b93dd1f0e369c09d88e9179a13740308029176a50da013c03f00ca2f1c0d18109009e2e1401880731812009c5f483a7006e4d846fd89cd249200a44718031074e00dc0398c09007e01945e3804f170a068c084802717d24d846fd89cd249200a454687fd025a2c0c62e93791ed21f1c441803910fa064a013c03f00ca00c41d38037009e2e145e3807318122194017813b004e30140f38a74804f2194017813b00620e9c01b80731812068c084804f00922e145e3803f00ca009c5ec860f0086025410788e3235200a204ac0090e7e1c54461871c805f00c41d38037009e2e145e380731812068c1cc802f180a4d54aa8402f8c7a00c41d38037012a00a4459803f00e630240d18109009e01245c28bc700ca00bc5ec860f094e083c0748083275a12ac546878f094a07ec38a40e98c7a00243be88830cc5025601f8065009e2e145e3807318120c3c0d18399215e3d82039c04f00e603e49eb80e280e723bc014802500e62a34474803f00ca0c0c096407397d200fc01881a3021237ec1d39360806303a4096807317d200fc0328bc70876068c0278b8507322b0c07f8c05012a30247e7936b061e1cb45468a8f152637dc738891b2c2620ac2488497005a453c2bf8405037e14ec2758030812b03fc60280e9025a01cc5f48bc7007e019400488ef0ea200a443f80250c4a41c4aca8a8d012a2f6207fc0ff01f2302207fd0c90c4a1cfc074812d00e600fc0328bc70876013c5c281a30012205447d864720c62f640b9937880e741d40278b8503463d045ec804301d204b45e38399007e019407f860918123f3c72c8c97151a07dc08784a513e201ca07fc00911de038c32092c881d3046c471802911d230240048d110bfa013c5c28bc70e7e3d0460280ff17b200dc25280e914aa13cc603411b83462f1c0278b850732042401f8be9024e23a45508c090c1e2f6418780430236083c6f18987021e31ac52a936111c600a418a8889180e020c9e441ad80121cfc6338f828237068c5f48127023623a46048009035a136439f87208237002406980df006e0dfc1c284750192202408d41ad97d2068c5508bd90c5e2f1c0278b850732042401f8607141a28446798957136a482c762911d26c1049e5f4804f170a068c0848bc7180a4f5c5ec8609008618bcb2784e5006e23a46048127041e330c23b80d305b6181c8328a0d03ee33cc9054127873233946f140e99112525a027d1a50346042402780e9077a05a402582c681d351540278be90346042401f87fd26c237ec54680e926d604b2074c1a3021200fc5f493611366259c01b836d00120df49188bd8809f03a44718029004a03a40d18109007e049c02790e081d350fc5f4812d007e01945e3843b0e9a068c08488ef181203a4160937900822a346fd9361076244bc3128cef122e034c26c8c5e81d32fa4096803f00ca2f1c21d874d03460424004888301d21314305847b26c2040c6fd8a8d22e6396483880410f8e0ba434e871d09f2089ca0d81bb0cee061c0ee40e99106002428688ef17d204b43a681a302122f1c01f8065009603a40ed93611bf62a3472c81ad1091076e3a683b1255106b601f80090f8e0ba411e8e4c83572734546802d092e35045c982bc8347) (q (ReplayFast.packedGroup 6 0x10c0918733077200fc55389e90a3e130403e8101151a4daca3a93cb0866031419683830dee081416d41018072038c00180590052040c9df85fd004a1394048862f0e66040203ec039012218bc001804309ca1ccc00b85fd01c6090402c8029004a040c9df8aa713d2147c26083b9007e019432685f92486208c03e803682071bec0718fcf0bfa00e40018733004a383207cc03900061ccc37d80e30012005c1dc88eb11e234440968029004a03e40818fcf1c19040e01c80f90012005c47880290772344401288eb0df621fc312812d00061ccc071803f277e040c546807d2795040e01c80f909ca002400b88f100520ee4688802510fe1894475812d0122000c39980e30203115485892d918fe020c9dd803681f3002400b88f100520ee4688802511d621fc312812d000600e404880430e66038c01f806517de2aec5f487d10bb203ce45b80eb151a2a3c5488e9f1ce2393c81e907d15c9024602c80e300721bec048812d2b9a048c5b587d100524efc5b3801d078e0102001c009002e0ee401c851301f2000c809887f0202040c06780f305c6013413392890441040e00b80ff16b9000e37d80f90122000c09680e32b9a00e472a8627034503e600b88eb01f21bec0718039025a000c02c80290202040c5c58b85003a2c8434080408207005c07c816d0203005c5c080ff8eb20e1a001c01711e21a740968009002e0ee401f8029004a18f4688804500063c7a07cc009002e0ee401c803f00ca17f431784e5012204b407c8433089600dc196838301a6181c22a8a8d00b200a401280e3025a00e472a8c09025a1bec071801700724efca3a80e7171503e601c862f0bfa038c00b80f918123954012833481f3260401c40f781be424206dc29301b503c61be8b6a81c723d400b40db9446002a01cd3d70071016647880168073005c475803917aa005c004812d17b223d41dc88f117be3444014805917b61f4405388b71516267c00e826f0081007631e801707724ca40688009003a223c9f340a78d3a1a8c0af804080b300e45ea801711ea23c42f34039969a005c0048039075a360c00b88f10072016405380172aca012c15740a780b200c401c85fd012b005c19683ad1eae23d439f81ad00f60c544f890d3046a135c95181450b1a08ac1a68f7f0a0606a202cc123002e23ac0148017007223d45ef80952ace2dfc2fe8bdb156e0eb409687d11b722a345458a8f065a37dc4cf8e711eae56c484e813720fa01ec03584d7014e010492193bb0bf2067c5ee870500b2521410781e905b5029e143803f00ca1a041784095802e1c6401cc03927ae05240834039a7ae00dc04a803f00ca0a1c00b886516fe00e45b28ded013b23ac09d4095807e01941438017078605a401c8b6501be02540208063025a112c50588ba812b00fc032917108aa2a340488ced02590246475801680e70f344e5406195da1982017c039005e2d9a01cc62701fd005e00b80392692018201cc017077e00243ef89c30c96033c89b804d04ce00e43b08357299643041884017802e4f5c078402f8c6a2f52013c0630081005e05388e900e600a401793d7014e038c0128017004e00fc0328009025a03e4a24809105aa0cb4549891b27ee1d44a078625012a199c0c6939709ca2d948528b7e812b00bc00b93d700e600a405380e3025a03e401f802528922a346fb8a9312364fdc3a8806505aa1f6c04a80090e0a083c661923d18ce06bc4f8809d24220f9418e916926fe15b433a40a780e623ec017832100e600a4013806300821a0401793d701ee0e9c0538bcd2b9a2f7c5c5817d0396010c31a8e4117de049431e89cd12a247a499440a780e600a4013868127ae00bcab380170106036c0538125139e27447388e4f04921e441ef40a7814e2f545c093db16cd036e0398029004e1a049eb85fd050e036c7ca80ff8c562d9207bc029004e018c0208681007e019401b81190bfa0a1c0808f952cb501ce471803f01ee00dc9ee8017058201049eb802f11de559c0418027025a3ff419586a31aca0bf4a4d80730d9e086c0ce8a2116ba2dfc33e919681ef005c16088ef005e00fc471812d2936009c00b82c10082238c09686a327ae00bc4779567010600fc03284dd237e2a345478a9308aa37dc738891b024a03dc10e9237058605dc5b240f9804a01ca00bd3d7002d03a6a658ee909ee395c66040178246005c703812301d203c61de9435009600bcaf440e9807e019400b88e3025a23bc091802f004e03a401b93dd1ffa01cc5a08e3505760b7c0d982c481d300249c040db804e1a0401280db17be2d945e08b7f06e242640bb40db804e1a047ca9385179a072cae64017805e005c47d80db234a038a06dc017005e23ec091804b058e00a4012802f025a00fc0328123004e0b5403993bb008202546e080db17862d8c5e087330c5601f204ac029004e0104017812d007e019401282d50122002404a86251c490256549891b1522393c54684550d020de491b953f16ca42945e04073825a00fc7fe93dd00e50246096803f005e0e2c1de83a701c63ff40128073abf6069a00bc029024600bc013803f00ca018c02088e9002e0ef41d381150202596c8538025176a189c1998a24802f00bc00b8073001221fc4448063007e03143769427054e17ca039c889005e002443c80c5041a1bc4a0c8848802f) (ReplayFast.packedGroup 6 0x456001848e820f000c784410380065302080c003271503fe001942e81f3000c92940f7800643fa079c003138903c6001901481c7000c55e40db80062ac2062c0031a7502fe00183c88167000c5c640a78006302a04ec00315a502560018bce8123000c47e40838006307203ec003174901d60018c2280df000c47b4065800623e2031c0031851017600188fe80b3000c5f040558006193a029c00317e1013e0018b72808f000c431404580061d9201fc003182900e60019281174a33e45e740378072222401b82970fde1e943c2803f08e6003c2b288cd2bf900fe01c80370fde1e9444492590f0a01bc71991890b16014a01cc8ed11121fbc3d2878500c600dc02387530eaa1cf4393803f00720114049804111ca53345338c6b0dfa013c42d884b0751013e940949d15aa2d2491b9438808f1e94023403f91121fbc3d28785006e018c01f8753008f1bcc6b09066807f22243f787a50f0a00dc717828b11da1d543f788890f4a1e14022803f007200dc472884b2b2e4f441648902808b22243f787a50f0a00dc03188e5008a011c09940458fde21644448037008a238402783e724c1013e44488590fde011447093690f4a00dc48186f31fc21d4c05940458f4a1fbc42c88e5111223b401c8785006e018c36686cb052e080c17991ab015e01143a99066808b000c55e8e2f10821c9c3aa94cd14ce31ac4258c171c32558a01cc00311121fbc3d28785006e018c605803916e6011442c88ed179e23940e58c291ece013c02a88410ea61cf43aa8abd171a016434e86cd0dc20a5c5128bbb1c32537a02cc8890fde01143d28785009e015442087530e7a02ca02ac8ed006e0bac15f8ccd0649013e03185870b6a20e4027404591121fbc3d2878511ca24dc02240398e1600e2023c75300c623b402385870b6a013e0e2856a808f190c42082eb057e0c9402385430a8a13ec8d5403991121fbc3d2878511ca00e4022c00317c2302c2a38bf1044600fc60a926b00ea000c0318041044630a47b3865a807f215c59b873d047900e600188890fde1e943c28e2f006e09dc2c188ed174a2f3c4728c2900721b3414b820305e62eec42080af086a10141ea87551376537c5c6403990b222243f787a50f0a238401c9369031e11cc92c800f0aca16eca9286228073222442c87ef11c223b403183cb1d2a51443d28a6c806f1e948004031911a3cda017c33b05d900a63c3806f0f09009605f80b6803b4adc97f4017981a55042be400980064b8c5e7400390ca005c04e8045006e005c4788029007e000c018801d004a00e4032844b11762a3422a80f1005e011401b80e3002e23c4012803f00ca112c45d8a911c9e2a3422a80290012010401c8681223237fcae6402f808a00dc071801711e2009401f8065089622ec5488e4f0052002402080030062007401c851317d22fbc01793a2808b000c018801d0072144c02c4009807e000c018801d01c600e4289806500c604b40048c0916d62fa40228c07027e2e1402a8095006d011601f8003111e328ca65856900b90026071801700c600e4289812d007e000c018804b003a0ee4032804f2b9a2fbc00493bb008a00dc92180df04fa0e4c5c5874d1a310026071801d009e2fbc03195cd000600c401c8513005e005c004812d004a0ee404188b7151a115407f873f012a473480b883f006d013e01c8513000600c400e804f00b30cb465182750129013e01c85d9007e000c018801d0a2600bc07180170012018c09680250772019401b844b16062a3c5488e4f0dbe19f4022808301fe1cfc8e6901709b2481c39c8b8101ee2d72022c03f000600244478ca315c2013ca654003800601140204003800600745f58c050072038c609802500b200a434080da808b000c00e8beb01c6304c0048017180a00e401f806500c623c489b812d00522db407f8b871b3e3044aad803701be0e4c13e401d808a007400180e3008a304c0048017180a18f4478802911d604b41dc8d110e4e009401c8513007e01043408c5b1822024403e92ed030a2db41308fc91442015ca1180ff0dee08141854091808a005c31e88f10072144c03580670a62479403d819c80fb005c1dc8f271d520344855404583ae005a012c0170772002402280251a2223ac053812c808b000c6028017077241d4012c059004a00a2001c0e3002e0ee401c8513007e019437d8003048203e402c8029020222cc03e869d004a029c86780450c7a30247e784a5137a4ca454680d11f9a22e401b8433292e01ec91e889500d6135c3d79275014501f604880e3007203cc604863501c61bec01f8101002e0ee403e863d2652034408187c701060314510805711764f2c219807b247a01ac26b8a3505f64702062c0e30072000c12086fb01f2040c04180c502021f943f387c700b200a403e801d0082005c0798c090d022b3c01f83b90c7a4ca406880911f5e1b5c37089d5037a24b449082a500da135c8e086f705f60d34193890305ea527a081c0e30df60164014807d003a01040798c09078e0402079c03900061bec07c807d003a010402c8101005202443e888b7151a12943408b2080fb038c01c800300b2040403e80290122010c399803f00ca2fbc55d8be90fa2176431a80f282030adc00b407d802e219404e8009002e17f407180390006090437d80590052009427280910c5e))))) (q (q (q (ReplayFast.packedGroup 6 0x434c0fd84cf0066015405f837b034d08d611480950876072c4e98cdb08062a4411a8e4f247d08d640a809d046a0ae40e14235812a10ec04e88150452070c81482ad208d073e45981ce8457336c778844101e108a6084809500720e640cb80b28443042449b80e2843b2544070421180b207cc01f4101845604020b5c63b09aa423c93a8aa51b0e1644035827881531ccc021839903961b845128a23145a25446fb899f123604840cd93170cba196c920816b0151080e1af80c083f355f4670926a839f225c03241c98f2a1e4c49041c380be29243d141b9848208f4036820d29460a34620908281ab1c9c39e80d483470e847ab807b09ae17cc49b949700a906563128d5301c504bea998843099a088466e8103103612fc30a91d48203087403640f3a516540413840d59f4600fa008c281002102ae10181f9001d022609d8095031e10ec0f7822311620ffc0538089031203cc06a85f30202092c09e8dc3025e014c0558d38825f217431185050a3504060c783ff012a04ec053869d0b7a04046b68229001e18fc306804f209e2c1c01c93fa820304ec04a818f0876029c10181b70372014c69c8a931236033c1ff8095009e40a41c58039068a54b2079c25327f2010206acfd7150e09a41254089827602540f7822311620ffc2fc808903de088c020813d025e063c21d88bb01572a2c4ce8100811307bc2c49356807707240e18b30804719f432d40098d4a007a002d42d1e6e220400288c3055e4ae43c7885b208a0024057873d036623b411a95c71f5a5342004d045055e057c42d800900460e040794023855e11a495c815f0f1e216c1078235001e03f431187170de607dc15482a503890026157815f10b60cb4044808b0a0e3cd48c7862306e603ecaa985c729ee01b47ab80f2800b3cdc4468881285a1e3c42d832d004e065495c81a300760224045859d101249bc0d980c7000a372c392871b01aa212c60f8ad7177a30943ca879300120e941c194d527a208343768d5f0b8e01b4986816717a2008c4c984370872266a004c88117c62e3c107809316ea53340e2839f008629bc0fb8cf30156378c662800881570dcc73180ab2735035606a8bee800b0224045880910b649bc3c781b3109642cc95c80c7004e2fcc5c78be30c5a073c730839b000a00220e7c02709b217420d9c809039e2cda01dc03b11863cda063c88b17161cec5ef403b8f1e3cdc0ca92b9042250b444081a310b6031c6e5904f0e4a1c6c007820f0e4e1d0417b811b299a29bc679803b198a212c5e88c25171e2f8c5ba830f036500ee42d800f05ee083c440878f0076554c37b81f70553212c0e240c790b60cb4063800f2aaa08d49f9874107120e9473240c78f1e4ae4108885b065a031c9c88d090e2e0e041c481b701e5031e3a08ec71c9213e426986f304660834063421190b61fd40578b370e7a555411986f12b8e003c25c93910076149466294d083471e3c42d8063054a1fd40578b370e7a555411986f12b8e12e40e78509001e54cc063c06d018e068a0e7c5b711da0aa20cac8c71e6d03565f6879117e5008e06a884b1116307c56b8bbd17a22e3c5f187950f260e6c187862d10d629bc5338a7319e61bf448d92e7005a125c35f892912d625ec01186050c0e1ad426c81cf0e4a083c0d9402392d62f8c5c781952a46266c12f81b30422008a06ac88b009a0cb4314884b183e2b5c5e88b8f17c6355c06a8b7501a60e94b1f9662855f11d4404885b02be141c6aa862281ab176434f9171141a11547388a250dca070c06a42a9953a1cf4ae3841c854f212c15241c5838a2dd2152c0830f2201d2104c3cd144503563ca8793039208244c980d4854710e40a183d6852f1f744fc428f8dce48fc3418af085171b2403e838d01650a1e413857f1055076693482f908d105de11981d8812f18ec04b402982ee00a213ec84525ad0676150819c84f7217496642798ca21a6a13ac651112909be32886d4802b194400a41618ca20582133c6510ae1096e328856e84af19442b540418cf20102129c6730081092e33b80408493506c020415d82ba01020a9c153008109063468040847b1a44020422b8d2a01020aac1550081056e0ad804084471a3c02042218aba010210ec6930081080e362804083ff159c02041f98d8201020fac569008107c62b0804083df221402041e9912601020f3c88f0081077639587910f9217640ef88248033217400c8505202d076e28a8518825b221409640dd8c6a03720ecc5050935014600c805081d3038c98f4097812e03a206cc38d01b1075ea728062838b0eac03141bf83e2018a0deca6100c500a6448802883771d543da409b9b0e026a0d9c73b066d06be1cf83e8835b21841bb41a790be168a0d2c73506b9068e064928e8003000440c4125884204920cfc38f059906760ec91e683270cbc416418d8742362a0c2c74303e9060e448962e82fb5434031417791224962057c7f5015d05d634b90c282e71ec4ab8417190ba22b20b6c67100c505a623880a682bf215c94d41598cea010209fc67b008104de03a80a7007e454402c413390820c6c0324025aa4a0092001c003203104c60018222825f000c0ba412d800605c2093c00303fd03d600180f48023000c0084125800622aa04cc0030131048e00190bc8237000c891411980061b42077c00301dd) (ReplayFast.packedGroup 6 0x25446fb811d2b62000206eca8b013328f4191407390c24fccafa838280e30e94add403b8e7a069a009c75501aa02ca004c0830f1e026409d80f1007e01cc152807500c61f24473809500120164a58807d09aa01d401f895b0dee01c405981f7294d002603982a500c6026409d88e7012a220404180f1007e01d43e48027014e1e3c28980f514aa294c52d8a5d08aa28f4727891b246e014c0048013025a038402280ea8027029c2ec85130f261e5404e878f009e038c0e5801301ba1b9433e86830eee1a9435088b112420a3c1ff892d05c21252004c0f1007e026409d8027014e1e3c03982a500c6020c03a87950f2603d452a8a5b1c9e37dc74f85d90e56239c04a87c900fa3804ac082970166055c04e80a70076144c260810d0dce148c3728683001103d64738095010600fc03a87c9014e454c05980f5029a055e6c3820b022617ca0a6c8591102133c28d809a821b052407140f5814e014c0988c3481c303d47de407380e60264476813a80e703c401f80990276009c053878f11ca018c340807300a604c40538365142e115491b816e80e7026409d802711ca018c04180f1007e21640128073015338ec0c74025a5da133c0124073800e17f40538681012a02743c7804f044201cc1148359032e02cc0b580590152010c35286a1021a10dc498892d128e0fb40708141129e267c32f410d8396226c086849307da27344a1821c80e7025402781cb0d02027403e8435007236fc4e68073021a37ec35286a107da0cf44964025a99618fc97691e50b2a09e41f08181040a00920a1c35106aa082c05f412d9c26514c7de40f1813204ec3c7800502220a940788063108e532c26786f7068e026a088ca9d10ae1cf47ed80af0fea1bc41028237166e06ccb1988410a4a3eb2078c0990276215c152811100c5032639e8c930de1029642e90172c2a03f40c640999166029c041878f01e2026403182a5014a063c064803f000624dc0a180590e4e1d5409680b300a6516403e949707420cb413a8f5700f6135c1209275025f04bc0d6414381d600fc49b8059025602cc39994cb21a63d5c1c58143074201f20a1c44b192104b601f8ea70e6604ac05940c990361cf4075831f1fb6081439e80eb1036063c45980a70192014ca6590d32b8e02049448f57261a0fac1c5804f1c7201f2064c73d01d61bc40a181a7019204b479282750491050e0f9873d1a1e3eb442e80eb202e04cc981837b21a504b642e873d034e03ec0648087016e3c942f782750156187a052c09900c60a9407888b30f1e04b40f9881b0e7a3f6c20c80eb014a217468783b31f5a050c0a681b902ae069a0a6cfdb0e7a05ec0f5963900da05341f941b990ba405c0998157810e055c13883f2826735b409992b682870cec39e81cf03763abc1d140a5934a01460f9881b0e7a03ac02884191fb6029422e845b1af655ac2508ec2814b1cf4075833b0de23f6c0f980a52722050c7188f10828703ac19d901710860fdc0a890d2814b022c3fb8d7b04e24d7c38e405188323f6c39e845910be1c4c028827107e6055c0a88d6d2c9a01b459b85b7014904b604c8063054a03c405380830f1e00fc001812d03d2050c029957d151a37eca3789a50372013c05981c3065e068c03e41c38436287a0a1c03f0f1e04ac059814302df24dc02c414383d21ccc0a18a31191a28f45478cdb0866001c3bb82770119050e700922900f904b601f8063052a029a075c4cf0de10266078878f0132106c0b7913e813303c404180a70f1e063c0fc88f300ea08c40e186a31b3202647c287930f2a04b43b6823481331e3c04180f103f208ac01f88f3046201d43ca879304d2135c260818f0386366404c8847014e1a8c0f98059013a153c07580b31152073c589806d151a2a2c0b384b7133e04b40e484db0cc209fc0a1892c81d7029c0f98059013a153c35185d9116e03ac5468a8b096e267c26d866120b2050c49681c884d3029c0e186a3031e366445386f10e8602cc2f986250bf223cc04c884700ea029c0f980590bb202749a692750206013c0408043095e091c2a3823513d6288c78a86d70df108d604e899f04d204b2115c08303f2063c44b80f1014e02743c78061038707bc6cc406180c22a2caa440618d46001c3ed899f147a0d9433090590eee16140a1827f055a0a041e981c3132628cc03088c113362a4427385b283f303c40b7c16f0105073e3a195d282df029c11186a30cfa23cc03a83cf1ba503c604180a7012a073c0318235009e0a3401f822b151a2a2c22a899f01e203140f7816f0cfa0d920b7c16f205e01620b7d23725ea014a078c0a7012a08ac5488e4f1516267c4ce8a8d08aa37ec027806311661e3c154835901e205bc0c78091126e016415b913f24da135c7da81f900a50ade02c8223246e48a4029416f80c605bc33e8365044505be04a843b00c622cc053809d0f1e22c41ff809107ae0f5440a893704fe0ab402c816f0c4a03dc66e8d9c82df0adc2bf85cd038605bc58a42b7a9863e742c281c28553025403e82a9031e3acc0a480b285530494031428d846a013c0e780c100c509a61408060818307cc0a480cf06be0a6c7528d8701361f0c84680c11086081437683dd1f0508d60e780631166029c041878f021204946c3818f032a024411a803f03e62a74830881b0e7a08149ab90e90de2)) (q (ReplayFast.packedGroup 6 0x464423884303de228c5bb8c21035e2e4439b839f10d6299c37e80d717524b2c21683a1017203440fb8205196601ec0408be502ea0dd45fa80e30319035e08c8c270e6e0e7c4358a711c9e29bc64689ef1ce2303c56d938301e22f942ec804302423f748518521098212c437b85f903ee02e42dc8cff254a15cc10980d680e701cc063c013076e10ac067919f006501ce063801308560cb42ff92cb085a0e846c380331eae081442181ef1146434c03d808103aa01cc8ea804502d60dd47318593035101ce0f98055048e155c6c98072818f026c7a980130856361c0ca90870066221c0f788a303662a346ae886b0e4e241c06340339b0e00ca04dc1af0416211ca65809b243506ee1178012836b07641329268827b217409e41a78156003e0d3824b02b6003a0d9cb130d464eb45d941af802610ac74d41898d4a364437041698012456c041415785ca1faa09ec27d109104e6ae0803e8043215c3ff8339153a1e1c1418b231c9212f401090b282531fb442e8e4a822f015c6358e0b022e0d8a093c28704e620aa017c299005d04962dd825682431a0c889411f83e20104089c15702b61fca07dc2270e3d03a60c4817f014217e2044c07d0276013c0c7953700a5004e044801281c7034c92e40c58b9a1a8437240c189c21ac430040bd84ae1e32009c0c9002502860208fd70495004e0098d2f0121004e6c38012807711cc0b040158d3e1a8c5fa4013a10e032400981b301820cb43c080c51086221c0f7801501c600ec0488c0f16ee2f945e981cb2abe1edc5c8873b1cc229bc53889ef1ae6066c0d780d301721f0c0c585f903ee1bb426084cf19fe434c7ee90570a7a083c0ed8389242209ba01dc0c10f02038c00a80c503de221c1968013036602443db80a110d61c9c00386f103f6434c37980eb0bde081429e80fb007602dc0b4813d0d4619844b7944881430304062888703de024400a87b714ce015c05087270de207ec86986f301d617bc102853d007605a43519448814303140f780130182221c00a809109ba299c02b8b9314de32343db955f10861e0407480b90f86062c2fc86ed099e434c29e80a102ce00ec05e944912761a8c35b892d180e2e1498b8c0481d329c46b98a6700ae03a4a2488bb0866515c95c811281d3299c02b8b9314e235cc53789ef102a038c34e86a31f761adc6038b6b176639643e395910fc646145c280e91d3215ea00ac0c503de221c0608781002606cc09180550bea02e406880910f7e00546078b7717ca2f4c0e5955f172239846ba81ae802b1e04091809100aa17d4068810319ba135c0fd808104ce1c9c39e801510d604e408f8a66822710ec5d98b7b16c2072c0d740c59162026ea77809a8183049407b8013018a479404880cf0182052414d81b502de062ca6581ef025202dc09e811317522f9460c8bf517221cbc272822c822704847b68112824b4bd406241218d46044eaf98a8b133e001c33040c581c6004c0d981251ffa02440da87b7108e07bc6db814301f203440fb90d30e4e1cf4435812714ce015c6358d0515a9004e0098089915e0312009c0c900261e040278095014e072c0448883027602443d388b10cfa088c351949701b6044a044cd870111044e10486e0818b43a43e08d248113004c10180c9012234bc04188e50276029c04a804f039606cc06283ff084243a40c787bd087640a44e989c9007e015c6e08088818b038c02c88e50276029c04a804f0396004c0d98125032e1edc0da818f0166031402181210bea044c02a41218172034409090d3129a1cf408fc0572891044e472813b087606d406281ef032e02cc3db8059014e013c0e58009010602743e185f903161bb426790d306f602840b3803b007e000c4e987332a3e3b24158927d042a047a009cd87019204ec0098883210e1eb404d81d321d20d3408981d48193361c44080338136034466893571162135c69040138106004c03e80950882020c00482310569004e03e8095036623943db813b014e06d442181ef1b6e48d418c80b3151a086c6fb803f0026030406490d3017e229c01941b58f6e361c9ab809b116201a4035834d1e9906ce0d994b1037607341ad81c90d2e06cc1c581eb039e05d4430804b036a07543e0820b022506d619681fd036903f6430832d0706369407e800f24ae075404085ef0c2a344a0f5c1bb039a0d6c0e4806903662a5c3df8090839f06cc0dd81cd06b6072403b81ce83bb10ec67741cf8d2e135c08141cd86be07260dd81b3065a0e2c874878106a20d3c068806d040e0d6a0ddc1b3037602520e1c06d01a20d420ddc203009e0e6405991c50416557c068925f21d106d61129257070a09ac0da82ef08fd06e61458c37012906ce01c84dd02920a2a0d3c1ff04a505ee0688a9d0e86397426b84cf00da020411381cc81cf082c95e80e682df0d4490e94ca805300a428e415d83d2105407a91150766003c0ad8e3282af05540ab8f4502b9055e0f381f50f0905360ee80a68217029c340810a81eb200407a412d80c6016403a80a7026203dc2ec811d8d020a4c1b0410d90160a8207ac1ff0f0903c626a81f31832304c39b80f110d6299c02b8dd32686423c6c3944c81e307cc1c5839f16da192466440e18e5a1ca4059400180ea1cb43e4813b00a6013c06d80a702620a24abe927d1dfe2a3410a8219048a) (ReplayFast.packedGroup 6 0x1bb4267814e81870ce43ff88890f0e030c14190b3164504a6a9785b9044217e2052c1270e7a0d2c05241278e7a2572040c6250102046a075c81b25121cf4ae3806d01a2062c86b823d0bf205bc2fa84cf076e532c0a98055016e343c30a80a481b31cf4ae387ed001a3f848338a35120604a40b2871e8187217418a87871cd20a0c13d40bd804e00ca05ac857004e1d043ff888902e63c84724871b146a13f427c80bc80c3079c18a405d9a1e029200bc01700c2212c05a811f02fa0174242811302321ca44358a711c9e299c37e8c6b14de32347388a69147a04040c6802701b203c40fc92370242038c42c80eb027e08bc06181fd02ea0acc8a89383237a248a061c0cd018503ae089832d049e499410781fd03790366080802709aa036409f911901c63364849863b03462a9410940d98202009c19683a1198a01dc7ab80d300f649740d180e28187039c932804501d6532a02fc05f0a4102d600b805d1096044c00b81190e5201840a4823f02c6037402280e302da03c4015886b1eb604fa015c3b7019e4194106832d10b63d5c986884921a6135c0a24017909602d496d8061006e05d406b8113031a009c080802b01ba1cc4061811f03de05f40eb8a6f14ce29c45398cf3191a31ac37e8d731c9e246c98b8eb3002e03c40218297246e066c0e381a108723ec436b8258802f05f40f7811f020220542898753189a038c34f917d0d4e0b5c00b40c3909600ac06e81010226018401380d901e218cc7308a670dfa48dc06180e281b31d4c980402b9096040405a92db022601840a4811f03de05f41058755005603c4025872f1356299c5398c6b1236065c1088b2b032900ae3aa811f25b6035c013802b027e31349cf80e28187009401340b591da018605a884b0226035c07a81a900c2080c08c81cf0e5226fc5468a8f152637dc6ae8e711236290c381826502321ca496d818d01ba076486d92e7061e08648a785a10a2a100c50e812680c3212c07a80b503524b6c06b81130186018407881d5027e07ac06e80d9020107ae05a884b0226030c06b80f50352018407881d50e5e33340a481c9023e518c70541d5832e075406e4061822606343a984d50202419c0e4817500c20ad20eac73101ea091c96d80d714ce015c6e081008187212c08980b501860754393872f0e6203c406e8c4d036207aa0eac84b018604fc07a80b50352035c08981d5039205d47058a9b056a2a3406e878f1aba05244ad825283ab030c42580b502260334666893703aa03c44da8a73048d030e42580f5016a06a496d80d70226065c06e873104ce072472c8a8d1aba21ac31280c30491099e08980cd04ae24dc07180f113020402132ccd90292094e07889ab023d02d642580f504a602d4101811302321ca412fc1010d4622dc5468d5d04be21aa05ac84b0256037412980f501ae044c08086a3016a04fc2f48dfd160502d642580f504a6040435181130256037439880a302da02d44358ddf0375094e129803284bf05b411f817c84a7212c12980d684af079ca4b4253822604ac06e873101ea04bc09f85e9153626d40ba8a73019a24dc124c0f1048f409c080412f825e090a122d0d30dee082c02240b5865a0e847ab80b484870e841968f57132201ec26b8241126e040a0d6c4c71715068e849859902d5028e095832d10c20e847ab807b132201ac26b9275035a525c07582150abe078c0518d930701039e1da820b20ca034486a80e6825f04ac11f832d07423d5c4c8807b09ae090493a812f034508fe1db863f199106d60da93d0846f11949094235860236ba10ec44f043906660cc924c8463172c25a405f9eaa27644ef892d0b5e017a117c2e50d5908b60f493de8457218411f42278b4a42a20e0c6bd089e22ea0c4c1890d4a0704525867d212603c2112c1a922e6038a111c1e92451088611e806c840308f4120806c830722440c18200843b1ae445d4133806e0172000c001026504b6000812c804b000401241c58002071210ac00104e9084e0008278842300049ff417d800205f200bc001002d082600083a883af00040eb4207800251b2101c00114bd07f600093d483f7000412f41bf800206fa0fcc00123b907be000954083d700041fc41db8002570a0dec001037905b6000816c83b3000417f41d58002558a0e9c0012b95073e0009440839b00049a241c980024e320ddc001280106ce0008d0c835f00049f841a980024faa0cac001235d06360008ad682eb000460f40658002019209fc001174d018e000806280bb000402e411f80022dd208cc0011849044e0008c168203000460640f5800230b2078c00117c5038e0008bf281bb00045c740d780022ef2064c1e904821ea408f40c780260fdca8083b3015607fc09f409b90ae2c8ca0b820f0d9a3a5a037c1e900dd01ce3598f3c80df03d47a74033800201ba009c1551a62044a000c1bb0192000404d8013006623cc443807300ea063c03e80b3014e0024041813b1fa62a345478df71ce24e0c7e182108003004c479807300ea029c064813b037608c40048083018e01cc0dd80830012032409d8013085a083496580b907420cb4215809b016601d40f78101062a525c458803f02621f04070927d08a23bfc1218000818f1a8c06e8dd280e7004c473807281030edc2124073802610ac0398c0f184e361c01980c7210e))) (q (q (ReplayFast.packedGroup 6 0x52406e8025005b00ac42592db00c2046418780150136042400b832f004e07a402f81131e4a038c016816d10d500b60ed80f514ce29cc02b891b1a8200b202fc84b005603d409f806102322c9496d402d827e4b6c07a81db1d063a444c6802d057a125a00ac01500c2212c08c802b25b605240b1805f01ba0404078830f25d500563c78061109604640158017029215643c0807102c6017c08083ef006203c400a867d034901ee03080b1036201ec0d6409387763aaa042c241047a0f8a033c32f03d22122030c84b002e0cbc0338061006202140498113015e1cf412e81111af61ee4065908281270184013884b010a038c080869f0126005c197806701ba00c409f8731043620c4045c16301e1021600b832f1a9a0182038c0710f0209041f7406787764c22030c02b00c9008e0118046805751bc00b402383d2105419780c6802f212c0158023002e4b6c1ce811e8057008c00b814900c1008e04280170186021401180170716212c05b80cf225608fc0b180cf198a093c033802b29aa135c0a2858b097e1c5c11c808b0a1d021604281490142005a042c023029223b400b838b08ca0cb411b8f57010a471403b809f0bda03f402a407b8e524aaa033c32d00f6019c98640c39096023a050c84b0155026604c8a308047008c019409f89ae09841224023802e008c050809e818308f42fa4023802e0284011884b016f03741ca813e815704fc1cb811e8047049c01140a1802e02841c5802300c20cb43a48f7c81430cb4011801707163d5c40d807a811f03741cf811e8047005c011808f013f212c04dd2db072204fa047c023002e065c030c84b00bf4b6c1cd80dc8047212c00b8023023e0e7c06e8397032e04fa011c84b002e008c09f839502560372011c84b0692065c07881010c6606d43c081cd2512001c0dd824309ae2824081899f0045016e0679065041a08040a2816f085235e201ac3b51d55005e42580d7031a005c02d802700be038c0cd80f10c5a023c08c873510d6299c5388a7318d61bf4727891b00c204fc060803525b606541088da91b4e083c08f80e5013603741879109042e00b4200892d15f2248433f800a8137215c3a18a9d041604341948aac806b1214030813f01e218b408c873510d629c47278a670dfa31ac5378e71004e435c06e803502ea04640c6810103f2446434f905f0d5608bc8518fb105b100d609f80f10c5a046439a886b14ce1bf46358a6f1ce2009c45986fb0ece030c3c7810103f24c1c3558035045e13843f5406181e218b408c873510d6299c37e801b000a018406e92db25f20402047c84b00be066c02d8027002e215c057820f011e23b40ca89b312ce0822047c85701c603c43168027003603747308a670dfa082202fc84b013603740cd80f10142046439a801700b6027c4358a731236035c047813f004e017c96d8211061e125c01281ee80bf03c408c8735013e21ac5388e4f14ce31ac53789ef1ce217f4013818d0df608fc08081f9023e08bc0908043031208c402f409b9096066c07880a102321cd400b805b013e21ac5338c6b01ae023c09f809b007b2a7401e814e8143005c42580d700b6066c04780f1015e083c04f80a101ba39845338c6b11da0652050c7f50e7a05c4a658857166e2a7448f810d13223c941bd92b6813f18cc080408f81e2215c013801b02be0abc06e846901421cec08d886b14e229cc6b98e4f1236023a04dc09b25ee3d0a047d2db25720374234811f008617f41968359020207bc48580c501a6071c1c48191256101860138cc501a64974080405b9096035c00b80f5013e04640cd80f100c206bc02d80f10e6a03d4055815880b704fc39a80f5016e038c316886b14d2299c4ce805718d639f422681c1227a023c7c3892700f2257c4cc805a816f1cd4055885d027e1cd407a913d02ea079c1a5824718da340a030c84b013e04640cd80f10e6a03d406b80170df60d6400d80dd00c2024496d81a9016e398406c8092816f0c3c39a8a6700ae11346a0821d1a0a01e44c280b681b339842ac811a816f29bc6ae8cf319aa06aa048c85f01ea024407180930d6621ac53380570dfa3c0c45d40918036217c07880f501420244055ca8d1aba091a048c43302b1018604f80911096027c08c819b01e21cd407a80170156038c049886b14ce015c07a811900c205d473b81008157006c42f80f10e6a095c0ba80a108661184961913d015653d49f040a187420cb4680838108d2034c10781bf1b36071202dc26d03ca0a14155805b2b3d027e42580f5002e066c07880d9013e0854050813f035e02dc42592db01ae005c07480e3044a18b40ee80df151a047c6ae81491cc20372074c81b0e7a343c792834b04b61eea05bc0f1024e0374026873b0e7a571c40d816500da299c040886a81430c5400b409f9096066c07a81a1002e212c06c813f035e03ac078873d2b8e206c03680d1047a17e405b84cf0142062c0748843022e359c533829f1cc2027c06e41a1802e066c42f80d90e7a571c40d806d01a208f42fc84cf014208cc0c58d6724fe22920cdc1f3002d05ce3f188b882cb015c0accd050201054e3c780050221053e00d8a9d1cba05240e98597099e012c03694cb02f60b440a140b78c4a479408d40a1a996054c05b80a110860f040ac9635286606dcb264021911200820a2c5f90bea) (ReplayFast.packedGroup 6 0x34c1d29110801b0194000c013000607cc39e802f10364a240c588ed02760fac03e95c700da049c0268081016603ac018804f0002014c02a80df0e9e17d4677818f030210cc197800d03d9000600181f30e7a00bc40d9289031623b41f580eb024e571c0368d0f003201740528fad06f600043d28035042900c6009807d00da07cc0268081261a51bc11f94cb205a063c02984d90896245a011c013002a029c34080108013005420282a28007004c00a8023012a000c013803f014e1a04004805302620a4c5048a23246e01640b18011802604c4053804f01b6380a004c013002a000c42c8027014e1a040118095006e0024012804f002201f40548017802a4f3495d4011802600540118095014e072c1148003004e1a0401f8037010600240188197031e02cc95d8405150229e45428a410e4625cc48d940d20563c5c53b82a30612005c009802b0a9e2c140a0817907b602ec008402b8cbe0f4c3ba402391da000e03280150026008c09d80030026008c09d803f0f4a24dc0248013007601c4059946f009e1e9449b8059008600fc3998023027608ac053807d0d46086c1c9804b0f8e1fcc45b802b151a486c087920480970cbc01483b3093e3d5c0c140038006012a01dc015002600ec011813b00970f1c053403b8026063c011813b007e000c3d2893700b200ec04a843b0096014c27280f7122d012e009813b000600ec04a8ccd0166063c01180150026029c01286a326ea013a01dc0130f4a24dc011813b007e00ec024c013002a014c3598059062e029a01dc013031e008c051823f00fa029c01d804e80470124011806100c90126032801302760124001812b0166063c01f812f00fa112c10d8d6500260e2c1c9805b009d01260f387a5004604bc0238ae11cd2133c0fa952f1ebd008e0328013025602cc09d803f025e08fc03e80a7009e086c003803b031e008c041800900061dc451f8df70e0a03543998c4d00b100ee009812b01660e4c01f821b090a04ec40a844b06c635944d88dfb00061f943f38cf3151a1e94625893700f201644d4873301d9005e009809c802b018c009c0131096005c08c8737002a037200bc84b0076004c00b81f300e203c439d80dc802b005c105803b153a39742cb9083002a07cc025817a8077004c00b884b02261ca4398811900e20372017c0d11af1004e0098017065e27f4425801700262234197802f24c2038a017c84b00ae00ec0fe802f002e004c018813f002a047c96d839d0226489406f84ed04c6037466c80f08077212c01d805f01c500ee00b802f00ae01c401d918909ae212c0898013006204fc06e821b002a012408f863101be593c87880f109b21d4c2f0405f8026396c00b4057802a212c08f802f25b6005c009888d004e0cbc93080e3244a299c37e942d027e4464080402f9096044c00b8013111a117c4d2802f011a037413b805702ea00c40fe813f1c020f64518403b802e004c0188015017e01ac4468027065e050c07c80d1040a017c079803b0159017e4468027065e0fd41fb829d015a021c0b0405788be2234197884900a223240144051865e105442490d522f646ea017c8ed0025008e0118c7c8027212c07a8015023e004c08d802f027e02ac02892db0126076c435811914ce015c635913d02ea022c68b80e280a3212c00a802f015604fc00981f301e2046c07a811f031a005c4d280dd0086014408c886b14de299c5388e7113de015c37e8d73242e066402f8175040e374c82e8227125a27647aa810080bf005c4d281f3002a047c04580e300e6037c0ae81bf00aa435405c80c080a3005c4d2841503e60054197873d10360034ae3806d006a034402883550dde01542fb402f9096004c0f980f1002a046c07a811f002e006c116802f01ba023c0ba804301224b6c4358a6f14ce39c4679805700be2c444ba809b0232081c0fd830d03c2378a04dc0911096004c0178175002a006c047811b10d6299c02b8017045a03d496d805f162224ec5388d7303e603c408f80dd00861cf440d95c700da059c0f792b48123212c00a80130036023c00b822d03e60242009c065002600ca042c0850be204a2009c84b002a005c4d2808f01ea004c04d809f0392097a04fc113002e269406e813f0436105400a832f019a08ec49b9507038a07dc62083548137004c4258015002e269404780f508b227944c8825f0f8e00a40e440139096005400b89a5011e03d40978061002606cc0be84f0806b105439e95c7103601b4068818b13ca0cbc01a8f2510ba017400c836f029605442744093802a005c197873d00e2206cae380bf2312070a006c32f006a2244006873d0f4a1fb4141906702ba1e1438f8f2118a20492045c01700ff22441978f2480f74624448832f1c660fd40aa935880d701ac10691d080e3082c3aa895500fe546c4c84061825e011c033405f888605ca017c017005b0cbc44891f2801f224400780411a9607c4993401391220cbc06480132312540494581a705220882015c4151122064c22e802e802b005c19780611096046400a807b0e6e024c06e40159096005c00a802b005a017c07192db027e01c453380570c3203d404584170225022e02f80711096022a016c84b005a052406e40719096038c0158015013601c2045c0e30292037400a813f1eb6022a038c86b02c618b4078405f9096)) (q (ReplayFast.packedGroup 5 0x20c00b80b319b200c200bc0150002004c0018083054a005c03e802302720252008c0150002004c001801700fa008c04a803f0022007c05980ff01c206e4187821b004a0164022877f00d2034484181f7014e0944aab8dae804b000400a8013002e008c00f80ff18fa08eca83807d012a058c26a804f2a5e16440298047004e029c77c8014803f004466c801300b2008c05381330026000c01f872b002e008c09d81070fa204d445c40118026005400080170046007c07f8c7d002a004c00b807d0046025401f80a70022009c6eb868111b200bc027816300b1004600180010026008c04a80b3061e005c0dc803f00fa04ec08387d1002245645288136803f004c00180150f361e743c7801700fa008c04a803f041605244ad90dd24361bdc027803900b21c9ca6584c1006a222493080530246037c27290c51d963f044e68a0d1042205c2e789ef191a067c86c851f0e12087c00f4017802a000c009802500b200fc00b942d006b008c03240338026000c7d58094804b000c009802510b60cb40118095007e01dc05980e1061e00cc932808303be05a2019c0130002005493282a4804b000c00a8013014e00fc09d87d10046025403b816301660384027830f03960e6400883c71e0239ec02984050446063a008c0010026000c00a8163009e02cc26a80a7012a1e3c15292752a5e16440298db915222a4c727891b0022227c7d24023802600fc0118083004a00cc001801300620052019c0010026000c00a807d01061f241528cd90166038404c8e00804b005400180130046020c01f80250063053402c40258006004c0008015007e003403b80e1049e083c0118027014e0094098824d01dd00961d08077065a009c79b816b09aa18ec6a9826129ee051a011c013001a009c01f80190046014c0128059005f004c00a810b00050096009802700fa004c00a805302c6029c098804f01b60b746ee40238002004c001800d014e216401f801900fa039c059821b01c2222411f9261009e532c04b8393099e078c02c80450de2045402186f50efe1e3c0fb833f068e0d0c12a816f021e061c52a823509590066a16800c802f0534041400d800200ca001c001002601d2000c0150026000404a800310361cf4ae3806d005e07cc053800d004e215c3fa8153015e1a0459b84d9003201f40118031004a09f44fe80168063004c00a80a700a604c407b82dd0c01008e00a801300061cf4017881b2b8e01b40008095001a009c42b8153015e1fd459b801900fa029c340814900e2005e0278017031d0066009801509b2029c34081f3003638640bb804d00a604c407b82931412288c30180230dc2) (q (ReplayFast.packedGroup 4 0x1400a8001054d00160088005082e00440098015000604ec00d809500320024029800f00fa18645488e4f03e6016405386810015003e0028067001e1ebc86a9189047a46ea007c01300220014033802d0276006c037911502b6003c12080848037004c008801b003201f40048053000a2244a37804f0236037c6778ab508661f1c02880288037004400c8009000a1054197815d0f5e43543d8807b02aa4c3422e83b3230604140ff93530a063dfa004c01100fe00160088013002a005c001801b01661d9c0c7800d1166009c05a80590e72001400f8095003201f40dc9249139a272c4e78dfb133a39c400484111bb2173c0ab401f8022004c000800d016a009c00f812c800b0044006878f000a008200fc0030026004400680b500b2029c2ec801b009a1ffc44480271eca04f400f87af21aa1bac04080230d3a4c14233849f235a472a011c11d0029007e0088021001900760f980108037004400d885711121ffc72e94890339006e0088743153a082c79c90d52a36004c008801f153a435c04a90d51cba006c3a18149099e046ca65808910ba3c94401818506f61de400e401f8022079c54e90d521ae397400d874303e6052426780d1047a532c0a185f51e4a05fc1258041187e4a743bd80fb26a5005e37d80118026000c00a803f0022) (ReplayFast.packedGroup 3 0x340088001082e001a000c0050002000c0088013003a016439c803d0165001e00780010026063c00e812d0026000c004801d00b20064003801b13d6288c529800b002e36c4053400b800200440028003002a004c007800b0012006400d89cb003a00f40598095080a318c95d807d150229e42ac8a4112e6013c0158032802f001400580110002004c0018017001e1f3c3e6801d007a02cc00c85fd00b208fc053804f0bb23f247e286a50945006e00a800f001600240e8899f147a0f444504019802a003c0098681014d003e00080bc8017001400980828013))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477945 : (runProg 6 (evenMask 217) (s2477945,get4 s2477945 0) p2477945).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h58 h90 h105 h106 h112 h113 h114 h128
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u42 := (R u106 Z2117 106)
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
  have good : Claims4 f s2477945 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2844,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z876 90),Z3686,(R u90 Z876 90),(R u90 Z876 90)⟩,⟨Z1483,Z4138,Z1483,Z1483⟩,(R (R Z2191 u41 41) u59 59)⟩,⟨⟨(R u71 Z308 71),(R u121 Z3132 121),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1022,Z3877,Z1022,Z1022⟩,Z1585,Z2332⟩,⟨⟨Z522,Z3317,Z522,Z522⟩,⟨Z1163,Z3961,Z1163,Z1163⟩,Z1783,Z2613⟩,⟨⟨(R u70 Z668 70),Z3501,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1370,Z4038,Z1370,Z1370⟩,(R u6 Z1923 6),Z2735⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2875,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z921,Z3758,Z921,Z921⟩,⟨(R u90 Z1514 90),Z4161,(R u90 Z1514 90),(R u90 Z1514 90)⟩,(R Z2220 u105 105)⟩,⟨⟨Z368,(R (R Z3182 u61 61) u64 64),Z368,Z368⟩,⟨(R Z1055 u69 69),Z3902,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u128 Z1622 128),Z2384⟩,⟨⟨Z553,Z3372,Z553,Z553⟩,⟨Z1204,Z3979,Z1204,Z1204⟩,Z1824,(R Z2644 u113 113)⟩,⟨⟨(R u7 Z704 7),Z3543,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u90 Z1402 90),Z4072,(R u90 Z1402 90),(R u90 Z1402 90)⟩,(R u7 Z1965 7),(R Z2778 u50 50)⟩⟩,⟨⟨⟨Z141,Z2908,Z141,Z141⟩,⟨Z951,Z3806,Z951,Z951⟩,Z1541,Z2257⟩,⟨⟨(R u90 Z450 90),(R (R Z3237 u59 59) u61 61),(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R u70 Z1089 70),Z3922,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1693,Z2419⟩,⟨⟨Z590,Z3417,Z590,Z590⟩,⟨(R u90 Z1298 90),(R Z3999 u112 112),(R u90 Z1298 90),(R u90 Z1298 90)⟩,Z1849,(R u114 Z2676 114)⟩,⟨⟨Z746,Z3602,Z746,Z746⟩,⟨Z1418,Z4090,Z1418,Z1418⟩,(R u71 Z2002 71),(R u114 Z2796 114)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u121 Z3041 121),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z981,Z3848,Z981,Z981⟩,Z1565,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z487,Z3263,Z487,Z487⟩,⟨(R u7 Z1124 7),Z3941,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1751,(R Z2458 u64 64)⟩,⟨⟨(R Z628 u69 69),Z3458,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1343 u25 25),Z4018,(R Z1343 u25 25),(R Z1343 u25 25)⟩,Z1886,Z2692⟩,⟨⟨(R u1 Z795 1),Z3642,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1457,Z4110,Z1457,Z1457⟩,Z2049,Z2820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2849,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u114 Z884 114),Z3718,(R u114 Z884 114),(R u114 Z884 114)⟩,⟨Z1491,(R Z4143 u112 112),Z1491,Z1491⟩,(R Z2195 u59 59)⟩,⟨⟨(R u71 Z312 71),(R u121 Z3142 121),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1032,Z3881,Z1032,Z1032⟩,Z1593,Z2343⟩,⟨⟨Z527,Z3321,Z527,Z527⟩,⟨Z1174,Z3967,Z1174,Z1174⟩,Z1794,(R Z2619 u59 59)⟩,⟨⟨(R u70 Z676 70),Z3509,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1374,Z4043,Z1374,Z1374⟩,(R u70 Z1938 70),(R Z2749 u113 113)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z2883 u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z929,Z3762,Z929,Z929⟩,⟨(R u90 Z1519 90),Z4165,(R u90 Z1519 90),(R u90 Z1519 90)⟩,Z2229⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3193,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u6 Z1063 6),Z3906,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u128 Z1629 128),Z2388⟩,⟨⟨Z563,Z3378,Z563,Z563⟩,⟨Z1213,Z3985,Z1213,Z1213⟩,Z1828,Z2652⟩,⟨⟨(R u71 Z717 71),Z3550,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1406,Z4076,Z1406,Z1406⟩,(R u7 Z1973 7),Z2782⟩⟩,⟨⟨⟨Z188,(R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122),Z188,Z188⟩,⟨Z959,Z3817,Z959,Z959⟩,Z1546,(R u106 Z2264 106)⟩,⟨⟨(R u106 (R u90 Z457 90) 106),(R u128 Z3242 128),(R u106 (R u90 Z457 90) 106),(R u106 (R u90 Z457 90) 106)⟩,⟨(R u70 Z1097 70),Z3928,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u114 Z1722 114),Z2424⟩,⟨⟨(R Z602 u5 5),Z3427,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u90 Z1306 90),Z4005,(R u90 Z1306 90),(R u90 Z1306 90)⟩,Z1860,Z2680⟩,⟨⟨Z755,Z3614,Z755,Z755⟩,⟨Z1426,Z4096,Z1426,Z1426⟩,Z2011,Z2807⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u58 Z3067 58),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z996,Z3859,Z996,Z996⟩,Z1570,Z2310⟩,⟨⟨Z500,(R u128 Z3295 128),Z500,Z500⟩,⟨Z1132,Z3945,Z1132,Z1132⟩,Z1760,(R u114 Z2579 114)⟩,⟨⟨(R u6 Z635 6),Z3469,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1347 u59 59),Z4023,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1895,Z2703⟩,⟨⟨(R u65 Z821 65),Z3652,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1466,(R Z4124 u112 112),Z1466,Z1466⟩,(R Z2063 u112 112),Z2830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2857,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z899,Z3724,Z899,Z899⟩,⟨(R Z1506 u26 26),Z4153,(R Z1506 u26 26),(R Z1506 u26 26)⟩,Z2203⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u121 Z3149 121),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1039,Z3885,Z1039,Z1039⟩,(R Z1609 u64 64),(R u106 Z2362 106)⟩,⟨⟨Z535,Z3328,Z535,Z535⟩,⟨Z1184,Z3971,Z1184,Z1184⟩,Z1798,Z2627⟩,⟨⟨Z686,Z3515,Z686,Z686⟩,⟨Z1382,Z4047,Z1382,Z1382⟩,(R u70 Z1946 70),Z2755⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u128 Z2890 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z937,Z3786,Z937,Z937⟩,Z1531,Z2233⟩,⟨⟨(R u65 Z405 65),(R Z3209 u122 122),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1071 6),Z3912,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1644 1),Z2393⟩,⟨⟨Z574,Z3385,Z574,Z574⟩,⟨(R u121 (R u90 Z1251 90) 121),Z3989,(R u121 (R u90 Z1251 90) 121),(R u121 (R u90 Z1251 90) 121)⟩,Z1835,Z2656⟩,⟨⟨(R u71 Z726 71),Z3577,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1410,Z4081,Z1410,Z1410⟩,(R u7 Z1978 7),(R u114 Z2786 114)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u121 Z3027 121),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z973,Z3826,Z973,Z973⟩,Z1552,Z2276⟩,⟨⟨(R u106 (R u90 Z466 90) 106),(R u128 Z3246 128),(R u106 (R u90 Z466 90) 106),(R u106 (R u90 Z466 90) 106)⟩,⟨(R u70 Z1103 70),Z3932,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u106 Z1730 106),(R Z2430 u112 112)⟩,⟨⟨Z612,Z3434,Z612,Z612⟩,⟨(R (R u90 Z1318 90) u122 122),Z4009,(R (R u90 Z1318 90) u122 122),(R (R u90 Z1318 90) u122 122)⟩,(R Z1874 u5 5),(R u114 Z2684 114)⟩,⟨⟨Z763,Z3618,Z763,Z763⟩,⟨Z1436,Z4100,Z1436,Z1436⟩,Z2019,Z2811⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u128 Z3085 128),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1001,Z3863,Z1001,Z1001⟩,Z1575,Z2318⟩,⟨⟨Z506,(R u128 Z3303 128),Z506,Z506⟩,⟨(R u71 Z1146 71),Z3951,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1770,(R (R u114 (R Z2588 u113 113) 114) u122 122)⟩,⟨⟨(R u6 Z647 6),Z3479,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1355,Z4028,Z1355,Z1355⟩,(R Z1903 u69 69),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R u65 Z832 65),Z3658,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1471,Z4129,Z1471,Z1471⟩,(R u106 Z2161 106),Z2835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2863,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z905,Z3739,Z905,Z905⟩,⟨Z1510,Z4157,Z1510,Z1510⟩,Z2214⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u58 Z3175 58),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1048,Z3897,Z1048,Z1048⟩,(R Z1613 u64 64),(R u106 Z2374 106)⟩,⟨⟨Z549,Z3337,Z549,Z549⟩,⟨Z1194,Z3975,Z1194,Z1194⟩,Z1806,Z2639⟩,⟨⟨(R u7 Z695 7),Z3524,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1392,Z4067,Z1392,Z1392⟩,(R u70 Z1951 70),Z2762⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u128 Z2902 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z947,Z3792,Z947,Z947⟩,Z1537,Z2243⟩,⟨⟨Z421,(R (R (R Z3233 u59 59) u61 61) u64 64),Z421,Z421⟩,⟨(R u6 Z1077 6),Z3916,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1670 65),Z2398⟩,⟨⟨Z578,Z3405,Z578,Z578⟩,⟨(R u121 Z1258 121),Z3995,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1842,Z2666⟩,⟨⟨(R u71 Z732 71),Z3591,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u90 Z1414 90),Z4086,(R u90 Z1414 90),(R u90 Z1414 90)⟩,(R u71 Z1993 71),(R u114 Z2791 114)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u121 Z3037 121),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z977,Z3830,Z977,Z977⟩,Z1561,Z2291⟩,⟨⟨Z478,Z3254,Z478,Z478⟩,⟨(R u7 Z1116 7),Z3936,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1746,Z2439⟩,⟨⟨Z619,Z3441,Z619,Z619⟩,⟨Z1322,Z4013,Z1322,Z1322⟩,Z1880,(R u114 Z2688 114)⟩,⟨⟨(R Z789 u112 112),Z3632,(R Z789 u112 112),(R Z789 u112 112)⟩,⟨(R Z1452 u61 61),(R Z4105 u112 112),(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2028,Z2815⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u128 Z3095 128),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1009,Z3873,Z1009,Z1009⟩,Z1581,(R Z2327 u105 105)⟩,⟨⟨Z513,(R u128 (R Z3313 u112 112) 128),Z513,Z513⟩,⟨(R u71 Z1153 71),Z3955,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1775,(R (R u114 Z2593 114) u122 122)⟩,⟨⟨Z656,Z3491,Z656,Z656⟩,⟨Z1360,Z4033,Z1360,Z1360⟩,(R u6 Z1915 6),Z2728⟩,⟨⟨Z846,Z3666,Z846,Z846⟩,⟨Z1478,Z4134,Z1478,Z1478⟩,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z2839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2845,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u114 Z878 114),Z3689,(R u114 Z878 114),(R u114 Z878 114)⟩,⟨Z1484,Z4139,Z1484,Z1484⟩,(R Z2192 u41 41)⟩,⟨⟨(R u71 Z309 71),(R u121 Z3136 121),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1025 u5 5),Z3878,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1586,Z2333⟩,⟨⟨Z524,Z3318,Z524,Z524⟩,⟨Z1168,Z3962,Z1168,Z1168⟩,Z1784,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u70 Z670 70),Z3503,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1371,Z4039,Z1371,Z1371⟩,(R u6 Z1924 6),Z2736⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2878,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z924,Z3759,Z924,Z924⟩,⟨Z1516,Z4162,Z1516,Z1516⟩,(R Z2222 u105 105)⟩,⟨⟨(R u1 Z370 1),(R u128 Z3186 128),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1056 u69 69),Z3903,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u128 Z1623 128),Z2385⟩,⟨⟨Z554,Z3373,Z554,Z554⟩,⟨Z1207,Z3980,Z1207,Z1207⟩,Z1825,Z2645⟩,⟨⟨(R u7 Z706 7),Z3545,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u90 Z1403 90),Z4073,(R u90 Z1403 90),(R u90 Z1403 90)⟩,(R u7 Z1967 7),(R Z2779 u50 50)⟩⟩,⟨⟨⟨Z161,(R u121 Z2935 121),Z161,Z161⟩,⟨Z956,Z3810,Z956,Z956⟩,Z1543,Z2258⟩,⟨⟨(R u106 Z451 106),(R u128 Z3239 128),(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u70 Z1091 70),(R Z3923 u112 112),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R Z1718 u42 42) u50 50),Z2420⟩,⟨⟨Z596,Z3422,Z596,Z596⟩,⟨(R u90 Z1300 90),(R Z4000 u112 112),(R u90 Z1300 90),(R u90 Z1300 90)⟩,Z1850,(R u114 Z2677 114)⟩,⟨⟨Z749,Z3610,Z749,Z749⟩,⟨Z1419,Z4092,Z1419,Z1419⟩,(R u71 Z2003 71),(R u114 Z2797 114)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3050,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z986,Z3849,Z986,Z986⟩,Z1566,Z2304⟩,⟨⟨Z490,(R u128 Z3291 128),Z490,Z490⟩,⟨(R u7 Z1127 7),Z3942,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1752,(R Z2459 u64 64)⟩,⟨⟨(R Z630 u69 69),Z3460,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R Z1344 u25 25) u59 59),Z4019,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z1889,Z2693⟩,⟨⟨(R u1 Z798 1),Z3645,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1458,Z4111,Z1458,Z1458⟩,(R Z2059 u112 112),Z2821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2850,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u114 (R u90 Z886 90) 114),Z3719,(R u114 (R u90 Z886 90) 114),(R u114 (R u90 Z886 90) 114)⟩,⟨Z1496,(R Z4144 u112 112),Z1496,Z1496⟩,(R (R Z2196 u41 41) u59 59)⟩,⟨⟨(R u71 Z313 71),(R u121 Z3143 121),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1034,Z3882,Z1034,Z1034⟩,Z1595,Z2345⟩,⟨⟨Z532,Z3322,Z532,Z532⟩,⟨Z1176,Z3968,Z1176,Z1176⟩,Z1795,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u70 Z677 70),Z3510,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1375,Z4044,Z1375,Z1375⟩,(R u70 Z1940 70),(R Z2751 u113 113)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z2884 u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z931,Z3763,Z931,Z931⟩,⟨(R u90 Z1520 90),Z4166,(R u90 Z1520 90),(R u90 Z1520 90)⟩,Z2230⟩,⟨⟨(R u65 Z396 65),(R u128 Z3198 128),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1065 6),Z3909,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u128 Z1633 128),Z2389⟩,⟨⟨Z564,Z3380,Z564,Z564⟩,⟨Z1215,Z3986,Z1215,Z1215⟩,Z1830,Z2653⟩,⟨⟨(R u71 Z720 71),Z3572,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1407,Z4077,Z1407,Z1407⟩,(R u7 Z1974 7),Z2783⟩⟩,⟨⟨⟨Z189,(R u58 (R u57 Z2947 57) 58),Z189,Z189⟩,⟨Z960,Z3823,Z960,Z960⟩,Z1547,(R u106 Z2265 106)⟩,⟨⟨(R u90 Z459 90),(R u128 Z3243 128),(R u90 Z459 90),(R u90 Z459 90)⟩,⟨(R u70 Z1099 70),Z3929,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u106 Z1724 106),Z2425⟩,⟨⟨Z607,Z3430,Z607,Z607⟩,⟨(R u90 Z1309 90),Z4006,(R u90 Z1309 90),(R u90 Z1309 90)⟩,Z1863,Z2681⟩,⟨⟨Z758,Z3615,Z758,Z758⟩,⟨Z1428,Z4097,Z1428,Z1428⟩,Z2013,Z2808⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3077 u59 59) u64 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z998,Z3860,Z998,Z998⟩,Z1571,Z2311⟩,⟨⟨Z501,(R u128 Z3297 128),Z501,Z501⟩,⟨(R u71 Z1139 71),Z3946,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1763,(R u114 Z2580 114)⟩,⟨⟨(R u6 Z638 6),Z3470,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1348 u25 25) u59 59),(R Z4024 u112 112),(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R Z1900 u69 69),Z2704⟩,⟨⟨(R u65 Z824 65),Z3653,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1468,Z4126,Z1468,Z1468⟩,(R u106 Z2154 106),Z2832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z900,Z3733,Z900,Z900⟩,⟨(R Z1507 u26 26),Z4154,(R Z1507 u26 26),(R Z1507 u26 26)⟩,Z2204⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u121 Z3150 121),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1041,Z3886,Z1041,Z1041⟩,(R Z1610 u64 64),Z2363⟩,⟨⟨Z536,Z3331,Z536,Z536⟩,⟨Z1186,Z3972,Z1186,Z1186⟩,Z1799,Z2628⟩,⟨⟨(R u7 Z688 7),Z3517,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1383,Z4063,Z1383,Z1383⟩,(R u70 Z1947 70),Z2756⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2892,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z939,Z3787,Z939,Z939⟩,Z1534,Z2240⟩,⟨⟨(R u65 Z408 65),Z3211,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1073 6),Z3913,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1647 1),Z2394⟩,⟨⟨Z575,Z3386,Z575,Z575⟩,⟨(R u121 (R u90 Z1252 90) 121),Z3990,(R u121 (R u90 Z1252 90) 121),(R u121 (R u90 Z1252 90) 121)⟩,Z1839,Z2657⟩,⟨⟨(R u71 Z727 71),Z3578,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1411,(R Z4082 u112 112),Z1411,Z1411⟩,Z1979,Z2787⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u121 Z3028 121),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z974,Z3827,Z974,Z974⟩,Z1553,Z2278⟩,⟨⟨Z474,(R u128 Z3247 128),Z474,Z474⟩,⟨Z1105,Z3933,Z1105,Z1105⟩,(R u114 Z1731 114),(R Z2431 u112 112)⟩,⟨⟨Z613,Z3436,Z613,Z613⟩,⟨(R (R u90 Z1319 90) u122 122),Z4010,(R (R u90 Z1319 90) u122 122),(R (R u90 Z1319 90) u122 122)⟩,(R Z1875 u5 5),(R u114 Z2685 114)⟩,⟨⟨Z771,Z3619,Z771,Z771⟩,⟨Z1442,Z4101,Z1442,Z1442⟩,Z2022,Z2812⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3086,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1002,Z3864,Z1002,Z1002⟩,Z1576,(R Z2323 u105 105)⟩,⟨⟨Z507,(R u128 Z3305 128),Z507,Z507⟩,⟨(R u71 Z1148 71),Z3952,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1772,(R (R u114 (R Z2589 u113 113) 114) u122 122)⟩,⟨⟨(R u6 Z648 6),Z3486,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1356,Z4029,Z1356,Z1356⟩,Z1905,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u65 Z835 65),Z3660,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1475,Z4130,Z1475,Z1475⟩,(R (R u106 (R Z2164 u105 105) 106) u122 122),Z2836⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2865,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z907,Z3741,Z907,Z907⟩,⟨Z1511,Z4158,Z1511,Z1511⟩,(R Z2217 u105 105)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u58 Z3176 58),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1051 u69 69),Z3899,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1614,(R Z2379 u112 112)⟩,⟨⟨Z550,Z3339,Z550,Z550⟩,⟨Z1198,Z3976,Z1198,Z1198⟩,Z1820,(R Z2641 u113 113)⟩,⟨⟨(R u7 Z697 7),Z3525,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1393,Z4068,Z1393,Z1393⟩,Z1952,Z2767⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u128 Z2903 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z948,Z3801,Z948,Z948⟩,Z1538,(R u106 Z2251 106)⟩,⟨⟨Z422,(R (R (R Z3234 u59 59) u61 61) u64 64),Z422,Z422⟩,⟨Z1079,Z3919,Z1079,Z1079⟩,(R u65 Z1673 65),Z2399⟩,⟨⟨Z579,Z3412,Z579,Z579⟩,⟨(R u121 Z1260 121),Z3996,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1846,Z2667⟩,⟨⟨Z735,Z3593,Z735,Z735⟩,⟨(R u90 Z1415 90),Z4087,(R u90 Z1415 90),(R u90 Z1415 90)⟩,(R u71 Z1997 71),(R u114 Z2792 114)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u121 Z3038 121),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z978,Z3831,Z978,Z978⟩,Z1562,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z480,Z3255,Z480,Z480⟩,⟨(R u7 Z1118 7),Z3937,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1747,Z2444⟩,⟨⟨Z622,Z3443,Z622,Z622⟩,⟨Z1328,Z4014,Z1328,Z1328⟩,Z1881,(R u114 Z2689 114)⟩,⟨⟨(R Z790 u112 112),Z3633,(R Z790 u112 112),(R Z790 u112 112)⟩,⟨(R (R Z1453 u25 25) u61 61),Z4107,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2033,Z2817⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u128 Z3096 128),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1011,Z3874,Z1011,Z1011⟩,Z1582,(R Z2328 u105 105)⟩,⟨⟨Z516,(R u128 (R Z3314 u112 112) 128),Z516,Z516⟩,⟨(R u71 Z1155 71),Z3956,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1777,Z2594⟩,⟨⟨(R u70 Z661 70),Z3495,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1365,Z4034,Z1365,Z1365⟩,(R u6 Z1918 6),Z2729⟩,⟨⟨(R (R Z870 u26 26) u50 50),Z3670,(R (R Z870 u26 26) u50 50),(R (R Z870 u26 26) u50 50)⟩,⟨Z1479,Z4135,Z1479,Z1479⟩,(R (R u106 Z2169 106) u122 122),Z2840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2846,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u114 (R u90 Z880 90) 114),Z3696,(R u114 (R u90 Z880 90) 114),(R u114 (R u90 Z880 90) 114)⟩,⟨Z1485,(R Z4141 u112 112),Z1485,Z1485⟩,(R (R Z2193 u41 41) u59 59)⟩,⟨⟨(R u71 Z310 71),(R u121 Z3137 121),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1027 u5 5),Z3879,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1587,Z2337⟩,⟨⟨Z525,Z3319,Z525,Z525⟩,⟨Z1170,(R Z3963 u112 112),Z1170,Z1170⟩,Z1786,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u70 Z673 70),Z3505,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1372,(R Z4040 u112 112),Z1372,Z1372⟩,(R u6 Z1925 6),(R Z2747 u113 113)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z2880 u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z926,Z3760,Z926,Z926⟩,⟨Z1517,Z4163,Z1517,Z1517⟩,Z2223⟩,⟨⟨(R u1 Z373 1),(R u128 Z3187 128),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1057,Z3904,Z1057,Z1057⟩,(R u128 Z1626 128),Z2386⟩,⟨⟨Z556,Z3375,Z556,Z556⟩,⟨Z1210,Z3981,Z1210,Z1210⟩,Z1826,(R Z2646 u113 113)⟩,⟨⟨Z709,Z3546,Z709,Z709⟩,⟨(R u90 Z1404 90),Z4074,(R u90 Z1404 90),(R u90 Z1404 90)⟩,(R u7 Z1968 7),(R u114 Z2780 114)⟩⟩,⟨⟨⟨Z162,(R u121 Z2938 121),Z162,Z162⟩,⟨Z957,Z3813,Z957,Z957⟩,Z1544,Z2259⟩,⟨⟨(R u90 Z453 90),(R u128 Z3240 128),(R u90 Z453 90),(R u90 Z453 90)⟩,⟨(R u70 Z1093 70),(R Z3924 u112 112),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1720,Z2421⟩,⟨⟨Z599,Z3424,Z599,Z599⟩,⟨(R u90 Z1301 90),Z4003,(R u90 Z1301 90),(R u90 Z1301 90)⟩,Z1851,Z2678⟩,⟨⟨Z751,Z3611,Z751,Z751⟩,⟨Z1420,Z4093,Z1420,Z1420⟩,(R u71 Z2004 71),Z2803⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3052,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z987,Z3854,Z987,Z987⟩,Z1567,Z2305⟩,⟨⟨Z493,(R u128 Z3292 128),Z493,Z493⟩,⟨(R u7 Z1129 7),Z3943,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1754,(R Z2460 u64 64)⟩,⟨⟨(R Z631 u69 69),Z3463,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R (R Z1345 u25 25) u59 59),Z4020,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z1890,Z2698⟩,⟨⟨(R u1 Z804 1),Z3647,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1462,Z4112,Z1462,Z1462⟩,(R Z2061 u112 112),Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2855,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u114 (R u90 Z889 90) 114),Z3721,(R u114 (R u90 Z889 90) 114),(R u114 (R u90 Z889 90) 114)⟩,⟨Z1497,(R Z4145 u112 112),Z1497,Z1497⟩,Z2201⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u121 Z3144 121),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1035,Z3883,Z1035,Z1035⟩,Z1601,(R u106 Z2360 106)⟩,⟨⟨Z533,Z3324,Z533,Z533⟩,⟨Z1178,Z3969,Z1178,Z1178⟩,Z1796,Z2625⟩,⟨⟨(R u70 Z679 70),Z3512,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1380,Z4045,Z1380,Z1380⟩,(R u70 Z1941 70),(R Z2752 u113 113)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z2885 u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z933,Z3764,Z933,Z933⟩,⟨(R u90 Z1525 90),Z4167,(R u90 Z1525 90),(R u90 Z1525 90)⟩,Z2231⟩,⟨⟨(R u65 Z399 65),(R u128 Z3199 128),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1067 6),Z3910,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1634,Z2390⟩,⟨⟨Z567,Z3382,Z567,Z567⟩,⟨(R u121 (R u90 Z1246 90) 121),Z3987,(R u121 (R u90 Z1246 90) 121),(R u121 (R u90 Z1246 90) 121)⟩,Z1831,Z2654⟩,⟨⟨(R u71 Z721 71),Z3574,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1408,Z4078,Z1408,Z1408⟩,(R u7 Z1976 7),(R u114 Z2784 114)⟩⟩,⟨⟨⟨Z190,(R u58 (R (R (R Z2972 u26 26) u42 42) u50 50) 58),Z190,Z190⟩,⟨Z961,Z3824,Z961,Z961⟩,Z1549,Z2269⟩,⟨⟨(R u106 Z460 106),(R u128 Z3244 128),(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u70 Z1100 70),Z3930,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u114 Z1725 114),Z2427⟩,⟨⟨Z609,Z3432,Z609,Z609⟩,⟨(R u90 Z1312 90),Z4007,(R u90 Z1312 90),(R u90 Z1312 90)⟩,Z1866,Z2682⟩,⟨⟨Z760,Z3616,Z760,Z760⟩,⟨Z1430,Z4098,Z1430,Z1430⟩,Z2016,Z2809⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u128 Z3083 128),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z999,Z3861,Z999,Z999⟩,Z1572,Z2312⟩,⟨⟨Z503,(R u128 Z3299 128),Z503,Z503⟩,⟨(R u71 Z1142 71),Z3949,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1768,(R u114 Z2583 114)⟩,⟨⟨(R u6 Z641 6),Z3472,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1353,Z4026,Z1353,Z1353⟩,(R Z1901 u69 69),Z2710⟩,⟨⟨(R u65 Z826 65),Z3654,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1469,Z4127,Z1469,Z1469⟩,(R u106 Z2156 106),Z2833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2859,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z902,Z3735,Z902,Z902⟩,⟨(R u90 Z1508 90),Z4155,(R u90 Z1508 90),(R u90 Z1508 90)⟩,Z2205⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3155,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1043,Z3895,Z1043,Z1043⟩,(R Z1611 u64 64),Z2365⟩,⟨⟨Z537,Z3333,Z537,Z537⟩,⟨Z1187,Z3973,Z1187,Z1187⟩,Z1804,Z2629⟩,⟨⟨(R u7 Z691 7),Z3519,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1384,Z4064,Z1384,Z1384⟩,(R u70 Z1949 70),Z2757⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u128 Z2896 128),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z942,Z3789,Z942,Z942⟩,Z1535,Z2241⟩,⟨⟨(R u65 Z411 65),Z3231,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1074 6),Z3914,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1653 1),Z2395⟩,⟨⟨Z576,Z3388,Z576,Z576⟩,⟨(R u121 Z1255 121),Z3991,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1840,Z2664⟩,⟨⟨(R u71 Z729 71),Z3579,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u90 Z1412 90),Z4084,(R u90 Z1412 90),(R u90 Z1412 90)⟩,(R u71 Z1988 71),Z2788⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u121 Z3029 121),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z975,Z3828,Z975,Z975⟩,Z1555,Z2280⟩,⟨⟨Z475,Z3252,Z475,Z475⟩,⟨Z1110,Z3934,Z1110,Z1110⟩,(R u114 (R u106 Z1733 106) 114),(R Z2432 u112 112)⟩,⟨⟨Z616,Z3437,Z616,Z616⟩,⟨(R (R u90 Z1320 90) u122 122),Z4011,(R (R u90 Z1320 90) u122 122),(R (R u90 Z1320 90) u122 122)⟩,(R Z1877 u5 5),(R u114 Z2686 114)⟩,⟨⟨Z777,Z3620,Z777,Z777⟩,⟨(R (R Z1450 u25 25) u61 61),Z4103,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2023,Z2813⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3087,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1003,Z3866,Z1003,Z1003⟩,Z1578,(R Z2324 u105 105)⟩,⟨⟨Z510,(R u128 Z3308 128),Z510,Z510⟩,⟨(R u71 Z1150 71),Z3953,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1773,(R (R u114 (R Z2591 u113 113) 114) u122 122)⟩,⟨⟨(R u6 Z651 6),Z3488,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1358,Z4030,Z1358,Z1358⟩,(R u6 Z1909 6),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨(R Z840 u113 113),Z3661,(R Z840 u113 113),(R Z840 u113 113)⟩,⟨Z1476,Z4131,Z1476,Z1476⟩,(R (R u106 (R Z2166 u105 105) 106) u122 122),Z2837⟩⟩⟩,⟨⟨⟨⟨Z35,Z2866,Z35,Z35⟩,⟨Z913,Z3756,Z913,Z913⟩,⟨(R u90 Z1512 90),Z4159,(R u90 Z1512 90),(R u90 Z1512 90)⟩,(R Z2218 u105 105)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u58 Z3177 58),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1053 u69 69),Z3900,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u128 Z1617 128),Z2382⟩,⟨⟨Z551,Z3341,Z551,Z551⟩,⟨Z1200,Z3977,Z1200,Z1200⟩,Z1821,(R Z2642 u113 113)⟩,⟨⟨(R u7 Z700 7),Z3530,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1394,(R Z4069 u112 112),Z1394,Z1394⟩,Z1958,Z2768⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2904,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z949,Z3803,Z949,Z949⟩,Z1539,(R u106 Z2252 106)⟩,⟨⟨(R (R Z446 u26 26) u42 42),(R (R Z3235 u61 61) u64 64),(R (R Z446 u26 26) u42 42),(R (R Z446 u26 26) u42 42)⟩,⟨Z1084,Z3920,Z1084,Z1084⟩,(R u65 Z1679 65),Z2401⟩,⟨⟨Z580,Z3413,Z580,Z580⟩,⟨(R u121 Z1261 121),Z3997,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1847,(R u114 Z2674 114)⟩,⟨⟨Z739,Z3596,Z739,Z739⟩,⟨(R u90 Z1416 90),Z4088,(R u90 Z1416 90),(R u90 Z1416 90)⟩,(R u71 Z1999 71),Z2793⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u121 Z3039 121),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z979,Z3832,Z979,Z979⟩,Z1563,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z481,Z3256,Z481,Z481⟩,⟨(R u7 Z1120 7),Z3938,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1748,Z2446⟩,⟨⟨Z625,Z3445,Z625,Z625⟩,⟨Z1330,Z4015,Z1330,Z1330⟩,Z1883,Z2690⟩,⟨⟨(R Z791 u112 112),Z3637,(R Z791 u112 112),(R Z791 u112 112)⟩,⟨(R (R Z1454 u25 25) u61 61),Z4108,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2034,Z2818⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u128 Z3097 128),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1013,Z3875,Z1013,Z1013⟩,Z1583,Z2329⟩,⟨⟨Z519,(R u128 (R Z3315 u112 112) 128),Z519,Z519⟩,⟨(R u71 Z1156 71),Z3959,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1778,Z2600⟩,⟨⟨(R u70 Z664 70),Z3498,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1366,Z4035,Z1366,Z1366⟩,(R u6 Z1920 6),Z2730⟩,⟨⟨(R u90 Z873 90),Z3680,(R u90 Z873 90),(R u90 Z873 90)⟩,⟨Z1480,Z4136,Z1480,Z1480⟩,Z2170,Z2841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2847,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u90 Z882 90),Z3716,(R u90 Z882 90),(R u90 Z882 90)⟩,⟨Z1490,(R Z4142 u112 112),Z1490,Z1490⟩,(R (R Z2194 u41 41) u59 59)⟩,⟨⟨(R u71 Z311 71),(R u121 Z3138 121),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1031,Z3880,Z1031,Z1031⟩,Z1588,Z2339⟩,⟨⟨Z526,Z3320,Z526,Z526⟩,⟨Z1172,(R Z3964 u112 112),Z1172,Z1172⟩,Z1789,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u70 Z674 70),Z3508,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1373,Z4042,Z1373,Z1373⟩,(R u70 Z1935 70),(R Z2748 u113 113)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z2881 u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z928,Z3761,Z928,Z928⟩,⟨(R u90 Z1518 90),Z4164,(R u90 Z1518 90),(R u90 Z1518 90)⟩,Z2228⟩,⟨⟨(R u1 Z379 1),(R u128 Z3188 128),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1060 6),Z3905,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u128 Z1628 128),Z2387⟩,⟨⟨Z562,Z3376,Z562,Z562⟩,⟨Z1212,Z3982,Z1212,Z1212⟩,Z1827,Z2647⟩,⟨⟨(R u71 Z714 71),Z3548,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u90 Z1405 90),Z4075,(R u90 Z1405 90),(R u90 Z1405 90)⟩,(R u7 Z1971 7),Z2781⟩⟩,⟨⟨⟨Z187,(R u121 Z2941 121),Z187,Z187⟩,⟨Z958,Z3816,Z958,Z958⟩,Z1545,(R u106 Z2263 106)⟩,⟨⟨(R u106 Z454 106),(R u128 Z3241 128),(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R u70 Z1095 70),Z3927,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u106 Z1721 106),Z2422⟩,⟨⟨(R Z601 u5 5),Z3425,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u90 Z1303 90),Z4004,(R u90 Z1303 90),(R u90 Z1303 90)⟩,Z1852,Z2679⟩,⟨⟨Z752,Z3613,Z752,Z752⟩,⟨Z1421,(R Z4094 u112 112),Z1421,Z1421⟩,Z2005,Z2806⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u58 Z3066 58),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z993,Z3858,Z993,Z993⟩,Z1569,Z2306⟩,⟨⟨Z495,(R u128 Z3294 128),Z495,Z495⟩,⟨(R u7 Z1130 7),Z3944,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1758,(R Z2461 u64 64)⟩,⟨⟨Z633,Z3467,Z633,Z633⟩,⟨(R (R Z1346 u25 25) u59 59),Z4022,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,Z1892,Z2700⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3651,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1465,Z4123,Z1465,Z1465⟩,(R Z2062 u112 112),Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2856,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z898,Z3722,Z898,Z898⟩,⟨(R Z1502 u26 26),(R Z4146 u112 112),(R Z1502 u26 26),(R Z1502 u26 26)⟩,Z2202⟩,⟨⟨Z315,(R u121 Z3148 121),Z315,Z315⟩,⟨Z1037,Z3884,Z1037,Z1037⟩,Z1604,(R u106 Z2361 106)⟩,⟨⟨Z534,Z3327,Z534,Z534⟩,⟨Z1181,Z3970,Z1181,Z1181⟩,Z1797,Z2626⟩,⟨⟨Z682,Z3514,Z682,Z682⟩,⟨Z1381,Z4046,Z1381,Z1381⟩,(R u70 Z1944 70),Z2753⟩⟩,⟨⟨⟨Z88,(R u128 Z2887 128),Z88,Z88⟩,⟨Z935,Z3784,Z935,Z935⟩,(R u90 Z1526 90),Z2232⟩,⟨⟨(R u65 Z402 65),(R u128 Z3200 128),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1069 6),Z3911,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1640,Z2392⟩,⟨⟨Z569,Z3384,Z569,Z569⟩,⟨(R u121 (R u90 Z1249 90) 121),Z3988,(R u121 (R u90 Z1249 90) 121),(R u121 (R u90 Z1249 90) 121)⟩,Z1833,Z2655⟩,⟨⟨(R u71 Z723 71),Z3575,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1409,Z4080,Z1409,Z1409⟩,(R u7 Z1977 7),(R u114 Z2785 114)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u121 Z3026 121),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z972,Z3825,Z972,Z972⟩,Z1550,(R Z2274 u112 112)⟩,⟨⟨(R u106 (R u90 Z463 90) 106),(R u128 Z3245 128),(R u106 (R u90 Z463 90) 106),(R u106 (R u90 Z463 90) 106)⟩,⟨(R u70 Z1102 70),Z3931,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u114 (R u106 Z1727 106) 114),(R Z2429 u112 112)⟩,⟨⟨Z610,Z3433,Z610,Z610⟩,⟨(R (R u90 Z1317 90) u122 122),Z4008,(R (R u90 Z1317 90) u122 122),(R (R u90 Z1317 90) u122 122)⟩,Z1869,Z2683⟩,⟨⟨Z761,Z3617,Z761,Z761⟩,⟨Z1431,Z4099,Z1431,Z1431⟩,Z2017,Z2810⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u128 Z3084 128),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1000,Z3862,Z1000,Z1000⟩,Z1573,Z2317⟩,⟨⟨Z504,(R u128 Z3301 128),Z504,Z504⟩,⟨(R u71 Z1144 71),Z3950,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1769,(R u114 Z2586 114)⟩,⟨⟨(R u6 Z642 6),Z3477,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1354,Z4027,Z1354,Z1354⟩,(R Z1902 u69 69),Z2716⟩,⟨⟨(R u65 Z830 65),Z3656,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1470,Z4128,Z1470,Z1470⟩,(R u106 Z2158 106),Z2834⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2862,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z903,Z3737,Z903,Z903⟩,⟨Z1509,Z4156,Z1509,Z1509⟩,Z2213⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3158,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1045,Z3896,Z1045,Z1045⟩,(R Z1612 u64 64),(R u106 Z2372 106)⟩,⟨⟨Z548,Z3335,Z548,Z548⟩,⟨Z1193,Z3974,Z1193,Z1193⟩,Z1805,Z2630⟩,⟨⟨(R u7 Z694 7),Z3522,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1385,Z4065,Z1385,Z1385⟩,(R u70 Z1950 70),Z2761⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u128 Z2900 128),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z945,Z3791,Z945,Z945⟩,Z1536,Z2242⟩,⟨⟨(R Z417 u105 105),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u6 Z1076 6),Z3915,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1661 u41 41) u49 49),Z2396⟩,⟨⟨Z577,Z3390,Z577,Z577⟩,⟨(R u121 Z1257 121),Z3992,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1841,Z2665⟩,⟨⟨(R u71 Z730 71),Z3589,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u90 Z1413 90),Z4085,(R u90 Z1413 90),(R u90 Z1413 90)⟩,(R u71 Z1991 71),(R u114 Z2790 114)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u121 Z3036 121),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z976,Z3829,Z976,Z976⟩,Z1559,Z2285⟩,⟨⟨Z477,Z3253,Z477,Z477⟩,⟨(R u7 Z1113 7),Z3935,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u114 (R u106 Z1736 106) 114),(R Z2433 u112 112)⟩,⟨⟨Z618,Z3439,Z618,Z618⟩,⟨(R (R u90 Z1321 90) u122 122),Z4012,(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,Z1879,(R u114 Z2687 114)⟩,⟨⟨(R Z787 u112 112),Z3625,(R Z787 u112 112),(R Z787 u112 112)⟩,⟨(R (R Z1451 u25 25) u61 61),Z4104,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2025,Z2814⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3088,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1004,Z3868,Z1004,Z1004⟩,Z1579,(R Z2325 u105 105)⟩,⟨⟨Z512,(R u128 (R Z3311 u112 112) 128),Z512,Z512⟩,⟨(R u71 Z1152 71),Z3954,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1774,(R (R u114 (R Z2592 u113 113) 114) u122 122)⟩,⟨⟨(R u6 Z653 6),Z3489,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1359,Z4031,Z1359,Z1359⟩,(R u6 Z1912 6),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z845,Z3663,Z845,Z845⟩,⟨Z1477,(R Z4132 u112 112),Z1477,Z1477⟩,(R (R u106 (R Z2167 u105 105) 106) u122 122),Z2838⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2869,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z916,Z3757,Z916,Z916⟩,⟨(R u90 Z1513 90),Z4160,(R u90 Z1513 90),(R u90 Z1513 90)⟩,(R Z2219 u105 105)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3178,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1054 u69 69),Z3901,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u128 Z1620 128),Z2383⟩,⟨⟨Z552,Z3353,Z552,Z552⟩,⟨Z1202,Z3978,Z1202,Z1202⟩,Z1823,(R Z2643 u113 113)⟩,⟨⟨(R u7 Z703 7),Z3531,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1395,Z4071,Z1395,Z1395⟩,(R u7 Z1962 7),(R Z2776 u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u128 Z2905 128),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z950,Z3805,Z950,Z950⟩,Z1540,(R u106 Z2253 106)⟩,⟨⟨Z448,(R (R Z3236 u59 59) u64 64),Z448,Z448⟩,⟨(R u70 Z1086 70),Z3921,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1687 u105 105) u113 113),Z2408⟩,⟨⟨Z583,Z3415,Z583,Z583⟩,⟨(R u90 Z1297 90),Z3998,(R u90 Z1297 90),(R u90 Z1297 90)⟩,Z1848,(R u114 Z2675 114)⟩,⟨⟨Z745,Z3598,Z745,Z745⟩,⟨(R u90 Z1417 90),Z4089,(R u90 Z1417 90),(R u90 Z1417 90)⟩,(R u71 Z2000 71),Z2794⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u121 Z3040 121),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z980,Z3847,Z980,Z980⟩,Z1564,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨Z484,Z3257,Z484,Z484⟩,⟨(R u7 Z1122 7),Z3940,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1749,(R Z2456 u64 64)⟩,⟨⟨(R Z627 u69 69),Z3446,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1339,Z4017,Z1339,Z1339⟩,Z1884,Z2691⟩,⟨⟨Z792,Z3641,Z792,Z792⟩,⟨Z1456,Z4109,Z1456,Z1456⟩,Z2035,Z2819⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z3102 u122 122),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1019,Z3876,Z1019,Z1019⟩,Z1584,Z2331⟩,⟨⟨Z521,(R u128 (R Z3316 u112 112) 128),Z521,Z521⟩,⟨Z1158,Z3960,Z1158,Z1158⟩,Z1780,Z2601⟩,⟨⟨(R u70 Z667 70),Z3500,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1369,Z4036,Z1369,Z1369⟩,(R u6 Z1921 6),Z2734⟩,⟨⟨(R u114 Z875 114),Z3684,(R u114 Z875 114),(R u114 Z875 114)⟩,⟨Z1481,Z4137,Z1481,Z1481⟩,Z2175,Z2843⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477945 ok2477945)
