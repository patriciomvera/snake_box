import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2437828 : Store4 := (node (node (node (node (node (lf 1335443) (lf 855785096552431766) (lf 119311307415701) (lf 131407411994799)) (node (lf 14832345243) (lf 9298023808194401697948) (lf 123709890928845) (lf 3219847)) (node (lf 127004935774371) (lf 125907840311491) (lf 9445746397715736690848) (lf 98967321215016)) (node (lf 4228243495) (lf 981897982156300482) (lf 1080992019110461640) (lf 138551887888456))) (node (node (lf 10134659219) (lf 3825639465) (lf 122060287959190) (lf 141303419347177)) (node (lf 10805829783) (lf 106115691405487) (lf 6510338135) (lf 3277083)) (node (lf 57178363133993) (lf 1468220762757857351) (lf 129757943210148) (lf 109963242962996)) (node (lf 62126769446953) (lf 1695823) (lf 68727060930667) (lf 125358956118106))) (node (node (lf 100615985488019) (lf 34638710399003) (lf 729173) (lf 6577340466)) (node (lf 123708011454621) (lf 292768064666533920) (lf 122610245099727) (lf 3227975)) (node (lf 8560118009301034123400) (lf 48383880929350) (lf 130857454854342) (lf 125356540198966)) (node (lf 3691421747) (lf 16040714439) (lf 132507057823917) (lf 131957099724906))) (node (node (lf 155035032076315) (lf 106115557187765) (lf 14832853195) (lf 16980484285)) (node (lf 125906229502117) (lf 141300197695649) (lf 141302345490653) (lf 3219847)) (node (lf 11879686315) (lf 8560226109437932765320) (lf 7047258153) (lf 109964048269376)) (node (lf 103366241058964) (lf 132506252353741) (lf 7584211023) (lf 103366241058964)))) (node (node (node (lf 1376393) (lf 855785096552431766) (lf 118761551593620) (lf 1076488969238724782)) (node (lf 12684861589) (lf 35738356244535) (lf 139103322218653) (lf 3162383)) (node (lf 100617059360931) (lf 125908377215173) (lf 7181492323) (lf 109962437656616)) (node (lf 11879702695) (lf 1053962173398212802) (lf 1080992018976014504) (lf 126458065109076))) (node (node (lf 99516339626131) (lf 4362543145) (lf 1777753) (lf 141303419314385)) (node (lf 12819095707) (lf 105015911309487) (lf 6376087639) (lf 3227943)) (node (lf 128104447402149) (lf 127007083520195) (lf 1892455) (lf 125356405981236)) (node (lf 132503030849709) (lf 6375989319) (lf 1639378441399517284) (lf 125359358771296))) (node (node (lf 100066162565266) (lf 34638576050203) (lf 123709622509781) (lf 1925339)) (node (lf 11476967587) (lf 106115691421857) (lf 1008928926708908190) (lf 3178833)) (node (lf 96218878664867) (lf 119310502125765) (lf 1071984270166769830) (lf 138550679928886)) (node (lf 32989107363890) (lf 62128917192783) (lf 139104127590573) (lf 32989107363890))) (node (node (lf 120407194837147) (lf 103916399665325) (lf 1810525) (lf 901182)) (node (lf 1026919682631073957) (lf 9445602264933595545760) (lf 141302345490641) (lf 1523770)) (node (lf 11879686309) (lf 1663051) (lf 62129453998121) (lf 125357211287616)) (node (lf 34638307680279) (lf 1080987069898670284) (lf 61030076833839) (lf 34638307680279)))) (node (node (node (lf 1679533) (lf 3825655861) (lf 52232641372183) (lf 508967238281003056)) (node (lf 2214846487) (lf 4362592287) (lf 9298167940976811278492) (lf 3293455)) (node (lf 819750800968704162) (lf 1026937276696404162) (lf 6980149346) (lf 125355600674856)) (node (lf 12819226795) (lf 15906480331) (lf 495454789460115498) (lf 119861129461846))) (node (node (lf 98966516703378) (lf 101717107974313) (lf 6510288983) (lf 9445818464107210014896)) (node (lf 14966841503) (lf 864796144299262110) (lf 6376054863) (lf 3195179)) (node (lf 97318121808009) (lf 118211393151171) (lf 495453140528414790) (lf 138550545711156)) (node (lf 106114751766697) (lf 14027448523) (lf 132507057873069) (lf 138553498501216))) (node (node (lf 3825475607) (lf 279256166205571098) (lf 123159866687700) (lf 2072701)) (node (lf 99517145063587) (lf 141300197744825) (lf 53332690051153) (lf 3318163)) (node (lf 102816082649251) (lf 114912455614601) (lf 7047274597) (lf 117660227125306)) (node (lf 4026990645) (lf 1513271053890756686) (lf 9298240007368015970476) (lf 4026990645))) (node (node (lf 120407194820755) (lf 106115557138589) (lf 68725987057749) (lf 141304224686273)) (node (lf 56628540153895) (lf 13356277955) (lf 123709890961569) (lf 1753174)) (node (lf 15906218149) (lf 120410416455883) (lf 128108608659625) (lf 138551351017536)) (node (lf 279253966913945622) (lf 6107619411) (lf 7449927727) (lf 279253966913945622)))) (node (node (node (lf 1433759) (lf 3825655849) (lf 423386749323493398) (lf 132507192107217)) (node (lf 4228112407) (lf 4228309039) (lf 53332690034775) (lf 3227927)) (node (lf 1384489) (lf 47834058006599) (lf 130307766132901) (lf 138549740404776)) (node (lf 16040583343) (lf 14832738501) (lf 131407411765419) (lf 128657222615126))) (node (node (lf 3691241495) (lf 101717040857256) (lf 53332287332425) (lf 9445818463007429755056)) (node (lf 1297089473536073758) (lf 35738356260897) (lf 123710025195727) (lf 3211583)) (node (lf 6789194545579406164104) (lf 963883583378350274) (lf 131407277777095) (lf 116560447045686)) (node (lf 864788446912544936) (lf 13893198023) (lf 139104127639757) (lf 138553766936676))) (node (node (lf 5906038806) (lf 68723839311931) (lf 1794139) (lf 8389361724)) (node (lf 125906229436579) (lf 106115557171361) (lf 436900847076180048) (lf 3285391)) (node (lf 1053937981860438178) (lf 114912455598217) (lf 7047274537) (lf 126456320278586)) (node (lf 103915996881045) (lf 132505178595529) (lf 7584211051) (lf 103915996881045))) (node (node (lf 981886983818403986) (lf 139100905971885) (lf 123709890977949) (lf 141304157569216)) (node (lf 1324114369164148775) (lf 112713432342723) (lf 9445746397716005191888) (lf 1884262)) (node (lf 3288719399) (lf 120410416439491) (lf 132506789388489) (lf 125357748158536)) (node (lf 105015777091751) (lf 5906276434) (lf 132507192090799) (lf 105015777091751))))) (node (node (node (node (lf 1597587) (lf 104465954168998) (lf 121510330671253) (lf 1080995317913796814)) (node (lf 10805813397) (lf 9298023808194401632412) (lf 139103322218709) (lf 3252619)) (node (lf 100617059377319) (lf 125908377182403) (lf 9445746396616225063072) (lf 100066832859176)) (node (lf 7449468967) (lf 1053955576194228418) (lf 1080992019110461608) (lf 117661971955796))) (node (node (lf 10403094675) (lf 3825639465) (lf 118761685827734) (lf 132507057856689)) (node (lf 12819112095) (lf 106115691405471) (lf 6510338127) (lf 3178785)) (node (lf 97318121824421) (lf 1468229559387799623) (lf 1062977070777794724) (lf 116560312827956)) (node (lf 1369129474381430824) (lf 5436465223) (lf 68726792478821) (lf 128657491050586))) (node (node (lf 118208171532435) (lf 33539064422427) (lf 6510288969) (lf 2072811)) (node (lf 105563922088092) (lf 292766964886405152) (lf 122610245099679) (lf 3195211)) (node (lf 8560118009301034107016) (lf 57180510822470) (lf 130857454854310) (lf 126456051843126)) (node (lf 3959857203) (lf 16040845519) (lf 139104396091597) (lf 138554169589866))) (node (node (lf 155037179559963) (lf 106115557187757) (lf 14967070875) (lf 1153060608667254972)) (node (lf 810742502202319010) (lf 141300197630113) (lf 123710025212065) (lf 1376296)) (node (lf 11611234469) (lf 8560262138234951729288) (lf 57731139051561) (lf 116561118134336)) (node (lf 846777897163456660) (lf 132506252353737) (lf 7584210991) (lf 846777897163456660)))) (node (node (node (lf 1638537) (lf 104465886920854) (lf 120960574849172) (lf 1974385)) (node (lf 14832345237) (lf 4362592315) (lf 139103053717709) (lf 3211535)) (node (lf 127005338427555) (lf 125908377247941) (lf 1876069) (lf 116559507521576)) (node (lf 12819243183) (lf 14027432139) (lf 1925227) (lf 128657088397396))) (node (node (lf 117108525670547) (lf 532537) (lf 53332287348821) (lf 141303419314353)) (node (lf 14966579355) (lf 105015911309471) (lf 52232909938719) (lf 3260711)) (node (lf 128104984289447) (lf 118211393167559) (lf 61029942616103) (lf 126455917625396)) (node (lf 106114751783081) (lf 7449731143) (lf 132507057873125) (lf 126458870415456))) (node (node (lf 117658348609682) (lf 32439015923739) (lf 119311441764553) (lf 1925307)) (node (lf 11476983971) (lf 141300197744829) (lf 1008928926440472734) (lf 3178845)) (node (lf 129204361732267) (lf 128106595147973) (lf 130857387475110) (lf 105565599039546)) (node (lf 32989107363890) (lf 62128917192777) (lf 9298240007368016167116) (lf 32989107363890))) (node (node (lf 102814874558611) (lf 103916399665309) (lf 53332555817045) (lf 770110)) (node (lf 1368103) (lf 9445602264933595480224) (lf 123710025113761) (lf 1572928)) (node (lf 12685025453) (lf 181425459019851) (lf 7047028777) (lf 126456722931776)) (node (lf 30239992635415) (lf 1080987069898653896) (lf 7449960527) (lf 30239992635415)))) (node (node (node (lf 13691617436) (lf 3825655861) (lf 423386749323591750) (lf 508967238012370992)) (node (lf 4228128799) (lf 4228341815) (lf 9298154428528259072156) (lf 3326223)) (node (lf 1035923583082487970) (lf 1026937276964839618) (lf 7248584802) (lf 126455112319016)) (node (lf 16040452267) (lf 14027432133) (lf 16040960235) (lf 123159664394326))) (node (node (lf 116558702747794) (lf 106115288719529) (lf 5973401673) (lf 8892402629997261095088)) (node (lf 8191210140627843104918) (lf 860289795624386718) (lf 6376054815) (lf 3260715)) (node (lf 128104984289445) (lf 127007486173379) (lf 495453140528414758) (lf 102266795671606)) (node (lf 132503030833321) (lf 14027448519) (lf 139104127639781) (lf 126459138850916))) (node (node (lf 5972959255) (lf 855787295844155546) (lf 119311374647496) (lf 68726792364093)) (node (lf 125905424130211) (lf 106115691323553) (lf 53332690051105) (lf 3342687)) (node (lf 129204361715875) (lf 119310502125705) (lf 7584161895) (lf 119859250413626)) (node (lf 103916265447589) (lf 114912858317001) (lf 9298226494919463764140) (lf 103916265447589))) (node (node (lf 837756402579759250) (lf 139101174472885) (lf 1567305453124927572) (lf 141304224555201)) (node (lf 56628540203047) (lf 13624713411) (lf 141302345474257) (lf 1785946)) (node (lf 15906349229) (lf 129206509478091) (lf 132506789404873) (lf 116561655005256)) (node (lf 252231819058266134) (lf 1744981) (lf 110620845065368920025317422) (lf 252231819058266134)))) (node (node (node (lf 1695903) (lf 466999) (lf 119311441649815) (lf 132507192107185)) (node (lf 6375596055) (lf 4228309023) (lf 53332690034767) (lf 3277079)) (node (lf 57727649128487) (lf 56630151028807) (lf 128108474179749) (lf 100067638165556)) (node (lf 8781505959783715651750) (lf 15906480325) (lf 1071986469458493610) (lf 131955757547606))) (node (node (lf 5838725143) (lf 105565532897448) (lf 6510288981) (lf 811091)) (node (lf 106113677910173) (lf 35738356162593) (lf 123710025195679) (lf 3244351)) (node (lf 8560118009301034123428) (lf 1035941177416278210) (lf 131407277777063) (lf 117659958689846)) (node (lf 1080961229026328744) (lf 14966972619) (lf 139104127639725) (lf 128658296356966))) (node (node (lf 48382269980694) (lf 68723570860085) (lf 52233044189259) (lf 17249050861)) (node (lf 99517413531813) (lf 141300197728441) (lf 436900847076180000) (lf 3309935)) (node (lf 1053944579064430763) (lf 128107668906181) (lf 57731273269289) (lf 128655343566906)) (node (lf 103366442524836) (lf 132506252353743) (lf 62129856929871) (lf 103366442524836))) (node (node (lf 10805813403) (lf 139100905971869) (lf 121510733455565) (lf 141304157438144)) (node (lf 1324114369164197927) (lf 117111478853827) (lf 8302034753247350751392) (lf 1917034)) (node (lf 4228259887) (lf 129206509461699) (lf 132506789388457) (lf 126457259802696)) (node (lf 105015777091735) (lf 6174736469) (lf 132507192058063) (lf 105015777091735))))) (node (node (node (node (lf 1597603) (lf 104465954168982) (lf 120960776315076) (lf 1080995317913796782)) (node (lf 12684894365) (lf 9298010295745849426076) (lf 123709890928797) (lf 3285391)) (node (lf 127005338443943) (lf 117111747322053) (lf 6913040483) (lf 102265856147496)) (node (lf 7449600047) (lf 1053962173398221003) (lf 1049465172316979368) (lf 123159530176596))) (node (node (lf 10403111059) (lf 466997) (lf 999917878962077846) (lf 141303419347153)) (node (lf 14966595743) (lf 106115691372719) (lf 6510338079) (lf 3162407)) (node (lf 101716168335525) (lf 113812943986883) (lf 127558718357668) (lf 117659824472116)) (node (lf 1369155862660497448) (lf 6376005711) (lf 68727060930661) (lf 131956025983066))) (node (node (lf 118209782145171) (lf 34638576115755) (lf 794713) (lf 2072795)) (node (lf 123156108132508) (lf 106115691421881) (lf 1008928926708973774) (lf 3260747)) (node (lf 163831125229611) (lf 57180510879817) (lf 1071984270166769830) (lf 128655075131446)) (node (lf 3959873587) (lf 8781650092566125297862) (lf 139104396091565) (lf 138554572243056))) (node (node (lf 87421711769747) (lf 106115557187741) (lf 14698504347) (lf 7449862207)) (node (lf 1026915284316102818) (lf 7121298999747529801888) (lf 141302345490649) (lf 1474612)) (node (lf 12684992683) (lf 8560262142083443769480) (lf 7584161865) (lf 117660629778496)) (node (lf 1499191) (lf 1008921229322191048) (lf 7449960551) (lf 1499191)))) (node (node (node (lf 1417373) (lf 1515577) (lf 1761367) (lf 62129856946281)) (node (lf 14832607389) (lf 4362592311) (lf 139103053717661) (lf 3244303)) (node (lf 127005875298467) (lf 954875284611965122) (lf 59380608049250) (lf 117659019165736)) (node (lf 16040468655) (lf 13758980293) (lf 61030211084331) (lf 131955623329876))) (node (node (lf 117110136283283) (lf 466985) (lf 48934106603593) (lf 132506789224625)) (node (lf 12819095703) (lf 864796144299327662) (lf 6376087631) (lf 3309863)) (node (lf 128105521160359) (lf 127007486189767) (lf 56631493189671) (lf 128654940913716)) (node (lf 132503030849705) (lf 7449862223) (lf 139104396091627) (lf 128657893703776))) (node (node (lf 117659959222418) (lf 279256166205636650) (lf 123709622509769) (lf 1794235)) (node (lf 93469629776035) (lf 106115691389105) (lf 1004422578034032798) (lf 3162463)) (node (lf 102815948431523) (lf 110514274869385) (lf 1908841) (lf 109963645616186)) (node (lf 3758530610) (lf 1513262256791076936) (lf 9298240007368016167084) (lf 3758530610))) (node (node (lf 120407060603027) (lf 139100906021045) (lf 68725987057755) (lf 7382745150)) (node (lf 30239724216359) (lf 9445602264933327044768) (lf 123709890961617) (lf 1638472)) (node (lf 15906250925) (lf 181426532859979) (lf 132506789404901) (lf 128655746220096)) (node (lf 34638307581975) (lf 5839167571) (lf 7449960495) (lf 34638307581975)))) (node (node (node (lf 647215) (lf 4362543159) (lf 423386749323591702) (lf 508966138500743216)) (node (lf 6375612447) (lf 4228341807) (lf 9298167940976408625308) (lf 3162391)) (node (lf 1035927981531660455) (lf 1026937276964864197) (lf 7248609381) (lf 128654135607336)) (node (lf 12819226791) (lf 14832771277) (lf 131407546245323) (lf 125358687682646))) (node (node (lf 116560313417877) (lf 106115288703145) (lf 5973401673) (lf 9445818464107209818288)) (node (lf 1318945) (lf 1581121) (lf 105784551419033653416149022) (lf 3178801)) (node (lf 128105521160357) (lf 127008023044291) (lf 468430992672604198) (lf 105565330604086)) (node (lf 132504104607917) (lf 14966989007) (lf 130307900350669) (lf 128658162139236))) (node (node (lf 5973155863) (lf 1548349) (lf 123159866687688) (lf 8389492828)) (node (lf 99517413499043) (lf 141300197744801) (lf 53332690018385) (lf 3178861)) (node (lf 129205167022243) (lf 119311039013061) (lf 62129454243913) (lf 123157785346106)) (node (lf 103916265447573) (lf 132505178595533) (lf 1957999) (lf 103916265447573))) (node (node (lf 981871590655615122) (lf 139101174472877) (lf 123709890978005) (lf 141303419248833)) (node (lf 1324087980348211239) (lf 13624729795) (lf 123709890896033) (lf 1835104)) (node (lf 8707709976289488486564) (lf 120410282221763) (lf 132506789404841) (lf 117661166649416)) (node (lf 279253966913847318) (lf 50583441154130) (lf 132507192090855) (lf 279253966913847318)))) (node (node (node (lf 1695919) (lf 4362543157) (lf 122609976533143) (lf 141303419363505)) (node (lf 6375858207) (lf 96111964126363120197550110) (lf 6510338139) (lf 3162395)) (node (lf 30789547139110) (lf 56630687899719) (lf 130307497435301) (lf 102266661453876)) (node (lf 1450033) (lf 15906611405) (lf 1941613) (lf 138552827412566))) (node (node (lf 5838921751) (lf 105565532881064) (lf 6510288981) (lf 811059)) (node (lf 123705863954589) (lf 35738221944865) (lf 123710025162959) (lf 3277119)) (node (lf 8560081976655523119240) (lf 1646665) (lf 128108608413863) (lf 119858981978166)) (node (lf 1080969475564880044) (lf 16040714443) (lf 139104396091621) (lf 131956831289446))) (node (node (lf 5906038816) (lf 68723839311925) (lf 51133398212635) (lf 17249050845)) (node (lf 125905692598437) (lf 106115557105825) (lf 436900846807679008) (lf 3252619)) (node (lf 1053944578930204834) (lf 8560262142083443769540) (lf 7584161893) (lf 131953878499386)) (node (lf 103366442524820) (lf 123709085556937) (lf 7584211047) (lf 103366442524820))) (node (node (lf 10537361557) (lf 7084401006900703232156) (lf 139103053766869) (lf 141303352131776)) (node (lf 96218610196643) (lf 125907571876035) (lf 9445746397716005191840) (lf 1966192)) (node (lf 7449485359) (lf 129207314800843) (lf 128108474212521) (lf 128656283091016)) (node (lf 101717107859607) (lf 121510599237829) (lf 132507192058031) (lf 101717107859607))))) (node (node (node (node (lf 13020446866) (lf 101167352037526) (lf 120960776315028) (lf 1080995317913600174)) (node (lf 14832378013) (lf 1564735) (lf 139103322218701) (lf 3350935)) (node (lf 127005875314855) (lf 125907840344261) (lf 7181475939) (lf 105564391079976)) (node (lf 11879702699) (lf 1053962173263995074) (lf 1080992019110232232) (lf 125358553464916))) (node (node (lf 84672462880915) (lf 4362543145) (lf 122060220711062) (lf 132507057660081)) (node (lf 10671579287) (lf 106115691372703) (lf 52232909938767) (lf 3211559)) (node (lf 92919941079177) (lf 118210990497987) (lf 129757741613220) (lf 123157382692916)) (node (lf 1369155863667154990) (lf 7449747535) (lf 1639371844329750628) (lf 138553095848026))) (node (node (lf 118209782210711) (lf 34638576115739) (lf 729161) (lf 2072763)) (node (lf 11208532131) (lf 106115691421873) (lf 1008928926708973726) (lf 3342667)) (node (lf 163834346455083) (lf 114912455614661) (lf 127558852591782) (lf 131953610063926)) (node (lf 32989107363890) (lf 1712209) (lf 139104127590605) (lf 32989107363890))) (node (node (lf 102815008792731) (lf 139101174472891) (lf 999920078253801626) (lf 901214)) (node (lf 1026919682631049378) (lf 9445602264933595545776) (lf 123710025179297) (lf 1490998)) (node (lf 15906218155) (lf 8560262142083443753096) (lf 7584161833) (lf 123158187999296)) (node (lf 34638441930775) (lf 1080978823360118984) (lf 61030076833871) (lf 34638441930775)))) (node (node (node (lf 1679517) (lf 35737953558581) (lf 52232641470487) (lf 508967238281003088)) (node (lf 8117414157133615939732) (lf 4362592303) (lf 8265136760400524181660) (lf 3260687)) (node (lf 127005875364007) (lf 1026932878649893058) (lf 59380608049250) (lf 123156577386536)) (node (lf 11745452199) (lf 14832738507) (lf 495455339820105802) (lf 138552693194836))) (node (node (lf 117110136348821) (lf 106115288719541) (lf 5973401685) (lf 9445818464107210014928)) (node (lf 14966579351) (lf 864796144299327646) (lf 6376087583) (lf 3162411)) (node (lf 101716705222821) (lf 127008023060679) (lf 61029808136231) (lf 131953475846196)) (node (lf 132504104607919) (lf 4058707078566841499718) (lf 132507057873101) (lf 131956428636256))) (node (node (lf 117659959279767) (lf 279256166205636634) (lf 123709622493385) (lf 138554170359994)) (node (lf 95119098552483) (lf 106115691389089) (lf 1843297) (lf 3277151)) (node (lf 129204227498147) (lf 119311039013063) (lf 62129454243941) (lf 116560715481146)) (node (lf 4026966066) (lf 1513271052884099144) (lf 8855504637150434525356) (lf 4026966066))) (node (node (lf 102815008776339) (lf 106115557138605) (lf 68725718605909) (lf 141304224686305)) (node (lf 56628003282983) (lf 9445602263833815416992) (lf 141302345474265) (lf 1736788)) (node (lf 12684992677) (lf 113813212455107) (lf 128108608659657) (lf 131954281152576)) (node (lf 279253966913945638) (lf 6107603027) (lf 7449927759) (lf 279253966913945638)))) (node (node (node (lf 148439304618014) (lf 4362543159) (lf 396364601467912214) (lf 141303419363565)) (node (lf 2080595991) (lf 4228341791) (lf 1826911) (lf 3211543)) (node (lf 1035927981531652258) (lf 1630279) (lf 130307766132933) (lf 131952670539816)) (node (lf 16040452263) (lf 15906513101) (lf 15906726059) (lf 126458199326806))) (node (node (lf 1237015) (lf 105565532897460) (lf 729175) (lf 9445818464106941382832)) (node (lf 6510092321) (lf 35738356260913) (lf 123710025195735) (lf 3178813)) (node (lf 128105521225897) (lf 127008023109831) (lf 495453140528185382) (lf 109963377180726)) (node (lf 132504104607913) (lf 16040730831) (lf 130307900350637) (lf 131956697071716))) (node (node (lf 48382269980694) (lf 35738222026805) (lf 123159866671304) (lf 8389492796)) (node (lf 125905692565667) (lf 106115557171377) (lf 53332689952801) (lf 3342701)) (node (lf 837765199746654370) (lf 128107132035269) (lf 7047274569) (lf 125356808634426)) (node (lf 101716973625493) (lf 123709085573321) (lf 62129856929895) (lf 101716973625493))) (node (node (lf 981886983952629915) (lf 139101174472861) (lf 123709890977997) (lf 141304157569248)) (node (lf 1324114368627277863) (lf 111063963566275) (lf 141302345441489) (lf 1867876)) (node (lf 1433647) (lf 129206375243971) (lf 128108608430249) (lf 123158724870216)) (node (lf 279253416822489110) (lf 50583441154130) (lf 132507192090831) (lf 279253416822489110)))) (node (node (node (lf 13825851550) (lf 4362543157) (lf 122060287959238) (lf 132507191877809)) (node (lf 10805829787) (lf 106115691405495) (lf 53332690001999) (lf 3195163)) (node (lf 57178363076646) (lf 56630687948871) (lf 129757943210180) (lf 105565196386356)) (node (lf 62125695688745) (lf 8707854109071898132676) (lf 62129722712165) (lf 123159932829786))) (node (node (lf 1252047979033116695) (lf 1531963) (lf 5973385289) (lf 679987)) (node (lf 123708011454623) (lf 292768064666533936) (lf 123710025162911) (lf 3162439)) (node (lf 8560118005452542083208) (lf 468422745127460934) (lf 131407143297191) (lf 123157516910646)) (node (lf 1080969475564880040) (lf 14966972615) (lf 132507057823949) (lf 138553901154406))) (node (node (lf 1269787) (lf 1423205656265465908) (lf 14967087323) (lf 17249050813)) (node (lf 125906229469349) (lf 141300197728417) (lf 123710025212113) (lf 3187075)) (node (lf 1053944579064422562) (lf 7969930299079227113608) (lf 7047258185) (lf 138550948364346)) (node (lf 101167217803412) (lf 132505178579145) (lf 62129856897103) (lf 101167217803412))) (node (node (lf 12684861595) (lf 9298023808194401697964) (lf 121510733455517) (lf 3187075)) (node (lf 100616656707747) (lf 117111747289283) (lf 9445746397716005126304) (lf 2064508)) (node (lf 3154468903) (lf 129207314768067) (lf 132506789159081) (lf 131954818023496)) (node (lf 105015642742935) (lf 121510599237781) (lf 131407411994831) (lf 105015642742935))))))
set_option maxRecDepth 524288 in
private def p2437828 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19a21e6c1cd0dc90ebe13a801281e7005437180eb00a2025c01b80f30dce00fc34b86810d3e0184121c0fb03d71b940a2c1c3039903ee118820681e700540298051012e00dc0f581ed0dc61bc407d83af01d6126437c80f3028a1bb412188070fad090e34f824300c10af6181840484870d0c29787dc828b1bc424c86f909361bdc05b86e3067a073437280df028a1ac400b86890d1619fc34086c90daa1a7c1e68061049a0af412c86ff0486184c30a85d70b511ac62f7866884871bf40a3c5bd0a41051637884990df20cf40a280170d161a3434086830d621b040a38321034314242f28530828b051412184990df2068433f86b50d66069415f46b3893205fc37c46af8612120c20243af81d60ebc37c849b0dee15ec354c6fd02ff177433440fb8dd61bc437180eb01f61ba4030869f0d021a2c0bf84990df2126c37b81cd0dca097e11a8261094d05fe075817f075e005c07986f881f71bac37886e301d603ec12f84990df209340e682550dca08d4350c49b0a5b1bdc253c0df03b5126640586ed06860c5c2a3425f8dc603ac0bf83af0df203cc00b86890d1619fc34086a30d6e1a7c05c8063049a073412f846d0caa12643768343068a14b41e585110dfa15ec37b44998afe15f437e85a50ded0ebe2b8880b0aea1bdc37686fd0a2218ec1fc8343068a1bbc18b83cb101e108a0bfc499094e1be207dc6eb0de21b8c075817f0486071c3728235075e03ec00b86890d161a3433f86810d061a8c35886a90d8202e40a380f70a12144437b80df0d4204ec09f81b700161bf419e85d7064214c2350c57d0af61bb437e83cb0bae184a2efc0df0612149207dc17f0bbe068433f86a3017203ec03186a10d0a1acc0a385090bce14c41d4866c81f703ec37d86430dfe1a9623686588bbf03ac24c86f88bb70c6c29844a7900e1bb42be849f8dee126e282851083431a7435781a100c512664058808875f05fc0d186b50cfe1a2434e86a50d5e005c03180f70343051c07dc5e70a1214c418b831b0dda2044076c7f70ddd0056029809701da068401e854d01d6156437c85430baa005407d81810cd103ee00b80fb0d1a0db636e86a8802b156437c80eb002a12c407d86a70d021a7c03183f1102d068607680eb0de215642ed86f88237068410540ed80a20484076803d00a6025c0bc811b0dd2018434f86810d161a9c00b80fb10320c7e32686f283430aac154801e823705e4076803d023604640048053012e0c7c00b86890d161a3433f86810d061a8c364869f0d52018c07d83f106da0aec15e80b70342093437a86fd07a218f41a283f90a221bb437786f707c6113c410436d87e202e424c84130a5e199a18fc097075e0db415d82bd049a18f431f831e86db05e404b881900c61a7434f86a10cfe1a0434286a30d6a1a5c35386c50172069c40285df06da127a1d7c17901f61a9c340869f00c60fc425383ab88260eac33340ed8236014c0288097006e03b401f86950d2e1a6434d867f0d021a0c342869f0d1a1aac03083af00c5117637683c9865e20421d7c6f1101a03bc00b81210d6a1a8c40386ed075e0aec41143af8172069c24d85df0792136422e846b075e1bbc18b88109047046400482bd016e068412686f50dfa18f431f844d07c614441fc86f70dde20862bc881f86120d9a406c0fb02f20482076c037012e014c07580ed01e21be4378880b0dda201c00b868d0d061b04191834290170cbc40886ef07f218ec288880c8237046c405855900a2048218fc31f08260eb4298480b8236025c0bf80eb00a6014437c880b01f61a9c35486ab0d021a0c342869f0d1a1a6c0318017007e129c1f88121102f15342a383170825202e37c80eb00a200f437881210bb715342b586ed04970cbc2a342498dba1b0208dc09702fe0514125824900a6176c031811b10161bc41f888171032005c34586810d62051c40ec5090c81206e2f2866890330fc4253831f0825205e0bf80fb0d521a0c3468017094e19aa405c17f081a00fc34b86990d361a0434186850d621a343558147002e03ec2f386688237025c0bf81450bb6018c08d824900a600dc01e80f10de21be440580170d1a1a0c360832306861bb41978811102b1bbc409c3ef07f120462258422901700f4078811b00a600dc405480f88921bd2406c6f70ade151a405c6f10df2201c376832f0cd6125c24d8425089a1bd22edc11b02fe1a7434f86a10cfe1a04342868b0d2e1a9c3598017028e201408d80eb00a600f407886f10df2176c404c8070dd9176e35a832f0bb606843ee86fd0baa15cc2a445db834e176c3ee480786860e8c1a24805807e03ec18f85090bce14c20a2c061028a1a8436c86b29007070c12d81c89003141428747ff861610043fec1e10ff709c43fcc26f00251fde1f786408feb1494290839b0b82004a3f9c5250a420e6c18647f187821fb23f7c5fb003d1fb60cc801e8fd7175c3d547e98b3e14323f3c03d03e11f9607881ee8fc7175c29947e18aba143a3efc31d0a6116ee2dd85b900251f7614986688fb7097432b47d9865e107a3ebc6810fab1a2c00b47d3820e151a24fc31f093e0f241d747d181be14923e7c73504521c0a3e6c7890aa61e323e5c7cb0f26110c3ba47cb886210cc3bb47c98f921ecc2a987b68f9315442ae87bc8f8f1f1c3c184310f091f1e21d842f0f25) (q (ReplayFast.packedGroup 6 0x19a43338299002e1aac1d483a5089a018a41cc21b00aa017405a8651006e133c33b84d70cd6199c14381ed05261754374826110761b8c36e811f10721be42a68540907708d40db82e490731b7408f86f90ad60cbc37644d7892e135c26983fb0dde1084213844b062e018a417c03900aa00dc414c21b0de2017405b86f51052112437783f9102618fc41748378aca0d0a417c28d0cd219ac0f783ad096a060c349c6d30d0f005c34386929053086c02e86f1051a02dc37a882d04021bba35dc25b049d1ade1e584dc84870bc419d417788e20fea02ac4370de201542148441088a111c37786f50dda1adc375882f02ee090a29ac5bf002505de01b86f1084220441df84bf003e05dc19786f9092e0c5c04c82870dd620a437e83e30a6a1b9c01f86b10d321b9434186bb028a0a7229ac1af03da199c2ea86370a9a15e429a85050ded20be01b84450dea111c37684410dde10a433a86fd10532044417832f0bba1be235bc0370de2111c37684410dde10a40e386f1006e0264146828f007e1a64341881108421a341978497002e1be4340c5ef0ccd018608786b7003d005600a803700c200f4373843710520a1c340805c906b167432b48338612147a414c05d045a089437186e501f6041c41486f89063170c31c48298cd219ac2f284a90df6209e32486f28d8b15342ab85530aa2090437686fd0dee09bc13882c707b2004c34fc5bf0c711a5e2e188288a5b03ec08386f90cd219ac2ee84a10dfa19d437a41e7853e081204bc1070a85018e1a086ec80c3018404b81e703ca00fc34c86830d1a005401b852d050e018c340c20d0409185619785408a5b0174116822504561b8c37286eb01f6041c08186b10df20a9c00f83a1002e091e2f8866884831544296411b820e03ea030c09703ce079401f86970d021a7c03086990d061a343788037085201542208445088e1bbc37a86ed10220cbc21083bf0df212fc00f8177002e17bc30a8287048e090436282050dd608bc08d461588521854210468b832a007a0f5c5e10bc6005a0f4c3170a61079e3788015012e00dc37381eb0dd6209c0f381e90d1601721d3c3a70ccd1a2e143805f0882111422386ef0dea1bb414c82930dd2018434f86810d16005c1d084291022108419384bf003e0f34130825302a2001c0168026905f2014210482d90261bcc415c4b7084120a62e28012904f0054121821b00b9090e01b824283d700dc0f586c504861bc2412c3050809208e0e281ee848710a40e341eb8dce0854031c01500b9014633583ad0cd1005604b803700a2090c01e8015016a018c37a81eb102f0a1c403c4a10cd51ae618182bb86de0bda0f5c6e70dd61bd40f582bb00c21a7c34086b9094219ac333818505390aee40b86fe83d707ac15d86e5039a070c34ec6470dd107ae33886fd094219ac33381850bc2005c34586b1100d018e05a84cf01721a8c33f869d00c2018c0f584a910330a1c33541eb8dce07ac40c86fe9043178433348198dd6205e35888030dc91b06254866a83d71bac373867303d60aee139822f05d1014e0db82ec802b090c01e86e7002a014401b805305760ae4360411d823a1b8a360c28703a2047436086e4901f09740e8480d8afa1482405c5530d97142429944738616004a207c3ed07f1014e12180b700a6025c335840f09520fe437980630d3a19fc32686450d961ba437f84731013096432c46c18d821b8a3ebc2ff080917262e480128dab03240ac46c5812e0a2c1468061007e1a7c37086968487090c14386f1002a014404b80370fae1be436286eb0daa1b9c01f86b10d2e201e37286810d3e018412381cc8dab0a1c05a809700be00dc0f486d50dc6047c2a685670ad61bf4376832f0a8217542fe85fb003e02cc402c4970ccd1b1600a8051006e1b123ebc287002a014401b86c50dd61b7437187d70dce08cc10247d780a2005436e86e3006e025c36281e90da91b762ac811e8dab0f343758287016a08d436a84cf05261ba413082e905ca191c0db86768dab02e4351867f0d3a0a4c03046c5850e0aec15c81d1023a1b94371828d0dce1b0611882048d6f12fc210469b83820732121c6f1002a014c0288097006e1a6c373803f0d2e1a6434086830d3e1a34030849904861be2359c49d0cd5080605b82010de91aae24b84208487090c35586e28d6308bc10246ab823e15342b586ed065e1ac42a04243820e090a34dc69b0dc6047c2a685590ad61be4376832f0a5e1502353c4c3084d12663358669075a126234dc1ef0c7a18fc0e081c50dca1ba434d86f90d0a1bac11a82610d66076c0ee80df01a200b437b80070a220cd42af88110dd91a6e34286eb046a098429685510a211a1605b86f507f216a637782018892071e21080f9892e19aa079c1b705dd00560288097006e0054079803d038e03e208dc1c90dc903e601b8097002a03cc01e86e70dc603e407580fb0dca070c374806102361a7c1d086810d16005c0c1866881f3014400a80f3007a1b9c37180eb006e03e20e3c6e70dc603ac143818101ea1a9c340869f00c2091c12081c70dca08c410044998be2005a07cc1cd01f61b92079c015012e03cc2d4803f0d361a1435580f501f2060424c45a981e607b42d446b387f21bba2d4c4990b511ac62ea84270c2b125c33645a98df2153407585430a5f175433444998a56) (ReplayFast.packedGroup 6 0x722344c689002d244e0b3815891370c7444d4911830a060c0f7490f89520fc420942118b42195a0f9c1c1007a08440f9490d893a21c2485c0c105d524262ea83170a81241e05280c4920b12744534903872e0d7a480c46d113d23fe04f807b018923f621b878291f7095432b48f9897a107a47bc331083d23d6236865486f70dec17b48f38c961e2a478c67507c618da2e6c3070a3d14d62e085348b97172c00885cc8dbf068c00b86890d691afe36f86be91df041c10148ed838a0a4c12748eb8fba19a4474c28b0e69239e086820a8b9f003c00685ce855f0cb42a342ad855e00641564419807a1062472c4b30cd510d601e8435082d238e19c83b3078218ca470c2ab0fe1237e246848b0025237624384890025224624e889091b7003c008827c8aab0f2c2eb85550b42183a46cc1df03b6022401948d78eb609643b648d5872e0f92469c1c5051207ba468c0d30a4110e621c8872919f070c0e08732919b141428387ba8d131b7c34448cb85e60e0a464c317006e105a463c5a30ca9231622587d8918714242f2888c83d307a420f48c18202150a45fc25d0cb122f619a841e91770c741e5833e917315e441948b7893a199a45ac0df0ae21492459c28b0cd1224e4498526916315e431c48af8a0e143a346c68d002d22b62b6851e91570fc420a48a98baa18d2453c5e50ccd2296149866a914707740f080df047522862ce8654913f169432a489d8bae226e284853091330f2c22184d8912f00b40f048958476077a449c0df0b0d0ae615c84da91231114443488f8bba199a446c0f10a65222e22083f691130fb44244887816e136a442c42f11070fb420a4881807a105243fc5d50c6521f62af851090f70fb41fb4879838a0fb43204877821a152a43ac10d0a8d21ce1f783f690e31764333486f85161aca436c4a10ccd21ae11782ee90c700f4431486988e21952433c66f0cc5219629d820a90c70a240f847e18a0e167c3f0486187961764307459186d6164242fc5e508b921762f2853290b7087c42cc1c310af095c0e448558aee1502429c1070415214612a8658909f096c32c484d8abe1432425c28704aa0baa424c31d08251b6e2d086548be7005c2f986910da21b6a140c2f3071a0c4a13fc281001a09fa423c1cd039e083412a82ee8d3f0f8434f48458466210e0838140875f09dc1d74841872e0e4c28f483f8bfa042c2a1483d8466080a41cc0c1091213f22adc3370ab520de1ce80130912174a417c06908cd20b61cc830c903f0cd440f8541084e17f42fd8829808e007a40fc005066a15043f7c5470bfa044236ec5fd0c6d0d3e210834f084d1b3605080ad05d51b1613981dc8d470cb42a046a1897a13e234ec5fd0fdd1a6634d86e68d2b06dc1734685881e1bba341c107040d19fe19985a98a5e152a2adc5fb0a8115262ea86668a5b03ac2a5440f885e103a272c10d040d135e07581ee893f0a4c403449b8df6168c37b4499862e03ac2a4445d851a19a21d3c30908110d06146866a81f703c42ad811e807f127c37c4015806e00fc01e86e7002a08b4112822b0dc61b94375820d01f61ac40818107050e0a9c00f86f90a5a0d0205cc017053a1a3c36c86bc80ab0f1c27f4015807e00f4373803b00aa00dc00a80b883db051437440b98dd6103c02e86ef01721b940a286e903ce0a7c119820b0dc603ac08f86dd0a9a15842b586f90dee1bb40868309023b149428f817101c502e637586b1045e0a1c103866b0cd2201c07584b101721a8c33f868903da005c37c817d020e047204dc4a901230a2c33540638a12154c3ef4015802a07440a2825d0dd2191c37f401580aa00fc02e80b70dea103c377803d0dce005401b86e500c60a1c335866909521bcc322864d0c921bfc37486fb04b2195c2c6825080c70814105823101d61b8c004811f0ace15ac2b0854d0dfa1bb437b844f07c6207a01fc03700aa1bc401f80610dce018c3758225028a0734374863f03ce0a7c1fc823304161bbc37180eb0122047a031c22503a2073402e82b90c7e1a12030c2250d3500fe03186e700c21bac01b86e50d620a9c152801f045e081c143803f045a1b8c08386f901360d063628669093617742f286f70dfa1bec120c0df0af616ac290409b85960904350403f80c61b9c03086eb006e1b9437886b1050e0154335805d0136135c01f80b90d2a1b7c35140918ab215ac22e4061868208ac37280630dce1bc402a803700ba02d404880b7007e1bd434c86830d1a07b437c80610dde0fec416881308d2113437986ed096e1a721a0c22b0dca018c37386f100aa00dc02e8091016e00fc37a86950d3219fc34186c90d1a07b437c80610dde20b422684e50dda109c18b8341040220dc1e84201874a0e9a030c0b70dea080422482870842082c25e806083db1264143820b040a03ac11886dd0dc5014e11a805280c71b9403181ec81e708d407941ed843601543788037007220a4375805d016a07b4334866b075a135c37a80b90d4619fc36684b5102616a20f6c28703da0a4c374826105d60ba40ce823502391a7621384ff062e0f1c1a040638de2015401b882f0dd6018c37f86730dea086c34e445d88ba1be234ec05d09ae19ac149869c906f0c5c19788370dd907ae13081da80c71b9410d805500ba1bac01c803710721bd405c86750d461bf433f868903d6))) (q (q (ReplayFast.packedGroup 6 0x6c3034abf873a02340094abd88ce193404f807b00e52aee2b9832f089a150420f85fd14012ae6331840b0a3a078255bc3e3089e13e255ac317063a1cec559c449083d2ac62ba8aaf820a150a556c0af00912aae33881b70c712aa623a8a3e954f1964269c4d305812a961f186750a052a8e2a18541065204340034aa1815a0122296c2930fba07bc2ea852c953f070410781ee953b175c3964a9b8f2e27443a84a9986b620b254bc39b061d2a561c68380837b05ac0de49cb8456272a549c07f00e52a460af8174951f058c0ab4a8584e60b3c5424a8d81060baa545c64705652a2604380c4950f12744524a858106077201dc03b09661052541c233053e23ba540c1c312d90f461a283d1068529fe254887094fb186427f4a7b8aea025a2b1c56314e129e601b820a94ef12bc3354a75808e082a19fc33f083d29ce17482e50c5619da536c3f114d929c60e6863d0a2129be1e3819d0c6529b6254841494d70f6c3174a69806e0a1c1024a6788e221ea532c4710cb1025608388ef14ca04e2049c093012a19aa532c18b0379298e0ca811294c3065c0894835906a149a52fc0eb041529762ec861094b711a432a4a59817e13ea52bc23103bd29560c08179057d0f461d183d094a70cec2124a5188de1962527c3ef149b11bc1fb44b1893a0d02209c3a90a6103de1b680f6863312c418c84129497125c1e384f8853717ac3444039853600e40f846958ce21a52162c1df058a0782524c3f11279291e1f7888a948b12c4410491184b6195a14cc299122219a2521c5610a1d27861b189e106cd29060b881da947f112420345b78b6e16d40094a3d801e00342e94435863a10d251dc27904f6004a51cc0df0a41029605280c2946f037c2db85b503b6077c51ac0890025153e2a78505146716942864a31814e01223fcc9670ff11f8e28487e2945f146428d839e945b0c144f44a2b895a1a02514c5f50a851a861ed86a0944f0c2c4564a25895a199a511c1b511b928862b088ae943f0f842814a1d836a0baa50dc021006128662238344942f0f0c3044a158a9218d2509c1b50c6928462ae8710941f05ac0dd4a0d84b6073e0e181ce849b09342c6866893c710bc4f14a0b87620f9a504c34b05e20c3a503c6930969281627e8503076a0f9a501c66710e217743dd4a01897e27fe25e801e93fb0a544fdc5e30cd117262e385c893f3020c28149f7889e27d624184068d5f113c35747d9889a1f624f9c5310c76104a4e6c227139927c620289ef85e60e3418749ed8516272a4f5c30913d3112c20249e78896101a4f2c2430811278e1f6841293c30ecc1f449df87720e0a4eec3090af2276e2d5851e828f15b40a349d98156009a4ebc10f0a952756084820293a701f40118030828b08940a249d181e2208a30ac56f0c29273e14b82950fa925e60e28978939b0a2c12c89cb816e0b0202dc0990126016a030c0610dcd27260da863880b3005402c49c78612148a4e2c30908090eae25883aa938711c442749ab894626aa4e0c5070e5926fe39685d90e5d0cfe18b833e937b15cc30a49bb865e152a4dcc5e50f5926de3d785d90f5926d606581568d5700dc35549b384ae0872441c4a1110526c64d784270982007a4d7c337003d26b631d85109357080426c49a98bba1daa4d3c7b70bb21ed24d2c76d0bb21dba4d1c5070f31268605282ea933f16ac4cd499d8b6e149a4cdc56d0a4126662ea8804932f17b43344995865e15cc4c9c5f50a8126462ec87dc931f1eac2ee87ae931b17743ee443d88d60fbc21e83f6931726243724223844607324c4c9730dc5261e2b58778930b141c28841e98bca14240f44983914e1eaa4c0c8c5079218541e180af099125fe0da88df0cc5072e0e5897d84aa198a484c9090ccd25ee14987e492f30a4c0f8497787820ce24bac30305ed25ce111814492e30ecc1f2496f83860fc4320496d8a0e19024b5c28b100d21ce0e186408f3f11ac43942298f3e08a410f87008f3f1c1c111871e8427084c10c82230e35084e38082130e051e463c8879f09521e4a3c8c49d09421e424b4c415007a1d121aac35506b618ca4b3c02f04e207724b2c21b045a1c0a4b1c7450b461d02090c22d0241258629a80130616149a4afc193032e03324aec10b0a95254e2b9854090bb142442e48e991d2254a4adc28b05261cd2474c66b114a23a24acc8a50e8e21c43a249578bae163a4aac8cd0b4614324a9c74b06821cca4a4c9490f82168c3db44c78032132a262c4c7003613124a8c0af0095253e22384450eed2536182835e92970bec1af47eb8fd61eb24a4c5a10b4a1ed2401c8030e35251e01e873c928b111421b87929287102404584049283011410246d980021b62370c00f00e51b0e06486c28db300b4368c1df03ba05bc07246c382c6038a00bc6d1002d1a3e36c868e8d231b8436140178d22005a347c68f002d24fe28387f680c7175c03142af8ade0aba41cc6731071232e1c688ca927b10dc440421d816e0874160493b8bb219a249cc3370a9524de22984f8926b0c74487493387860ed431b49318c620edc31c44d78baa135c2a1492f850e19a2496c84107c924ae22b84209253049c1b049278952199a492c2e9124702fc00f492187ca0ecc2a0491f8382072248ec2fd05ed246e183852292330fc43c149178b5e16c400949158426) (ReplayFast.packedGroup 6 0x31361ad834b083d312e28d801d000a19242b7810d061a3126066801102b5311e3268c45000a15e4186801b0002310a611cc230f0d3116326801b0502000400283131887003c0398c41850e30fe07c8466987b23342884c3b8f6a1e543d9877918730c740d04c37892e2062166c2d1059a18d261ac5a3148530ce3e1881b0f7d30c64668669185f1444616c7b50bca1eca615c1b915e530a63ce84a10f6130966128794984f1eac250879698331e6c25087ae961b14dc3be831d0f311fa63e287c30fd21ee2466c8cd0f6a14243d947eb8fd61f143ce87c3161a1ec23f5c7c71832309c33488070fd5309e3c687af08e20fd260fcc1f0f5d309625087a8984711c43d44c218f0e1e2c3f0878c983f1ea43f087ac983b21a43d74c1b8f2a1e6c3f0879898331e4c3c1879b15ae1e6260bc7c50f3a1e043df80630f85305639587250e5e1cb4031872098271cdc3a387450e86155439f4c118a7a0332607c7c50f861f843dc4c0d8e5e1cb43f0872898170e4c1864c078c921f0c3e285d9180d30261f384fb07062af2603c64d0ebe19a43ee88b3050e1d245758770980b037c11a81e281df03bc2f4c5e90a65287e33a8a1e980706dc2ba8140980317dc2fc801e85f30be41b0838b05ed2ffe2bd8b6c97fb113c5f94bfb8ae2034c3f94bf981b6078a5fbc5710a852fd60ca811097e715bc5ad4bf18e1e159c3d74bef83fe152a5f6c44b16852fae083824a97d30cd40034be7847a081a5f2c5710a8d2f8e02382a704152f8615382a5135d2f7e19a854a97bb140c25e83e68d0708cc3414bdb820e08cc2ba8b1d15d52f6612b824e9297231422583b512952f5e0c5863497ab25d428d8ade97a7043443a854b07862f4447380af003e1a744af80d90b112f461e180b10fd92f3e0228426979b06c40ad4bcb854e0a9400f4bc983fe1a742a54bc78c0217fc00f4bc58c6e18bc0b681b8978708c44774bc1810a030a5dfc5a10c212ef608789af084d2eee1b783c507260bda5dcc5670e252ede1188b1e976b004c18584049767003c04183e709f52ec646c8033001a039208fc22d023d2ebe2a1810f0d452eb64048750975705a40dd4ba987660ce25d3c455080d238e0dc88e2974b077c0ee86d1145e1fea2f6c18903750a6e2f6829a974715d455542b98862128423886590572201a315c62b0c4205d25d0c23113f52e7e115821b0e692e76115876c814b140c05284f8973703fc0034b9982ca056a5cbc10f04052e560698524972703440ed49778a8625dc2a34b918cd21f74143873b040620f41178b8f8e1a25cc39245e18bc228925c6c00906bd054e0a9801e971700744af854b0a8615bc19c4b89821a03fc2c34b878c5213f25c2c26504c6004a5c1c56f0d452e0611d81da95b712a456d4b7f8cd201442f94b7d841a077c1094b7b96f61c442ac87b296f715442b0871296f31ee42b0871896ef15cc2fd832d0a891e9e36087a68a0b14142a8850c96eb11fc23d801296e705c40f04b71877e0f0c43b4b6f91be17425b6c0df147214941cd89fa96d70a343b74b698e7e03c43d54b6786da1a3253ec61714f92c761038547163a150a5b2c42116c700840244b61832e04425afc4070816113c1874b5d890212140094b5b8612271428f852512860e745acc17100252d5e1dc82f50701092e2bb824a96ab01141054b5381a6257a5a8c00300952d3e27e84ff089a0f9a590c0a716412d3627e862509f52d2e04180c2969316843964b478ada150a5a2c56f0a852d0e195841e968317943964b3f84361c6a59ec675159d2cee12c8a50967315fc31c41a9835218d259bc0b109fd2cd6021800683ef0a4c0e281f6966702fc27e4b318332080a597c0af01620812596c16103712cae081883c9653040409f4b27821e150a592c71d038a1c6a591c75d0b4a1d5a590c02500e52a763978a9d0e552c7e0818202963b02b43f84b1b832e007a4aac047084114b60e2852c8c0b162c4aa46038c060074302488d8ab22232513c5bf144d04862b58120956317f45584b19889227d24dac18f13692bc61dc8af0951f03245474a31804a28c258bc36307660d9a351c6a3003d2c56184840a96270a4c4114b118002036446c4a9f81e22a7a587c57b1471178e0bd85e2961b12844384031800200c2430c8d915be00045314821894620822b4c56910c12c2e25186809613037c11a81da960f03240724b0581fe080a581c471113d2c0600080c711b1220e2f886690302220a57fc00300612bf6022802695f7129457cc2910cd5220e2828532885710ac4414af78b4622ba57ac0c701c92bce33d863495e30bd419d45e38bc6184a577c45b0b1d247e12e891e882b000403940998cd6026420a492f8baa24ba576c21703e92bae11988ee95d303640f04247851e091a573c2590cad0e961d283ad0c1d2b962ec88b28fa715c43e94ae38a961504096858895c3176422e4adf83be008446c4add841604b41024adb8866212256cc46f0ca92b5e23886da911711bc4454ad58c7a073236ac29f045e0034569807d0106094c172864b030e1b540ed4ad3845e0772568c2590e652b3e0db8630959b1ccc461875a94c7081c53182049597022c4168ac9800600ca4fdc1df03b602244fd4ac783b62b16134826b00252b0e0ef81db0a421494044839b13f705cc009417b82f627ea560c1990566)) (q (ReplayFast.packedGroup 6 0x119c02f89be995f10cc2178772937f318c33489bf188e329e3ad85d90eb9328e36c851b049e01fc65282a5050e328c6538c4d195e017c2338cb1871a0bcc1864caf98e232b63348a9d188e32ae3ac85dd0eb932a6022800708ae0bc420f4ca78db2319628d824f00fe3194652cc57045e0e340ef8c6708cd328e1278287135e16a621381ff0b512a6e39d8a9b0e192e963d787ab0f5a1cfc5d2870e992700b4015827f02ea004a5c7cb8f0ea131163e188710f8901fe61b807e981b0c741a14be795be081a03fc24f056200744658191032a0ab436c84670c8a319c03f8407060610a40038025040e24f610680588fd7314c49e8750849f006c4658c4480ff0ab436c8191050e0ac400e8199032a232c233805f18ce01fc001802500da081c5f38c9b0a96146c60381e104aa31dc061830d06b60d5c2bc84fb0fd618fc1278c52980f19a44348b410dd22f660e18bd897cf146c213834b061a0cec63b857103c208f203fc2b1003a232c2338c67031606540cc851b000e2af403982f105fa0c0403f854b03c2301c158801d050e2f9c33c83e709fe31ba5f3c2b1032a0ab42bd8c8917cd301e2a582ad050e109c0fd800b02722f26114866903da2d02434c76d10361daa36cc64d0c8a21a46068191050e324c5e486d9056603e460346d9986e0a9460686d9194632941ad858913de119c64486830b0132966068c3111960ec416a4ca38892327236cc2a5181a0a1c36c8c6f193a0d6c2c046d9981a0a1c64386d908ce30c41ad8589020e1a0c012800705e216a236cc2f313de001c2bb8ca10db2262a650c22f1887262c6434c319862119a5a0cb410e552f266068bc9188530c6633840697930a1c07c8c9317920a9460682870a9a30c433a8ca109fe0b4c00f85fb18d932861ed801e993f08bc3684bc9981a2f24621cc4305652f26649886903220a1c07c8c0d050e2f2464f840706b6115264fcc6708ce0bcc4f78007005a31aa63dc75b130a1d5a5e4c2a50a9a2f2463d4c9d8842107c00f80450662001a5e4c9af1792109a64dc34b192d32562ec88d6992730341588c43986e301a606c01b1885301e4348191003a00640cc81951196119c633840719263254465846718ce101c1ad85810b12301c64d8c87129325244888c0c993708d40ee8255190932561ad8287055a160464a854b0892325e1788338992b15342c085890a960bc40038025040e046c1068c0f1292321c3358c95115e24443964c958ed21ea4394825d154d324e434801918ce101c1ad818b032a066400e82870a9a325464b8c6d0726324c1874c97850e15346208635059a0b2c0ee8c97193315d46184c9793161d6c3ab875f0e0a28862d18a20992b21a400c8c67080e0d6c0c5819503320074143854d15e6112464a8c9385e2324a64ac01d0672324e2a58c3099231f0c2f287be95e731045794c8f981a321c60789491221321e3ad87570fc21d72620c35707260f925d2c0f10fc521a632686451902320c61f828103223104054846306220d6c00f83c508c6107c05482b10566319c2a68ba50c0614ec2bb88691912081a434cc87045e323c4c589490e9e21a43aa4ba585620acc143857f18d608bc5d24c4185023102647c7b90f86141c3f44c6b8ae631aa646c6710c69321e1688c8698cf008c6334c8b838a0fb440e4c89804a012a643c2cf0a0532164a486568dc31df421f878a86230c4418a80030dc1320e1ab83930629320661f8c7f832a06642a58c7d8a9a31ee1438c3098f32af427d4c77801e00441414c3f86960bc418841918c9a06425b8c0d502e906465b88c43003e06443458c3f0a360332638c7bf02fe1f12621c0b1015231c42334c3f8c9230fc00c8c4306b600045b888cb186e119c633840698872dc44658019000a0004621830e8b3f25242cf87b898eb195c3ab825b0e5131ce0a880cc8b3f1f0c2cf87c498d31ecc40d87b4987f2dc4634851b187e31c632488ca98df19ac3348c190bba309a634cb7118d20d2c1408c450c92007c0cc8287003e25742a68c3098db19d431a4c69800a0c44186851b071a30fe61f8c45816202a42334c3f803e1a2c0c880cc96e319346228c3f06b60d2c18483050c92006c00e82b305620a1c00d8001080e319c5b88c6918de13046368c6098df101c634841f18da31ac2c14c6d800203fc119804b040d31ae2bf8c6098d3315c01780d500252dc643b8b71077a119a633c07d00e530fe00d864d003a0acc1588c45187e146c1858c570c92006c00e82b318be0ac46328b8980162e22632c287179b15ec6304b898b0e2e2411980cd179a04e2631c98b0ebd31864c5875910361d6a62fc01d00360004324810d019a2dc40ad800d00e6119c62ec3b9077a21da61fc01b0c9a00140008287061e003c1c68073187d311e0e186ba988b193400e801b000a0a1c622851b188e0dc41dc837d07620eec186835b0ade15f42bc82b30562315c20f864518b7316416ac4f905aa13ea628c7c50f861c643a487bf0bae2236284888c96d32da43874c4b90ba1e22623c64d188a006c00e82b318960ac428d8287188e314426084b90c9231242be830718ae191462cc7eb1316314a62bc7fb18ab08bc0ed4c538ea20fb43a74c49800a0c345c48c4898a3312c00d800500021924233860300e6003c186834b06ae0f12627c0050002119c039800f061a) (ReplayFast.packedGroup 6 0x2f644c287c29007200c63f88ec998311244154cbf8eae0a2c3b44cbd813e030a65dc7130eb225cc3954cb9919a14344b188c70c0a194c65bc8ed0eb532d62338b2115b932ce3af828b0ee132b63af87bf0f861dc464cc5e5116532363ad828b0ed9320e00080e497b31d5c3b48bd90e51231e63e8659118e235a4d9c77113661cc262ccc590bba17643dd4c598f7a17943e0407f8c9a01fa629cc210db2306a628c3450ef930ce3cc84a10f59268e4d18794954302b400f4a9d8e8a16843a3407f8c9201fa54cc7330e0a1c743ac875101e207ca548c6d9171d1f961fe8a9889db213c641449590da1d42140c2190fc901fe140845f00fd0fb63c783ed0f390b3e25b82ad811a1252140c28100fe0b3c00182f105fa0c0c27682ac91b31d3c4c487228b5331443c542ad8c8a146c15685a911b12746427872f0db61cb246cc64508d20a1c54e45a988d215c41688427015a16a45608c3f10f71a2c2a545a988d216a4168c2d1171e2624391887b0e4116a614385a8858b32a421342ad88d2023446c82c5055923664e58c59084e07ec46c49cb80660782276c2cf00fe000c322828106060bf4178851b073211a4143857b0ada272c23c84ed055a0b144e88aa1084d274610982d113a2213c38d8b410fb90b1601982c489db0a1c4e584790026001400184691866314c27884ed09de2a441668427015a07ec15881b505de31c612a81cf8cb21d7c0e7873098a7001420f8a9185a2314c32c825518fe06d41528a9085a31d3c3a682d1085a1d42619c287006630ca62cc85118a71e3c3c0879d10f710b443d4c5190361e22619c1e110a230ca4e5c49518c20236045808c859f0a0403f82cf18a211f423a83fd08060c2428d8469050e272c2c38c53187e0cec20f8c6e987f006c61f4c5394ae2a724e5c4030a360a1c2b889cb055a0b1465949cb8ae2100c28d8399050e32cc3fc89ca98a301fc16784030502146c143857b0ada318462882c5055931461438c6107321fe4201828718c2272e23e847508d20a1c0f08255139530de01e8750980b1fec60242cf8502146c03f882d15320d2c1ab856f0afa15e432282ce979b262c168c74f18a60fd2167c39918b20ab45e6808b092a107c1678c370ff6076a167c2cf05a214025e6cc5108d20a1c20f8bcc98b30e6462c808b092a31c462b803498e319e428080a31695316620f860307320a1c62c8479191a0a941538c98953b31c43348a9d109e32aa64cc461078a007a646c6790a02028c0614c59892a3164046c08d03c12f365be865904aa07846468a9b085e2f32646c213153621ec5e6cbcd04b61d3a140c6490501320e3d8879d093e1d22054c0ad015231aa63fc25b04b21c7a4e8c75f0e921efc4e8871898fb1d5c404876898cb107c1ad8399062a0ff420f4bd78b3e19546074281850e03e414042cd83322f5a140cc6500fe0e64504828107fa107c5ba840308ea0a1c63e82fb059a31bc6438577131631fc3fd8c83056602b405482c5004e03540034c839942077263fc2b1055a006c05680a90c0e21dc635c027000d0b361408c7d06ae01fc1cc854d08fa11d46328b75080615cc2bf8c7f18d21fec63582b30036182416681dc98d70e641438c6b0ff62b4a63fc2870cf631fa63ec07f0732282414083fd083e153423e847518ca2dd4201828713de0c3c0028c7d18820fac00d82b105663264640cc9f18d131f6143866b08d2320463e8c19183612843d8889f0f5131f6143852f18fa0f1400f85750a960a9c0884c81850e153415882ad0cf6006c63f85810b12181c083854a98ff14bc31a816902d606cc0f08c6993161d6c3ab8af70ebd319603f8399141231fa61fc01d056510c63d884310f39093e2cf824e939719643d889cb0ee10a06322828090f306d464642d590f61e1a140c28701f201fc1cc8281187e320c18a835b1902107c2348a3105aa0a1c2b9852f078a007c46682870caa31941538c6912c6168c3ad878b10f21e62632c2870cb219a446b85a3185928c63c7879d0db30fb421783f485ab167c32a424f8caa1fa203fc64900fd093656281e08323086c3a0407f8c9a191414380f90db2146c03f82d506160644181824f18ca09341598007112e0c2400e88cb050e119c02f89bf0ae228c4656424d8a360c2c3fc8287196a31c43348a9d049a1eec2ee87c0996b146c18587f9050e15c4659c98b0eb624ec3ae4c658db20b5403f851b050e15342bd856d18ca03e465948978ff6225a659c24f0566007446582871862119c200805f058a316a632c28701f231923fcc22f0ff2076a632c6d90ada319261cc7c30f3a1efc61c8780994719a45a08c0d103609343df4c0d8efa1eec6068798849b206c3ac81c304b609344884c8b8f861d243df88c30e3130de61b8bcd0e4930de46789890eb6314c40e8758979b1c7438d872d0e46322c39542d58db201fc5e68c3705a915a62d0856885ab093c159801d1196146c143846700be319c1628cb319460b54518ccb50afa090c5184cb58b0e0d2c5184ca39196119c02f854d0af6316e3348b41119e2b3435d8c32959b1d645668704946328c42134bcd986e01fc12786d90a360a1c6528ca319662f3462d846700be0b5616a857d195b32b460b42d5850e161c62c835b06ae0b5262dc28711960ec4658835b0afa316a5e6cbcd196715b42b785711962)))) (q (q (q (ReplayFast.packedGroup 6 0x30417082df05c6004c0ba815f0002032c0258208814f19e415c8c1d09f101c63248c7b0a3601fc2a6801b0032232c3f580a70af215b42bd833b0d4e31241858629022a01c454c87cb159a30345c8cb911733309c6894b9190ba17945b4866709422e4254cc4bb0cea02fc5398cfb0c5a1fec11c82ec80e3006463d80a70af615b4324801b11961fac2bc833b0d4e153403f851b189218a4304807108ce12ec6208c2b0cf618d40b58b8113162a62038c019022a017c0388007019a2e645c08c5b12b62b32314c01b11960c2c2b6857b0fd6146c03f854d041603ac31487f913161d6c42e87588c5300642b6857b0036232c3f5807f0416044c0008205041a03ac2a68629100e217437c462989762af463c86291a4213f263cc4bb18f2348621480589893006c46587eb06761a9c00c830d00220e4c0ad8c49022a0334003807108ce125c56688a50cce344c2f2874498931fac6248a730f961ac44c58bcd19831d7c3aa84710e9d29ce33a8a7298930064008801b0c1230ac25d8467013e2f8e22984fa94cb323442e84958eb20a2c3b540a78c92006c46587eb18f601fc24a8309014e15c419d882f95ba1a9c031cc591a421f74031875a8fd702bc53240a78c92006c465807f18f61254184830b0a36161c3f58be31892130c233882f00e2029c0098007084e330429e867719f605940664c498612161c00d851b1936312467fccff0eb61d34382875f0eaa15a43ae4cff92b22594296873f194f128439d4c4980360c2418583e71a561ffc608c8cf12ca0f325f1c5870ff230445f184c3008e14f42134c118b0e006c00c86071196326c67f807108ce125c4dfc6671316329a3f5cc7b00fe192424a83090b0e006c465830b07ce0064303851b0cf206fc53987eb1a52130c233882f00be01c40538013000e109c210853d080234044c58cf9137d29d6146874a8fd7006c3f583390a7a29d23f5c01910ee33fc0af80710082324c01344958036232c62487eb0ae215f419d830d072634ec69b8c1118b231bc6908293092934de00d833b097634ac23380a71a6d34ee33c8a731a523046261842714cb029c23347eb9892006c46580190a3629942c3830d00220e4c0ad8c111a7634f424b84c312b21faa69ec0190022056c2c3846700e2029c00380cd0a7a109c3e38677003200440dd809f127a0bb269dc587097634ac2338071014e001c066853d1a6f109c2294c11803200440ad867914e634a4261846700e2029c0038c11084d34a64748c1919ef201c2ec8cea94e712ec539846694cb312400d88cb0032146c1ad83570ade0c1c08a8cf71a5619dc5328cfb092e345668a866699f7119c4178071013e004c00382eb02c2033267bc67919ee33ec15c4c498032146c694857d1892001c0208adc9a53006428d8d291a6e0c34624800f000e01c402080270d6200d269bc51b06b60d5c1838d2b18ae2364631898b0eb61d5456bcad70eb934a600d88cb0032146c69b8c49000e01c423384970976130c3e38d29100e024469cc8710eb934de33c835b069615bc67b82b90986107a675cceb1166125624a8754954f08a44c587550e3a1ccc3a588e904ba0a345534a73813e13fa09bca73026e0baa69ac25b0fba1c6a699c1c5043225ea698c28b1a5f1d542508750935326a43b74d2d8462076a532c255061215f418387fb11b2262c6318a650ea934ae25d8a5885731f1c6378d2905161d7c3aa874f05721d42694c7630ee21d9c533876480c71d343ac875100c61d7245dc74d0eaa22ec3ac4d278e421c9c45d872a91fb110447e4d258f8a1ec43df879d11761e02691c25d0e95348639b87470e861d14031873a953704ac17245558eb215543ae42898ea21cec3b282891535347e039800f00f60c3468ec35b06ae13ea3f1c7ad0fc61eaa546c0891519257600f895d000d1fae3f587329a3708ec3684d19846a077a68bc7570fba1d0268acd130bba1d1c452875c9a271d644528742922b1d1c48a872e9a23033c0664bd9997e2f62687c75d109e1cba127c59f049d3436686801e98eb167c607850d18e934360818c890415342e06d81da997b19e465e84fe9a1315242a54d0782920332682c7410a9e1d1a5cdcadd107a00845cd4c218a9e1dba60ec4971407316433347e9892e3084607859f14063072127c24f0fd214346114d03877a232a680c0d5019a05940f04cff90ee001a16dc1df03c231dc16d82d90a0533f64ac8c8699f7130c6264c7b8c9231ea67cc74b051a1cca67bc4bb199d33d654482ea99e702fc5524cf1884633be010800699db08f41014ceb8eca21b43b34ce998ce0782592c79d0f7e21243c048cf919e2c92673c759184e02443b548078f321eb4646880699cb080c0038109003d338e1498738942b19d450a8ce1835e007a66fc5fd035e31b266ec2930e89336e6668cd10cd5336624b8c2f919a30bc3334cd78e9a110c3aa4cd58cd63344669c75f05261d22668c96305263312640cc69190203543fe4ccf86b60d5c27c4ccd8ebe1efc3e187490bca1f72665c93d05c932de4b1883b04aa32dc4768756996f258c57b8cb69993259402c4cc5998a1d5a4b1c9630e81331e4b28cc9198e1d7c296874899931d5c2968740998f258c2968cc595ee1d6a4b1c74512c622ba661c02d000d31ee2a686f7130a1bea401c23b03ba08a463d895b1006) (ReplayFast.packedGroup 6 0x56c3ac87bf0e2627343b5415b8616146c62b854d0bca068442e8667062e03ac24b841f179e10040038d01019a056c0c9801d030e2bca44ac7ab0eaa32643b346d38eb61f0c3d6876d139a1c5218dc30d0636125c25b84c106761b4c3efc98b0eb6229c3ac46d3801e2184117845718ee108c02289ca86370c340078cb1189e119c590842704160cec00e8112822b31ec012856d0af615e4324851b0a9a0454185831b0f961b3c62b898b0eb61d343aa87590ea20c7425085e513e51b3e4038ceb0bca339a18dc54d0af215b42bd84590a360c2c36981e50636163c15a84cf0df6328c1d4ccbb0bca14240d0885d0cce06041d4809d0d1e1b3c35e84b5053a1f7c38489730e410c6e267856d0af2153422c831a8da7133c62b831b8636163e22384370ee90c6e60686f9034221742f2881b0302057418d8667013a1a3c18e86cf096905763a6828b0ec1045663d80250ada15e4324807f0a9a32c4186800f022a1f2c2b48497184e119c590815d041115a63e58667041217943df87970f12299c3d542098f861e643d68a670f15045663d80250af20c341c98cb10ada01c4324851b00fe153408a820905c319d449b849709722852104c30d001e32c4104849705b7199c335805780ae3232104c54d08ce017c5908c07191a12540aec5e50a12297c299411585b6319c23384b9022a08bc00f81af18da2c6c4af8cef0411045624b866711fa303433580578bca1252012c0710c9231ec03f802500ae04540ae835705c215562b4857108233164666866918260a4c3ad874d0aaa1d52170c2e10a360c2c44b80490996125c3ff842086af12dc2248c3111960ee420f42e18616146c33c82e10ae2225425b844906ad0b86608823b11d2125c0ef840116c9057608a80570a361534658830d001e0b840ae85710822103422c84cf096e119c02f8c6716423464213831706760e8462c8ccd099619a404e84b50da6163c3ae87471a6a23b22c7c58f034216843ac89110e55163e3ad89fd0d0d0576186800f02ba10422b4cc631316009c0df874d0e0a15a43aa44118b1e0b5e6588467164224aa0aec587061a00440078cb10a9a12dc2338c671642347c21380010a7a14e44d7815d0336067416b8c63004e06fc2ec8bbe85af077c16b81e085c30e4c0078cb10a3631dc17084110ae2225662c8ccd11d619a453a8c12882332c41b48aa718c50da6474849719d2119a170c4b7197a119a08ac05708220da408a80570a36161c1708c110b1e1ffc61888cb077233fa170c057022a146c608858f0616225c3ff87fb18620d5c60483b109f60b840ed441180ae0da402b8cb10a3610443e584cb092e119c63387f996fa0162208c4110b1f125c265c9591a721d6a208c51b00ae0c341c98cb108ce319c5be82db119e0f3216dc45305b5045602b851b0a9a04541b4c57100c50d5e27c8a0b186104561ab830b1a52029c2088369022910461e383e7076230c421482e286d319e427c840111290d5e18683931a5219e40538936822b318c01381bf169216843a587db0e39015e2b78c5900ae20146264057861215bc2be8c590a9a015c5668ba50cce1f74653405798b20d5c1ad854d11fa2594333849709f62b343ee80b50e8e1d0c3a2873b113a104402b40a7892e23a2012c0710c9231ec28d807f004a029c08a858706d208cc4a0800713aa2e221b4c587023207942a68c590cce19a46468495013a21740d0818101ea0ea45b342df969613f208ac51b00fe0454022800718be232c00f895f12ba107420d8c31189d045608a89b0814f15bc60e8c4c804b01c43248c7b0a3601fc05380250ae20b7c18583690ff22e6c2038429182a1196112805886d3316456e846319d612e41b48c8908cd0da662c8369182e19a464684950a12163c2d086fc88c7232c6868bd285bf32c4186800f18b2199c24b8cb4804b192463d807f0a3601c405382df061600943fc822993161ba20dfc75d13121cba013c75b13121cb2012cc7b00fe146c3248071014e0b7c185858704520fac013802518be33bc5d340259196132c00f8467021e2e2c0128006804f239c08a81bf003e057c003820b192614f429d802708ca118c1e2422998f601fc28d864900e2029c16f8587153230ac25c8c5f000e33bc012840708ce10a468183b90a9607f40ef822900b12d2663f89890cae2d243974c2b8b0e232c64d801f021e152c2ea8c8917a720142334a9998f601fc28d864900e2029c16f830b0b0e15344738115037e007c0af84b9000e082c649853d0a76101c013842908ca0f141e382e398a20b8c2ec86690c1e168465942e3868a1dfa16fc58705c60b7c314822f0d6232940ef84cb077e2f4c677462991b2318c168898b08e21d5216fc30d0726003c658858705be2c8423384970972326c00f8603821e342216fc11505be007c25c820508a60b8427d42e3861a19e463b82e30f9633dc3e2879b0f1a299c3d742e3861a0e4c0078cb10b0e0b7c59084670972326c00f810f0a96064c0668cef03c233b216fc115003e12e449b4115821e082a053c0710c9231ec28d835b06ae0c242b7857d060e180c0538c5711b2318c5c786d908e231643338497022a0ae64c58754822b0d5c1a5835b00fe0454667846709f60f1468f807b05c20b7c171801f004a004c104818f02e904561ab835b119600741dd8ccf09f6)) (q (ReplayFast.packedGroup 6 0xa741628bcc80af1b3c00182f3014e2af41d4835b014e1b3c00182f3157a0ea4322805708ce017c00286490c9a0bc403f82510fd61a9c12d8575068a114c1d48429000a1004231827f127a1b422c6ccbf15ee32ca231c3a908521534401893d04090d161d484290a9a29cc1e38c51130a0d143bc425b8fd6119c02f864501f229cc1c9825a87532e1c27d425b8b0a119c2a686450fd62b7402f862d04aa1fec3e78c390cae3344623825b0b461d6a128c46700be19143268abd0a9a2a4c6338073062218b4554800d06d203e42ba80e51006078411e820481f315342c28c3915ba32e461d40578d9e0bcc05386490c9a119c0018abd05e201fc2a6851b0ada15ec35e807f0d9e000c00282f305e2029c324864d0a360bf418183010ada15ec07c864508ce017c55e854d08b2015c00c80690fd6057c08980130416322c1d4846304aa195c566895b04a223ac476858d0e89118e0ba862b08c50ea62a684cf056a18b43fd8c5b0cca2b343ee83a90e89015e02f854d1526319c31681e1180e05746468057092a226c5c740f988ce2af42a680f90d7b109c3f58a9318ce01240f0862d047a080c0758a65179118b633a82eb08c718b427f40f988b20b6c2a684cf056a1b843e386750c5a0baa053c6450c9a1b3c03f854d0c9203e405384630d7a0bec3f282090986007c3f48577092e257466a8ca1172d1fa632487e88d7b125c2a685810b1217f6607859f12b22bac66a4463814e192424b82f3000612e425b84bb003e118c4a88cfc88c719242c18c5908c633f2053c649092e0bc428d83030602029c50185710bfa1af426084c3003e180c49546bd99ee22ea2fec4970d79029e180851b0c92125c1798003097212dc25d801f0bfa15c435e80a712a3043c1b4820a8d7b26fc62b84ca8bfb192450142e1919a1af207cc6cf0c9a1924170807f0a9a17f407c8cbf19662bdc64647df8ee6110c3c245fd8c92125c17880030a9a1f7c2ba89510982130c2fe4951892e31a466a89510d611f7e2a6864919b10b8624b851b060215b42bd82db05c2315c3ef46e18ff6199c33586e107521794149875892bb303c2cf89598cae19ac46b88af197d17f600f85fd13ae335249bc6670cd61794369492b8cd620b443887ca91771e340b286d90f35222621f87768dc31df43c587bb0f321b8444447cf8e521cc4302872c84331f3c10b82190e0d22661da83c30c6920b63b683410e8920ae0dc86348ff31c4c2f287148fcb130425c82088ad31d14146876c829b05340664209841215a23e5cb6b0e8d1f1e33a89368da71dac146874282cb05943c646cf8c9a0092127c4710f1508263e3824f0a0e082235ec5110ad31f1c3dc879518460b52276cc73003d131e60b87c70ad23064108820886d31fac025433f803a131a12dcc2d1a2d07a61498c1282cb1f1423887ae804b191463d81e90ada00942b7882d08ea100c2b887e5073211a428d807f0a9a05943fe898b0e9a1d543ae8cd70796226424b84a1067e1d420b2c57108d21af423a8b750ada11a412d81e102d6059422f8421083e14f429c8337033634040038043003d096e167864902b507a601287e5073231ec28d854d04b615e42bd882d080611a423a836909da1ff44c587590c92117c0f4875a89db11a435e846903c2077c12a820d0cb21d7c3d889ed0ee10da61b487fd04510da61b482cf8ebe1e743b8896b0f61096e01287e5073211a463d851b00fe1534167882d0b0e11fc2018b7508ea046433b825b09da0ad40d886cf04aa19643af87bf0f8a1ec43c085dd11320f2c25184a50c2627f436f46cf826e0314483801b0d9a294a276c4ed06ae1d7c3df87c50ee2177445944ed94ae1924208425b8cee1f2c36781b1180a349442886591a1e0b9c12d82330ea213b439246cf8f9634941b4c85103c20d5a167c7e5073211a428d834b061215f41b482cf083e125c4c58759111e1d7235ec35718c50b3e1678c4c86d328c41b4868f1012134462b88fd07f61e243c6898d0e711a3e3a786d90ea113463b186d90ec90da654888d886af196463f871d117e1d2a12dcd2704b622ea0c3cc7f1a461c720adc6590caa235c2d0875d10121dba012c645004904563a78763051616a2038c0911352199a012cc7b0a3615343248071004a15e42b6857b022a056c14e81870df10a764c58acc830f061c14e85e50616199c24b8acd034223ac3ff87fd062e2d8c2124187830e0c6e5668b99053a179442e87dd0cce329c5b441878b1e25946068acd030e1e5c3a182d7807a25e20c3c1a11036179414986670e6e125c55a415b822a31ec012857b0ada15e403886490a36056c658830d001e061c170849705ad0b8668988a7053b1d6c38a8d330e89061e25b846718ce2c8441584290ff1056e63d80250af204542b6857b0c9215340ad87cb0d9e15a46138209159a21740758b9082b715343248c7b004a15b42bd81150af20c341c98cb100e2056c1708acd014e256c233805f180d056e63d80250af20454186839300e20b841868cb10a3631dc1b4411598f600942b6857b0af201c4324851b00fe15340f2811506360d5c0ad898b18c21d6c3a687050ebe1d543ac871d088617942848667013a128c077868f068a1af426888bf0539056e3248c7b004a15e42b6857b022a01fc28d807106360d5c185851b18ae15ec2b686d3112a) (ReplayFast.packedGroup 6 0x252a077c50901dd272e2ae8a328cdb06c433648798b8a21e24dfc39d16dd26ce08789ae8d2719c434949b1854a2caa4d4c22f0d8926862018aca85e70bcc54a497382e62afa4b5c4a1114d257631c893107c9256601e878290c7037c696456381b22b0a2a7c1690c7108560e2821510c50886110856280fb153c3c34023804601f40194957873a0e5431c442b8f161e6421587ac92a317743e2494999de1b4249ec16902d6078249bc003009123ee671874e91db17943cc48bb8bca1df244ec5e50f1522360b4816f05d52226070852690a3073438f484f81be295a41ec76f0fc21da2417c0db1a59175e1e083bd05ee001a2ccc59901990b3e16787590eba175c3ad482d846a0b42401c50912ad1fae63e86550cb22c8c2d282590edd093e3a7824f10461ce23f4c78f085e1e723f2c05f0f851f7e0ce821e8f9f030427f41cf801a073a370cbad0ec91b6e22284410f09045e0c780cb022d1b3e0b7816b02711af6685801282ab055406646bb810602140ee454f8f1a153c3c746a781622682273c4e717191a4e2e2827584ea198a347c001006519b611a80db027118b6119862b960a2504003421f84ae087c15f46298ea2070c39246058eaa070c39345fd8eea12843bb458d836e08d433a87fb05cd057e214815f129d15561348d0a89e319d407944ef8eaa213c39344d18cea02fc07944c7829e2dc225ac6c9079d12ce3fd82e8892b08bc195832717962504672446382c62c1a230c8b30ead117e117820280f7027c03d80c2885b0f8c22684f8882321740758cec87fb1104223877286d3179437d435b979608121a2c74d087e1d3a18dcba118ee34b218ac7590bca1d6a188c02d08150b8e3a788b30ec50b563ae87dd0e8d0b4606f8a370a4d0b3e3ac87050eb6223439941cf805e073a156c4b30cd909466148a02843b0a1c104cc590cd1073e5ba840a834f1f0c44e87c480af0a8402b415f88ea10120adc42d109104de22a840481f31a2435a81a680ff1f7c21d888880c7206c37d40558f7e1c643b88749153e1cc2012c64500c603e402a839908d201fc2a686490c9a1184012800305e204dc632815f08062dd423a8bd70aea0b3c634821d1902013209bc003073211a428d856f0ae20c0c09b82d1011a0b8c01987fc826f0bc4213856d0ae211a409b83030ae215bc2b6851b05e20e642348acb17aa1ff411d81fd0a9617540ad8cb30cd104de6318137037d057e18a857318a5018e2a680630412192402a8469073203e418a8c4d11fa30f416a879480c71914326802505fa0bc400280030a36082407c8055073211a403f864902be161c0e78a310d1e2024268806318ae27420e7c427083e0c6c0e78ca90821073e1cc846908f213c42778013159606c46028c7105d5057e32482090c9a009417e851b01f2015403f854d0af611a40e782e3000a0e6412884790026057c12a831082bf06d433a82eb02ea13d40af81931425073e1cc800305e2107c18d846904a20d1412a87fb039d09461cc82ad04a10d1623c84f109de2874009431b995a11a41ab8851011a272a188c65914610b8e518868f10121342170c4f505d5093e38580f10e71082602a83fd01f20e6412782091412107a12dc9371059093e02a847508fa11a42a682090c92193401282fb1872195461d85a3186630ba104c3030d9d04de36d802681f3117c02a40a78786181a039c73f08e21ce202fc24f0f59015e0d782ea80ab1b3c03f854d014e1924322805700aa017c17e82fb189a082202fc2f30c8a015433b846700be19243268003157a0bc42a680730b02162407c84270fd62a4c09b804917862f646438c751292141c3e140f98a9a16042c4859f0cee17f460c8cf7026e23ec607407380aa0bcc32280050c9219342338003157a0bc428d8303060201cc2138ca90fd6096c2aa40738cee22ec67b80730c5215c409b8255098d01ce3fd825b03c201a4019405580060bcc55e8d1d05e6119c32286490c9a000c178805500e6006c00c86070b1216042a5812915c6167c607865704aa076c64740738a9a19142c0858918ce0c44554836915ba01cc2ea854b15c604a40ef8c8e80e7303c668866880ab0bcc324864d08ce000c55e82f106060c04039805500361fac1f386a717c501562b886450a361534549825b01f2107c21482e10cf2015417142e198c606fc01385d90b4218440ce8cca81f315c45c7840f11b101ce3228467157a11642c380730fd620ba039c587099e153454980f9081a109c02480730cf22d3c1d08c59140619a46468495013a217413fc4b503021a4a07cc0f90cf2114c27e40f98b0e018c039c233153620f202bc6cf014e1914324807f0a9a015c039857905f631342b982e080e70bcc32280050c921934233800305e2153413f80f90aea01cc3f586a718d20874167c2cf100e16343358af7184908763588cc680e701cc00680e504b631a207cc54d0c8a119c02f8abd0b0a08743f586a715ba30e466d80f9184e334465b881b119e1d6c35d872c843b017c5498c670622101c22a842700920a7410e82c58462077210ecbd9043a18142c6889513661d7a10ec7c30eda1eb439688d7191a087214ec1b704660b9213fc2f30c8a0014324864d08ce0bc4001854d0a360c0c2b6857b04a2096c00c87eb02261a9c105831a84b72a4c674425185e200144c58cc119ae))) (q (q (ReplayFast.packedGroup 6 0x107c05783fd0da215dc3d146d1808a000411d86d08ea7000447e84290d8a108c20f80af07fa1d4c00487a30ade1e943d3839b12051e9e01087fc8f4b05c407247a3957e2a623a9c235072e1d4c2e587a18ae22db23a9c8fd08521b14211841f015e2f1c2a0854b0aee0414500894e8d8b23f419783fc8c77145437b45d7820203322ddc2a3003d16e65f485410bae2a7a29cc13305dd0e5e13982350b3a196c29c86c503b600a401085bb0d2e1a0c32383970b7218ec17381ab02461cf62a18a930c0d18ee0518c3f155116e617782e902462b042a1453984e608d40ee865b04e6050401980830c8614e407985710b9d14e613982350c8607745b680330b9e1aec079439781be153428a8be28623086c3a341f7884e10841978456828308d42ce86bd07360e441cb839d116a0c440fb85c30b7209cc0ed80d1000e2dbc17b840500160ccc5f485390282007c09b8673017e2cdc1744539846a09cc0ed854d02661154322867305ce0a1c29c459787e22e2229cc5390f2a268c28745398d821e843d187e10f49105e2ba81b7027507de0fb82550b3a105a268cbcb1785105e32b86fe83ef1af41cd88b5073a0e4411a81dd03b600b4068800716de0bdc0fb8405062e0ccc5f4853d0a7215d409984290b961154324859709a2007c05f82e5050e0a9c20b44d1833626c414384178dfa1bc436087a7082e1e8431d89ca83ef1af41cd88b5046a0e445b7839d080a077401681db01a20bdc5f4800b02820ccc00f84d108aa02fc0fb44178d82251c20b41f78b96192c5fd86490b26150c075812305ca0a1c0fb86f089a3134422a46bd846a259c3fd86bc83ef1b044a3873d03ee1d4a644c6550f4e1e7263fc5f5002216bc319838b0c9631fc2cd4c81970a0a8c1754c7f936a28a263ec1070aea28a24e7c4ff09fa0f8c22947d59402109a156c9cf055a1f5263dc673075e0ba263cc32d12a531d658f801e98e71e1c2ae878c98e31d440e2873a98d31014203830518cb00bc0094c61889e271262fc59d11711aae355897898b715e45ad49f993f20292629c5bd161d314606381108fe32ecc5a981070fa61fc40568206989f199c0c2866a989b15f4419415b87de12a40ad4c49924e1cea623c39b080905860b0813c988b06dc2bf88f0929b0f744a64c4187de2a02212c44d065e109261ec393073213fa61dc697005e2c6261cc41d015e2a625b0cabf153202bc2114b5596c2151a5a9c7d3066a041c2b88a9317662d5400388e716a620a256ec4f90a02021c0614555846a1552447c4a9111d0d063b883410e911b46368802115b930ce0398748868330a41a04ad18e6a2b443a4495b92b633e24acc73912b207d2618c3e114a51fbe17e8329116a1fba443c793110e1d92617c77108de1d8a36ec18d0db91fbe3f78bd293b309ac1294043808627642104c2b8846107c0578c2a91d723ac67c866898572d8c02484070006122c1874c2181c2004a60bc005182b031c4bb4c138b7a22e2608c349061a0ce42008a3e87070bd454a8382981b025c3e982a70fe1302619482fd06c1173600985c90b99301e2be8b6c8cdb19b40094141820a06ac0a04bf98ff62fe40094c0586520be25fdc8ef020e2c721dbc3b7078614025fbc23516d92f8e4d38d1697b3125c3228c44947315c451c4bd7845a1c1a5eac5c10c652f4e2b68540913f1d743ab875f1982227a5e7c0cb02212f3642d872290171f0c40587c4979328ec431416382c605625d9c10717ed2e260e2896c8acb15942b38708942328445c487b69423159c5084b4f969e1edc2af877e95af1d3c3aa875f15ae1d6a5a7c55d169d2ec63d585530f5d2eb63fa80dd00252e9e573874e97430b9c1768b850ff605cc042828497371eac2ab877697331de43bd8b958abe1eca5c8c50710f92c7e2bb8b1e971f2da43bd85650f792e360da8630971714d445c4b898ac21c5a583cb070ed52dce4b98b7283e71e7439881f30e912e1e2be8b94967f089459f4b7d8ade297a5b8c0d90a4d2dbe19482f696d71de42ab85590b5628e43844b698aa6155c3bf487f8366036c0a143c7878e21fa5b3c0d70a411de62a885570ef12d3e2b2877896930f943194b2b8abe15843844b1f820a1512583c7970eb208543a14aaf8c022aba579c33915312b8e54a82f515312b765d886d090471d744118746959b20fc00f4acb8ee20a343a44abf877e0f0c2a0418d831a06242a14abd831e064c2a14a9b95361e3255ac34709f52aa654c868b0fe2150a553c1990c0d2a7e2a38541032e181a54dc5d90f152a662a38b1b0a812a561de83b90a812a4e2a183c10a8d22ee45d877a952305ac31c4a75800a0472539c08305dd299e52f851f0722004a4f6c9ed0ed5299604982c094bf14940b8851e93fb27f43a14a31835e0a94518489d913a1e22074c0e912bd294e31c862f031a06e2110c7310f721c6411087808b47196432b87e50b46308a0d6c1ad028107c60f8897914e900d60458034946f0aa458f4a3381ba1482518c2ed05ce0214062407d80fa1e2250ec5bf0b992856007800d0ba1282e00680e10fe927f6682874893e7245c63649ed98421da2440c8810e8117e633a81af0b5617e431848d58c6e235431849d5872e0fa2418c3df1061047e2b5811e8dab09ac36a44e789d6139a4e8c08b1765220e2a88882939b00145fd494b8656) (ReplayFast.packedGroup 6 0x349e2408a1e9a4b331c205830b147607822efc57d0bbd16b659c85ad0b860eba603c231180d348e06f8d18915322a43344d1f8b8e29d268ec57b0d3d34661398c549a2312745014d0d85f61012685c88d01c52d5e24d86548c9316ac4ed838d8bea19242cd838d16ae264a684c047178d341605f84f5180231b20f5c23503d5340e0d88012904b004c5ae88249a0312143fa4cff889e2a92528ca510ddd226e2ab889a99f715ec5674bb5957e2ed267cc2fb15fe102267bc457083d336e46283c9015e012252fc44b13d210244a180091986004c1938cda8ba3147c52f85d09573198c55c802f0b9128d60b78a3499d300645d542158ede1d1c10a879a83af075c01485b70a41339e1ee8ce5860e0d9a5b4cb3516d1338e18b836299b70e541af4cd98372004429e4cd587c21204052495192a21efa668c73f136e1f7207ec01d01fa13b2666c2731782076a4cbc28f132d28964d9868905362892596cabd165a18ca663c8df04f2237c0708cc703c1332e1818526998f237c070848d0b92100c293403d886e00f45364cbd81ba04f20a5c14b0b3532e657f803119e132de0098b5d09f20e4c2024aa183322a8249fc5a515cd12ae0e2893e81330fc42558098996b12f45f64955897e2552658c3c10c1129961488a64995b003c1f0839901492ce633a81b707c62ce263cc5fb18f12e563bc8b94995718c44988608995306d45ae4a6b8cea1a74535869d003e06bc318441781a2105a653c39507c9329634e8632994719d43fd82e905ce03040da80128d03112419b841e8bdf0e6418744138d0217bc2094af9963a080a4d9c4af15f1012e056804a906f26cc10543e7818e038a16fc3e700360ed416f47ed875a05f434445ad836e0f8c2bf8c450c7216b42de85c50d2e20dc2dc80c107861a9c3f682ea99431a7c2de83af1336198c06e88dc99370fc44b648e585222392480c9010eb9136e252809309b530362b88c0d15d532663a0855d0e8d324e2db838a96eb14841c580e1005e101c2468b750c9d323e2258b5a99170bf45b74c83817e13fa615c021149d302e197844d008500b60168b3496d701045b4c06518d523e61198bfa8fdf0f9c1d988f88d6f00143f740798ab2230a03ac4430d6d01ae5b58b68800f01ac003406580ca001a037c06f000d011602280068007000c03a4001800201e2024c0010091012e000804a809b00040264bf38e32047c3c04b55890a28fc0418b5497d30c244a140718cce01c46554a0581822812066c0d901990a26360828897830bbc5e082e880db01b40034bdd8ac600a40ee480d801a172406e880c9783062c5d54817902e2baa016c335005925064a08bc0977b2f8415385470f4607fc5de4bc197d210744734bb581622aa24dcc9b90f552e2634e854495130bbc17380a315112e1e19a854096c302240b781d904f927b64f6877096ab2f7427e424b8202092a019cc8300652cde20f8423185602bc5b1840890931c2438688490e251f9e14987e695fb006c00c860895831c140e187009383270439440418082001a556c197031218c2518c019146128762bc8a1c8ba70e740b889170a6a174a551c2250e01219e241886695272d542a04a7584e629ce339866294b309cc34b862314e607724e5c16903712676323874e92ef0a1c359495f8cde2374529866307c228ea014c029000d0d1e1a38c0a83770ba4177818b037523be0838575163a23ba4a3c575127308c45fd48979526151c4bb8c9714e91f3e000887515460f0430347a78146028410547538bfe24e2368c23303cd1b1600d801d056100ae01580068c0717b417640c58d7603122f8c5f1052a19a22dcc6750f9d14f63248b570b3514661648bc08a2f0c245c34161819e058468844eb86520bec1ae415f886e1e6a0a7c4bf14b1042e19a8043883e12f4016c4231872107a012c02108520094513856d1416004c5f98195129d00960108429021615bc2b8894f0b1e0654053801101c20094324864b133a0c0c0a7802d112e010c0ef823b00ee2bf20a7c007029e13aa053cb5d176900960af8021021615bc2c7894f0022038429380250606029c58c824d0c9d029e0088021129e10a40168403000e13ac0658149014e0cdc1f3801f08e712fc21083bb814213ea053c41f014e152a0afc4290042042c2b7858f0a2e1464239840502be00b44df839d02ce13ac0038be905ee107c1dd838489d70334086853d08462ab420f410b804210a45f9894f0b1e06541c585b708e600b40854473880e2dcc4df438b8a42147c0708472832b00bc2428406821710a40108bf3129e065400380d90ac6149418582f30a82150c19b810d0202042c00f83e7047612fc3fe80bf080613ea179c95f014e181c1e0841e832b001418185b8822311043c640218db623f436284290846107c24b80af096e12f4010801f0c060122010c3fd128e15dc47e84290d8a108c022841f015e000c01087a70da200040888423008a002420f80af000600843d380010ea625240f0823b01ca00440b4831306be0ed41f484e909d6007c17581950332152a088c009083e108c0578753092e252411d81d30ffa098413784cb178e152c08889b5003a166c1c582f306bd251e21486c511fa240e5b0841e8f4f15cc3d146d191fa10a4362842307fa107c05786d10ea715bc3d146d18ea623f421486c50846)) (q (ReplayFast.packedGroup 6 0x33bc2e6828510a60a8c12a865703a21cc2151c3e704a50a162b78309006222d45be8833018e26fc58a851703f200ac5338bfd191e274c6b3881883f315bc1848031018e149419483b1024e2f92027c0310ade20cc1848b7d018e26fc58a8517009e07e42b78bb5061200c445a883316fa031c4df8b1513a6299c2e684670c9d084e018856f0612149419483b1024e15120fcc0310ade20cc1848b7d018e26fc58a851703f2013e0078a15005619140278b6e83f315bc1848031116a20cc5be80c7137e2c544e98bfd191e14942ce8a670b9a0a140fc412f85d204bc17541f98c9e19dc23386e917b20cfc4838ae70e7a1bac09282e8818f15bc41980310a6a013418485bd144e145c5be83e71562031c0fc8213065200ac58a847f0c9d084e018856f061214944198bd317ca186449441f98c9a013c5b7802b000e31ac0568252818f1a745c1404f952a0e12026c08912e62c52018c56f17fa323c1848525106600c429a81f9009e036406480c7009a08e45bb82290c9a0abc56684c500ce094c04280b2839f19343c8404f83f200c42b78c8f061204744198535005e102c4b981dd047602040e785ab0b7a2df41f386b718d6193c02782a313b107e62b78833006216ac29a85bd06122df46c38213023a00bc0e7840b0c9e02041f389d903f20aac34e8b4687cf2af40ac42138ade20cc01885350612149406c810d107e08f45a38b77003e2f2c05d86170c362a346aa82ea806315bc004830916fa149441983b10062171c2d985c911be102c017802b146a020c1098d870f9e08f432d818d06830a9417542138ade20cc01885c906122df446f840b005e084c372864703fb233c0e640318ade00241d88bfd06122df42928833006203641a08c930b2619dc017840b12e6021c04081dd18d6150c0fe8bf50bda0bac11d43b197fa0c242b7883318122dbc1d889d4868315bc184852501b22df441989bf142a102c5338b6f198500c62b7830916fa149441983e7023a0d044df8a1500610d062b788330b26150a157c2af0ade2aa40518b4503320a1c2a38329065e0c2429288330b3a2ff42c986070b7a289c29a86170c362c74644840b146a0bbc37583410fb61b92644c46908fe322258ec56319862c726c3c56f15f20c245be856f0a4a20cc083810d07ce002458e802f198630140094b1d9aaa07720ffc1ff16392b8e2b7832f008e011417e8ae305ed2ca6069857116512d56007844916a936162fa8632877702bc1dd4d83880a101c182802b002526ae26d89ab0171349669284010a4d36060db8c7f0d792b3e0db82e701e62b3c051869c97770cc45dd4d7f8b7a051c2b680e112bd2f5e1158bd697931c3c39f872717921ea2336c3db07c219d42c687fb01e6028c060868b0cd935f6226832f0ae621d40858045084535ee1f888730eb103762bc8309089e0f8c4e2836701ba00224e2c44f16ba27126bcc22f07c20f6c5e58ca290f321e446e4c3181ba271a57fc28d0e7129a65348a6c93f3004461844b595fe2a5a16fc9f907260b7a100c2010d1212d25e7c00718d5063e0c78bce9aef031c0894a0f941e0ba26bac0130ff6022c0ee48d5836e15d446a854083a32cfc0e8437b86620dea3d1c8c5065e130c3d144379aa2057c3f084370f3135ce32587ac9ae315fc1ef83669adf192c50687549a5302443aa432d865a0f641b24c3981d617545a34c15811609ec0ee4b0d8d1a0db407a4a618d962c324bfcc1312fd148660a85208c9315b432449ff93fe2d92416c82d06161af229dc9b50b3614ec53040318062102a539c3af14e526f64de88c5079215cc2fd8c38987730ec433497f8b7a19c4513856d075e34a44bf4d6d8b86198a113c5c510cd017605b822700b92f164b88bc49ad72d2c05180a1040935a605082e49acf125c2338790906f0efc5b24151803e0aa44e98837005602240a88252906f32e450d8837067532be0228a62891b15f424685c9195d35960688a569ac7330c2034d61803a00645794d5f83b2102a6aec6970cc6237c0da8a88872f09cc1cb866309161af26adc33512e90da6185836893a310844e88a1a997b05b465e4bd5801a2f540b487f49ab315ec6abc23116d930866108c568d9f03fc3674d5592e6102a5b0c3170685222601788890025200e2058b610a4d1b1e2ad869d164e007a22dc579138d0e960b8800501c90dae2a9836b0bba0e94333436b90e2154c6aa817f013a1a1c36388030caa116c1b54d558bba18440bc885c9a6b17545d98c588a47037c1188d35158d0da62df852283630da437c40cf819e06c409d4d5381a207aa6a8c4370f29353e24d865683ab07640ea81429a9b1d9c250876496570c141cf49879656261c3884c658b360e3c29e404b840e012c1014b5f96ba31945af4cad995a10126a5cb5d089e31a26a4cb5d147d32b6656830e86bb15fc1ae4d478ea2278c3a74d45959233ba6a1c5590f7935062ce88f480870cbc0214d3f8d4e1402340c4bd0d0101960158065011d25fe4bf895c9a7b0a4c3604d3b84661fc2650c1b70aea328269cc69d175d34de2be8b5a894f08d4253857b01be09c43fa4d358b7e246a657c9c701ba237a3baccaf0eea10fc3c14d2d8afe2b3a46ac8d5076618da695c52505e21fca425c1b70cea311459c85d50d3a167405f8657109619a2694c5bd075e219a5f4c44b17d1) (ReplayFast.packedGroup 6 0x9442f38a03185212840e784ee84a31954128473d941a1d6a276c57d191d108e5d98aa716a503366618195019a052405343bd8fa615c464b851e86970fbc32241b9972e20a4102415181ba112451f8955057a107c5a5833b07b613ea095c4b7097a280425f80dd089228fc20282bd048633c4084864f09da03640a84129961e0f8c2bc8a0b14a5048e25e834a803b0f6c00e866f0cc6191c51d82790d8a048c4fc81b90b0a22641de863482470f6c00e82310406048c65588990252108a091c23107b604ac0918a590847295c6b584fe869719bc3318449163210140448423048620941f1834b1521108e58c8089089219bc211873d1435272e00d8047097e109c5ca84fc89ef15b44718019003629ec0dc86310c660f8c27b895513c9238e34e8a7b164e007c1ed89cb0c651a8e2b6869d14f62f4c59386a3192e0ccc4714af9803e1a744eb495f83be35ac27f8b2f08b1074e13c81d312be15d457a804b01c9257e5fd895e95e700741ed85fb0c6a18bc0b585750371153e2b6854f13352b3e2b686c693cb22b464b8bd293bf03742428481184211242108ab312aa286c4ef89e494d711dc23c8012877b333c1de839e94bf02fc34e4a238cea0f8c2bc8a1d0c72288c5394a5987b60f0c31745b38cea16ca52ac1af032e18d24efc56d14d5064e0d781930c6902ce1ed84b909fd01be03780b291630f8c458469f8af619d40db80bf0d3e320217ac2f513bd10d61f884348e7b281451d43b3820e1cf2180c301195d0b0e16183b30d8d03264cd856d16ce0324566801300ce094a161ca9305860ece00c806f02c6094a161c69d058626ba002c031144e15b451980050ada147c4cd80310766325c60b8a92876700742fd8c510a8500165c2899b0ada0a7c6b0800502c6094c03780070d3a2bcc0098bd307662f52519c3030a3d27162b88a329287112c18489e916e2250c6638a5f002212421e7c3cf09b1221e1ef8ce48cbb0c2c6af8960860328741808ac906ea0af409b8a2705ee106c53143999a32038406f80d9135208bc139865d198e30546ba8a4515920e64677851f0ea6081c2b685ec85532ac4154810f19d917a626184c1003d00ce33882731a3226a432284cd0cc6022c24780110065179e2f3879a8acb159438b856b0efd179e3cc85a10f39176e2848a550bd1116e28485e70bb5037606e89c50b82116a379c57315f119460868af88a4311345008b43003d13362ba852083ff251444341fb83f607fa1b5c5a106d5116622c84cc89231164248464f88b2193a264c4590991124e22c8492891f1164247400188b20002001c45900050e1e22c8386870b11641c2438188b20e021c4c459071101de22c807680db01b4379437986f21bca23dc47b0de511fe23f86f280d301a4379447d88fa1bca1bac3750de5130e26186f2897712ec37944b989721bca25bc4b70de511e623c86f288ef11dc379447588ea1bca1bec37d0de5130626086f286e30dc4379437f86fe1bca310c62114b1148611a8ace85bf268416f4005800a14822d1c6510b452e965f88ba4930315fc6c047a38f462602502c00f19a91fbe0078a0487d71fbc1f54a4182e629025cac2f118212e0e21f83f4904b113c4124a198af62eb2291c5790a45247e2b58a18865b15cc19648f98aee23e2107c20f123d03f600c80fc86b708bc1ad45ad8ce616b25bec23517f12dde2b78c08929b113c4a6443988d610e2035c54d00d52da62458a2c968f0cf45ca45d38d2e174a1a3c2f1068d14660518518963b1a7453d4a6f844a29ba233c4670de5191632286f294df08ac38f45338e4a25ac393434f884e0ecc1a7833a89bb154c29942c38c6618bc0d7867a816f02dc11584dd14de0b0a580c203045e08cc4c544e5808e13922f7ccc31ac617bc2044ab987ba0d821aac39306aa0f9233cc67905bd27c64f8859a951f09cc546ccc71571299e12a8a44941f283c1764a459512198a0b1c0c902c514e629c8bc0946b00ac5b449d98ec611ac3b349d5873a311a1c7c39d071e166a4dfc95b0d65181e30386668d6f237c35b49ab836605d23a9c2071602298a208c1190ab21042269c28b09a602421d3c44b074d14de083875317962baa190c3210a6d25ce0c080b89253313c4d5485384c207840ee823501c9206611786b105ca011c06247d7951e266a3e7c49b15cd1e4622480a68d731774522831d161a14da35bcd0d1b0519362be8c308c0f17542a145bb9a1a358a2dbc6190c3619d42e18697075e122406082eb17a213fa2d9c1b71a3909fe04e827e8b2b0f8c2bc862e81df156407785090826230c40d88a7013a02e22a2c67510f2198c2dc86968a2f19cc1d78c7b05ce030468142a1854216ea262c1b7046a0b9a1d8c00705450cfe2b08510855f004c46e8d1e850b23141e48a3f097e2d8a109c3250d7107e61178bcb05ca0314050835a83a31f5c6b1412f83b2101a07bc469073d031e0c08b0c809f060429b404d81ee1a32018c56f1066167464780310a2e013c2d985b703a200ac58a804d050e3222026c1d1018e15bc4198031009e16dc02685ab0b660c245fe8c8f0a4a167433b812e83a315bc419804f0b560c245b78595042504be28b802b162a021c644812f0c96256a063c04f006215bc41985931765013e0188517061222d42b78b7d1066167406389bf162a274c02781f90056))))) (q (q (q (ReplayFast.packedGroup 6 0x28ec245827904da095400e80c30c8619bc32285c307c22814214844901620aec145875114da243c2548927006e0c5c16d85d50236275c41540b182660afc160819d016a18e431a84ff0786116457e80b1015e2192061c0c3044d0aee3b28103802a29b2061c0011476122c08180ab04f609b42248643080a25541c980c309f6125c2c04227803a07fe2c7805882671b043b241258d821e6a065c7b70eba1f043a385970f3502ae32180ab000209b415d40ab800209b44ad8a3b04aa007406580ab0cde170c1f086eb057e067445440cb84f609e441240ab800228ec24580ab16321124202865f05bd02ae000826d0ef100063218125000227dc45580cb08fa237c099844b08120bec0f0865d01aa0114408842118d60cac05584c88267032c23e8469024a00044fb8945021207fc2ea890f0c8e0bcc18b89530259032e000812513ce049400080cb13ee1914323840708160d2417989530baa04264938667093a1e4a065c9f7115619f433185cf081607841828b5880030494017800116d2004c08488ab019611f42018133105e002411389bd0c8e0bca113c44b044e160c4f041338196100c23e8125021200041a689bd0c8e04ca1a6c125044e316445b845c844f112c19783b50aee240a065c125021222ac017800116d2004c22586470b76191406a80cb044e26f4179c5c5112a1eb2113c2f3044e0cbc43b40cb805e0424092800113d22da4009844b0b76035432288ab19b62e0411386970afe06cc4d580cb029204f41ac834d0c66285c20f42279a22307a084c02f024a00045b480130896120c2dd80d50c8e089c4aa8cb5003e0424683422798760494241828512b60822000c125044e217c000846908fa237c20183ff105e00244af8647128a181c0ff857319c6243a0ffc793093a07fa4afc647025922ae5468c130cf90006113864710be04943bc86450002181e16d84731a623532000c02f0ae631e449c8009115627e46618001021a359c30348ab871230141c2485f844e191c4ad84730c8920f642f87aa844f120c092844f18d2089c401c6470ef304b43224125824a120c2e3465d83c2035432e445d8ece26e422e873e8cbb078406d8d1a824b190c09245c7803a0b122e2c49d05b5049600e8125058b253c02c413f8a9a261c3bc8231127204fc3bd4125858a191c0928077163211240178955080a030c16f865b070e13ec24b8a010b02218c15e8b75019a330c08685868b03321c1f5c091134a199a1c3c39307d50b163228647058a1154203802f025a1a5c0968455080e00bc09b8581057a0c2c5ba8cc3070e15b40008d6705b516064038473197e2e440ae42c5824a19143238077025b04b43b6876514fe1dba09acc59124d04b609687990f362b943a8412d89521b040488c8d14fe1d72092c12d058a19143758125151a19bc2c04125825a0b14323895b0c8a1bac2c088670d2e170c2e2802f16be077420581e105e208ec09281350a8e23ac36088ed160d16062e38580842b08543ae45c7895224aa2c0c7990e762b843cd44738d661b043c9412d858a2c642248c3b080a04b43238b3705e20c3c1c9847316ca100624b8cfc825b11242028b19005e30ec15e80a70b920e2c18580e11702076c1f5812d08e603344ff42c58c8e0aee32289bf0de904ce4ad86b3137223aa081ca3b04da171c18588028153074400940778cde219c54685c50d2e170c0178b5f03c20b141d2401d97ae04cc245801d173e083432381030c8a01dc0e982870151062e068818a83a708145db8047003e2c140dec1d11986100420d82ba827f15345fd8b46815308ac359876680ef003c6b2840b05fe01143158c6b015201da081c20d173e007409f8287040a00dc0818644827f08ac6a6866a820725141158d4d11561d9204ac4550096074200ec01d17ae025406f822b107a197204ac133001e00441068b9f17ae209400581d3003a025408185c71a4a029a081c00b0b0229ec09f8103037919763218b9c83a7007410681db0c862e745eb80df045620f2099c20d147607740ed802f0026036c5eb401d89060834337801d14760774331802f0d2d007624186430c8a19bc5cf820d001e00441f085c3140a209433184490cba04cc4af8af3003904ce337866303a600740998609032e2cc2099c62f0c6a04cc2c24a7b801616040a1404b81fe012a158c3751985062e07f8b05040e04e4056818b05612966086804a906f006c41b45318a1a14c43d9487b954e21ea52bc527134207824fcc2fb16dd27ce0178a390ae222d418583030026330c0808cbc93cb15bc1978a929133030416989f28fa311dc53587fb036a16c468282ee827704e409d857f00151b7e5c98cc282ab19c41648c3f0566198c65382cc81a7034c08081548c2712a418f45e78526177e33585a1893a19121e3c667078e1362299c2a105cd098e1318265014d05ee25284a30cca184c0bd86de89df11b418f43e984ee17321dac44b13d20cbc462800906be0e541da83e889db11d463042518f7a16843df41cd8a660944184857d0fa200c427686af09de07340e18a03039e34ba299c03109da09442be83090fa231342e386af0232142c59f81e5044a1cac396872512d62f22277c72b0a661cb2128c03109da177c1288b1513a631842be8309189a17441c88d67140509462be8b5b08d2177c01884ed089e) (q (ReplayFast.packedGroup 6 0x1e6c3bf89350f79032e000822f1a320e5c2c4865101c9007624180010ce6032c2248405003a1abc1858b55061f1724539401d81962c6432386430846007418784018802109200ec0010ce6120c32388cf0f6e00743de8505085f24542ce897c803b1cbc00086730906191c4678b3f0892101458c8425097e2d8c1e4801d039510963408449118a2742211c4830196112400086470c8629d42ce89d50d7a0ed4142830f990e103c62c87dd0e890a162248483000229d44ea8405050a0c3c19a8b36876b28443db88af0f81032e32280010c8619cc32380cb083a2cfc46783b50e8e1d743f3879a883b2a3c00043ff87e22a02065c6450c86191c06583b5876a0f3c1ff440f8fc2176468b43ff8e8a34f43cc43cf8bb2264462443b58e661d4461b8a6c8583155c3b9420184621e82000c643000102de3c2889d116d02163b3883d0e7d000632280b70582182c0428001189e0ed43b1876713b210ec21c84d909b608021dac645010a02dc00083b50f1610f43d643b5989e199c160860b144a17ac36483ff076a11ac21d8439079d0ffe048800113390fd64c187ac876b0214048827c816f191404280b684fb191c3aa419d92f200dc0fb415d94e21b920a3c0610dc904a620786f0822b344432240ed8e5a243439340858c861bac160866f02ba16f432280ed010a191c08a8129102610fc0f7819d04fa22cc0a3427d8a9a0b6c24b827d051622cc2ea8b410fbe18c213ec7590aae1d341f18595089a2bf456e414783ca1d6c3ac831510360a1c20883b482530454160815d0b7a19bc00086450252086208ac2c101da0574042864700020452042c6470b7a00040a3856d084a238c537827d010a1d2c38f81c310a109f6214895511f902162b6866f0b7a22b432280010c8e10940a3841d07de238c1fa84690cc60ffc0b7827d09ee02142ea88b3124e272c3a8441d979a1d3a0aec6470c8a05740008115067f1104409419d85b612a40ce429b8eea1e243c189350ee50a4625c860882bb03b416080010c8a05746be86ef04330ff440941f1804201620aec2c101da1914323800102ba08643b181f10ed9086632286470a52182c148833f0536086465f433f820e0a6c143828b0ea212a453c888485370fbc3608725134621cc3a8429180020a220aec2c101da1bac322864702ba1e5465f86c082bb19140008647128e0a2430584cf067e323414582910ea21c1421784a90ac2351c33383170baa0a6c4a986c907a2057219fc645051f1b0437842898e9e026c3c14219851e0a441f782190f3210bc25483ab0be6199a10cc507067e1b8a076c64301d9085e14c8b7e83df17542ca88ba81db03b432381b111d503b6323895b05120b040768219084a233c37581ef0e36216c39941ef91d630e40f741f18ed21d2c620871e81db19140008abb0dd603b43a0874517221cda076c21701da18f400a81f081db03b41f78641038a1ba2076c74f038a03b21ffc8db1ad90a2632182c107fe0a2410ccb3f18a60862144c41d05820ffc323895b11d621a418a828910b22d02144c64718a60a24322441d85820ffc323856d0c8a108c20e442598a635fa20ec95b0839108e1068b3f16da086220ec6c111d61cec63884d688131e2c283878687ff0004322864712b619ac25487830f2a1cec3cc84ab0ea10fae39b855f0e81010e226856f00850ed633384ad095e21741238b0c848b09142c843b3813a25ca1acc4b7083d0d261a483590c0228021acc3491a1210921a4c32f13ae0d221a6c44d0a9a010c3e4434994021f6217dc2fb06921db43f0876e86930d343f0875b191a0fac1a48208869b1d744598c590eba0fac1a4c4970fb10bee3b489a708c10bce10b88d28583190c16042f18976007a160c6fb0c8e0b0437e42df8ae22ecc5a9819907650b0637585d911661ba215dc93b0fc232fa13dc09d140d09e63b487b50f6e2b843a0426d8d2e120c4fa840501062a5c28182f10c321502113c9350f25081e2ec8123916e1912055c3c9118a0cbc023887710aa132402280091295000637580010c8e191405b80ab10de1ba205bc49d0de902ae694876680e31ea42af8776803b190c00e40018156120c038866f00022c642248955016e081c5a585bd159e048c27e420789060004224840500e202ac4aa8b190c8e19bc3218cad16960bc428184fd07b6125c57c82da800301c405b8000833b1d443cb88ed116503a639087250e56030e1f88ada816f19bc241844f016d00060008647033a19142c7810280e3030c58c848308921014055895500022d2c07486af070e13ec3218497140212f43238071021e108c11e82070406107443d40e981862c64055844912aa2d2c0008483080a191c1368cb505f6007c13c8497044e286c022800d01d201c213ccab5083d03a6197824b01d221da113c3c9044e1082136c0ab01862c6422489551696191c2418405070e13ec24b86430b01089e24b8070833b18a439282250eca215c3a84125824a1b040bf87968267163c0818c1a825b1c943968a7f0e5d030e3218802816f0f8c05285030106101a05ac00d0d6d02ae3238001119e2cfc1e6401d8b9e12d2000c6eb0c8a00740008a3b01562da44a2826d04aa11cc3218b690212181c145812d0baa19942b987550b8602da058c76d0ece1d944b5876a8157171c00ec00104f609e441280ab0002) (ReplayFast.packedGroup 6 0x2d42bf8bcb12662fb213ec001036e15fc3388831075e34b4655866315fa066467a40b78c8a190c1368133016e0fbc36d83f884db04cc00e80010b5a08665cc803e842700040db86710b6e32ac555819907c20ebc1708a72828b02fc15382ec8267000400e8671026605144de88d50baa1914103c8b70de90516099801d0aea00040db8671028a0cbc41883af04061a7431b8b1f07b2007a101c6cd0d4e07da0a2c6ef026605120c4c7a90e822a1c3ab414580fe0d2a099c01d0aea000433885ad0266120c224826d17460f8453941338dde007400085ad04321912087c2a105d5031e119800b108501d6227836680db2b24657405b860601b2013c4cb171e043c09f8208803b191403a8027000204cc02d8d231a3203644d4822f003a0a143d7843d0f1a107466389671986196c1c58c21057a031c531858716d200dc536879a80b7191400e80750f5e1cbc1128285026607940138001056a12743598667189e190c3e08d350bd6262c02d80b880eb191403a801d0c861bd445b843d1535048e32381158dca03b60a286e880eb04cc013801d000201d41398d2313523464117841d198e259c06c86450cb60e2c6108cc303a2031c53185871286084c5a88ce903f1031e01884551ab60dbc049cbcb037101d63228643004e031c03a80311a2101d608a80c7093a190c09981e5003a000415a85df10e220840768c4f0efa262405c809300e90456063849d0c8604cc0138d350ccd031e3218133004e007439380c7131209f2063c9b70212079408c81cd05be2e3c3d585e10cce05fc04e80c70fc5043e3bd8737131a1d32013c027022a1edc32187c114222612013c643021e0004013822f1a3209cc00e8123040e1ed4438893b184a0a1c40c820303122eaa103c6430fc21bea091c643003a081c3d489a70245081e3218001003a043c01389a91a3203441038c590c8a1f8445b87ac840f2f0c08d84d1020e0a1c33f8cee804f007401387a90c86081c3da40278c8e190c08a87e1004d045600e86430dea045400e86f50bbe0a1c0878aeb000102d60008233089618ac58280b519f104fe1e5817a821f0074323864317c604fc3218423003a191c321810f0fc2179c3ad42cf8e7e29243c942af8db61e7c59f873f0d361c9a0cec8a5092e0672142c4450f5d06ae24e873f0eaa263c3ee41718aee1e8a099c643026504fe3a387af0bce1d72099c01d0c8e132c2d0810f99a21d5200ec01d0852043c323813303560abc09f817083570074214810f0266191c32188fd07fa010c104844111f504fe0878001003a10a409986430ce623f41fe8043101a15f410485cd07d20a1c060883905d606ac5004133800219cc24186af080a1fbc185830e821f190c00e8285021e04cc09f839709120b3c00089a9045e0084564868f195d0e5e00e810f050a04cc16780010ce626a468c822f199a29d43d280c10d1d0b3e32381718882236209fc8fd003904ce00e842911fa0ff409f8001046619cc09984f9090e145c5a18bca827f00044d88a008267000411983d707ba0b3a087c285003a05c45088133000219cc2418429086e2c640878405027e233462c8305079d0e1e1168aa282e300741428133090610a4000867302e20e1c58c8955027e32d44d8801e870f10dc00e42cf9796145a0b8c001021e23e42c74133890600040998d19045e29d44b38171104a163a142c643003a0a141ff8110850b0a1462c87c9003a10a43238387059e11744c48397167e233c65d871b12f61c021cbc483000219cc53a859d0c1e292c3334387803a10a41c3848316320a1462c88cd0f9200043398397027e2da41e7ca730b3a173c65c83170a610e5e241800114ea275435e43878c860e5a142c643070e00741cb828500420f3c3238c87004e26244c8871a879f10a43db87470f821e343978507087e07043bf832f0fee0d62142c387072e191c1428c42872f191432383cf02be00721c3c643003a0e1c1cb83ff8c8e11041ff4397803a0e1c1cb86450c8e0f3c2008b18870f04443db87c10a0e0e5c00086730906057c1c387470e5e0704217850c872f000433983970041118631580471776007a157c2af000209cc584445d8e8e1f043de80790e2d0abe000867304e6346411780e11782030415743cf899612a43cc83cf0ea110e61a18720803b0074377834b86960fe2211c7e10e890ffe3c588fb12750e1e2a68c0b169d09d63e4803e82070fbc48c40cb8ca21e9200ec0010ce6120c06586af003a11245aa80a70b9209d200ec00101960074322864302063034096cc59124e1bc2081c001019619cc20e86450c86191c08180270bb204b449389890ea1040e081879a8197007400086430ce6120c0658b190892043c099813f16d229cc2e78a1b183a108209fc449080a2d541c384f9097a090c65c413388922c64241800114ea346401789d516b1043e22489551632120c00086430d022f2c00f810f08be04cc5b483c914e6173c50d413380021a045e5844912aa007c087845f163219cc5aa8a1b0415032e3228643019631644938c1a8197032c00e86450002190c323813f026623e41ff812c82671914321813287ff262401387e10ead04fe06586450c86191c3db87c10eba1e6c1ff872e8197007432280010c8619cc2418a751a3216740b88d4b027e032c46684230a1e1e5444787b28847))) (q (q (ReplayFast.packedGroup 6 0x1cb20b2c3e30ae62cb20adc8f5063d048e2b9844f19e6002434e832d19c223c203ec43307e21b04493803b063206142f9401d800200740b2807d0dee00740b2812302b608943e4815c82cb1bbc00e812302ca1ca400087b918461ea44e1811f113d059600e812302b6089400080cb003a048c0ae8a11169e1574094816517d6343c157831e82b70004398872716061cba091c6ef003a09d409186f682ab209c24d4133924e0c7a091c6e5044a00740918b4f02b9048e220812910260262063c1b70aea031a00ec01d044a1b9200ec01d0ddd047e3258b56803b007436d83cd0c7e0fe200ec6ef0dca007408f412188de0c7a08fc44100021ee45068757149e0c7a00ec01d021f00fc2a886f881f328343a740e988de291a073c64b0ead007600e8146813312dc3ec401d803a35f41fe84650131032e00086fe813300746be83fd081a14a4267860b0e521c842af809918fa1c0421c891f07a20e8c36486bf0645026600087290e62126c4e0884c81030994087401d828e007447e8a6f00b101de33a81b70466051458e401d91fa007463e8076803b000400e800b006608844c38079893618ea019c1b70aea211200ec00111f21b9400e87870e161e2c2048c350f1d007600088f9003a1f0c3da87150936290c31e8222803b000447c801d00661ee44888ad9006b0c7c3ab40338a0e144a00ec00109361ee45bc898480030074000812304e600cc01a85bd144629d446e80e114ad01de1c38058806b00cc040801d006a01dc37b4035800209cc01a848310ce1a4c34b85c3005e2d7c1d281e080ef00cc0408643003a191c322803501ce01dc4b280790e2a1c2c38284ab0e0501de000809900ee16dc53a40798066020400e86430196026402c802100f211043c5407988821ce403c8788819700cc040800114ea00cc073859d006a032c28a4077800209cc03b8d79054a28042a240e781ce08b405a40e7806a1b8a05ac8fd00b102662448001006a01dc4d4822f1af22f2c3478ac9129221e42fd8a6281031bdc01a8081006600741c386470dca026405a81fc819715345bd8c0b130d0266372803501021914321864701321c3438a8ac1193502662b089ad006a00741c38098816b00042418673089202d434b8661018220e42818a010c4e0d0204cc5610c8e190c04c89850eb5026632280010066182c3218483056a070c0658697018233fc2c7896d0efa048408f81790f32026418c80f8819700042418673039502d624180010892101451f86930ce6198c539827716d2349c65b8cb905b2146425e89410485020632180810c89028e1508924810300d404087110e2a1c2c28383ef0c82191c56040818dee158401a838702b900ce32280330c8e1bd4373849d114a1ba203bc001045e34641398671006a117c17381b515e900ce00e8123000208bc03b82730ce200cc2de83990cc501de00082730ce2259c6ae4033800200740918671045e3464322803500661bd45188d7712ee117a019c001045e346401a80330c42032a01ac01d00ee04cc05a8001003a01dc2de857b155623443388643036e24c467d86450406028c41883af070a198c13e848d091e00d434e8c8b01021b3463540b58002007403b85bd0af62aac33881b7126208cc5e582e710820eba03bc64700ee007407380010b5a002c0aa80b501d21bc20aac0010ce209cc07984c5150a19b405f8697059a2a2a074c64509520fc4321801d0002039c2d680b500ee163c467864112d2141c44040e78c8e191403b80b501ce1e4c39d8a870ea1039e00e8077014619140c488cf0c860fc4254896d0e8a22943ad40b7894224244f140a3800219c4139823501e61314542864701461a5c0aa8001036e19c42bf8831075e291203bc001003a190c07388cd016e16b45cc80770a221eca03bc643003a039c05a8001016e16b45cc88cd00ee14443ca407780ee007407380b5000202dc2d686450536056c37640b7803a039c03b8001046606dc33880b50c8a040c05b87ab0f1211ac5c1877b0afe20c41d789770d2902de00e80770c86191407380b7137210f444e40e797b6000205bc0b5128a007432280e7016e22dc11340e78a52190c00e80e7000208cc0db8671016a03a4139886b0d761a5c4d88caa81d314a40e440e7800208cc133829f0d2902de2bf88b70eed01de0008233003a06dc05a86430c8e19145ed88cd016e16b4241869300ee03a4073820680ef0004139807681cf012c5cc88cd01d2039c09d80eb14c223b44b78314816f000400e864317b6233432282330c8e02d405b81c90e56081e6bd8796839307243c988ed116d072646683f1040e0c544398b40816f00040db867104e61af42e18a44816b000400e81b7016e02d42de857b0c862aac0998203039209f2101c0010ce216f4498892c8393007405b80b5026615ec2de8001155619c40db893119f625fc34e89c5125a0fa41014133800219c42bd86430b7a33ec6508212816f00043388273046a13140798a8501461a5c33181db01b6237406240b58002007405b86450c8e19c41368133036e0b7c4d880b5000208cc0db86710392127445b866b0baa0a1c17382ed040a0ebc13b890708c107265cc8001036e19c43d487270f56181411288010392167453342df8c8a191c321826d02660b7c24e88b70d66344c4538cdd06290b7e4dc8206816b) (ReplayFast.packedGroup 6 0x3e401a80170ada289c018812102b62e1418f88f50b3a0014519899b0ab60a8449680c90585056e07c822882431924361899e81f3005c01a8c0d028d005e0ad80f91316005c37781870e4e09dc0908754830f005c07c86ef0876089c0d2830e80ab106402a415b856a03e44c581870eaa192c0ad418781f2262c15a8223030e0c3a111c01701f2262c1118227887605da111c2b50f121d3c38580ef11e503e600b860b044603e411382770f0a1c9c090c767024222fa113c60b002e088c07c86db0dde06963cf831e81f31bd408c81bf01f20694238835681f303e414d42238362005c37786f5006a15ec113827d0c96088a113c43b036e11820d8c1ed0dc9005e37a801713161ba432581b084470b84482831e83630c7c24e81b10ccd073e38a896b0e19061e13e821f0ab22c2c32582e111860eca0adc7ab0f5a03bc38740f5863e018624e846d12521aca00bc1cf002e01843938725037e089c4364061802e073c08c860b00c2088c32581a480c3056c00b81cf141a03d4030811903ca192c058847d090503d60c3875501ea1a94413415b802e073c01a857b0612276c0ad822384fa0e8c45382e082b715ec18489db0162317c3ed40f5862a33aa00bc1cf05b200d4235815b0e421c9c395871f0aae2c2c1238afb002e1ab40df825b0e5604640f2864b01ea1cb20dfc71f0e4e0abc38e818709a60d5a0adc035039e0b64235815b04ee09f416682730aae091c57d81bf04b609f408c81e50c960b84284822282b7056c0a3425b8c96096c24e831e88fb13bc45f415b806a073c16c846b141a079408c86e90c96120c23e830b0606056c2bd88d112ba01140d9801300562f3a241c7ab13720fd45cd87ad0eee1d9c33486cb013a116c12e85db161911f62bd851f02b716740ad446b8af60c2422589eb17d214d432689c7002635c40988956839f1b940e780ca88cb209c170423388d222820e7c1cf006a15ec119845d036e253c34d84610e7d073e01a845d08ca15ec18489db036e073a232c57b191d117650686e8846706dc01a857b08ba08cc32581cf928a073c232429d86162862119c29f046615ec3158a37160a192c51989130a6a099414e88ff04a511961fa846183820c7a22eca0d08ba15ec3ac87550aae1d3418489db062a21b4647875088bb07940db82b50af628343ac875516160ecc3ad85ab1066335c0e088268767206c45383b310b9084e109829f02560cc4316443f84a6274c51f412b8da226c44144001800204aa161c001058509460008250887300045f944378002193a219c001092110c60008492885f000433c44238002174220ec00112a110660008aca881300044f64401800230ba1f6c00107d90ffe0008ad087f3000461941a78002069a1f4c00110150f5e000843087a300045d043cf8002227a1e6c00115ad0f2e00089fc878f000450a43af80021fa21d2c0010fc9015600080548637000418d43a3800230a21ccc00119210e5e0008b2486db0004607434d800233021a5c0010b3d0d060008cd2864700046594319800231da187c00118c50bb60008a3c85c300043e142df800219da16cc0010cf50b3e0008748859b00043b842af80021cc214dc0010f1d0a0e00087c484fb00043df427780021ec2139c0010f0109b6000879c84cf000414142578002172a10fc0010e31039e000875e806b000401a821f0f7205740738c2d119a1ed424d866715de1952073c001043e1ee40738728838312740e040358002087c3dc80350e51089e3258b40844700043df84130d1a0db43e180f581ea2172109c4491362084a10fc15d043e08862a8803e843f057437c41c996f600fa0b9c675180218bc31883db19c105b65c680128247113c2b983e3024607245ae817302da18dc34e80bf1a7d085e2ae85a50c7506fe000877110b61d7a0aec0cb037e0572109ca01083d083e14986ab0cd506fe37b855d037d07f637b81bf8b4a14520aec1bf00021f1437281fd0ede09740ae8827190906fe0df81fd02ba083c18f81871a9e31f40a342078892081a03dc47509f601ec2338827152a232c202420f837e04640fe815d0dca0c7c0d2c0010ee21d7c65982571166024410f8a6502fa1fb435a81a483fb06fc0ae86e5019607f45ed8146809b014402641f380021e743a481f3093210620feca0d03970c7c3ae41bf82ba1b940fe80010f7200d6506803483130c7c0df415d8dee032c0e586e5141a05740c4875d0ede09743258c84840f15d408585f513262abc46089af14022cd4210418983121f6c3754189893631f4375820f0dcd057606586e503961bf40c4801d0aea06dc0ae8207137a01c410188f4840f06dc5ed857502122514239866503820b3a101c59d093636142fa8c7f1241070647a846d0b3a0f1a0c4ca0d02ba157c0c4875d169e2a0c64c81c1069a1e6c64d820683130074101865508d2062437642078a521e6c0af803b87e212a449383ab0076313c2f942038aea167424d85f51679072e0e586f681cf283407341cb8dca00740e582030a2a28442b089870426081c3ed8706842723d4387420794b6048a101c00103962de428a41cb8dca032c24d815d0ac228340e541fd82ba158437141cb8c961c120e4c6750ae6048c1f189c916b901d62b983e300e9070e143890a831333fc52f8c44810303040404185852600e410b41798c96)) (q (ReplayFast.packedGroup 6 0xac020823d14d21b02020c1030ada025c08387d311c22324105402b820609b44458782802f001c00c81f2800f001400c803500aa005c020802b0cea001c15380bf003601dc2b68897021a342c4cd87f51a56020430d8540808300d400b80550032001433a8007017e01dc0158121054e006c2b68a1d19022e140da801300ce0a8c08680c90c362d12015c017006a01540378186800f15b434e8baf164e2f4c229801f06660efc5d484f90a0218bc0438534800b051c0028035003201542b6801701ae001c155802b047a1944102811d06060102015c01b0062289c2b68a19012e041c1de8485017a082c0578a7c800f001401a8055002e006406b82a90ada00c4325858f144e061c34e801f0a862ecc5e983db021a0ccc5ea811d07ce004c351800700561674635803703f6094c12a865714da09b206bc03500aa00c400c80170ada289c0c380d71432025c24285d50bf61a741de80bd100a29f206bc121086d015e29a816c800b00d400b818700aa006402b8005028d031e62489270fba1d42002c0bf003619d40188a270ada01dc44b8121086e04346408005023a186c64b854080df08a421b4057802e19d401a8055144e00642b6806900de031c5c280050a6a1214060805705d6007c3138abf0b71031e01a8055002e061c2b680a380d210da037c03500aa00c400c8017030e163c34e8675144e15b406381b7143218dc06083db003e020408288cf17120c5c423890f0e49006601a801700aa061c0378019014612fc3ec82ee814700d42b6855b0d3a007c54c8acd0c2a2e1c558818d014615b431983471159028e2df830d023900662b68a270062112408580a3003212fc4aa8421001608dc05680a1166a2ca409080e302c6035c5ae8d49002610dc044843e81c715b44cd8d011699028e2b684490216156c34e801f15522b345588121086e028c29a85c100563522051c56d157a06345588543155a266c31980e302de13cc21f406f802e061c02a86e5006a070c25f80bf0032045433a856d0ab603b4150869f103e04841c4806f0472028c12a8265170a0f8461e82230a6a03da111c659148e0a6a037c04711ce01ba0e1c1150cea15b42ad801f15322b3436e8ab1068e047208ac6750ada156c51381150d3a007c5678aa90a8606bc5588aad04720f4208ac4490cea15b405f84bf09fa10845ae8d01015a223202ac05503fe01540e18187002e00d406e8115055e1c8c392846f0db1045606580dd0dd6097452840558dca1be414e826303860454111821f00aa192c1cc82e10cd20a1c2084223847e192c40782c303ca088a161c7610e0e1cd43b68557118506a626f84e103510a7613181c3002e032c177803508921bac12e857b0cb2195c234859d057a101c20288d100560a72131c017006a061c06e8263067e0a6a131c0e901ba1bba0e1c1c303fe070c08a801704c60b0c177c3fd00b10b0e25f80bf0cea112469384fd19523202131c0cb038604540c382630dde11bc1f783fd07ed098e00b8675006a112413182c3061e12145ae8535036a0bac27184f518da1754334828705ce08e44ef83c115650bae17782eb053e08e2187c4490cea1a8415e8407003e0cec0d7808119710b0e22486750af606dc16186a1057a101c040833b1971070e0e180ca83df0b6418741c3802e00d408a818703861be400b82d9006a1a7c33a823f03de2b642ce85950c962bf20f7c0dd0cea0ad43c18227095216ac2a4859483871be4187857900d2037419e8675056a08fc37781c315b216740f789270f3203bc38641c38cea16cc59c81b7188a2e1429a85d5038619a2187c30f0012096c22680dd0af20f8c33a836519ce0cac218801f035e0202187c25b089a037433a85b3036e311421880c1076e020216cc0bf0cea0f8c25f844d0a010b3669982ce85872d740da84850a6a28cc31c893109be0cec55942438eb2155c3a640c384fa09b4061827282a31d643a880c30e990006224840506160af451f8151097a000412183810b5630042cd815319e107ce0c381f304da0c8c360425b889a0f8c33a8aa509f203045008535035e22c20d6c105035908a62b686490b5617e43eb42238ec2088c3b642278e1603bc3c542238aae142420983b283e7117437241ed8cce19a42f88297140d06fe33a84b7085a06fc23c8534837f19d425b842d116206d45354187863e06c20b9c27d04e609b41cc889b05c103e62ac85570e1102de29a8083169901a62d58172802f1bd40ad8035002e00c451380b700d20b642b6849d01f20b342588667059e17545d98b27178a2f4a07cc035002e00c451380b700d20b642b681a50ab60f9407c88f50b3a153c52940f9893a15b40c380f8834b251402c41878ada289c50c855b0c962ac41c2801f1ab628d46a088d081f323a433385d5012d02de034831f03da06fa034c6f501f201a405b843d053502de07c8069093a00d400b803104e6110c35986670baa02dc10f856b006209cc5b08bd2816f0a1c0188a270ada031c1a08b8503e6289c50c800d0ada2e1c32588c1076101a607c8035002e01a40d2856d030e0a6c11180b704d9088e0ce8c0d059d01a607c801700d206964c5818680d300d40188a270ada2864063882708fe0b3c034826d093e061e18f80e680d3156c55885e9003e01a4233831f070614b407340f981f2056e36d805881f3) (ReplayFast.packedGroup 6 0x6fe6a1871683570014087822f0222158c16f800d0355068e002801d0a9a043c25380f9037e323c0ad40f981f21dec2b58712803b1ba400e80158dce00544bc401d821e1ba400e81a303da07ec21b8005045e2c441778007800a08bc2268c0712aa0024657849505fa001c20f835f06f60ddc27384e9179612ca0fdc2df03f60a1c06282931a2a127439f40c5800a08bc0068c210022117c358804715be031406f860283f719a4359898e83db00140d1801d021e129c0ad81e901d207b20f9c6750af211341f188b10b2a0d940d78cb083db1e2447d824e80d315e416c806883d30014253822f1af22c443a98861195e011c21b85ab00d2300428d8c6d06f6338203fc07f00b1068e00e840d0dd2043c0d184cf007207a40dd812b0e8e0dac0f641bb800a12dc1178111162206ec007827108f22b4c43180230052161c233882708460de446541bb800a08bc58884b7184211dc4138209050e08140dd804483d31ba420681a3099e00e400e810f037e074c095873703d207b6413874483d3179422d81ec83a7001425384b7045e35e43a98861162232bc0708a6b0b7230840ddcb2106ea119a006c005045e003413886bb10c606ea0d5c005045e30844138209050e08140228375000d068e00e815a82f3076c0024163800a08bc25385790ac6002465782fd064e001c50e851f06c20de43fd815d8c4e07e200ec0050dd2043c0b181ab0892065405380111842033408b86f9006a17c451586890d6a00740718178822f001418489eb02ba0e9a00ec2b5023206040d18c59041e007416a40cd800a11240ca80a70022308413780e10cea14d40da8ccb02ea045c3fe80cd111228043fa84030d42248c1d441ab821e074c0ef81ab1a29077e002822f12ce30840ef81e90b0e324c21b41e9800a27ac1ce894283bf060421b41d3800a043c25381cb8012006416241c3800a129c1178967184214d4008830b16e232bc519843706ee0dec29d8bcb08bd058e0878163058a06c622484b701ea11d415e8407083e20dc19d419f821e058c1624197800a08bc4b38563184232bc531847b057a0dd420d8974831305ec0c0818783d208220c0c82d000905ee002823501be077c62b882d08f608740e941798e1234cc39b416f800a129c11789670a6a3084185847b08162dc4180416d99861ff20b1c005061227ac1d380b502bb08cc444403d8ea200f4399414780721cea0a2c005089e16ea09fc005046a12dc2168b39148229aa01cc293038a00e4452412f88821e22095c7590e860a4c0e28d1300730a640288038822b001433a849b046a06dc33687d11906045201cc039140d043e08786f682431f245bd8b9913620b64290411d800a35e433a822f028a04562ce849b180218d2088c005089a255424a8358820b0df41e240f78cea0014224819512aa03dc5e582a5097a1a8464e8cb70902035462b40f7800a35e41178449032a117c651801113aa32dc52a8a0081eb112423a840701ea1012054c00501b603445ae80a880a700140db823508921634262805307c212044ea812f017e1a846368b1b027503d625b895506b2319c233882711960dc417a40ed84b21eac2698808816b11ec516409381d60a1c58040058196001453786e5101e1bac002c0cb0dca08940024035852e29da002c03502ba001404980310169024e00281fe80931e6c01e8746803b2a7452e8744800b00141068b3f070e00d40248d3b003a1a040494005800a03b4078c0e90ddd03b601a815d00621bb4071c44700b1001601a804901320bbc25b800508ea109451f40d78c2a266406440b991ea19542378784809300d402480b9167e035c3938725102e0e1a06bc22501730694024c0b9070e0b1401a815d0172001416f80310ade185419785d50a8e19a43338197050e125c064823913ca283c0fb80a100910326197856f10ea2b8c21340b9800a00d405c820d167e2fac29b87f1169e0d2c31d40b98dca00d40ae8d3b0d3100d601a80ca813b1134020841e812f0d040bf406f931a0b3a01ac6e5044a00d4395806f03620dac0bc40358df200d40378187111e1bc2043c6850de100d634c81b1047e01bc01a82b5000a0794043831f01d21e24109864b0e2631643dd85670cce09442f084af0c2208240cf80b8810f06c40f2823f00de0ad40c385dd02fe28ac33384af0172060456a84dc8103113c69b4077885204442238d370efd00d601a80ca80df001437e4035828e1b9401a8387034a00d403b806f05721eac1b58d7280df103401a80771316079415a806f1976111407a406f870e154c2ee817f0cce01bc02c4077931600140f282b50f5e0a140308005031100d611281a5010200d43d5836b1ade1eb201ac081006a079415a8087088a283403080770eb1021e01a8119056a154c1b585dd02fe22dc3338287141a01dc09f862d0e7a1d341bf80068103079400282b50f5e0a145068061039501de14f812b0c5a13041bc8331000e25d467b406f894612942ee844309aa178c0bd868d017203c4124832080cf1d5c4808754809f31bc3338c27013a30642fe813f0f261ae418e804e80ab0104225841f136217a2020c32706562f2c31640058dca0894002402b88da1e1200cc57908960e9c18489eb01160d9c1ef8432802f14d448d8012800f0c9c48e4005828e001400c8055030e00d4003801711fa)))) (q (q (q (ReplayFast.packedGroup 6 0x175c66141518ae623040a24149800a0f8c2b9844f09d617d4460814519862d7449e8b731b0904360968007019a04346be8086826f10042378288821b051c227813700120cb421b8148817b113c1f18573028a043456687a7077613ec5da88e6814b113c1f18ab7014a140c05e84588293113c1f1857308ea01ec0a284bb1599051e002810704621bca09bc00507c615cc22784eb145234e4086814519862dac5ae8917127a3612096c005000e033433a812303e104ae33a80bf0976273a091c0050246050459c41258eb61c14510875681f7175447540cd819a056a039c00716ae0d340ce807281cf24e400240cd800e26f40d240a7800a15cc1178651006224e462a8c79013703940b481f8812f0014118804a81171fac033846d0f5e1d9c49f87a880d301a4045406f9ab20012035cbff0009018e32a805d95ce100200ec49b0caa11b43b387cf0ea9001e06586f9003a001c37586e905161aa200ec6f9000e01744ad801d021e018c374806b000a1d2c39a8763038a0fbc140881d0e0e09043b6406380ba043c03786e900c600142d5824111721b9c37680fb0dc501be002800700ba256c087874b0e6a07141408707048221a202ec01d000e043c02e87590ed601bc04b8b3b0f11025e3b580dd013620243cb846908922554000405d80ba025c37480638516018a02ec01d000e017437586e900d70964528405d800a043c2d5858b0c160074003850b117201ac51580971366091c34386d700ba169c573405d800a16ac45c824102a21c143a6844700ba0d0c3aa83170892255420f81950002300450081a9014d025e00386ea803b1be400380e712b6209c0928827012e133c00e868501990496475881b10d214ac18a82f30e89039e07386f881db355c00240e781ce007404340e7812e133c003810f081a209c06685570ab2039c12188bb11661d82073c005104e301c38387050ff222ca066c00705b61bec284885d1036104c13f40c3961e001204bc15b003b007408784ed036207fa049c2d70e890076003801d00df1d64076876a803b001c0cf8ceb0bca209c4034007800a043c00e827d0126025c20e828300de05fc45b8667050e0d0413b84a9045e09b422f86b1162203ac56f83e901be001c21c406f803a09f404b828301ce01bc087801d0126025c20e80c3018e10da061c8b704ed025e002801d01ce09f408784a7043e0b3400e8093021e025c06681e9001e030a066c29b087a09da04bc01d021e024c13e8097019a0374047826d04e610d41674097800a007408784a7043e039c13e82cd003a024c13b849d021e070c13683d700d20fc41cb4093803a039c13e810f0126107414180970cce05fc1438341052a04940dd826d07da0ebc1d582ad0d22119428482451039049616f80c50745025e00e827d01260a0c087809709da06c40bf8341018e05ca04bc01d01260a0c13e810f012e001416f841d001a308433383a302f602d42c381968127043c00e80e7000a09f4253821f0ab234cc167827d104e0e64170866901262172063c005045e259c0638c2080cb001411784b70222037c42789b118ae2b7c01187d508ee2bc42334057825600e60b78038803b1ba400e805700ca04b43738293024904b6032813700ae00740878087000a08bc4b38c21025a031e18580110b6a209402d4065821e007403281368147006c25c841508cd019604384ed03fd016e00288930715015e00e805b034a015c043400f800a35e411784a70af20024032800f04e22f7465182fd17960c941b04065800a129c00485791af219d429a8c210b2a22c418381af06c2276c6584057800a043c04780c70baa015c0608271005e1214574840b060605b403280a280af001433a8535028e0c2c3fd8057002605b40da84c7086d051e002853516e2149c0708b5d0026102c1f08cc3073e0ddc21b408f800a19d41178d7912ce14d4610830b09022dc4205839f19860dbc2938bcb03b20ba417380bf19c101a6002822f12ce2e2a02dc10f003a1ba40348137099e051c34280050cea11d4413805b0a6a023c5b880d9061625843ff87fb036a05d40a4817707b6007c25d8b3282ef19d4509829109f1023e02d815d0a6a023c0b6c00506160c0c28d816c811f001423a85270816222466183e106ea28ba02dc00508ea0304138802f011e102c574805a82bb001429a838a826f00740d24069800a007408780690cea35e409580b30a6a308409b84770f8e125c25c84bb0cce2f2c00f85d5035e29540c9819a8167001433a822f001e030423c8ca301662f2a09bc005094e002441385791af219d429a8c211162165423b8307035e2ae41cf83b90c1104ae0028d79045e259c23a853518420c2c5b88129873e0ac42054069821e007401c8827025201a2045c57908a200244438005001215e411787fb18422f7417e8367162e057428f40698f061e1444e886c8073001411789670a6a3084185847b117204da00ec6e9021e00742a6803900d22e3c64787cd08de022c09586e70fba2c4c32a860d0a561ef2095c005045e158c003843681170074034854d021e2e3c647803903f61ba2034c005007200742a6810f094e03e4647800902b6113412d83e300d2339c1b381f30862147404587fc807300742a6840d0dd2043c0d18b8f191e06ac0bb84cf007204ac2a9874682ef1f345d886db02ed) (ReplayFast.packedGroup 6 0x1d842af8768806700cc00e8987006b005403c4033800a00740058007046a00cc60180eb002a007401a805116260faa028c74d0abe1d5a01accc51626258a00ac01d002a00d44138007169e022c3f5846908de1bbc028858b0a5207f43bf807d0f3501462248a3f085e101201ac01d03fe209c00a801d00a20174031860b0b16001c294803510121baa01ac03508de100432982e30516024415f83ad02fa17ca02ec345149e1d3a028c007002a182c413858b0a5201744ad806708921bac47588e900a226cc24b85f30842060c0be803703ea0ffc15f406792b6182c2c586b30131017600e8007015600142fa84490d0206544aa891715f20cd42f7815318ca27c201ec46d1121005600e801503fd0086002814109a226c435e85ff00220dcc2cd809702ad00560038021003a00f42c4805d104e019c00a807a80bb00141178651177a1ac40dc805d0089019e003803d004200742c48067002a1ba2033c005045e19445de8c9f0372330c02ec5ff170d00f6003801d004214dc00a805c8043209c2c5801d000e14a43058067007a16740108ad901350086002803d0b5e1fec48b802f15a6008201ec067000e182c413858b003a14a401e87750206293404dc77300fa1e0a03fc5f50aea06dc59e8c7f0c6625c44c9403d80fe008600e80670c16209c2c5858f000e14a401d803d00421cea03fc00700e6019c03f8067034901fe002822f12ce17d433a8d7914b2337c5098c9f02ae004c66183770b3501ce00285751b01019e30588270b16019c039859d00fe1954237809a80ff001403985af0ff6245c0338007045e01fc33a80c1194621ac15386230d8d01ce413860b000e019c039858b013630ac002409b800e14a43a780210e7101ce002801d000e01cc03385f5045e01fc33a8d79142618d466f809b03b62b7c16386b08137118c072859b09ca317400f407f803a01fa015c46f005501ce2fa8575036e156c59e8c7f1691019e0028067122e16c40178d490155019e003801d00e6026c32c8255015600142fa86750892019c5ae81b51426131c26f88bd0bdd02ae00e82c481370074003860b104e162c234846d0132019e00280670bea11243408a3f080a27bc2cd818f1452152c5ef8a0919860e4c0a781528133001c294873f00421d52039c01d01ee0b12033c575036e081c2ad8d8518fe0f9202ecb23169e14543ab4021838a061200ec007003a00c40438007003a019c010805d0ade0cbc54f86150786032407d405d800e00740188087000a001c00e856f00ce0cbc30a85470c0201740398c5104762b0a039c0050c2a164c51c405d800e035c00ec02100ce007402e8073190a23ac64a821480e7017421b805d003a01cc02e8067003a008400388c5092e24aa02ec05d010e0174003801d00420cbc0558007065e017400e802100ce02641e787eb0a5a0fe202ec82700ba019c00e895b051d01760038067003a256c01088c5079200dc05786eb178e1bdc4dd80eb15da208c49f8732803b0084033805d013602d424d801d05f6059200ec0b50136019c00e40b5813601740108067000e1fac0458349026d017604d8437000e00840498a110c76001c04d805d004201640af85a51aa1026e0108067000e024c413849b190a235c15d83b480cf001c05a80310136019c2ce80b90086021a05ac005000e07c400280670b3a00840038141142218ea04dc09b000a07c4003409b80ce00840038031104e095a033c005000e019c0f84073800e026403940938aee039a033c067086e001403380070062126c010809b016a06942278475032a051441280cd190e0ed420780930f31033600282350aee040406740b5800a112c66d8a5b0b75026e0028067000e00c424d8021045e02d452c80cd193e321432a8cc304aa11a44fc8c55028a0de404d40cd800a134435e8371060a0f4c23d839e816b0014117896701ea231405a87a305be241c3fd853918ad019e002800700ce07c2055c00700f614b4373407b8e9e2c8c56c4067904e01ec00380ab0012019c066801500790336002844f065e23141e48cb5129a280425f8195104a24dc1c086010295019e010800700620694033844b041e1b9a055c007015600142278577046a1af44b38481060a0f740e880a9073e04042cc88c08157001c0b881a480f7001400381f1000a001c47c8009045e0084018882700ba0694227807b14b2051464f8b5d0902330c201826f18ae0ca41af84f309ea14e203dc005089e00c41178651028a327c661840306520d8a02ec3c90692011c5e380aa804304b406683e3000e043403d8167024a1674004823b0cae0954010816d00ba036a0b6c0050ae614d45bb8bdc82cb04dc32a4125800e059c09680cd02ca10dc06d405d8936049402e88c682d3282c002416587c615cc2fa8d85132605940c68cd882cf01ec09681690b3a059c32a4169800a01ec09680071472008424d88c702cf036c200846f174d036e003807b019a02640434021800a01ec09680070c1614a42c589950042209c01d81370dc101ee00380cd025a043406d8167086e00141f18573089e11d40ca8145080a209406a823b00f60c145c089fb097605ac6524167800a0f8c2b981671b0a352c0b581691701059e002844f032a245a06dc005000e03341f18573089e13ac096810d11d617540a88b5d01b606cc319816716e6)) (q (ReplayFast.packedGroup 6 0xd2c67781dd04aa195c1b6401b800e015400e801b010d0076002801b003e218c13787fb04e2213c06f800d001e001c106806513622f9c5648adf140201f44da862b069e1f5404e82cb05920c5c1e08b8f09fe0e3c07881a704f9006e002801f10c61fec1388255001a003c04080c7061600fc02d84490b3a195c0b9400d80be0014006800f000e08341008bc30d060a1c153803711f219ac33485d5002a296422a8b51183211cc2f7893b104e10aa00acbe117dd00360078007001a015c68a84a1002a086c39d4015801e001c00680570132005400d8d15093a00740078007001a015c04c80150036345424e8119056a06040c480270eb9006e002857d17ed005610d83ca801b001400782df02320ad40f2802d171e253c01d8863001a1fec00d8455007e013c00a8c58807f0c2c4ea805a8037001401d88630ff6213c06f802d001e0b7c003820d136201f400d8c67007e115c0628adf050e071a01fc07d001e077c23d83710bd2119a01dc02d001e2e3c01f402d800a301c00fc00f04e9007641381870799003e029803b00a6001c4b28005005a014c00780070aea06dc00e86750132212c005866d0c6e18e434e809502820e7405f8453143d0076007801d000e0834033802d00a6007c031805708aa01ec048847116ae19542ce807e80f7001400e8073093623d401a847b03a1018e1a08062803f003c00e802d00a6001c106809900ae01ec228808b0bea007a045c00700a6015c04c809108e22d5a00fc575003e022c1948992811700140db857518fe1fec033895314520d44093863303c600a448b401f800a06dc2ba8c7f0ff6007460181ad10fe0cb44da801f002602ec079808b065214f4189862506cd022e1b183650c4a0e3203dc00500ce00740a0898109361af400283df060a23d423d8128805b014c0038965000a003c003820d0aea00740db802d0cea2aec005866d035a050c31b8639140217d434e82ed0ba6320a016c00700a60264007801d041a019c0db85750116002c1018c03035a01ec22b80910142007c016809a81430cdc20f8ad90bd1026e4a781f7102617a203dc0a1000a01cc0a081b7003a15d435e80970136007c29f8b3505fe10dc03d40a1800a01cc0a081b7003a15d435e809b0a7e109c21b85e88137001404b8b870c66330c2f7839506aa102a04bc5fb07aa18ca045c053001e26f40028007012226541978099003a022c63c8097015a028441d82550b45022e04581f68133086c167408b932a0cbc24d808b012e2b6426140978d3a31d2045c99509362b642604067800a040420b4053801e001c106805311de2f5a029c00f00a6001a023c047000d014e5ed804680772e7c003402b84561daa007c00f000e08ac375400f8196001c045896500ce022c0298007001e163c0158103045a1c3425488488057022c00780f900a6001c2c780670056182c047809904422bdc01d879680cf022c0038965000a022c029802b000e08346bc80b3001e03e404d809700ce14d46108c6d08ee175440287c680cf00146bc86750b0a0474033409b811e00fa007c08b0056003c0e44099845a1c4204bc005016619d40d781b5012e29ac00989cf02560b7400f837108ce008c0ee409789720bc2045c005000e129c04580970442064204bc21b0e85025600287fb0b1a13c461f81991245022e0158005094e06dc08e8d790cea001c106803f0a9a019e32b825500cd014e003805312ca014c01580f7011607a40e4408b800a03dc0e981550222161425b80b31af219d4003820d0caa195c234825509fe019c0d781b505a601f4009845f06e2028c08940678c6e24bc17340538056001c10680670116014c074809184361ce2029c005036e19d422481950152014c09d8c3f0d1602fc69386bc8117001403384a7005612dc045800b022a0014015800b0cda129c33a86550cae11a412a84ff098a02fc14382b30cd2066444c88cd185a21f445d408b8cea04fa033c0050056129c090803e8057017c003802b008f08b4371402b800a00ac02384a7036e251437a81c10a9a00fa023c0470056001c0208827045a073c38940478dea0014253802b000e083402380050d7a11ec04a80050d7a11ec0db857f060a102c202806703b2075409d835301fe330c03dc37505ed019e00286bd08f60c1420586df06ea26c417b832506b62f2c6b4801e805700ac02fc055000d015e10d873e80ab086c373402b800e00ac02a81c90386010421e86ee80ab00140158007041a01040e48057104e2c440b18caf01f2115c02a8bcb00fa117c0d780eb03f2095432c805f08e2312a02ac4c111ed011e413807a808308b4387402b800a129c10c8005136201f425381b70afe0104023805500561bd45ab8d4100cd01f6002882906b5019e1ec85f70c650156002844b0d7a0f7c182835c808f0014020857f094e26c402a85e9084e011c00f83a107b2019c03e85d5081a01ec3d587a907ea220c13d866880fb001403381b70c660f14176839106f22df43478cee80f72d5c23886ee80cf17dc0824045800a08c4083811b17be002c0c58044800f001c0654063874619aa02ec6750245014602c8025804a0012019c0050ae22fda00ac815104d001e0028015000e009402c401d800a15b45fb4015802a126c00e8033169e18ea01ac6bd000900ce01980150936007401a805115ce) (ReplayFast.packedGroup 6 0x1c0098067000602442ce8005007616fc04480010a9a1fd403280c700de046417e80290496006456c800c80332e7c00185290ec61e2c3c1802b132e239402689588027004c3778015801a11bc00e4013803a003400a8003000211b4009800b00e2024c2c78017173e016200bc00300021534073401388da11a400a80030002153400389bd028e005c00f844f07c605140a884eb006e04042fd8389029a029430b8b2b0032004a00bc0150006051c0a4801e802b000c03980628007043c0008007000609f42a985590aae0a0c10f827300ce031c0558399083219a2001c0010006005c3e68015149e003200ac001002a043c097855300ed005e0018001002e009c00683ef08de0fdc0008441004d005e001800d002e0ff4527800105821e2200bc00d002e291c08780070156006c06380030151005e08780070076005c02b80ab00660034063800300021534234846f113a249c3c1844d007a234407e8a01016d00f6087803b0002153400b852505fa0c1c02b80291431005e000854d000e014c02780168067000c36d810f018e006c05483fb0036000c05483a508e2021200dc0030002043c003806701f2005400d800d03de23f452780268037043c001801b02b5000e0878001000600cc01e8b8f039a005201ec003021e00042a6800700de2f5c07c8c8f01ba069201cc02f02b900ce08780010a9a001c04d804f005e033c076801513ba03e2001c10f000215340038067002a03e406e8c8f128a01a46644001819601e4000820d000600cc05a896500222f5a019c003000201e400d8039001e00ca01cc079041a01ac5eb40338456017a00dc20d010e001c025806700aa259403f8ac919de0322001c001041a01e4003801b001a00cc05a896517ae003c00140338002083403c800700660004006801b07e601e4003806712ca0a7c01e800f026a025a019cbd7173e00ec06a807d04aa0c2c41a401b800201e4003823f00de25945eb822b03ca01fc0478535015e010451380391172253c030400180f201440004011800e012c02d807f015a021c6a281e6800700cc025805b053e01fc05680a1008e079c5cb803f175633bc0ac82e504a6027c0014001800e00040078a030022184c04b4011801e0004006801101d202ea008c079000e0004036800f041202c4033800d1a222e9415a80950022045c071801a81631b4c2b4836b0f9501b6000806d001e025c0038c590265025e06f879a80db000404b807907e601b4007820918b2017c05880bf06d61bf205fc00f0df501b6003804b00ce016c03f80ad010e01b204bc00100f2003c1048097050e00f205dc0db0f19025e000800f0412316402f80b11406125c690809681631eec3de8211056e2efa04bc00f083e0c5c0d086fa80bf1dac3b6836b0edd00f60078007056a012c033805b00fe02b402f80bf02f2038402380af0f2217b401f80bb01b20b7c54440018002001c074831e80031bbc03c8001001e025c006803d01ba07fa01ec0b1021200f44dc4001801e025c03c8007000202a4037800d0476011c0608095889202543c840478022011c03e40c1800e01e403781ca815300ac2d4406f807615ec06183690a6a0066017808880031bbc04b807900b201bc0048007063e10a400c80dd12aa025400085350f22120402380891342035a00cc019129d025e04b844100b1025e03c8059000e019c15a8429001e03842238c5b003501e603c80ca812715d4224810b012a03340548101118220fc0b0813d14022d7430e861f09f101e6007807880c7001c0258575016600d404681b70126025c06082a10cea018c15140e5928a26f44a740e1800e08fc1138788818b0234062406391fe018a06fc79706d61e6206dc78906d61e2a00ac015037d0016100800481b306f400240d79112001206ac863000903464f98004819f228c00240cd8bde0012064c7530009031e1208004818b214c00240c1899a001205fc45f000902ee0fc8004816b1e8400240b39aa60012057cc21000902b656980048157148c00240a383d60012050cc55000902760eb80048137324c00240298052001204cccc3000902560ca800481270504002409194720012046c5550009022e046800481130934002408796220012040cac5000901fe36a800480fb2b1c002407b92ce0012033c25f0009019645a800480c720ec002405f8d62001202dc22f000900be017800480af0784002405583ba0012029c2690009013e135800480970984002404781c20012022c0d5000900fe06c80048077037c002403781a20012016c235000900ae57f8762804f1c2c2ac878880431c2c2b08786803f1d9c39f828d08e5007608f80068037001c11f87090ef603bc3be400f8c96001a006c31f000f001c0068bd7000a00340078007041a2e7c00e801b01be213c4318201063202240158267159205ac00f800b171e0c3409c82d101d621745ce401f800a001c0068b9f180e006a00ec005000e00345cf820d0036037c4278c0710c60c6c665802f0016330c367826680370014003800d173e003c00d81071786046c04986c5154202b40228b510672152a00dc22b081100562a98bb8801b011c00780070036003404c83110066085c0c8400d80360034043800517860a1c341852f00290036002801b17860a9c2688683040200340078007041a1a04010804b16a2))) (q (q (ReplayFast.packedGroup 3 0xe6c044800b000a1fcc564800f078d001600b800b000e000c0488065004a019c002859d02320bf400d831f149e02e402180188037001c01d8003012201941cd8089016a00042a680d30139002e003803b00060244032839b011200c400580d0802f004c0008017002a31ca00bc00f002600045a7801b001a005c00e82790aba012200ec00300021534225832f1205006e0008b4f00061534003804b011a02cc01680a3006a01ec062882501320b7c19489f905f20dbc09885328027004c00180010a9a00ec3fa8007012216fc044808300de008c045804f0b3a031c0b4801b139a34ac151831f176a150453e80b88037) (ReplayFast.packedGroup 2 0x1c005800f0476003422783e300ea13ac182808100fa01540178099008a2092007c005001e126c000898714220024001800d089e0cb452d80bc801b0034002800f00022d5c23687a90ac21c3a005c0050002261c5088003000e012c02e80a712ca039402c40058026000c000854d000e005c01d809100ca)) (q (ReplayFast.packedGroup 1 0xc02880088003001c0018009000200140188565144e02042a6803900aa08340284009800a00040048015004100260028001130e284400480030a9a) (ReplayFast.packedGroup 0 0x32c002800112ca000a000c009000200440028bd70007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2437828 : (runProg 6 (evenMask 217) (s2437828,get4 s2437828 0) p2437828).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h2 h58 h59 h60 h63 h64 h76 h125 h188
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u6 := Z247
  have u70 := Z248
  have u14 := (R u6 (R u2 Z258 2) 6)
  have u22 := (R u6 (R u2 Z259 2) 6)
  have u38 := (R u6 (R u2 Z260 2) 6)
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u2 Z3895 2)
  have u67 := (R u2 Z3896 2)
  have u8 := (R u2 Z3899 2)
  have u72 := (R u2 Z3900 2)
  have u12 := (R (R u2 Z3903 2) u76 76)
  have u4 := (R u6 (R u2 (R u1 Z36 1) 2) 6)
  have u10 := (R u6 (R u2 (R u1 Z40 1) 2) 6)
  have u18 := (R u6 (R u2 (R u1 Z41 1) 2) 6)
  have u34 := (R u6 (R u2 (R u1 Z42 1) 2) 6)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2437828 := ⟨⟨⟨⟨⟨(R u65 Z31 65),(R Z1369 u89 89),Z2158,Z2845⟩,⟨(R u70 Z668 70),Z1530,Z2366,Z3320⟩,⟨Z928,Z1725,Z2486,Z4032⟩,⟨(R u7 Z1127 7),(R Z1900 u69 69),(R Z2694 u124 124),Z4111⟩⟩,⟨⟨(R u65 Z396 65),(R u12 Z1389 12),(R (R Z2219 u105 105) u123 123),Z2896⟩,⟨(R u71 Z717 71),Z1562,(R u63 Z2388 63),Z3446⟩,⟨(R (R (R Z977 u4 4) u18 18) u148 148),(R (R Z1768 u3 3) u33 33),(R (R Z2589 u113 113) u122 122),Z4051⟩,⟨Z1181,Z1958,Z2755,Z4133⟩⟩,⟨⟨Z512,Z1431,(R u60 (R u12 Z2239 12) 60),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z781,(R (R Z1610 u64 64) u160 160),Z2419,Z3645⟩,⟨Z1002,(R (R (R Z1821 u4 4) u34 34) u164 164),(R (R Z2641 u113 113) u123 123),Z4070⟩,⟨(R u57 Z1220 57),(R u71 Z2003 71),Z2792,Z4158⟩⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u14 14),Z1508,(R u125 Z2310 125),(R u125 Z3193 125)⟩,⟨Z889,Z1632,Z2464,Z3868⟩,⟨(R u70 Z1086 70),Z1848,(R u60 Z2662 60),Z4090⟩,⟨(R (R Z1320 u89 89) u122 122),Z2051,(R u63 Z2814 63),(R (R Z1320 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R Z1373 u123 123),(R (R Z2167 u105 105) u122 122),(R Z2858 u127 127)⟩,⟨(R u70 Z676 70),Z1535,Z2371,Z3382⟩,⟨Z935,Z1733,(R u57 Z2499 57),Z4036⟩,⟨(R u71 Z1142 71),(R Z1904 u69 69),(R Z2699 u124 124),Z4117⟩⟩,⟨⟨Z453,(R u60 Z1393 60),Z2223,Z2902⟩,⟨(R u71 Z726 71),Z1571,(R u63 Z2394 63),Z3501⟩,⟨Z981,Z1775,Z2594,Z4056⟩,⟨Z1193,(R u7 Z1976 7),(R (R Z2778 u22 22) u38 38),Z4140⟩⟩,⟨⟨(R (R Z521 u67 67) u76 76),Z1442,Z2250,(R u125 (R u121 Z3148 121) 125)⟩,⟨(R u65 Z824 65),Z1616,(R Z2432 u127 127),Z3689⟩,⟨Z1031,Z1827,(R Z2645 u123 123),Z4075⟩,⟨(R (R (R Z1291 u18 18) u58 58) u154 154),Z2019,Z2797,(R (R (R Z1291 u18 18) u58 58) u154 154)⟩⟩,⟨⟨Z610,Z1512,Z2329,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R Z897 u66 66),Z1636,Z2469,(R u2 Z3911 2)⟩,⟨(R u70 Z1095 70),Z1852,Z2666,Z4095⟩,⟨Z1334,(R Z2061 u72 72),Z2819,Z1334⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u12 Z1378 12),Z2188,(R (R Z2881 u64 64) u184 184)⟩,⟨(R u7 Z691 7),(R u63 Z1544 63),Z2379,Z3388⟩,⟨(R Z945 u67 67),(R Z1743 u66 66),(R (R (R (R Z2565 u18 18) u34 34) u58 58) u178 178),Z4041⟩,⟨(R u71 Z1150 71),(R u70 Z1941 70),(R (R Z2726 u61 61) u181 181),Z4123⟩⟩,⟨⟨(R (R Z468 u66 66) u76 76),Z1403,(R u60 Z2229 60),Z2907⟩,⟨(R u71 Z732 71),(R Z1584 u127 127),(R u63 Z2399 63),Z3519⟩,⟨Z989,Z1783,(R (R Z2615 u59 59) u179 179),Z4061⟩,⟨Z1200,(R u71 Z1988 71),Z2783,Z4145⟩⟩,⟨⟨(R u12 Z533 12),(R (R Z1452 u61 61) u157 157),(R (R Z2272 u76 76) u124 124),Z3158⟩,⟨Z873,Z1620,Z2437,Z3756⟩,⟨Z1041,Z1832,(R u60 Z2649 60),Z4080⟩,⟨(R (R (R (R Z1295 u10 10) u18 18) u58 58) u154 154),(R (R Z2035 u8 8) u38 38),Z2803,(R (R (R (R Z1295 u10 10) u18 18) u58 58) u154 154)⟩⟩,⟨⟨Z619,Z1519,Z2341,Z3305⟩,⟨Z907,(R u65 Z1670 65),Z2474,(R u2 Z3919 2)⟩,⟨(R u70 Z1102 70),Z1880,Z2677,Z4100⟩,⟨(R (R Z1345 u59 59) u155 155),(R u57 Z2076 57),(R u63 Z2824 63),(R (R Z1345 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u60 Z1384 60),(R (R Z2195 u59 59) u171 171),Z2888⟩,⟨(R u7 Z703 7),(R u63 Z1552 63),Z2383,Z3425⟩,⟨Z951,Z1751,Z2580,Z4046⟩,⟨(R u71 Z1156 71),(R u70 Z1949 70),Z2742,Z4127⟩⟩,⟨⟨(R u12 Z480 12),(R (R Z1425 u76 76) u124 124),Z2234,Z2911⟩,⟨(R (R Z763 u8 8) u14 14),Z1590,Z2410,Z3608⟩,⟨Z998,(R Z1794 u67 67),Z2626,Z4066⟩,⟨(R Z1210 u72 72),(R u71 Z1997 71),Z2787,Z4151⟩⟩,⟨⟨(R (R u12 (R (R Z551 u4 4) u10 10) 12) u140 140),Z1485,Z2276,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z880,Z1625,(R (R Z2456 u64 64) u176 176),Z3823⟩,⟨(R Z1053 u69 69),Z1838,(R u60 Z2656 60),Z4084⟩,⟨Z1312,Z2043,(R u63 Z2808 63),Z1312⟩⟩,⟨⟨(R Z631 u69 69),Z1525,Z2359,(R (R Z3312 u124 124) u127 127)⟩,⟨(R (R Z922 u3 3) u17 17),Z1720,Z2482,(R u2 Z3927 2)⟩,⟨(R u7 Z1116 7),Z1889,Z2685,Z4106⟩,⟨Z1353,(R (R (R (R Z2141 u10 10) u34 34) u58 58) u170 170),Z2836,Z1353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z1370 u89 89) u123 123),Z2161,(R Z2853 u127 127)⟩,⟨(R u70 Z670 70),Z1531,Z2367,Z3322⟩,⟨Z929,Z1727,Z2487,Z4033⟩,⟨(R u7 Z1129 7),(R Z1901 u69 69),(R Z2695 u124 124),Z4113⟩⟩,⟨⟨(R u65 Z399 65),(R u60 Z1390 60),(R (R Z2220 u105 105) u123 123),Z2898⟩,⟨(R u71 Z720 71),Z1563,(R u63 Z2390 63),Z3469⟩,⟨Z978,(R (R Z1772 u3 3) u33 33),(R Z2590 u113 113),Z4052⟩,⟨(R (R Z1184 u8 8) u22 22),(R u7 Z1965 7),Z2758,Z4135⟩⟩,⟨⟨Z513,Z1436,(R u60 Z2240 60),(R u125 (R u121 Z3136 121) 125)⟩,⟨(R (R Z786 u72 72) u76 76),(R (R Z1613 u64 64) u160 160),Z2421,Z3663⟩,⟨Z1003,(R (R (R Z1823 u4 4) u34 34) u164 164),(R (R Z2642 u113 113) u123 123),Z4071⟩,⟨(R u57 Z1223 57),(R u71 Z2004 71),Z2793,Z4160⟩⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u14 14),Z1509,(R u125 Z2318 125),(R Z3210 u122 122)⟩,⟨(R Z892 u66 66),Z1633,Z2465,(R u2 Z3905 2)⟩,⟨(R u70 Z1089 70),Z1849,Z2663,Z4091⟩,⟨(R Z1321 u122 122),Z2054,(R u63 Z2815 63),(R Z1321 u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R Z1374 u89 89) u123 123),(R (R Z2168 u105 105) u122 122),Z2859⟩,⟨(R u70 Z677 70),(R u63 Z1538 63),Z2372,Z3384⟩,⟨Z937,Z1736,Z2541,Z4037⟩,⟨(R u71 Z1144 71),(R u70 Z1935 70),Z2700,Z4118⟩⟩,⟨⟨Z454,(R u60 (R u12 Z1394 12) 60),Z2224,Z2903⟩,⟨(R u71 Z727 71),Z1572,Z2395,Z3503⟩,⟨Z984,Z1777,Z2601,Z4057⟩,⟨Z1194,(R u7 Z1977 7),Z2780,Z4141⟩⟩,⟨⟨(R (R Z522 u67 67) u76 76),Z1445,Z2251,(R u125 (R u121 Z3149 121) 125)⟩,⟨(R u65 Z830 65),Z1617,(R Z2433 u127 127),Z3742⟩,⟨Z1034,Z1828,(R (R Z2646 u113 113) u123 123),Z4077⟩,⟨(R (R (R Z1292 u10 10) u58 58) u154 154),Z2028,Z2800,(R (R (R Z1292 u10 10) u58 58) u154 154)⟩⟩,⟨⟨Z612,Z1513,Z2330,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z898,Z1637,Z2470,(R u2 Z3913 2)⟩,⟨(R u70 Z1097 70),(R (R (R Z1874 u5 5) u33 33) u38 38),(R u60 Z2667 60),Z4096⟩,⟨Z1336,(R Z2063 u72 72),(R u63 Z2820 63),Z1336⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u60 Z1379 60),(R (R Z2191 u59 59) u171 171),(R (R Z2884 u64 64) u184 184)⟩,⟨(R u7 Z694 7),(R u63 Z1547 63),Z2380,Z3390⟩,⟨(R Z947 u67 67),(R Z1744 u66 66),(R (R (R (R Z2566 u18 18) u34 34) u58 58) u178 178),Z4042⟩,⟨(R u71 Z1152 71),(R u70 Z1944 70),(R u125 Z2728 125),Z4124⟩⟩,⟨⟨(R (R Z469 u66 66) u76 76),Z1406,(R u60 Z2231 60),Z2908⟩,⟨Z735,(R Z1586 u127 127),(R u63 Z2401 63),Z3522⟩,⟨Z990,Z1784,(R (R Z2616 u59 59) u179 179),Z4063⟩,⟨Z1202,(R u71 Z1991 71),Z2784,Z4147⟩⟩,⟨⟨(R u12 Z534 12),(R Z1475 u89 89),(R (R Z2273 u76 76) u124 124),Z3178⟩,⟨Z875,Z1621,Z2439,Z3757⟩,⟨Z1043,Z1834,(R u60 Z2652 60),Z4081⟩,⟨Z1306,Z2038,Z2804,Z1306⟩⟩,⟨⟨(R Z627 u69 69),Z1520,(R (R Z2351 u14 14) u38 38),Z3306⟩,⟨Z916,(R u65 Z1673 65),Z2475,(R u2 Z3921 2)⟩,⟨(R u70 Z1103 70),Z1881,Z2679,Z4102⟩,⟨(R (R Z1346 u59 59) u155 155),Z2117,Z2829,(R (R Z1346 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u60 (R u12 Z1385 12) 60),Z2205,Z2889⟩,⟨(R u7 Z704 7),(R u63 Z1553 63),Z2384,Z3427⟩,⟨Z958,Z1752,Z2583,Z4048⟩,⟨Z1158,(R u70 Z1950 70),(R Z2749 u113 113),Z4128⟩⟩,⟨⟨(R u12 Z481 12),(R (R Z1426 u76 76) u124 124),(R u60 Z2235 60),(R u57 Z2926 57)⟩,⟨Z768,Z1595,Z2412,Z3609⟩,⟨Z999,(R Z1795 u67 67),Z2627,Z4067⟩,⟨(R Z1212 u72 72),(R u71 Z1999 71),Z2788,Z4153⟩⟩,⟨⟨(R (R u12 (R Z552 u4 4) 12) u140 140),Z1488,Z2278,(R u125 Z3186 125)⟩,⟨Z882,Z1626,(R (R Z2458 u64 64) u176 176),Z3824⟩,⟨(R Z1054 u69 69),Z1839,Z2657,Z4085⟩,⟨(R (R Z1317 u89 89) u122 122),Z2045,Z2809,(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨(R u70 Z661 70),Z1526,Z2360,(R (R Z3313 u124 124) u127 127)⟩,⟨(R (R Z924 u3 3) u17 17),Z1721,Z2483,(R u2 Z3929 2)⟩,⟨(R u7 Z1118 7),Z1890,Z2686,Z4107⟩,⟨Z1354,(R (R (R (R Z2143 u10 10) u34 34) u58 58) u170 170),Z2838,Z1354⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z1371 u89 89) u123 123),(R (R Z2164 u105 105) u122 122),(R Z2854 u127 127)⟩,⟨(R u70 Z673 70),Z1532,Z2368,Z3324⟩,⟨Z931,Z1730,(R u57 Z2490 57),Z4034⟩,⟨(R u7 Z1130 7),(R Z1902 u69 69),(R Z2697 u124 124),Z4115⟩⟩,⟨⟨(R u65 Z405 65),(R u60 (R u12 Z1391 12) 60),(R Z2221 u123 123),Z2899⟩,⟨(R u71 Z721 71),Z1565,(R u63 Z2392 63),Z3498⟩,⟨Z979,Z1773,(R (R Z2591 u113 113) u122 122),Z4053⟩,⟨(R (R Z1186 u8 8) u22 22),(R u7 Z1967 7),Z2764,Z4136⟩⟩,⟨⟨Z516,Z1439,(R u60 (R u12 Z2242 12) 60),(R u125 (R u121 Z3137 121) 125)⟩,⟨(R (R Z787 u72 72) u76 76),Z1614,(R Z2429 u127 127),Z3666⟩,⟨(R (R (R Z1025 u5 5) u17 17) u22 22),(R (R (R Z1825 u4 4) u34 34) u164 164),(R Z2643 u113 113),Z4072⟩,⟨(R u57 Z1229 57),Z2005,Z2794,Z4163⟩⟩,⟨⟨Z607,Z1510,(R u125 Z2322 125),(R u63 Z3231 63)⟩,⟨(R Z894 u66 66),Z1634,Z2467,(R u2 Z3907 2)⟩,⟨(R u70 Z1091 70),Z1850,(R u60 Z2664 60),Z4092⟩,⟨Z1322,(R Z2059 u72 72),(R u63 Z2817 63),Z1322⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1375,Z2170,Z2860⟩,⟨(R u70 Z679 70),(R u63 Z1541 63),Z2374,Z3385⟩,⟨Z939,(R Z1741 u66 66),(R (R (R Z2562 u34 34) u58 58) u178 178),Z4038⟩,⟨(R u71 Z1146 71),(R u70 Z1938 70),Z2704,Z4119⟩⟩,⟨⟨Z457,(R u60 (R u12 Z1395 12) 60),Z2225,Z2904⟩,⟨(R u71 Z729 71),(R Z1582 u127 127),(R u63 Z2396 63),Z3505⟩,⟨Z986,Z1778,Z2610,Z4058⟩,⟨Z1196,(R u7 Z1978 7),Z2781,Z4142⟩⟩,⟨⟨(R (R Z524 u67 67) u76 76),(R (R Z1450 u61 61) u157 157),Z2254,(R u125 (R u121 Z3150 121) 125)⟩,⟨(R (R Z840 u89 89) u113 113),Z1618,(R Z2434 u127 127),Z3750⟩,⟨Z1035,Z1829,Z2647,Z4078⟩,⟨(R (R (R (R Z1293 u10 10) u18 18) u58 58) u154 154),(R (R Z2033 u8 8) u38 38),Z2801,(R (R (R (R Z1293 u10 10) u18 18) u58 58) u154 154)⟩⟩,⟨⟨Z613,Z1514,Z2332,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩,⟨Z903,Z1638,Z2472,(R u2 Z3915 2)⟩,⟨(R u70 Z1099 70),(R (R (R Z1877 u5 5) u33 33) u38 38),Z2674,Z4097⟩,⟨Z1339,(R u57 Z2067 57),(R u63 Z2821 63),Z1339⟩⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u12 Z1381 12),(R (R Z2193 u59 59) u171 171),(R (R Z2885 u64 64) u184 184)⟩,⟨(R u7 Z695 7),(R u63 Z1549 63),Z2381,Z3422⟩,⟨(R Z949 u67 67),(R Z1745 u66 66),(R (R (R (R Z2567 u18 18) u34 34) u58 58) u178 178),Z4043⟩,⟨(R u71 Z1153 71),(R u70 Z1946 70),Z2729,Z4125⟩⟩,⟨⟨(R (R Z473 u66 66) u76 76),Z1412,(R u12 Z2232 12),Z2909⟩,⟨Z739,Z1587,Z2404,Z3545⟩,⟨Z992,Z1786,(R (R Z2618 u59 59) u179 179),Z4064⟩,⟨Z1204,(R u71 Z1993 71),Z2785,Z4148⟩⟩,⟨⟨(R u12 Z537 12),Z1481,(R (R Z2274 u76 76) u124 124),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z876,Z1623,Z2440,Z3810⟩,⟨Z1048,Z1836,Z2653,Z4082⟩,⟨Z1307,Z2040,Z2806,Z1307⟩⟩,⟨⟨(R Z628 u69 69),Z1522,Z2356,Z3310⟩,⟨(R (R Z919 u3 3) u17 17),(R u65 Z1679 65),Z2476,(R u2 Z3923 2)⟩,⟨Z1105,Z1883,Z2680,Z4103⟩,⟨(R (R Z1347 u59 59) u155 155),(R (R (R Z2138 u34 34) u58 58) u170 170),Z2833,(R (R Z1347 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u12 Z1387 12),Z2214,Z2894⟩,⟨(R u7 Z706 7),Z1555,(R u63 Z2385 63),Z3441⟩,⟨(R (R (R Z972 u4 4) u18 18) u148 148),Z1754,Z2586,Z4049⟩,⟨Z1163,(R u70 Z1951 70),Z2753,Z4130⟩⟩,⟨⟨(R u12 Z484 12),(R (R Z1427 u76 76) u124 124),(R u12 Z2236 12),(R u57 Z2927 57)⟩,⟨Z769,Z1601,Z2413,Z3610⟩,⟨Z1000,Z1799,Z2630,Z4068⟩,⟨(R Z1213 u72 72),(R u71 Z2000 71),Z2790,Z4154⟩⟩,⟨⟨(R (R u12 (R (R Z553 u4 4) u10 10) 12) u140 140),Z1494,Z2285,(R u125 Z3187 125)⟩,⟨Z884,Z1627,(R (R Z2460 u64 64) u176 176),Z3854⟩,⟨(R Z1055 u69 69),Z1846,(R u60 Z2658 60),Z4086⟩,⟨(R (R Z1318 u89 89) u122 122),Z2048,(R u63 Z2811 63),(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨(R u70 Z664 70),Z1528,Z2361,(R (R Z3315 u124 124) u127 127)⟩,⟨Z925,Z1722,Z2484,(R u2 Z3931 2)⟩,⟨(R u7 Z1120 7),Z1892,Z2689,Z4108⟩,⟨Z1356,Z2154,Z2839,Z1356⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z1372 u89 89) u123 123),(R (R Z2166 u105 105) u122 122),(R Z2856 u127 127)⟩,⟨(R u70 Z674 70),Z1534,Z2369,Z3328⟩,⟨Z933,Z1731,(R u57 Z2493 57),Z4035⟩,⟨(R u71 Z1139 71),(R Z1903 u69 69),(R Z2698 u124 124),Z4116⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u12 Z1392 12),(R (R Z2222 u105 105) u123 123),Z2901⟩,⟨(R u71 Z723 71),Z1566,Z2393,Z3500⟩,⟨Z980,Z1774,(R (R Z2592 u113 113) u122 122),Z4055⟩,⟨(R (R Z1187 u8 8) u22 22),(R u7 Z1968 7),(R (R Z2776 u22 22) u38 38),Z4138⟩⟩,⟨⟨Z519,Z1440,(R u60 (R u12 Z2243 12) 60),(R u125 (R u121 Z3138 121) 125)⟩,⟨(R u65 Z821 65),Z1615,(R Z2431 u127 127),Z3670⟩,⟨(R (R (R Z1027 u5 5) u17 17) u22 22),Z1826,(R (R Z2644 u113 113) u123 123),Z4073⟩,⟨(R (R (R Z1290 u10 10) u18 18) u154 154),Z2011,Z2796,(R (R (R Z1290 u10 10) u18 18) u154 154)⟩⟩,⟨⟨Z609,Z1511,(R Z2324 u105 105),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R Z896 u66 66),Z1635,Z2468,(R u2 Z3909 2)⟩,⟨(R u70 Z1093 70),Z1851,(R u60 Z2665 60),Z4094⟩,⟨Z1328,(R Z2060 u72 72),Z2818,Z1328⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1376,Z2183,(R (R Z2880 u64 64) u184 184)⟩,⟨Z682,(R u63 Z1543 63),Z2377,Z3386⟩,⟨Z942,(R Z1742 u66 66),(R (R (R Z2563 u18 18) u58 58) u178 178),Z4040⟩,⟨(R u71 Z1148 71),(R u70 Z1940 70),(R (R Z2721 u61 61) u181 181),Z4121⟩⟩,⟨⟨Z466,Z1402,(R u60 Z2226 60),Z2906⟩,⟨(R u71 Z730 71),(R Z1583 u127 127),(R u63 Z2398 63),Z3517⟩,⟨Z988,Z1780,Z2613,Z4059⟩,⟨Z1198,(R Z1979 u167 167),Z2782,Z4143⟩⟩,⟨⟨(R (R Z525 u67 67) u76 76),(R (R Z1451 u61 61) u157 157),Z2260,(R (R u125 Z3155 125) u127 127)⟩,⟨Z872,Z1619,Z2435,Z3754⟩,⟨Z1037,Z1830,Z2648,Z4079⟩,⟨(R (R (R (R Z1294 u10 10) u18 18) u58 58) u154 154),(R (R Z2034 u8 8) u38 38),Z2802,(R (R (R (R Z1294 u10 10) u18 18) u58 58) u154 154)⟩⟩,⟨⟨Z618,Z1518,Z2335,Z3304⟩,⟨Z905,Z1639,Z2473,(R u2 Z3917 2)⟩,⟨(R u70 Z1100 70),Z1879,Z2676,Z4098⟩,⟨(R (R Z1344 u59 59) u155 155),(R u57 Z2070 57),(R u63 Z2823 63),(R (R Z1344 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u60 Z1382 60),(R (R Z2194 u59 59) u171 171),Z2887⟩,⟨(R u7 Z697 7),(R u63 Z1550 63),Z2382,Z3424⟩,⟨(R Z950 u67 67),Z1746,Z2579,Z4044⟩,⟨(R u71 Z1155 71),(R u70 Z1947 70),(R u125 Z2735 125),Z4126⟩⟩,⟨⟨Z474,(R (R Z1424 u76 76) u124 124),(R u60 (R u12 Z2233 12) 60),Z2910⟩,⟨(R u12 Z758 12),Z1589,Z2409,Z3598⟩,⟨Z995,Z1789,(R (R Z2619 u59 59) u179 179),Z4065⟩,⟨Z1207,(R u71 Z1994 71),Z2786,Z4149⟩⟩,⟨⟨(R (R u12 (R Z550 u10 10) 12) u140 140),Z1482,(R (R Z2275 u76 76) u124 124),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z878,Z1624,Z2444,Z3817⟩,⟨(R Z1051 u69 69),Z1837,(R u60 Z2655 60),Z4083⟩,⟨Z1309,Z2042,Z2807,Z1309⟩⟩,⟨⟨(R Z630 u69 69),Z1523,Z2357,(R (R Z3311 u124 124) u127 127)⟩,⟨(R (R Z921 u3 3) u17 17),(R (R Z1687 u105 105) u113 113),Z2478,(R u2 Z3925 2)⟩,⟨Z1110,Z1884,Z2683,Z4105⟩,⟨(R (R Z1348 u59 59) u155 155),(R (R (R Z2140 u10 10) u58 58) u170 170),Z2835,(R (R Z1348 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u60 Z1388 60),(R (R Z2217 u105 105) u123 123),Z2895⟩,⟨(R u71 Z714 71),Z1561,Z2387,Z3443⟩,⟨(R (R (R Z975 u4 4) u18 18) u148 148),Z1763,(R (R Z2588 u113 113) u122 122),Z4050⟩,⟨Z1170,Z1952,Z2754,Z4132⟩⟩,⟨⟨(R (R Z500 u3 3) u9 9),Z1428,(R u60 Z2237 60),(R u57 Z2928 57)⟩,⟨Z775,(R (R Z1609 u64 64) u160 160),Z2415,Z3642⟩,⟨Z1001,(R (R Z1820 u34 34) u164 164),Z2639,Z4069⟩,⟨(R Z1214 u72 72),(R u71 Z2002 71),Z2791,Z4156⟩⟩,⟨⟨Z580,(R (R Z1507 u14 14) u22 22),(R u125 Z2305 125),(R u125 Z3188 125)⟩,⟨Z886,Z1629,Z2463,Z3866⟩,⟨(R Z1056 u69 69),Z1847,(R u60 Z2661 60),Z4088⟩,⟨(R (R Z1319 u89 89) u122 122),Z2049,Z2812,(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨(R u70 Z667 70),Z1529,Z2362,Z3318⟩,⟨Z926,Z1724,Z2485,(R u2 Z3935 2)⟩,⟨(R u7 Z1122 7),Z1895,Z2692,Z4109⟩,⟨Z1365,Z2156,Z2844,Z1365⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2437828 ok2437828)
