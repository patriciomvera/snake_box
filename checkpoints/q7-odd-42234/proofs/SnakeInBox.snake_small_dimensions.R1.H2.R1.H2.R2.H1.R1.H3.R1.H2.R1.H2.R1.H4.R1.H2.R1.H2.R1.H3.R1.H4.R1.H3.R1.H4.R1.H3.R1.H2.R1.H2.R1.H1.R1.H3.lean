import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s1095575 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 1153061708313116862) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 89464347826477860678582308) (lf 13422878792) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 96718788228420168508112928) (lf 139103053766813)) (node (node (lf 1319057) (lf 3244301) (lf 1319057) (lf 1319057)) (node (lf 11745452199) (lf 109962437656616) (lf 11745452199) (lf 11745452199)) (lf 99135164195684672269221896) (lf 141302345474257)) (node (node (lf 119309428007063) (lf 3457353) (lf 119309428007063) (lf 119309428007063)) (node (lf 105015642742935) (lf 16912449620) (lf 105015642742935) (lf 105015642742935)) (lf 14027448519) (lf 130307900137643)) (node (node (lf 35736342749209) (lf 3187075) (lf 35736342749209) (lf 35736342749209)) (lf 12953559227) (lf 66526963769431) (lf 111225898279995991999184944))) (node (node (node (lf 1122437) (lf 70926889525345) (lf 1122437) (lf 1122437)) (node (lf 8560118009301034123400) (lf 16912539772) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602264933327044768) (lf 69825364451415)) (node (node (lf 1220629) (lf 3490073) (lf 1220629) (lf 1220629)) (node (lf 91882494649641645491191824) (lf 119858981978166) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 8560262142083443769540) (lf 15906660549)) (node (node (lf 50031738740763) (lf 3490135) (lf 50031738740763) (lf 50031738740763)) (node (lf 66524279021593) (lf 139652607492186) (lf 66524279021593) (lf 66524279021593)) (lf 62128917192777) (lf 13429788191944845393964)) (node (node (lf 8264866511433774596240) (lf 1089543) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9298023808194401632412) (lf 123709622509721) (lf 9445818464106941382832))) (node (node (node (lf 110512261243017) (lf 141304224751857) (lf 110512261243017) (lf 110512261243017)) (node (lf 837765199746654370) (lf 14362484822) (lf 837765199746654370) (lf 837765199746654370)) (lf 1613893) (lf 140202699612375)) (node (node (lf 47832446984211) (lf 3178801) (lf 47832446984211) (lf 47832446984211)) (node (lf 1532083) (lf 131953878499386) (lf 1532083) (lf 1532083)) (lf 120410416439491) (lf 1612345848116068390)) (node (node (lf 2214830107) (lf 3359079) (lf 2214830107) (lf 2214830107)) (node (lf 16711622809) (lf 136355548954736) (lf 16711622809) (lf 16711622809)) (lf 14430134419) (lf 16980484301)) (node (node (lf 11342749859) (lf 13422862408) (lf 11342749859) (lf 11342749859)) (lf 96114251527134608856825886) (lf 1558296054712582170) (lf 136904835801273))) (node (node (node (lf 1302673) (lf 3187075) (lf 1302673) (lf 1302673)) (node (lf 11879686309) (lf 102264782405656) (lf 11879686309) (lf 11879686309)) (lf 56630687883331) (lf 106390194929471084095537232)) (node (node (lf 1253401) (lf 3350935) (lf 1253401) (lf 1253401)) (node (lf 12684927125) (lf 117661166649416) (lf 12684927125) (lf 12684927125)) (lf 14832738507) (lf 16175145129)) (node (node (lf 2214846487) (lf 3375473) (lf 2214846487) (lf 2214846487)) (lf 103916399583387) (lf 122610110881991) (lf 132507192090831)) (node (node (lf 56628003266595) (lf 16912449541) (lf 56628003266595) (lf 56628003266595)) (lf 140200551833759) (lf 999919527894007962) (lf 139104060407996)))) (node (node (node (node (lf 1204359) (lf 70927023841393) (lf 1204359) (lf 1204359)) (node (lf 89464347826477860678565896) (lf 14362402902) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691389105) (lf 1008927827197264028)) (node (node (lf 1812127763) (lf 3162383) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 123156577386536) (lf 16040452263) (lf 16040452263)) (lf 119310502125765) (lf 9445746397716005191840)) (node (node (lf 6789122479188201341064) (lf 3244363) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 855785096552431766) (lf 14362132566) (lf 855785096552431766) (lf 855785096552431766)) (lf 14966972619) (lf 129207851638955)) (node (node (lf 53330676293661) (lf 3416479) (lf 53330676293661) (lf 53330676293661)) (lf 12685107373) (lf 66526426882073) (lf 111225898279994892218925104))) (node (node (node (lf 73735) (lf 70926621089857) (lf 73735) (lf 73735)) (node (lf 58827831894059) (lf 11274616849) (lf 58827831894059) (lf 58827831894059)) (lf 5033746499) (lf 69825364418639)) (node (node (lf 10268876947) (lf 3522847) (lf 10268876947) (lf 10268876947)) (node (lf 106114751783081) (lf 131953610063926) (lf 106114751783081) (lf 106114751783081)) (lf 8560262142083443769480) (lf 15906709669)) (node (node (lf 120407194837147) (lf 3440987) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622839) (lf 136354475212896) (lf 16711622839) (lf 16711622839)) (lf 132506252353743) (lf 132507057873101)) (node (node (lf 2886000675) (lf 1187973) (lf 2886000675) (lf 2886000675)) (lf 35738356244511) (lf 136904298930377) (lf 1728691))) (node (node (node (lf 9887797121271134814212) (lf 141304224686273) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1053944579064422562) (lf 835601) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13490495683) (lf 140202699579599)) (node (node (lf 118207768879251) (lf 3424567) (lf 118207768879251) (lf 118207768879251)) (node (lf 12282388643) (lf 109964048269376) (lf 12282388643) (lf 12282388643)) (lf 981897982156300482) (lf 66528037642343)) (node (node (lf 10805813403) (lf 3506535) (lf 10805813403) (lf 10805813403)) (node (lf 9150449853405433495704) (lf 139654620758136) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 5973385285) (lf 62129856929895)) (node (node (lf 1351843) (lf 14362386518) (lf 1351843) (lf 1351843)) (lf 140200686117051) (lf 122610379350171) (lf 136904768684216))) (node (node (node (lf 1433735) (lf 3350935) (lf 1433735) (lf 1433735)) (node (lf 15906349229) (lf 117657945423896) (lf 15906349229) (lf 15906349229)) (lf 118211393167559) (lf 106390194929469984315408416)) (node (node (lf 48930482233367) (lf 3473729) (lf 48930482233367) (lf 48930482233367)) (node (lf 103366039732372) (lf 128656283091016) (lf 103366039732372) (lf 103366039732372)) (lf 15906513101) (lf 136905372803273)) (node (node (lf 86441664369572614550798358) (lf 3482023) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 102816351084699) (lf 122609976533143) (lf 140203773485263)) (node (node (lf 100616656707747) (lf 1187847) (lf 100616656707747) (lf 100616656707747)) (lf 9371810785588751483038) (lf 68725987057755) (lf 1720445434923434046)))) (node (node (node (node (lf 1597587) (lf 70927023808609) (lf 1597587) (lf 1597587)) (node (lf 128104447402121) (lf 835591) (lf 128104447402121) (lf 128104447402121)) (lf 141300197744801) (lf 1826911)) (node (node (lf 12013707411) (lf 3293455) (lf 12013707411) (lf 12013707411)) (node (lf 35737416622121) (lf 136350717116456) (lf 35737416622121) (lf 35737416622121)) (lf 128107668906183) (lf 1925347)) (node (node (lf 7969822190145161576584) (lf 3391829) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35737953558553) (lf 138552827412566) (lf 35737953558553) (lf 35737953558553)) (lf 16040845519) (lf 1062978719843958954)) (node (node (lf 123705863954589) (lf 3359103) (lf 123705863954589) (lf 123705863954589)) (lf 139100906021021) (lf 66526426865737) (lf 141303419347177))) (node (node (node (lf 1122439) (lf 141304359002353) (lf 1122439) (lf 1122439)) (node (lf 129204361732267) (lf 12483436602) (lf 129204361732267) (lf 129204361732267)) (lf 14161584323) (lf 140202833862875)) (node (node (lf 1237015) (lf 3162407) (lf 1237015) (lf 1237015)) (node (lf 132504104607917) (lf 105565599039546) (lf 132504104607917) (lf 132504104607917)) (lf 58829979639883) (lf 129757943185572)) (node (node (lf 120407194820755) (lf 3318163) (lf 120407194820755) (lf 120407194820755)) (node (lf 101717107875993) (lf 16107044966) (lf 101717107875993) (lf 101717107875993)) (lf 132506252353737) (lf 15906726061)) (node (node (lf 12013838499) (lf 11275378728) (lf 12013838499) (lf 12013838499)) (lf 69823350956087) (lf 1117015867454570696) (lf 1024085))) (node (node (node (lf 1286277) (lf 141303956119745) (lf 1286277) (lf 1286277)) (node (lf 3288703013) (lf 16107315312) (lf 3288703013) (lf 3288703013)) (lf 1630279) (lf 9371954918370892693662)) (node (node (lf 100615985488019) (lf 3359035) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685090995) (lf 123158187999296) (lf 12685090995) (lf 12685090995)) (lf 1679437) (lf 66527500754985)) (node (node (lf 10805813397) (lf 3441003) (lf 10805813397) (lf 10805813397)) (lf 11584834534455803985946) (lf 12544200349672429617172) (lf 62129856897103)) (node (node (lf 1417381) (lf 15033475168) (lf 1417381) (lf 1417381)) (lf 140200686117039) (lf 122610245066955) (lf 14020102025498287898684))) (node (node (node (lf 1695919) (lf 3514795) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 128653061865496) (lf 4228259887) (lf 4228259887)) (lf 963883583378350214) (lf 123710025212065)) (node (node (lf 84628054252196339615170568) (lf 3391811) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1396149973103861798) (lf 139651399532616) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 8707854109071898132676) (lf 1925227)) (node (node (lf 10671579287) (lf 3252619) (lf 10671579287) (lf 10671579287)) (lf 846779546229620890) (lf 999917878962077846) (lf 1080995317913600174)) (node (node (lf 819747502366670982) (lf 11274616839) (lf 819747502366670982) (lf 819747502366670982)) (lf 35738356260913) (lf 53332555767885) (lf 1720444884026638398)))) (node (node (node (node (lf 73733) (lf 70927023611969) (lf 73733) (lf 73733)) (node (lf 6789194545579406164104) (lf 16107233392) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 7121298999747529801888) (lf 53332690034719)) (node (node (lf 14161207443) (lf 3375385) (lf 14161207443) (lf 14161207443)) (node (lf 62125695672361) (lf 105565330604086) (lf 62125695672361) (lf 62125695672361)) (lf 128107668906181) (lf 15772442787)) (node (node (lf 50029859676187) (lf 3359063) (lf 50029859676187) (lf 50029859676187)) (node (lf 66524279136281) (lf 128657491050586) (lf 66524279136281) (lf 66524279136281)) (lf 62128917192783) (lf 62129722712141)) (node (node (lf 123705863938201) (lf 3473791) (lf 123705863938201) (lf 123705863938201)) (lf 139101174472877) (lf 53332287234073) (lf 9445818464107210014928))) (node (node (node (lf 1122313) (lf 141304358969569) (lf 1122313) (lf 1122313)) (node (lf 102816082649251) (lf 13422960712) (lf 102816082649251) (lf 102816082649251)) (lf 15235342531) (lf 123710025162911)) (node (node (lf 30238650343447) (lf 3457321) (lf 30238650343447) (lf 30238650343447)) (node (lf 8855301943827497320592) (lf 119859250413626) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 120410416455883) (lf 57731273252903)) (node (node (lf 981871590655615122) (lf 3473761) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953526425) (lf 131957099724906) (lf 12953526425) (lf 12953526425)) (lf 8855446076609906933904) (lf 16175177933)) (node (node (lf 12013887651) (lf 12483338298) (lf 12013887651) (lf 12013887651)) (lf 69823216705591) (lf 1794139) (lf 13872528070709319761976))) (node (node (node (lf 1679533) (lf 9482770506746634698944) (lf 1679533) (lf 1679533)) (node (lf 11879686315) (lf 16912621692) (lf 11879686315) (lf 11879686315)) (lf 56630151028807) (lf 70925010329633)) (node (node (lf 7895918115861830975622) (lf 3522875) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12013838485) (lf 136352327729216) (lf 12013838485) (lf 12013838485)) (lf 6241787981) (lf 62129453998121)) (node (node (lf 14832345237) (lf 3178861) (lf 14832345237) (lf 14832345237)) (lf 105016045559987) (lf 1540282755513507862) (lf 61030076833871)) (node (node (lf 56627600613411) (lf 16107044869) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866551) (lf 8191345281055680184474) (lf 139104127525053))) (node (node (node (lf 270353) (lf 3211529) (lf 270353) (lf 270353)) (node (lf 11879702699) (lf 139648178307096) (lf 11879702699) (lf 11879702699)) (lf 48933166964805) (lf 141302345490593)) (node (node (lf 84122774184073) (lf 3342663) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015777091751) (lf 835668) (lf 105015777091751) (lf 105015777091751)) (lf 5302214727) (lf 13355938164705535279146)) (node (node (lf 14966579351) (lf 3449251) (lf 14966579351) (lf 14966579351)) (lf 35738222026781) (lf 48934106603593) (lf 70926084202577)) (node (node (lf 26940786663433) (lf 12483354682) (lf 26940786663433) (lf 26940786663433)) (lf 96718788228421268288241712) (lf 123709890977997) (lf 140203773386943))))) (node (node (node (node (node (lf 1204357) (lf 140203706269886) (lf 1204357) (lf 1204357)) (node (lf 89464347790445215167578120) (lf 688135) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115691421881) (lf 139103322218701)) (node (node (lf 1450129) (lf 3260685) (lf 1450129) (lf 1450129)) (node (lf 12819226795) (lf 11274977320) (lf 12819226795) (lf 12819226795)) (lf 99135754527523827993837576) (lf 141302345474209)) (node (node (lf 88520954912905) (lf 3490121) (lf 88520954912905) (lf 88520954912905)) (node (lf 855785096552530086) (lf 17046683732) (lf 855785096552530086) (lf 855785096552530086)) (lf 14966989007) (lf 131407411962059)) (node (node (lf 53328528793625) (lf 3219847) (lf 53328528793625) (lf 53328528793625)) (lf 106115557187757) (lf 53332287348761) (lf 111225344864161882050265136))) (node (node (node (lf 1220741) (lf 70926889525313) (lf 1220741) (lf 1220741)) (node (lf 8560118009301034107016) (lf 17046683655) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602263833815416992) (lf 52232909938719)) (node (node (lf 46730922074131) (lf 3522841) (lf 46730922074131) (lf 46730922074131)) (node (lf 97318524526761) (lf 123157516910646) (lf 97318524526761) (lf 97318524526761)) (lf 7969930299079227113608) (lf 15906660517)) (node (node (lf 50031738707987) (lf 3539287) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953526455) (lf 15033221216) (lf 12953526455) (lf 12953526455)) (lf 101553310987325458780586000) (lf 13429788193594314162220)) (node (node (lf 8265006124671624773776) (lf 1106053) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1564735) (lf 136903762043081) (lf 9445818463007429755056))) (node (node (node (lf 6198790635083801870468) (lf 141304224751841) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1053937981860438178) (lf 14630920282) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 46734143692867) (lf 122610245099679)) (node (node (lf 47832447049751) (lf 3211569) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466531) (lf 136351925076026) (lf 1466531) (lf 1466531)) (lf 129206509461699) (lf 13208364209916567142438)) (node (node (lf 4093878299) (lf 3408231) (lf 4093878299) (lf 4093878299)) (node (lf 136902151184553) (lf 138554572243056) (lf 136902151184553) (lf 136902151184553)) (lf 14698569923) (lf 16980484269)) (node (node (lf 11342749859) (lf 688133) (lf 11342749859) (lf 11342749859)) (lf 106115691405495) (lf 1558297154224209946) (lf 140754200363224))) (node (node (node (lf 1433745) (lf 3195139) (lf 1433745) (lf 1433745)) (node (lf 12685025453) (lf 105563317338136) (lf 12685025453) (lf 12685025453)) (lf 56630687948871) (lf 106390194929471084095537184)) (node (node (lf 18143619768341) (lf 3375425) (lf 18143619768341) (lf 18143619768341)) (node (lf 103366442500260) (lf 119860189937736) (lf 103366442500260) (lf 103366442500260)) (lf 15906480331) (lf 16712016073)) (node (node (lf 2080595991) (lf 3408241) (lf 2080595991) (lf 2080595991)) (lf 105015911276715) (lf 122610110881943) (lf 132507192090799)) (node (node (lf 56628540137507) (lf 16912523388) (lf 56628540137507) (lf 56628540137507)) (lf 7084410014100092207262) (lf 1810525) (lf 1153060608667254972)))) (node (node (node (node (lf 1335431) (lf 70927023841377) (lf 1335431) (lf 1335431)) (node (lf 128104447402149) (lf 14630838362) (lf 128104447402149) (lf 128104447402149)) (lf 106115691389089) (lf 1135030266232520860)) (node (node (lf 1234000593027235859) (lf 3211535) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 16040583343) (lf 11275124776) (lf 16040583343) (lf 16040583343)) (lf 128106595147973) (lf 9445746397716005126304)) (node (node (lf 7969714099905612644488) (lf 3342667) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 855784546461073558) (lf 128657222615126) (lf 855784546461073558) (lf 855784546461073558)) (lf 16040714443) (lf 1071986469458690250)) (node (node (lf 53330676293657) (lf 3441021) (lf 53330676293657) (lf 53330676293657)) (lf 12685107357) (lf 53332287332425) (lf 132507192107241))) (node (node (node (lf 188423) (lf 70926620958785) (lf 188423) (lf 188423)) (node (lf 58827831861283) (lf 11275477032) (lf 58827831861283) (lf 58827831861283)) (lf 1450199766641705027) (lf 69825364418591)) (node (node (lf 10537312403) (lf 3211553) (lf 10537312403) (lf 10537312403)) (node (lf 132503030849705) (lf 136351656640566) (lf 132503030849705) (lf 132503030849705)) (lf 8560262142083443753096) (lf 15637979301)) (node (node (lf 102814874558611) (lf 3473755) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115288719529) (lf 138553498501216) (lf 106115288719529) (lf 106115288719529)) (lf 123709085556937) (lf 132507057873069)) (node (node (lf 1306066984232058915) (lf 10200743941) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 69823350956091) (lf 123709622395033) (lf 15168323762))) (node (node (node (lf 1286289) (lf 141304224555201) (lf 1286289) (lf 1286289)) (node (lf 1417261) (lf 1187942) (lf 1417261) (lf 1417261)) (lf 13758931139) (lf 140202699579551)) (node (node (lf 100615985504407) (lf 3473719) (lf 100615985504407) (lf 100615985504407)) (node (lf 12282388627) (lf 12885590080) (lf 12282388627) (lf 12282388627)) (lf 1053955576194228418) (lf 62129454243913)) (node (node (lf 10537361557) (lf 3539303) (lf 10537361557) (lf 10537361557)) (node (lf 1531963) (lf 139654889193596) (lf 1531963) (lf 1531963)) (lf 51132995510293) (lf 69826572574827)) (node (node (lf 11611218085) (lf 14630469637) (lf 11611218085) (lf 11611218085)) (lf 106115691372719) (lf 121510733439179) (lf 1153058409375531192))) (node (node (node (lf 1695879) (lf 3416479) (lf 1695879) (lf 1695879)) (node (lf 8707709976289488486564) (lf 119856968712216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 118211393151171) (lf 123710025212121)) (node (node (lf 48932092846103) (lf 3506497) (lf 48932092846103) (lf 48932092846103)) (node (lf 103366442385556) (lf 131954818023496) (lf 103366442385556) (lf 103366442385556)) (lf 14832738501) (lf 136905372803241)) (node (node (lf 10805829787) (lf 3506545) (lf 10805829787) (lf 10805829787)) (lf 855787295844221098) (lf 999917878962176198) (lf 140203773485231)) (node (node (lf 100617059377319) (lf 1105937) (lf 100617059377319) (lf 100617059377319)) (lf 9371810785588483047582) (lf 53332555816989) (lf 1720445434923302974)))) (node (node (node (node (lf 1597603) (lf 70927023808577) (lf 1597603) (lf 1597603)) (node (lf 128104447385737) (lf 1106022) (lf 128104447385737) (lf 128104447385737)) (lf 141300197728441) (lf 53332690034775)) (node (node (lf 14161191059) (lf 3326223) (lf 14161191059) (lf 14161191059)) (node (lf 62125695688745) (lf 138549740404776) (lf 62125695688745) (lf 62125695688745)) (lf 128106595147913) (lf 1859779)) (node (node (lf 7969822190145161560200) (lf 3424597) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 66524816023607) (lf 139652339056726) (lf 66524816023607) (lf 66524816023607)) (lf 8781650092566125297862) (lf 1071985919098699946)) (node (node (lf 123705863954585) (lf 3383707) (lf 123705863954585) (lf 123705863954585)) (lf 12953559213) (lf 48933972287513) (lf 141303419314385))) (node (node (node (lf 1237127) (lf 141304359002337) (lf 1237127) (lf 1237127)) (node (lf 102815948431523) (lf 12885426193) (lf 102815948431523) (lf 102815948431523)) (lf 15235326147) (lf 123710025195679)) (node (node (lf 17044108140563) (lf 3375401) (lf 17044108140563) (lf 17044108140563)) (node (lf 132504104607913) (lf 109963645616186) (lf 132504104607913) (lf 132504104607913)) (lf 58829979607107) (lf 127558517031076)) (node (node (lf 120409073901723) (lf 3375457) (lf 120409073901723) (lf 120409073901723)) (node (lf 136901614297257) (lf 16643981414) (lf 136901614297257) (lf 136901614297257)) (lf 8265082710607389065360) (lf 139104127639757)) (node (node (lf 15235063971) (lf 12214255621) (lf 15235063971) (lf 15235063971)) (lf 69823350956063) (lf 1008925627905540248) (lf 204517485248596))) (node (node (node (lf 1417349) (lf 141303419248833) (lf 1417349) (lf 1417349)) (node (lf 7315267629) (lf 16643981329) (lf 7315267629) (lf 7315267629)) (lf 47833655337027) (lf 9371950412022486253726)) (node (node (lf 118209782145171) (lf 3391803) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416606373) (lf 12885737536) (lf 12416606373) (lf 12416606373)) (lf 5436448843) (lf 57731273269289)) (node (node (lf 12684894365) (lf 3457387) (lf 12684894365) (lf 12684894365)) (lf 1414164371881812010) (lf 1761367) (lf 62129856897071)) (node (node (lf 1368103) (lf 835589) (lf 1368103) (lf 1368103)) (lf 140200686117023) (lf 122610245066907) (lf 141304224653533))) (node (node (node (lf 927837191354318982) (lf 3547567) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449485359) (lf 131951596797976) (lf 7449485359) (lf 7449485359)) (lf 963883583311200390) (lf 141302345490649)) (node (node (lf 84628054252200188107210760) (lf 3260741) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1396149973103861782) (lf 14362001492) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 1695823) (lf 59930564976683)) (node (node (lf 12819095707) (lf 3375481) (lf 12819095707) (lf 12819095707)) (lf 855786745484361882) (lf 999917328870719638) (lf 1144046262788145326)) (node (node (lf 819750800968704134) (lf 11275395112) (lf 819750800968704134) (lf 819750800968704134)) (lf 35738356162593) (lf 68725987057749) (lf 141304358887647)))) (node (node (node (node (lf 172037) (lf 70926889590897) (lf 172037) (lf 172037)) (node (lf 8560118009301034123428) (lf 16643981319) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933595545776) (lf 53332690001999)) (node (node (lf 12013756563) (lf 3408153) (lf 12013756563) (lf 12013756563)) (node (lf 62126769446957) (lf 109963377180726) (lf 62126769446957) (lf 62126769446957)) (lf 119310502109321) (lf 15906709731)) (node (node (lf 50029725442067) (lf 3408215) (lf 50029725442067) (lf 50029725442067)) (node (lf 35737953443865) (lf 131956025983066) (lf 35737953443865) (lf 35737953443865)) (lf 53331750395977) (lf 62129722712109)) (node (node (lf 123708011454621) (lf 3506559) (lf 123708011454621) (lf 123708011454621)) (lf 139101174472861) (lf 66526963769369) (lf 9445818464107210014896))) (node (node (node (lf 40134926082057) (lf 141304358969537) (lf 40134926082057) (lf 40134926082057)) (node (lf 129204361715875) (lf 688145) (lf 129204361715875) (lf 129204361715875)) (lf 14161633475) (lf 140202833862863)) (node (node (lf 47830836387863) (lf 3506473) (lf 47830836387863) (lf 47830836387863)) (node (lf 8855301943827497287824) (lf 123157785346106) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 120410282221763) (lf 61029808136231)) (node (node (lf 981886983952629915) (lf 3490145) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16711688377) (lf 136355146301546) (lf 16711688377) (lf 16711688377)) (lf 8855446076609772716176) (lf 16175177901)) (node (node (lf 15235113123) (lf 12885426181) (lf 15235113123) (lf 15235113123)) (lf 69823216705583) (lf 51133398212635) (lf 141303956185305))) (node (node (node (lf 918828892453732484) (lf 9482770504547611443392) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11611234469) (lf 17046839422) (lf 11611234469) (lf 11611234469)) (lf 56630687899719) (lf 70925010313297)) (node (node (lf 7896026202252887867526) (lf 3277117) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12685090981) (lf 138551351017536) (lf 12685090981) (lf 12685090981)) (lf 7315529805) (lf 66527500509225)) (node (node (lf 14832607389) (lf 3309933) (lf 14832607389) (lf 14832607389)) (lf 105016045559979) (lf 1540279456911376406) (lf 61030076833839)) (node (node (lf 30239724216359) (lf 16107217008) (lf 30239724216359) (lf 30239724216359)) (lf 140200551866543) (lf 999920078253867162) (lf 140754468831452))) (node (node (node (lf 401425) (lf 3227913) (lf 401425) (lf 401425)) (node (lf 11879702695) (lf 100066832859176) (lf 11879702695) (lf 11879702695)) (lf 40136939708425) (lf 123709890961617)) (node (node (lf 119307280507029) (lf 3375433) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015777091735) (lf 15704342612) (lf 105015777091735) (lf 105015777091735)) (lf 6375989319) (lf 1630363545428901930)) (node (node (lf 14966841503) (lf 3473785) (lf 14966841503) (lf 14966841503)) (lf 68723839311931) (lf 66526426882133) (lf 62129856716849)) (node (node (lf 31338833174537) (lf 12885426183) (lf 31338833174537) (lf 31338833174537)) (lf 96718788228421268288241696) (lf 139103322218715) (lf 140754603065566))))) (node (node (node (node (node (lf 1335429) (lf 2105473) (lf 1335429) (lf 1335429)) (node (lf 89464347826474012186542088) (lf 1106004) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115691421857) (lf 139103322218653)) (node (node (lf 1712273) (lf 3293453) (lf 1712273) (lf 1712273)) (node (lf 16040452267) (lf 117659019165736) (lf 16040452267) (lf 16040452267)) (lf 99135754527527676485877768) (lf 9445746397716005191888)) (node (node (lf 119307817394325) (lf 3539273) (lf 119307817394325) (lf 119307817394325)) (node (lf 855785096552530070) (lf 119861129461846) (lf 855785096552530070) (lf 855785096552530070)) (lf 16040730831) (lf 131407411962027)) (node (node (lf 53330676293663) (lf 3375485) (lf 53330676293663) (lf 53330676293663)) (lf 106115557187741) (lf 66526426882121) (lf 111225898279995991998988336))) (node (node (node (lf 1351813) (lf 70926889394241) (lf 1351813) (lf 1351813)) (node (lf 1400875) (lf 17046757502) (lf 1400875) (lf 1400875)) (lf 1597507) (lf 69825364451407)) (node (node (lf 46731190542357) (lf 3195163) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751783085) (lf 12214648886) (lf 106114751783085) (lf 106114751783085)) (lf 8560226109437932765320) (lf 15235326117)) (node (node (lf 10404368998033204142098) (lf 3359067) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12416639145) (lf 128657893703776) (lf 12416639145) (lf 12416639145)) (lf 123709085573325) (lf 16175177963)) (node (node (lf 8265006124671624741008) (lf 1187845) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 35738356244535) (lf 119311441666201) (lf 1859795))) (node (node (node (lf 7379382255801213173892) (lf 141304224751809) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1053944579064430763) (lf 15033171985) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 46734412161093) (lf 140202699612367)) (node (node (lf 84023517546408279781031942) (lf 3359031) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1466515) (lf 138550948364346) (lf 1466515) (lf 1466515)) (lf 129207314800843) (lf 1612349146650951718)) (node (node (lf 4093911069) (lf 3424615) (lf 4093911069) (lf 4093911069)) (node (lf 136902151184537) (lf 139654083887216) (lf 136902151184537) (lf 136902151184537)) (lf 14698569875) (lf 9298240007368015970476)) (node (node (lf 11611185315) (lf 1089620) (lf 11611185315) (lf 11611185315)) (lf 106115691405487) (lf 122610379350227) (lf 140754200363192))) (node (node (node (lf 1695889) (lf 3219847) (lf 1695889) (lf 1695889)) (node (lf 15906250925) (lf 109961363914776) (lf 15906250925) (lf 15906250925)) (lf 98531217821735768159698950) (lf 106390194929471084095471648)) (node (node (lf 13745439023113) (lf 3408193) (lf 13745439023113) (lf 13745439023113)) (node (lf 103366442500244) (lf 123158724870216) (lf 103366442500244) (lf 103366442500244)) (lf 14027432133) (lf 16712016041)) (node (node (lf 4228112407) (lf 3441009) (lf 4228112407) (lf 4228112407)) (lf 105015911276699) (lf 119311441649815) (lf 140203907735759)) (node (node (lf 56628540203047) (lf 17046683653) (lf 56628540203047) (lf 56628540203047)) (lf 9371810785588751548590) (lf 53332555817045) (lf 2089087)))) (node (node (node (node (lf 1597575) (lf 70927023841345) (lf 1597575) (lf 1597575)) (node (lf 128104984289447) (lf 15033171975) (lf 128104984289447) (lf 128104984289447)) (lf 141300197744825) (lf 1135028616763637916)) (node (node (lf 10134659219) (lf 3244303) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 128654135607336) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 110514274869385) (lf 9445746397715736690848)) (node (node (lf 7969822190145161576596) (lf 3342673) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1515577) (lf 131955757547606) (lf 1515577) (lf 1515577)) (lf 14966972615) (lf 1071986469458690218)) (node (node (lf 87045020344130017658339344) (lf 3506557) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 16980091067) (lf 66526963769429) (lf 132507192107217))) (node (node (node (lf 319495) (lf 70926084087873) (lf 319495) (lf 319495)) (node (lf 10994520702001000833058) (lf 12215001142) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13356277955) (lf 123710025195735)) (node (node (lf 10537345173) (lf 3277089) (lf 10537345173) (lf 10537345173)) (node (lf 106114751766697) (lf 138550679928886) (lf 106114751766697) (lf 106114751766697)) (lf 1663051) (lf 15906414757)) (node (node (lf 120407060603027) (lf 3490139) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115288719513) (lf 139653010145376) (lf 106115288719513) (lf 106115288719513)) (lf 132505178579145) (lf 16980484331)) (node (node (lf 11208532131) (lf 10201636888) (lf 11208532131) (lf 11208532131)) (lf 35738356211759) (lf 136904298930329) (lf 1024121))) (node (node (node (lf 1417361) (lf 141303956250849) (lf 1417361) (lf 1417361)) (node (lf 4094009387) (lf 15704662122) (lf 4094009387) (lf 4094009387)) (lf 13758963909) (lf 8265145767599913156766)) (node (node (lf 118208171548823) (lf 3506487) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550824099) (lf 117660629778496) (lf 12550824099) (lf 12550824099)) (lf 1053962173398221003) (lf 62129454243881)) (node (node (lf 12684861595) (lf 3359083) (lf 12684861595) (lf 12684861595)) (lf 34638710399003) (lf 6241820693) (lf 62129856929839)) (node (node (lf 11611218085) (lf 14630821978) (lf 11611218085) (lf 11611218085)) (lf 106115691372703) (lf 121510733439131) (lf 2072701))) (node (node (node (lf 1433759) (lf 3449251) (lf 1433759) (lf 1433759)) (node (lf 1433647) (lf 123155503644696) (lf 1433647) (lf 1433647)) (lf 927851487757353094) (lf 123710025212113)) (node (node (lf 84628054144109948558278664) (lf 3522881) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1499191) (lf 136352864600136) (lf 1499191) (lf 1499191)) (lf 15906480325) (lf 136904835670185)) (node (node (lf 12819112095) (lf 3539313) (lf 12819112095) (lf 12819112095)) (lf 855787295844221082) (lf 999917878962176150) (lf 1144046262788374734)) (node (node (lf 100617059360931) (lf 1187975) (lf 100617059360931) (lf 100617059360931)) (lf 9371806279240076607646) (lf 68725718605909) (lf 14093889002892771967038)))) (node (node (node (node (lf 873787397950718084) (lf 70927023743073) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 101716705222793) (lf 15704580202) (lf 101716705222793) (lf 101716705222793)) (lf 141300197728433) (lf 53332690034767)) (node (node (lf 10403111059) (lf 3391763) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446959) (lf 139649252048936) (lf 62126769446959) (lf 62126769446959)) (lf 119311039013061) (lf 1859747)) (node (node (lf 1269787) (lf 3473749) (lf 1269787) (lf 1269787)) (node (lf 31339772715033) (lf 123159932829786) (lf 31339772715033) (lf 31339772715033)) (lf 1712209) (lf 1941613)) (node (node (lf 123708011454623) (lf 3408255) (lf 123708011454623) (lf 123708011454623)) (lf 12953559197) (lf 66526426865689) (lf 141303419314353))) (node (node (node (lf 1368199) (lf 141304359002305) (lf 1368199) (lf 1368199)) (node (lf 129204227498147) (lf 12886089792) (lf 129204227498147) (lf 129204227498147)) (lf 13624729795) (lf 123710025162959)) (node (node (lf 30238247673875) (lf 3408169) (lf 30238247673875) (lf 30238247673875)) (node (lf 7084346957107568115856) (lf 12482936890) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 12175256455500821782594) (lf 129757540286628)) (node (node (lf 120409073868947) (lf 3408225) (lf 120409073868947) (lf 120409073868947)) (node (lf 136901614297241) (lf 16912449638) (lf 136901614297241) (lf 136901614297241)) (lf 8855378520966094717072) (lf 139104127639725)) (node (node (lf 11476983971) (lf 12214902838) (lf 11476983971) (lf 11476983971)) (lf 34638576148527) (lf 1117015867454570648) (lf 2039929))) (node (node (node (lf 1417373) (lf 9482770506747171700960) (lf 1417373) (lf 1417373)) (node (lf 4094009381) (lf 16644186232) (lf 4094009381) (lf 4094009381)) (lf 56629748359235) (lf 1843297)) (node (node (lf 118209782210711) (lf 3440955) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685041829) (lf 128655746220096) (lf 12685041829) (lf 12685041829)) (lf 7315497035) (lf 66528037642313)) (node (node (lf 14832378013) (lf 3506539) (lf 14832378013) (lf 14832378013)) (lf 1414164371881811994) (lf 52232775720983) (lf 69826572574799)) (node (node (lf 25841275035683) (lf 1089638) (lf 25841275035683) (lf 25841275035683)) (lf 105015911309487) (lf 120410684874907) (lf 141304224653501))) (node (node (node (lf 1187857) (lf 3383707) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 136349643374616) (lf 3154468903) (lf 3154468903)) (lf 1646665) (lf 123710025179297)) (node (node (lf 84628054252200188107194376) (lf 3342661) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1396146674501730326) (lf 14630469716) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 5436465227) (lf 1630363545496281162)) (node (node (lf 14966579355) (lf 3408249) (lf 14966579355) (lf 14966579355)) (lf 1548349) (lf 1777753) (lf 1144045712696787118)) (node (node (lf 819750800901554310) (lf 12214919222) (lf 819750800901554310) (lf 819750800901554310)) (lf 70922862567473) (lf 53332555767837) (lf 141304358887615)))) (node (node (node (node (lf 303109) (lf 70926889590881) (lf 303109) (lf 303109)) (node (lf 8560081976655523119240) (lf 16644104312) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602264933595545760) (lf 69825498701911)) (node (node (lf 14161240211) (lf 3424537) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446953) (lf 12214501430) (lf 62126769446953) (lf 62126769446953)) (lf 128106595131529) (lf 15638225093)) (node (node (lf 50031738724379) (lf 3424599) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524816023593) (lf 136354072559706) (lf 66524816023593) (lf 66524816023593)) (lf 62127843418185) (lf 68727060930637)) (node (node (lf 123708011454617) (lf 3539327) (lf 123708011454617) (lf 123708011454617)) (lf 16980091053) (lf 66526426767385) (lf 8892402629997261095088))) (node (node (node (lf 79790579942186610048679940) (lf 141304358904001) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129205167055019) (lf 1187924) (lf 129205167055019) (lf 129205167055019)) (lf 15235375299) (lf 140202833862815)) (node (node (lf 47832447000599) (lf 3522857) (lf 47832447000599) (lf 47832447000599)) (node (lf 8855301943827363070096) (lf 12483084346) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 129206375243971) (lf 1612349146718330950)) (node (node (lf 981886983952621714) (lf 3514795) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12416524441) (lf 138554169589866) (lf 12416524441) (lf 12416524441)) (lf 14698602707) (lf 139104396091597)) (node (node (lf 8338730055520019054755) (lf 12885991488) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823216705567) (lf 1558297154291458122) (lf 141303956185273))) (node (node (node (lf 647215) (lf 9482761497348356702400) (lf 647215) (lf 647215)) (node (lf 12684992683) (lf 92369177608216) (lf 12684992683) (lf 12684992683)) (lf 47834057990211) (lf 53332287299617)) (node (node (lf 7896026205551489900678) (lf 3309885) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12685090965) (lf 139650862661696) (lf 12685090965) (lf 12685090965)) (lf 14027432139) (lf 16712081641)) (node (node (lf 8117414157133615939732) (lf 3342701) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105016045559963) (lf 12617996333166656798742) (lf 69826438291535)) (node (node (lf 56628003282983) (lf 16643981317) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866527) (lf 999920078253801626) (lf 140754468831420))) (node (node (node (lf 663569) (lf 3178765) (lf 663569) (lf 663569)) (node (lf 12819243183) (lf 102265856147496) (lf 12819243183) (lf 12819243183)) (lf 48933703852103) (lf 141302345474265)) (node (node (lf 101715631349911) (lf 3408201) (lf 101715631349911) (lf 101715631349911)) (node (lf 101717107859607) (lf 16107044948) (lf 101717107859607) (lf 101717107859607)) (lf 7449862223) (lf 131407546245347)) (node (node (lf 8191210140627843104918) (lf 3506553) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11658900734477227884572) (lf 48934106603545) (lf 62129454063665)) (node (node (lf 31339370061833) (lf 12886007872) (lf 31339370061833) (lf 31339370061833)) (lf 96718788228421268288176160) (lf 123709890977949) (lf 140754603065534))))) (node (node (node (node (node (lf 1597573) (lf 70927023841401) (lf 1597573) (lf 1597573)) (node (lf 89464347826477860678582280) (lf 14362001415) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 141300197744829) (lf 1135030266232520908)) (node (node (lf 1204243) (lf 3326221) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 119858042454056) (lf 12819226791) (lf 12819226791)) (lf 99135754527527676485861384) (lf 8302034753247350751392)) (node (node (lf 119307280490633) (lf 3195211) (lf 119307280490633) (lf 119307280490633)) (node (lf 828762948696850582) (lf 123159664394326) (lf 828762948696850582) (lf 828762948696850582)) (lf 13893198023) (lf 131407411765419)) (node (node (lf 53328528777241) (lf 3391869) (lf 53328528777241) (lf 53328528777241)) (lf 139101174472891) (lf 48934106505241) (lf 111225898279995991730552880))) (node (node (node (lf 1613957) (lf 70926621089889) (lf 1613957) (lf 1613957)) (node (lf 58827831877675) (lf 10201735192) (lf 58827831877675) (lf 58827831877675)) (lf 4765294659) (lf 69825364451359)) (node (node (lf 86321931657363) (lf 3440927) (lf 86321931657363) (lf 86321931657363)) (node (lf 132503030849709) (lf 128655075131446) (lf 132503030849709) (lf 132503030849709)) (lf 8560262138234951729288) (lf 15906709701)) (node (node (lf 87421711769747) (lf 3391835) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416639129) (lf 131956428636256) (lf 12416639129) (lf 12416639129)) (lf 132505178595529) (lf 139104396091627)) (node (node (lf 8265006124671490523280) (lf 1089553) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 35738356244527) (lf 136903762043033) (lf 1859763))) (node (node (node (lf 7379454313395251101828) (lf 141304224686305) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1053944578930204834) (lf 15033573472) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 11953868503918561476612) (lf 140202699612319)) (node (node (lf 100615582834835) (lf 3408183) (lf 100615582834835) (lf 100615582834835)) (node (lf 12550856883) (lf 139650460008506) (lf 12550856883) (lf 12550856883)) (lf 129207314768067) (lf 1908841)) (node (node (lf 6241394717) (lf 3457383) (lf 6241394717) (lf 6241394717)) (node (lf 136901614182553) (lf 138555109113976) (lf 136901614182553) (lf 136901614182553)) (lf 981902380672499858) (lf 1957999)) (node (node (lf 11611185315) (lf 14362001413) (lf 11611185315) (lf 11611185315)) (lf 106115691405471) (lf 122610379350219) (lf 140754200232120))) (node (node (node (lf 1302663) (lf 3227907) (lf 1302663) (lf 1302663)) (node (lf 12684992677) (lf 10201235480) (lf 12684992677) (lf 12684992677)) (lf 118210990497987) (lf 106390194929471083827036192)) (node (node (lf 31338296188951) (lf 3440961) (lf 31338296188951) (lf 31338296188951)) (node (lf 101167016476820) (lf 13422608456) (lf 101167016476820) (lf 101167016476820)) (lf 14832771277) (lf 15638012073)) (node (node (lf 6375596055) (lf 3457393) (lf 6375596055) (lf 6375596055)) (lf 105015911211163) (lf 122609976631447) (lf 140203907735727)) (node (node (lf 88858040197222780681601030) (lf 17046741118) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9371810785588751548574) (lf 53332555817037) (lf 1720445434923434078)))) (node (node (node (node (lf 1335443) (lf 70927023808625) (lf 1335443) (lf 1335443)) (node (lf 128105521160359) (lf 15033491552) (lf 128105521160359) (lf 128105521160359)) (lf 141300197744817) (lf 1135030266232406172)) (node (node (lf 10403094675) (lf 3260687) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 131952670539816) (lf 1450033) (lf 1450033)) (lf 128107132035271) (lf 9445746396616225063072)) (node (node (lf 7969822186296669536392) (lf 3375445) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35737953558569) (lf 136353804124246) (lf 35737953558569) (lf 35737953558569)) (lf 16040714439) (lf 1071986469458493610)) (node (node (lf 87046200935750735069642768) (lf 3539325) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139100906021037) (lf 53332287332377) (lf 141303419363561))) (node (node (node (lf 581639) (lf 141304359002361) (lf 581639) (lf 581639)) (node (lf 102816082665643) (lf 12482723857) (lf 102816082665643) (lf 102816082665643)) (lf 13624713411) (lf 123710025195727)) (node (node (lf 702645114753925252) (lf 3391779) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 132503030833321) (lf 139650191573046) (lf 132503030833321) (lf 132503030833321)) (lf 58829979623499) (lf 129757943185604)) (node (node (lf 120409073885339) (lf 3342685) (lf 120409073885339) (lf 120409073885339)) (node (lf 136902151184567) (lf 15704342630) (lf 136902151184567) (lf 136902151184567)) (lf 132506252353741) (lf 15906726093)) (node (node (lf 11476967587) (lf 11274616837) (lf 11476967587) (lf 11476967587)) (lf 35738356211743) (lf 136903761928345) (lf 991317))) (node (node (node (lf 1679505) (lf 141303956250817) (lf 1679505) (lf 1679505)) (node (lf 7315234859) (lf 16107044881) (lf 7315234859) (lf 7315234859)) (lf 918844288368394372) (lf 9371954918371161129118)) (node (node (lf 118209782161559) (lf 3522871) (lf 118209782161559) (lf 118209782161559)) (node (lf 12550824083) (lf 119859653066816) (lf 12550824083) (lf 12550824083)) (lf 1053962173263995074) (lf 66527500755017)) (node (node (lf 14832345243) (lf 3391851) (lf 14832345243) (lf 14832345243)) (lf 33539064422427) (lf 5704818709) (lf 69826572574823)) (node (node (lf 1384613) (lf 15033171973) (lf 1384613) (lf 1384613)) (lf 140200686117047) (lf 121510733373595) (lf 8389500989))) (node (node (node (lf 1695903) (lf 3482023) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 10201382936) (lf 3288719399) (lf 3288719399)) (lf 963880284776317062) (lf 141302345490653)) (node (node (lf 84628054252200188107210772) (lf 3547567) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 31339772698647) (lf 138551887888456) (lf 31339772698647) (lf 31339772698647)) (lf 15906611405) (lf 1117024664621220008)) (node (node (lf 14966595743) (lf 3277173) (lf 14966595743) (lf 14966595743)) (lf 855787295844155546) (lf 972895731106496662) (lf 1144046262788374702)) (node (node (lf 783718705347707014) (lf 10201653272) (lf 783718705347707014) (lf 783718705347707014)) (lf 1581121) (lf 51133398294557) (lf 14093889002892771967038)))) (node (node (node (node (lf 1089541) (lf 70927023743041) (lf 1089541) (lf 1089541)) (node (lf 128105521225897) (lf 16107044871) (lf 128105521225897) (lf 128105521225897)) (lf 141300197728417) (lf 69825498701915)) (node (node (lf 12013723795) (lf 3326231) (lf 12013723795) (lf 12013723795)) (node (lf 35737416605737) (lf 102266795671606) (lf 35737416605737) (lf 35737416605737)) (lf 128107132035269) (lf 15772442819)) (node (node (lf 32437673631771) (lf 3539285) (lf 32437673631771) (lf 32437673631771)) (node (lf 66524279136297) (lf 14630568026) (lf 66524279136297) (lf 66524279136297)) (lf 53331750412361) (lf 68727060930667)) (node (node (lf 106113677893785) (lf 3441023) (lf 106113677893785) (lf 106113677893785)) (lf 16980123837) (lf 66526963769417) (lf 141303419117745))) (node (node (node (lf 1630343) (lf 141304358969585) (lf 1630343) (lf 1630343)) (node (lf 129205167038635) (lf 13422362641) (lf 129205167038635) (lf 129205167038635)) (lf 14161600707) (lf 140202833862871)) (node (node (lf 47830433718291) (lf 3424553) (lf 47830433718291) (lf 47830433718291)) (node (lf 8855234388183685070992) (lf 117660227125306) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 113813212455107) (lf 129757942939812)) (node (node (lf 837756402579759250) (lf 3440993) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953526441) (lf 17046683750) (lf 12953526441) (lf 12953526441)) (lf 8855446076609906966672) (lf 16980517101)) (node (node (lf 12013854883) (lf 12482723845) (lf 12013854883) (lf 12013854883)) (lf 34638576148511) (lf 1117015867454455960) (lf 8121032793))) (node (node (node (lf 1679517) (lf 9482770506747171569856) (lf 1679517) (lf 1679517)) (node (lf 7315365933) (lf 16912449553) (lf 7315365933) (lf 7315365933)) (lf 47834058006599) (lf 53332689952801)) (node (node (lf 6715326495144419672198) (lf 3473723) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12685041813) (lf 131954281152576) (lf 12685041813) (lf 12685041813)) (lf 5436448837) (lf 66528037642281)) (node (node (lf 12684861589) (lf 3539307) (lf 12684861589) (lf 12684861589)) (lf 1414164371814563866) (lf 1540282755513507910) (lf 69826438324327)) (node (node (lf 30239321546787) (lf 15704563818) (lf 30239321546787) (lf 30239321546787)) (lf 105015911309471) (lf 999920078253867210) (lf 141304224522429))) (node (node (node (lf 139273) (lf 3178761) (lf 139273) (lf 139273)) (node (lf 7449468967) (lf 138548666662936) (lf 7449468967) (lf 7449468967)) (lf 44535120453701) (lf 141302345490641)) (node (node (lf 88520954929301) (lf 3211591) (lf 88520954929301) (lf 88520954929301)) (node (lf 11437260579666835849238) (lf 15033172052) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5436465223) (lf 1630363545496281130)) (node (node (lf 12819095703) (lf 3424633) (lf 12819095703) (lf 12819095703)) (lf 35738222026797) (lf 53332287348821) (lf 1974385)) (node (node (lf 1384489) (lf 12482723847) (lf 1384489) (lf 1384489)) (lf 96716463925156082222497824) (lf 105181121517887267174711324) (lf 141304358756543)))) (node (node (node (node (lf 565253) (lf 70926889590849) (lf 565253) (lf 565253)) (node (lf 8560118005452542083208) (lf 16912449543) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602264933595480224) (lf 53332690001951)) (node (node (lf 7748434236364146507923) (lf 3473689) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 91880723694654925561987088) (lf 117659958689846) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 119311039013001) (lf 15638225061)) (node (node (lf 32437673615379) (lf 3473751) (lf 32437673615379) (lf 32437673615379)) (node (lf 66524816023577) (lf 138553095848026) (lf 66524816023577) (lf 66524816023577)) (lf 62128917192781) (lf 68727060930605)) (node (node (lf 7084274890716363292816) (lf 1105925) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 16980091037) (lf 136904298930391) (lf 9445818464107209818288))) (node (node (node (lf 79791760533807327459983364) (lf 141304358772929) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129205167022243) (lf 14362001425) (lf 129205167022243) (lf 129205167022243)) (lf 8338874188302428700867) (lf 122610245099727)) (node (node (lf 30238650327059) (lf 3309867) (lf 30238650327059) (lf 30238650327059)) (node (lf 1499315) (lf 128655343566906) (lf 1499315) (lf 1499315)) (lf 129207314784459) (lf 1612349146718330918)) (node (node (lf 1286173) (lf 3539297) (lf 1286173) (lf 1286173)) (node (lf 16711622825) (lf 139653681234026) (lf 16711622825) (lf 16711622825)) (lf 14430134467) (lf 139104396091565)) (node (node (lf 1351717) (lf 13422362629) (lf 1351717) (lf 1351717)) (lf 69823216672799) (lf 1558297154291458074) (lf 141303956054201))) (node (node (node (lf 9961593105864873607174) (lf 3162371) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906218155) (lf 100065759117336) (lf 15906218155) (lf 15906218155)) (lf 56630151012419) (lf 70925010214945)) (node (node (lf 7896026205551422750854) (lf 3277119) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416491669) (lf 13422461000) (lf 12416491669) (lf 12416491669)) (lf 13758980293) (lf 16175145161)) (node (node (lf 2214846491) (lf 3285391) (lf 2214846491) (lf 2214846491)) (lf 103916399648923) (lf 119311441748119) (lf 140203907735787)) (node (node (lf 56628540153895) (lf 16644087928) (lf 56628540153895) (lf 56628540153895)) (lf 140200551833775) (lf 990912328639266970) (lf 140754468700348))) (node (node (node (lf 1187977) (lf 3195149) (lf 1187977) (lf 1187977)) (node (lf 16040468655) (lf 105564391079976) (lf 16040468655) (lf 16040468655)) (lf 99135754527527676485877828) (lf 123709890961569)) (node (node (lf 119307280507017) (lf 3424585) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015642841239) (lf 16643981396) (lf 105015642841239) (lf 105015642841239)) (lf 14027448523) (lf 131407546245323)) (node (node (lf 1318945) (lf 3539321) (lf 1318945) (lf 1318945)) (lf 11658900736126696652828) (lf 53332287348809) (lf 111225898279995991999184976)) (node (node (lf 57727649128457) (lf 13422362631) (lf 57727649128457) (lf 57727649128457)) (lf 96718788228421268019740704) (lf 139103053766861) (lf 140754602934462))))))
set_option maxRecDepth 524288 in
private def p1095575 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21d414e88e307fd32a62ba8ca78dca300a652c53d1395328e1cb82e299431ce43d14c7f8e7a31fa64fc3cf1835326e186801f00320c6c4d78bc90f8a274c36386ed137e240e64d845b1206252264ec74f0d79326e36381d30dda274c4df8c3b88b61b02615c30d01c223ec15f8bc9186e0f2c3e28c3b133e005c6154c3b8d8e007c00c86ed1875301e60387e8992f18743f5899110ea24cc64b4c998dc61f2264bc6630be6270a64ac45b0aad311e1e18c46987f007c00c8bc90652074c3e286c7187e30ea649c2c707b20db2621cc43186d31b630e87ea8aab02f44d980b10aea16242c185870aaa03ac4ee89cf137e3114648880510a2213441c89bb13b227943f5899110ea238c63683fe99230e8c61b4c8f8fce32365fd893298271ff460987fe99170a1c0394c89922619a4643c86d126d30fe00e80190d8e1bb461f4c8586761f1a631c01f00321b1c63184870a422762641c62d0ad9320637287c498ff1cfc02d48a1927a2282602c8451809306600d801901ea306444c4c7d938616542c789cf10a2277262bc9e51386163c62b4c3d840a0a7445c8c3d07fd317662e89dc98f71ba43e14c2598ee1fa43e189d30dd2309263cc7570d8931de4cb886d11920bc263ac8c518e7264c4714c658aea1f0c6328c71937e164c4e14c6f90da25da636c29d18c131ae62e89dd107231a64e7858f1385319e4bb897911cd318e3758c6313a531964e986ed18c7077c4d74c61935e317e3768c0298bb16544e144fd8fd613f43f44c5b8bc6176a62cc3b105e1315e4e788a58c6e1ffa445c2c106d9049630b805f024a222c4c188a4978f1f1c5e3833f135d3156163838706d930ee61d89be98a70cbc4cf83cb080e0afc5e482e30392073c0f74c518dd62762105c32f108a1f144d28397057e2f2417184230416098436e82b6989f0e5c3ef4c4d90ea26443f54c4b872e0c8c20e4c49871a0db2623c2c70609311619487c69887267c00b82bf17920ca414387c50dca07bc00781ad05c60b9c1cf80ae9883210c6024c3f840a26ba61ec86f11d130ee241845b13a530e64bd8b970d7d30de15f8329060930d643788b8986718fc26285e098631d0c02d4c2f86861f124c3c989130d30a62cf8c1790a21f0a602c9e117b71ec44e14659803a006417888c510ea22cc32c89af17b6081232ccc17180a26ec1a186e50cb130163728c04984330846144c2d865e267c00b82bf1792306c1438c2b83de003c0d682e305ce0e540574bab97562642614c17f133e123c4e7818b13760cbc41d83cf060a0c2421082c904f607ba247c59f107218dc346856d0ae214fc28087c3091e11b2613c805109a1fa4612c74f13b13086199817f133e30844e7818b137620ec1e78309084208343e24bdb8d8e1b3436989d9137e168c3e1884d109e2f6a611c6c70d9a1b4c4ec89bf106e168c3e14c218b3e20e431b868d0ada15c4280853f0f861bb42364c1f9022307630b87ea98370afc1918304983321d446282f0982f1b1c60289bb06861f143e4884f0b46276436589be982b19043ff4c138c961d9c0394c118e6e1e8a607c39900b5303615f8325060d302e42187c6981326244884659803e00643e487c50b3e168c41d884f139e26fc4f289d90a421d3c2438659180f2fec47d4c058316273c2cf8c03867e1f22600c337039e086a5ffc80f0e9e1ee43f48bfd92e62fee4c9899097f3267c00b81cf05c61e9c16282c30d66112400a4bf792ee25e44b24bf58f4e0b8a5f9c6410ae52fc64bd87b897df0b2c164801497db2f244d94beb865e1f125f4c33b0f89234643a88d097cf20d43ed4be590e222ea481c48310e321c44814be38e5a1f725f0cbd313b92f7e39b87da97bb118c2ab84fd0d792f6e4dd818b139d2f663f88bd7923a25e44cb4bd58676213c3e246598fd21fc440286590f86167c4e74bd38f5e270a5e8c7570fd12f3e42387da979b114435e4bcb872e108a5e4c2bf06520c1a5e3c1df13a52f164c98940978713ac02d4bc1907216b43e34ba989c22ea25dfc6b30d6213b439d805a977b1acc35884ed089d2ee62878bb8977708fc389494d932625325dcc28b00e52ede41b87fa976b074c0de4bb384720dca5d8c6bf175f08045d6c9411757264c4594ba989c61f6a5d3c7a906be176a5d2c22f06dd2e8e34a87aa97431d945cfc8310ff52e7606180c116d12e6e17886bf1733232c5cbc969128d2e564b2877e97270f743258802972304d42ed4b8f88a2144a5c6c0bd05e52e2e0ef82f0971317fc02d4b8787222db25c2c2cd059e00525c1c70d0e2609a4271805a915720bc3ff487f8092063c43f898311552e064458b7f80922196432887e96fb1d245914b7b8e921afa42fc85f00012de634b84c70e212dde34b869900292dd6000804910be260443e4b7392e62dc64c988c496df250435e4b6d8e6a1ccc02d4b6b87721fa25b4c1e303ca2d9e000805f10c6260c4454b659116017a5b1c433085e1c2a5b0c53f0a8200525adcb5b16bf1ebc5654b5b96b62aa418987b916bb1ebc5aa4b5b96b60c4c3d78a9c96b71ee45acc6c916a71ebc57c4b5196a22d4c0e78a9916af0c7453d4b5595f21b2457e4b5396a20c5c18981cf14fd16062c08b070b2e2b822c0c5810b0a2b925a8c30d05c52d365a68b4f969e2bcc2c08af6969f16342bd8b06969b2bfc58785771651) (ReplayFast.packedGroup 6 0x26ac05889b313861ec44f08841105e211437189d913ca30544dd49b386821f22488c9c30aee315a32fc0e113560d043e280b10b5e16b44e189bf139e197c4e548b99326246232fc911122a21ac437865f117226ca00ec01d00321b346024bdb81c226ac1a080b1138e169c3e387c9100a2f845ed89e1108220bc421884513b227944e789bb0dc630564df8c0793a6196c45a4c05853a08225f0c9c701c226ac1a085a70f921f1c5ed89e11086273c4e1858b0dc626fa46fc88f12be237a481c1cf0dc21ac2449c73f10d30e743ee477b8d92196622d86bc8aab1a443d5420b85820e0417140e181c22f82074c05f10d2224a073c7ef07fe1dec33340e18162155405e89b30cb20c3407480e71206326c4dd8c2b10ea1f1c4c880e1186e0afc3e283cb180a273c5ed89e1072e082c171867f0d521f8a602cc37079e27941e683cb07460afc4d2865518da202c4f0839704160b940a881a097f3148433349039206201461b8bc907462fe44dd8851108a20ec4e789e1192e27925fcc1d3061a0c6c4d789d311fa0e8c3dd880517b62784420882f13b227943a7861d18da22d44c88997137e21d443688e31266251433386bf0efa0ff41ba8bf892070c343e4899f186e2f2415f8287120626bc18d89bb080e0b8c0d681ee92071b1c00f801918be26fc48189d296c325044c988fa8cb3155405e89b3016203a432c80e11386310c61e48b99172240461f46598cb223f662089ce8cb326cc32c818b1376314c60d4659900a006c00c80f5113221d44c88659137620ec4f28c9118d9196600c801b01ea227443688e7113221d44c88c37100a0e8c1fd8c6d13ca20bc1ec89e106f626da32bc53d190515564e380e9016215540738657061a1f143638c0713762d842d189bf1386167c4e780e1003e006c00c8c050aa2244443588fd090e14844ec86eb0cb1301e186831b190226ba5b0c30d0f8d195e32b859f0b46273c4e189bf180e26ec1888b61192226ca603c805003e006c422884f180d2d8632b859f139e270c2d189bf182a27945b089d2982b201400f801b105e20dc603c9e113b217cc2908bc7991215425b0c805116a27644208c3c916b007c00c85210d961d3c60384868caf201400f801b0cae26ec42888451076273c4f089e5138617cc2a8891110d624d433186110c2e2f1a32cc9af062a30b44d94657934a267c00b8311063626cc4d78c37179207ac0f48b610ade15b4286817b00e515564e380e90162007c00d80190aaa19642cf85a3139e270c4df8657074622d44dd818b0cb603d460a89e4916b272c488886b116a31a24e5c01f0036306232dc3a318d5195e2d189bf1386167c4e7865713ca196c4dd801f003631846028551122221ac45a8c21136522d65f4865f91fa22d400f801d00321b1c6318205090e26bc2908c508caf167c4e789c30b4626fc32d89bb003e006c00c865718c2301432f8551122221ac47e84870d8e2fa232bc59f139e270c2d189bf0cb626ec00f801b003231846028551121e244443a886b132223f43f586110cae185c24089cb08a214f42b94c61803e006c00c80f5113621ac4888c198aa230162f185f3189e278232dc01f003600640c58c0501ea206444d889f13ca21ac4378911120215442f2865b1396120429e864118c119662aa8659190a26ea32cc555138e03a4058801f003600644e18659074631c44f28c19139e062c07a8c15913621ac48885510bca30544e54c7181d2271c2aa8659076231144d94c19934a267c31b85710ffe1fec5dc816d091d19663e38329067e26cc4d789d303be196460c4c05803e006c00c818b01ea226c44e886b10da2444473855107f6178c2f983750fbe27822aacc0501d2007c00d80190aaa279441c882f139e27840c580f5113621ac48889c30be615422aac555074602c4635c3b118d330dc4d94c658eba1f9a2aac555180b30144dd4555900a271c07480b1003e006c00c85550b3e168c4e789c3137e062c07a889b113a227c435886d10de244449b89010aa217cc2f289e11396210429e89d90a42199c240861118c311442b94555900a03a400f801b003215544f28839106e273c4ec818b01ea227444f886d10de239c48083ff053a26bc6018c5f0d8e26fc62ec521090d15564e380e90162270c402855518af273c4218c3d8f622782613c3290f91155600f801b0032062c07a8899113621d44358991122215442f289cb0a7a15b430887ea81d710b423640e981d215540754c25826a0dca5d6c73900b503ae0758c5c840721cc45e40eb8aea03ac4dd8c7d190903ae10189b301d62eb245bc979116d2eb62ba8c4481d7080c4d989c701d603a40588c9117592f1e652856c975b2f1c5d64c2382f60a1c1f44bc7857e2f2419485750f921b1c0e98805133e007400c8017195226bc10288b3116e21d4436899111ce1fac1fd861106ea15b417181ad16c1080e4e38c2304060e8c1d88c56840715d40588bc713ca31944e989c30b1e164c4e789bf0f8618dc37486ed0ae227644d7845104052f1e2ba87c3178e205c4ec86e918e12f1e0758575178e15d46128c709847271c07580e9184e0ec45d6cc6b13c9080e00e801918460a741018bad0d81309e4028575184e279441c883713a6273c4ec8599137e318400e80191846077c61e4c2793a632a44d78c69100a309c426899113b2)) (q (ReplayFast.packedGroup 6 0x296c32987d919e6291c027804b0c1214f42e385e31a0628b43088a3d10ea28e46758a5b0c22168c6878a4a90db251443689970fcd343e3a788150fce265c43689450dc6021403f84a90f9211441998d0d8d7a1b345154875902a33f4499887513221f9c3a58a4d00c6013439686910e221eac16382c90481340e52d8a3d0c22340a685c7730e15341e5e2890e9a07292c40a874f0fce26444cb887510da24cc4a28cfd1472341c3d78a551a0634262d187c89a0f20543a787e7132221d44998ceb06820cec5138a350b1e34160c586629a071b1c3768d01945633fe0ef86be99fb162c67dc5210cc133ce52d86110cd619bc65a8a550f8e1f0c6798a4a99f3205c1d88c77090133de4cb88c992f22322679c30d188a2f84642833f145a289c51a8a2b07621b8c36e8a3914a200ec3a78ced17561fc2673c997197b25e44a24cb58f5e28f2658c74f1495321e02589a9019e034c05747d98ca6013c025860f0c5a1832329ca3d00ca0184329804f00961f6430786310c191f660308065190e19342e38a3d19ce1f643088cb119d628f4523882f197a0b0c41787c5148215dc36387a7148201944f689a90dc61b7452584711472294422d85210aae246443a88fb08fe110421f8cb4997b1f04177830d147a29045238577144e0afc160833b145a28c451a8cf119ea32f2658cc87147a2904523857719ce1f6430889ed13521eac3d78a55105e1a4c34a801519e60c341a0833f0652289c5158a2d017a33c46588cf5924224f44664cf38f8a1b8c34f85b301520b9a643ca3d0cd6321a673ca3d190f339c6754977990e25da673c06500c2013c0258ce70cde1944417860e99cf339c3e346538ca2194c2fd8cef8f622962673ca41147a1844673866f061a31141a0833f067628b45138a2b146a02f42be8559123221d445987c30dc628e401d8ced8d8e1b745258a5103be33a614e820699cf0c3451e8a410c22178c0328061009e012c52386510c1e15dc41787c3188a0d0419f833b145a289c5158a35017a062c2ac891910ea226449980f30cc600ec51c882d0dd22942435c32f14691f660328061009e012c2e2860d0ca61824419866b0fb21f743d48a3d009626a43d78a550f862f8435482e9012602ba3ecc5c5009e012c304866b0c1a018403286531066339c52187a90f4a28f452086110bc61f646748ced144e33bc43587c719d521ae0328c6b19e6246c435892711a60dd44f489a500ea018c0268397071a28d451882410e22293464b87af06a629541d28cf499e715f403189ed19e533d61948a2c99e7156405e8a2d06160c940f74cf1817a1562677c06113da026406c4ced947a2f846754ce999d228f2675c7af14a933a63d78ce514a9339e009800f0b8a013c02586090c6e151a21ec06500c601343fe87fb0fba1f6c21e835b048206e40dd8c6b0e1510f6032804f0e1e1c342e3843d099133963e3840300c601841c68c4507c5338e14e878099c31d2c3f34cdf8a8a04da32fc8190cbd33761af813699b70ccc1834cd986ea1f8266bc33f0f8933562fd87de99a7062c5fc4cd18996178260ec3ab1839333e41887dc999b20c43ed48ed933a0fec439c87311d9332e5e48a2c99931d5c35e4cc78c3a1f9a662c5210efd330e41685210f1133063ab86be997f0c8c2114cbd857e28b465dc0bd19730e941794cb7858632d61628014918b23144c98898996727a44d28075014602945ba4cb185ea077c5254caf905e1f6a431c98310c52e065c0805e995b02f417a4cab88b6148435f8ca996c211fa5b7c99316dd135637d86f709aa12d2652c7570cb50ebe0c283af07fd328619f822290fb21f402448618c22185c2eb8a4290bf218442f4c9b894a28e2619c53d186531ae3d5843b18d6172c3ed4c97844e08ac2df85bd023a048c25984af16e91fb640b83ab0fd90bf60d682fd05cd32462978ca09913025c06b4c0f8736303a641c4e909ca1aba638cc7118fb180c3a087da98e330c43ed87dd0c0a303a635cba9099131a63fd87ff07a62ee2631c4eb089d318604080851482291c2cf868c98af315c5478a810d962a2a62bcc570db21b4c5984c5795d61b345734c41987a1d043a18c4098a7294440a8a5a98a3270436989d4988730f439f873d18832e2402d8c3f87361f7a61ec7db0fba0e645c44c2d8a7a17842eb8573012a180409b4b898c022e22615c3cf0ffd30861cb82e497db11243594bdb84fe1e624e5c1e9060d24064b489009223184c3314905874a074c17848fd877231b232dc3b10fd10bbe1a087c4803b277400e865b061a03844d580b1003e00643e287c70d8e15d42d785ad0b4e26fc4e789c70dba27644e9852108b6121c47d887512821b040e982ef17d922d60e983068cb700744ee88fd100a02c44e187b113c221044178843108a1b8c4ec89e5139e26ec4df89d30cb6162c45a48fd900a0c3407089ab01621f242ba89ca803b00744ee48bd8ebe2eda32fc61d09030ec43f5401d81c226ac00f801906822f6c47e891117c216bc2d6865f137e273c4dd87c50dca1b744d789d913a60074290845b117a12044398904983318746368c1597ae155a603c97912392f861a087c692230d042ba87c691fb2f6c07089ab0162201448888fd139716bc2d689c3137e273c3d889e1108220bc42289d913ca301c4dd48fd91fa2f6c488880501c2) (q (ReplayFast.packedGroup 6 0x1eec6b489971322233c4bc899308822d8c2278913123a24cc2a885af0ab2198c0718a269ad3292c64e8a510e9e18346c385fb148e331c0dd4bcb949632745288a5b0e9e18346c385fb148e06ec30e806500c61dcc62985e30ca628f469387e7132a1cb43488bcb13121f743868a3511a60dd41c6822514620eac1a94d2794a215dc525806300ca29343b88749196e296c629861d0fce26444c989330fb2198c51c85af144e062c6c68a34996f20bc3fd4c9d9a7e361a64dc6dd17d1318641b87c297df0a743c44b858e8e1d3c3fd8a5a96ef1b8c25584a9089211ca467c08500fe265c4c8897913262474499855719f6114464d4875935227b465b486b92f2244a3ecca5114b6314c30e8cfc8dfb0b1c3d541bb8c1a290465a8a550376169c29e87d90f5627b432986fd0ae6018415f8c888fb329043298cb514aa183437e81bb0d221a4c29e85730b4e01844f68065009e35fc6c080d68dfb290465a8a550376168c4f680650fb21834520853d0ca61eac37e85e10e070b046bc46fd948232d452a81bb0b4627b4032843508d906ee65a8a551b0e1834520853d0ca6018c03089a913da0194027856d0ad606ec41787ff0ff61f1c37e82fb07c61c0c3d58365193a2e12381c0631b0e32d452a81bb105e183452086530ffe14f42b687c705f60184027806513da1fec37e83e30ad61f0c3d3843908da1ba469387710e0617820ddccb514aa21ac6228a410ca6183429e856d10d6034c6c3856b10ea1eac64387d703760bec172489d92f2227243acd75193a2fba0ddc061009626a44f68065009e1e9c0dd8b7706d604da435ca5b0ca618345208cb514aa361c2fd8a4710ea14f42b584510ada28b46c68a35076231844208a51119e1f24363886b1af934e669c8998993b10d42f048cf94a2296c51680b1061a0bcc46788ef133a35f2630ca2d0ca61834520853d196a29546c3856d0ad6363451a83b10f8e1f0c363830d145a1144058806113da292c64e80d7068e28ac0ef82f3119625a44a386c31ad2318264eca4b0d8e114405889ed00ca004423686e914a20bcc5cc8c9c9b1b21145e548758a7a15ac2b6806113da019440287c70f8621d452d8c5310321ba451a846d065e0d1400880d690eb20143e186c70f8e0c3429e856b0ada01844f68065009e1ffc3fd83a305f628b452586fd146a20b452886eb1456077c43a46fd85f60d1420180d719121f746bf86fd0f55362e41d87c696ef2ddc3d547098e1217826c4c7b11479361e6778a3c96ef2ddc21c8cd09b0b25e447f41bb80c601344d489ed0375360e47788ce9b0326a44f6801517de2e8a6bfc011012a33426beccb10fd106ee0dd8b77048535ee0e782189af301840258d77813604da5f7c9a913da2fba6bac06100960b1c16581369ae700ec5154d71812a0db26b7cb97123d35b61c683e291d335944744d6b992e1bda6b4c08501061d1c3cf872714961d5c5264d63979628d26b0c30d07f60fe40c5829d144e0d1c5154cfb8afe33ea435c99712f225144354d5b98de1ee2435cc9d14951836435804b009e18326aac2c10aa934062ce87b898c31d3c52849678d3e1eaa435cd531aaa31845218653010a020469f8a511ab629346b086c70dc61b9451c8a4b14561d246b18a470a4235a43e387fb14a21b8c51c85210dca28ac52586c714b6314c30b87e7132e26644bc8969128a259c6808787145a0a744354d69900a20bc4228a5b146a185c3f3829d1acf26643c38d6592d2259a6b1c8430d193586630804b009e1f0c42186089abf1b2c32c4d018d8e1b946804d5d88b6148423f4d5b80c60134032804f0e5a1a44386870b0992004c21d8d2d0481339641787dd19ca1ffa6a2c06300ca35126a8c06300ca35426aacd5518c2194c042808100c6012c032804f0ee61824419868c9ab3348c2ab4d57858a1eaa6aacc610ca60214040804b009e1824423868c9a7f1cdc0428083108231ae36e87a298c3194c69f86550cfa31ac6308d53996a29526a8c6910ee1351e1d587e898d732d452a804f009634fc30685a9147216b4513867d0aea290c329806300c201945e58a351aa2296c3fd87ff18d6351c1f14c6b87461d1c031806506520afc1ec87c514621b1c36e8a4b0ee2116c39686910d7a1f74635894306ea1c444c4822511a60d4a6a8c6211a9628b419487c50dba294452588171a9f1d3c22d8d4d982a1f9a6a5c0bd062233c41d88d4999ea0bca5e5c08301020cec5e54d47871a1f7439b8d458e5a1dc26a1c00f0026151a6a0c2f3173a0bc2446c88d00bd34fe025804f0c1134f622d8d3b8aae247c69cc969128e1af269bc737199d1b6e36d87b89a6b0afc3d54d33991a198a4bbc18b1056198c4bb87b89a631b743e24d2f927a24ea696c2c10f5534ae008813519a134a6160836a9a4f173409a87ab00ca018c4f689a916ee1dc2692c18b19e2198c691c8b9126534863bf8d1f932234764c989609a371a7c1714d19810201fc0678d17866a044268ac7490d79344e41385210b2e1982688c3750e2a1f72687c3a30ff9340e058856e887b20bc3c487870e2a1d1c3a4843d1499304636e87c290eb292c22886c110df251c43788cb05e11f6621c846c8ca7013c02586530fb218dc32086088fb31f6451e887518222942679c5a7144d33ae2d38be09823021404187af14aa210436e8c1090eb) (ReplayFast.packedGroup 6 0x249e4f78014924b284c00a492193e60052483c9f9002923ce505801491e327b400a48ef93d60052034c0690029019e0338014806f00dc00a4035806a0052018c031002923864cf801480d701ac00a403380660052024c8e10091225e470889680bf24c402f488392be220a433c95f10cd23664af88f2800325c4000487b92e221ea469c983120d22c64c088b08857262421541ab931206aa045c989011522be4c489269153262446948a7932624920b4c8ef02d1228e47788d8912b23bc4514891927a24b2447c93d12411ece4b787b2885723c421541ab915e06aa0b4c8a902d1221e453816881172254045405f9122017a441c88f00bd0126443804891032204024486791060122000c86700012eee34c8bba87831d3c1e04ced861e33b25cec02b17392da60168b689aff15146bf4d2b8a8a34aa634c03718d1310e4248c429a4f20846934db98d22373a17ec2c905f932964098ca48ef71d243bd4daf868e36e2617c6e5185d332e1a38dae865b0cb46654c4985823122150c07b0541063603c818c831f01e40c740c5805603120f3c02d03cd119601784648a4701f4291403f803200fa01ec019007934263718d089bd30cec105473d810a1cf268cc5a71a3103ae01b80ea98c7009c6314c898066322229cc0850a7111ce01b847288df00dc2374471806e11c2236c03708d9011e01880468a77021429d4533810a14ca29bc0850a6d14d60428534815f008c05742b781060ada15ac08305690aee04182ba857b020c15e419f8102067a0d2c0810349010e0188042834f02040d34045806201120d0c08103412ee601b8bb881af00cc06b40d98066036206ec03301b9036e01980da83e700d40f940df8066037a227c027089d0ae604182b8834702040d141f1806a07c20fac03503e907be01a81ee8fb3137c3ec4de78dca1f226f2c58919e1378e348872f0d61366e19b8d9a9bc313142eb4ddf898a1c2a6eec1970845376e13284229bb333c45334dd7898a144a4b4c57315e5254e4b48952929f26244a74dd5829210726e9c59b14cd374622686b69b9f1cbc38584df0d5d37360ba836c8e531ca4395805a9b9708dc1b548899112017a6e4c25f0485371e27586b49b8b137c35a4dc38f5a2c02223c485090e109c2234885809224c44424dc18c42155a6dfc7a906d936f62f48af49a4320242908d21198d367601c88c3851e088a431c863000121966ce8666853f0a7c0248865118536ee11e836a9b731bb42d787ca9b6f1bb43e24db5836e06d41b54db38f4e1a4434a824306d536c668f87809b5f01042d781109b5b2f5c67848df83c61afa1e0c7510ea6017c46f83c09b57138c3a24da98eae1f9a6d3c23f06d53696233856e9ae30b3c6b84da388ce15aa6d0c641100525e629e87aa832b0654099817c923b25e448e85589a3b1dfc4a0cd1d1281367e3768d08928f25a43a389470d85367628a84a89b37073c1054d99930e258a6cbc44d0d5d36561b9836b029a2e0a6c9c3810831364602f888910ed2eb639d8bac9b1f077c57c4d818e9e2be24a2c979128a1afa6bec3b906a935e65b587e91a930eac54c4c738bae09a40a68ba900b50f9e05e8d491ad90f961f3806d07c92466188818b19e20fec63989189aeb34845b54d6d817a161c2ad4d699a721fa26b1c6c3128a25e44cb87e89ac303c4077818b151200ec5724d598c06181402d4d458826101c1814d3782f60fa2693c5210e921b2c38b877e99cb0b9c1718157015d332e1e680cb060931ee55f837b15a92ef65de8c13804e1aca39ec4e90a65123e2478033006a019c0348bc90e7a34dc3c5c3971ad91cf62478a13006600d45e489f5106e322c4f981df1322280436987fd0e8e1afc4a3896911961cf43c58ccf072e0e344fe89f916ef0c3c3c6c3a505e11cf641b87fd091e26446458d3f16ee1ffc31b878d00d21f1419d8c7a891f2ddc69f88371826123c13e8767106e34fc3fd863716ee264436e873c891f34fc5bb8837132201cc32583d302da05dc3fd848f0f1a1b7441b8c8b1a7e31ee39b8c7a99171bac66b4c7b999e1e8c1ce82b490df077c43786bc979700d46454b858ece0f6c3fe4b778c922e824c8c5a318f524ee36e86b68f1b1e3449d473d8f361e8439e8532927714cc27387da91ff287403948cf8bb6177421d84ca9113260444447d9885e132a21ec6131a75038e0718c9d037618346c38a3d0bf6291c2bb8a4b0aa6021403f89ed00ca178c5bb8a3908b610f452d87d90c3a356221ec0e3193a361c3298cb71a8a3392071cd8701c620bc6b18d8701c620bc30686530ffe0e8c5258c9d14a2178c0dd85fb148e28f469388cf128a25e421e48cf993a29443068d870bf6291c41680e3105e194c3ff83a31496178c0dd8a3d1a4e15dc21e8979123a23fc2ab845b147216bc513818b0cc624ec49e88eb119e0dd45f1443d92ca239c416882f0e5a1f741ba8d610f8a1b1c37186e5147228ac290829d087923fe3068d870bf6291c0dd861b0ca6292c64e8a5101c620bc5c285e3147a349c47f8a390e5a1a4437187dd0d62244e16d87c491ff247447f857713d201d44d2852108b61b2c23f855b0d86110c05881d3173a332a467c18b1ac20fec3e2831b0dda28aa071c5e30ca606ec6c3860d0bf6291c51e8c9d1a4e29442bb8063135201940278a5b18a61dcc30e8bcb0fa6)))) (q (q (ReplayFast.packedGroup 6 0x8b277ec88b06e20a0c6e44efb839e1ac277cc29d0dae1e1a77bc16f033d3bd61ec836a9de7073c398872f05c60b9c0ab805a9de3291c005800912dd3bbe19483029ddb25043c04eeb8672082a774c83b1cb53b9e0b880d688a7114c2ad4e8d909e3a326a6c6a90d5613c23aac00b001a00ca22bc75508ae3532772c85101c13b8e38a86ef0d613b8632c89c09dbf18143ef439b8fce33843a78b2e87330e6c30283989dbb14543464edb80fa01ec3c34ed9810202140dd868a98631d046184ed79dae020404286530d1d0e661cd8e630732356276bc081010a1a32486c9c91482310458245238a4601244864e9d86363a72757c2c91d5d3b5614c87889da70c6c0c583fe9da30ee44d44ecf83b21afa766c3ab1d313b2e22d847e90f721ec4404ec990e624fa6e3cec508fd220e3488dc70d221ad4358878f0dbe2d8c227418f9106063a763c5af19313a2e35886b50dc6113a69cce8b15e931963ae84591a723192704c07d1c113b1645c88fa88f3274c23c4ec3821e04440a881a29d83169c3e4492f925e1fa2232c03b08c9345e06785a71a2d119673384850886119275fc70b0fa6175a453c8a712653af649787e69d770eac3f54eb19d62175a75ac7250d5d38662a282cb0f5506362f58eb482c3198c3308161031a147c70c451d8a3a1c643bf4eb98d321eaa75bc1df16453ad608e85be9d6705d404f4eb182ea177a456c18d1107220c45644d98cce13643314eaf83da0c0a756c8a911c93aae39687e09d53395c5b24ea7886a141c2364ea58e5a1ad20fcc1f90d853a8e5cb86c29d431d3c59943bd8a7a39421ddc3bd07762d9274fc16f0ca13a761d58e9b86f63a660c583fa9b7b17cc6de4e9782aa044a74ac00b12413a4e480847e9d23002c4af4e8f9a5e198a746c6dd17d5038619787c68037006c00c80e101e13a2e54e8a6715e63a2629e85a71ca13a1e3e386e30b6530563148c1518c93a163ef87dd0e862e22741c61d0ab13a06593874b164939fe34886b09cfb06d41204c3f987e2db461e4e7b8b5e39c273ccadd074a2aba13bc5a71c4509ce1398277040139de5168a271a32290273ac45b13a939ce56b874f15a539c637187c2987f180461f4e5b868a396a737c5a309550a4e3c0877f05263822736c00d001200d2735c2f103be2cd2734c6910e621ad2733c03b090d39963ab8b34925f1d3c59a45f7809224bc2fb4c738fbe1f6c63985da9cc72db43ee4e618a121f6272fc1df19f13976451899c9cb7169c3e34e598dba2c8c3a78b269caf17d42f88b7e8a3717c428d4e558bca325a729c5210b32198223cca4914222e0223bc47908ee19820eac1d511113946067856c9c9f07740ec8b668bcf179c28dc51b0cc139360bc864e9c970a741fc4e49819e0c12723c29d13c539160ef8cc09c872ce42908ae89c831b747168521166138fe69786609c7b23544948e3b992e0d4a71cc74f191e33f271bce3715ee15e45724e378aee15fc56f4e3597ae1f9a719c873133938c636e86b09c5f0ee45c54e2d8dc62b9a715c3450f9538a61dc82f29c4f33c45544e25877a0eec5c04e23866a1f1a5bac12316e938860bf84209c3f01f403c86669c3b16bc3e34a4394860034004800b11e5386e14e89d69b1f363c1784d6b914e25346b5439b8fb61f7c1cd8b6c9c33219c4564e178c262bca70ace151c2e2c543108b069c2f185c30e8b049c2b2cb458986131641384e118870e9c23140c28684a89c1f37ec21c856e9c1b0e94705c37b07f1365611f8d949c13147c28c8b809c0f381c53d832114bd381e18c831714b938160ba81389c0705bc0d04e01850a0a240de47298e521c2a6ffc0710a121c4c4f582409bfb1434284843e9bf700dc019856e9bf329cc5378d2714c937de0bc80dc8a73140c29c4df58a1a11ca6e7cd491b9d37ce1d583b9153135263f58c9b1a9137c664d8aa919c22a9a6f7c7490de937b60ba81369bd7019403086509b9f2ac42408a96982700946094c9b87721faa638c5210076121262ac5110ee62ffe036865096fb009401182e6944b1a64510c2c30f55287603580670ca128663c787910e1528560bc80d8942733d417a4a0f941e284c2cb859d14d9284e572859b14c9283e5948a750b322bb2505c17901bd28265be8b24808b01fc0224a05940a29ec1888a5c940b0c6c1878a5e940329ac05e8aa093fb034c18249f9856e099412c870c93eb23cc2f4896e93e7009401182ea93df0e9418783f893db131c21f49eb8e16097c38949e383160c6c20049d7874a0c3c0ef82f118ea0fe24e6c30f03be081c014858319e126b64258c7093531b245ff49a3909e326a4cfc80b198d00564ed8014932727244c94989938a26224c1c9bd130526064da898092e3278c4b8496f93a225ba4afc9df12bd24f64f3893c9263275c498492d938224b2493c9ad124d24964ea8924924326c449049079372241a479c9cd11e523c61e18c5480e726a403948ef935223c2470c9a711dd00c60108030808f005c47040458042011a021c021008500fe0108044805301dc014403d80ee00f2014c029007d00f6014803c80e7268c039400d801a01ca005c00b00e500260048072802b286400a4993941200524c4ca050029260e4fe8014930327d400a4971944200524b7ca0f0029257e50e8014927b289400a4931942a0052496ca010029) (q (ReplayFast.packedGroup 6 0x28c5b34053800e000c00289b1004600941738341124e00843df82e90aea2df47af89bd136a014c4f383b11e5e25c41c6812513923dc479189d10c4223cc2fd8bde824b26c4011802505d2000c00280071e5e25c41c689b9136a3d7c4de83b105ce0d04493833f12420dd4010857516fa269c4d0859f0b4627144e889c11032062c01d8ecd11ce2394471889d119222a45fd80f301ea0bc40b3835509fa1fac05a80a503b60492029c0211362008c01282e70f7e3d7c4de89b500a6001c002800303fe0e8c1d289070ffa2e143ff89f30ebe090c0ba837283ff001c001800503fe264c2478f3483ff001c0018005124a26c4011802505ce0d04493833f124200842ba8b7d1ebe26f44da81ff13a216a41f989c083ff001c0018005124a26d44d88023004a0b9c19f892103be2df41a08927017a0bdc46488e7119a22841748375004215d47af89bd03160fdc1fd80f3104a07fc4b88f690c2232dc3a38f6293ab265c05e88c905ed01ce4d88023004a01461c682e880433d7c4de89b51362008c00380050006009401083a5120e0ba41c68f34804f26d47af89bd0762279c41c807280432df47af89bd136a26c402980510046001c0028003004a009c40282e705d23d244ef833f124227544b883a1104a208c40689d113b6279c0108b85124a3d8c3a38bb70c76304a4eac007000600144d88023004a2df401382e71e92277c1a0892705d20dd47af89bd136a27544e88819105a279c4ed848f18c2272477086111ed127564d88023004a2df40138007000600141738f4913be0d044938f5f137a26d47b78f91002a205c4f389d5196e184431b89c90afa3c8a4eacb7d004e3d244ef8805000e001400189b100460094173833f124226d43a387c30d8e27527c8cf4913be2df4013880518213d062be8cf0804f3d7c4de89b10046001c0028003004a3d0446488e71e92277c17382e9067e0dd449083f9053a276c0038003000a009401389c50f6225c439b893a9e83001c00280031e9626d47a082f08a97152c3344f419362008c003800500060094173833f1e813c4e78983fa9f1f0a747c6c5210f0d3e2e1ed836a9f1309441fc487b90f600f27c3c2810e193e1614583ea80e73d7c4de89b513620144003800500060e8c1d287ff0ffa241c31d863d0c6201ca7c1c23d07b60dca4eacf6313a93e0612183709eff1d2c3f44f7d8c221fea7a1cf4313a101ce7028073050a0dca7bdc0f1118a0bd21dfcb711265059e1df82f302ce1faa7bcc28104853dde1df8f7581720bca7b9c6170fd616fc1d1811506d934c643388da8043009c01086c71a6231427b8c9b9077218747b44f6f800e001400189889edb0b9c20182e89ed7360c17a4f698b063c8a7b3c34517813d9606185589ec3116c6b64f5f800e000c0028f5f1ec225c27b1c1df16fa2e6a7b0c9b1004600941cb82e896fb26c41868b7c9ebf26c401180250f5a277c19d82e69ebb09fc15b4f5b8c2633ea0a2c3ff028a0fe27acc8330ff53d5e3a387ee9e8f20d43ee46299e8e257a22bc62908ad3d5631887fe9ea7184c78b4f5183d60f2c1844f419e8224827a7c95f1e9b1ebc4c449b1800e001400189b11e97257c7a4c7af13893d1e3d689709e8b08f43864f43800e001400185f313113d060ef89d49a6314c42554c138c7a01ca4f9c7670eca01ca4d8c2c1182627cc4d88d3100a60144420884f074134c64d88c131a6126c660989f3138a001c00280031362260c1cb8e749e7b167c79dc8511909282e2cf8c0a9363304c1f78007000a000c00a8a0b13621b9479d4a0b857e26d460989f30582014402983ef0742282c4f389b9102e0dd414e8f3c9e7f21c44754c1398263cfc36e89da9e7f275419d89bd000e0014001833f12420a7460986c7057e26d416089b9074a0d04493830d03be0bc44658c35040e00ec371892c9e7b275c4ea4f3b80a600840128f39843e088c13d82b89e6f077c1004f359e5e25c2799c68b0f761a1a798c29d13dd3cbe3d889c49e5b116c68a4f2b8afa352a794cc951a4633f2609c7a718253c9e6038e3c9e4b0f2441d87fe9e3f05cc2f04e758f6225c2505c39700a2001c002800305a2282c493882f137226d40038005000627cc3e38375072e15d44de83a5062239d43088f23132618dc78f89d09e4702f41798f21919a223c6784f1f831618440038005000619042d1848f11e627144e080150bca20b47298f1d9d920fea73ac9b513e60e5c4de831113720e941ba882f0f8a1f1c3d48007000a000c65b87ff051639d41f189d100de05dc77089930b463c6e23685729dc3062c65b874706221b1c0038005000602f417988cb11922e5c47383fb105a276c3748ee1124939d62cf85a91392270405e82f3119a223c73a8d6c834f069c0cf867502da1ffa505c82f0f8e008c010800317823c6c2d38a0b021205bc0d14f1b996e1ffc14583e302ee05b40844f19903218746e74f17905a33ea78ac7310e5e016a789c37505d13c462ad8d6f0d813c3e22d86d300761b04786cb6109090fce0ef80bd08b61b4c01d8d6d123e248c61a88951b06081c07983f305ed3c2e37484aa9d8b116c2c3803b1ada3b142424501886e14042394f0988c2118c5b34f07873a0e7c02d4bc38fba1f6c1ce839f17853c1629884a89e0710b42394f0186da09741b94eff86f6386a116c2750352) (ReplayFast.packedGroup 6 0x33cc3088cb71b0d33ce4308a5b193a29447ee8a470a42292c3488a4d0e921b2c6a88cc50aea038c76c8fe514b220bc3ed87fd0fbe1c5434d877f0f8a25944b58403197a34bc51a8f2d0cce29040c58cf29fcb14842ba8d2712d634bc33085f31479218664e8a511fba291c2908a4b0d2229343a486cb009e019434984cb198a15d40718ed913d201d44d288610fce31944cb8999133632f46b28d2f1e5a3304693851d0efe1e1c33086671482296438a871b04de051c2d387db108a2dfc5138a3503022d927eeca4b0d22293464e8a510e921b2c02780650d26132c662857501c61e9403180610b3e29047f2845b1a7619cc41c85d71fba296a7f4c2ef0b653f9e042808300c601943ce87a3106e1dd27f2c57501c60214040859f0d1629043088d3c9fc31efc1104cc5998a28f272ac4811a1b062c6994cc59fc2038c76c87a513d201d40318061134a019402786910d26293426587b114b234fc4228843105e294451a8a4714b621846708997132a266465e88a9115e359466287150fc20dd41c68a3107560d541a981150bbe39545214cc594961a4452687491db2343451c86cb198934365258691149a1d24042807f0dc612a462f84511a1921863d288609fc704d42ef4fe181c61f0c34d87db1b0d3b6634888051b12296465a8a5501c61f6c0428081149a3f84528869b14961f0c3a48ed918a6291c2cf85a90b5a1a2c5208a39144e18447dc4ed9949a3f8452888051b12296465a8a5501c61f6c52587490d361f0c3e28d510fbe1fec3fe8611080628d44168a470b5216b476c8a39144e3ee63658fb89fc3362452c8fdf996a34fc52a4fdd8c42290a76cca410c6e3b627edc1130222023406f4fd987461faa7ebc5d714853f562548f030955364e04180811b253f4e397844b0e16143c21f4fd1871a34a27e7c80f0fcd3f3654b8ac71c8a2afa4e4c9c9060d3ab60ac8c63002202ba4f7c3a513de3ab41a94fcb847e1c427e1c2e705c6055c7e14fc985820b8c7e3c3890716016a7e2c2c30d2a0b9c17186b10d66055c2768fc384d2016a7e0c33f0682010a7dfc5b3008612927dec89113353eee5fb87809f73161c69e4fb78d2a1ad27dac5450a8626027d9c4ef02b6016a7d8cfad0c0a356463f8faf871e1f727d6c7df0fb60e4463f4fab96da0e7c3ef4fa98e3212bc37a4fa78c963e961e987fe9f4728b40058009001a26027d0c6930d2a26027cfc81f15b6204c5a5481f900e207c56e4f9d8f52200c2b9817701ad3e6e04c8a149f33289c005800d0012249a7cbc51f0be22df27cac1890bea198a7c9c7a906060c1c0bb80d88a0312ac28084a69f231ffc50a830a9f0f2e2c5844f718932318a7b7c2e7012633925e1c29b1701000e0018bc29e0f000c783475580061d52618c00318613c560018f149cc7000c7314ef380063bca639c00318e53a160018e84987f000c61f4c3d800630f2736c0031cd936560018d9480d3000c0344a1d80062872394c0030e51019e00180668067000c019406b800601aa01ac003006937ee0018dfa806f000c01b4e0f8006383a5d6c003175935660018d5899cb000c6724c7f800631fa620c003188126b600189ac981f000c6074c438006310a5c4c00317112efe0018bbe80b7000c02d4b8380062e0a5b6c00316d92e1e0018b868ca71ea42ef86530bc13da63a48d3c9ec718843f34f5f89be13227a5c26305713d260a681369c7722a44578e3a9e8709241354f3584b60902791cf23108a3d3a797c159015d3c8e0018849072e01a47918f2f066e0adc13287dc9e5f000c7918849072e01a44778c4f0fba099427782b700b605640e782ea9e47000c1cb88ef1e4630c43ee4f23872e3c8c211833b1e9d3c8e1cb81550fbd3b860aa81a09d4b053c09c484990920e5c39b87dc9af70cdc6bd4c518c3a15dc6a54c13881a31221ccc00307312df630e866093e720cc3ed49e7833e1a2a139c1dd04e61afa1ccc84b0731277e195830893b702f407749d18b521f0a4e4c0250609271641887fc938305c406c49bd8c4233824dcc6130aad17be5b285ef16fd188e05d862282d304841d481688c47188c2ac49b581aa0c2a4d0c9a103dd26c613d8420934f090438649a185123e1a479c0b1116920f631085588f1f06145c0454b81620e8c18244fd90621ffa27dc6130ab1114e41d87c487ef21143e241ff8bae059e288870a824b1da43228802814709f415c40738e9e2492029c8030f1e1ffa013cd6f0ab5009614381ee8047116c78840039e92277c00189b10046009419482e68043261c4724017907a0f3c3fe4007864a0c0a002c6911d49000e003800500063d2c010857516fa3d7c4de89b51362008c00380050006009417382e9067e0d043df83751242249c0298015053a005c1d183a50762009c48389e713a201cc0c5882d12e21ffc2008f430c223a3c4754017800e00140018053002a26c4011802505ce0d04493833f12420ba41ba80210aea2df47af89bd002e264c2cf85a3138a27444e08c51031620b401d852107f6239c475889d1b0a34bc07a854b090d005e7af89bd000e001400189b100460094173833f1242014c00a829d0682249c1748375004215d45be89b5134e268400b80bd05e6232c46688c9186a228444788e707ee062c0c089d10b523dbc79189c118a200ec2298d6d040e03c427d81d703b6))) (q (ReplayFast.packedGroup 6 0x34fc4178a5114b60a74741854b1da5020604084450faa1d12479c00f03923392381c60d148e2184031806100ca1c0c33185e5200a290a3bdc6170cc51b5644e88b701e623cc10240759b0e3f7c03a46538862113a0fcc45b08fe2dbc47d4083859a1eaa03ac075009e11d4227842f086200443068a47147a162c36a8a5b03f2020c51a8a51105a1484430806300c20194658877b1486362452c8a4b0f5601840258cdd0ca5292e30687e10fba038c42d477b8c2e179464786608dab07e465a8a550ef6361a168c6d505a11dee0718cae83f307e46a942d18ef6116c65441f9888a2934026804f0e8a1c543068a4714a2148403a847501c60b4441781f885a3038c026804f088a1d1403a86a70f8a1f7c03a86a708ea218416841f9889e10c40fc408380ea11d40278083089d27a642287da922732345be4083810601d421889131aa6038c3068a470e2a02042228a51149a14840fcca4b0d9627a2041cd53010621146c340839226354c03a806300ca020c0fc877316c507e63068a471aa6020c528852100ea28f42c58441149607e4365847f090e116c5208e5b185e35cc51341f99226296c526860d148e314c52888fb1b0a2fec4b281f91a4e2962041c085010631aa489cd5301c6013402789130102111480787449227038c5f38d868bd3185c2f4866083f318345238a4d204a269452041bb8efe2fdc3dc40759aa61834523886100ea1abc0408a510a42013402784450e8a293438a86b303f206ec5208a4b0d96244c4f481c911dd244e41789130fbd27a652887490c1a291c031806100ca296c629877f12c625844a78bfb0dea338425686110c2e3f5a201c03b063608220fcca4b00ea1834523886100c60134032804f0d5e1c54040844514a229343a287710a421b2c3a48f2d197a25943bf8805104e20b46298a55146a038c3e287fd08061f7a03ac60d148e21843638075148215fc65a8a5501c61b743728a511456292c22d89e90d6a0724381855701c61c0c805860d148e018c030804d00ca247c60388b9172e24dc79681f919f6293412082c10aaa400480647038c1a291c031806100ca18443098a4320021c0a4f4c60d148e2944290804d009e1c542228a4d0e8a3cb46c68cbd146a25944168bee83f31834523857f08b6148447d848512c221847968a4d0e1a1d1c0fc8786934b187467044458e5a361a221c2c707b20c0a14cc57f192907665eb8c6c80eb01d452886dd1aa503c615f80cf064e0c1a040c7371b0d01d63638cb514aa1b9407888e7126e25944cb8a3d149628ac3068a4700c601d45168443057e0ca468c9027039207bc4e48303190e0e8c172837503b228d44168e4a80eb18345238a3d0b1614840408a2720520c543068a4713d201d44d2882d053a062c5f78787075e19a412b87510ea63aa2040c861010201fc1a085a717c2044c4028299146a2fbc38a86b503920b6481142998b4e2f8440283411dd2296c3a787e916d60e8c6c98a3081e332d452a8a3d0dca28ac0788443061e0a62221ca3d1456154c73b831b053328d40eccd8d19dd03c63638cb514aa1b942a98d85119222dc44e860d148e28f42c58a4b145614846768a2d1cee0afc1948d190076399c2228443204e06fc0e48209040a272414c81d9016232cc0785027857e33947ee800f139133b63728a2b204e289c01d8ced205328d46c68d86a04f1b945158a4b03be020403f83410b4e044405882f4a04b154c0dd8be714b61834523806300c2012c032804f149a338430b8611148614f42ed85d70fc2132c1c38011026d408e47787aaa0430dec798501f8dca020c03f8ca0a03b0cf41734ca1839e328280dc33705c5406636e87c89a630e343f0437d9a620df280bc60d148e163451e501581622fce29e8bf2a02707a41815011863a1ee2807c835189d3276228860d148e018c0308065148211cc2ab8437086a3272477c5410a7e23ba806ced91479402e3068a47100a20843ed8a589e173c2c78184a884af094c12b840090f321e40145009857e3bba803c53d0df93a0e2bb8e82923b24744cb5005a0021eaa801c1df128940062a2854311dd3ffe40c861709013ff62a087aa9ff71c9c3ed40e7876220644918c0710e624dc4cb80e68c1b183451e4ff98666379a7fbc62119293fd619a87c897870a545e14ff3816230da7f8c5430f5518ae05d862b0ab12e462a28b90980b00ec18d8c048c1b1834677470390c2176c38187aa9fdf1ea42a08fed815e0ba2306c60d1086354a7f3c3b117193b5e26385d68c1b354c7f380850102183434586111dae15d42cf85a9148228e45258c95123e2e5c22d8d3f0e5a294452686cb1a290b4616d82d10d662ef47f5c4310f553f9e30687da9fcb1dcc386460d8bf618327eec2e7011a339276cc5e5148537ae21c846c9aa30c2c107830490c321846a94cf3826a0dc2662c5851a792186042807f00ca038c662869310c228e42d185a90dc628f423984a50d4233cc6f58caf19dd33ce6798a4b0d2229344308a390dc6021403f869300ca33142d18473094a1a847f38a510e92354435280e3147a16a452385af144e3b6404187b114b232dc3ed87e114b61efc42283750fce088c51a899d145621cc7234cf3998a218451c85a9148e168c520804f00ca1a4434984cb01c61e940318061193b18443098fd690c332746a8886114b6) (q (ReplayFast.packedGroup 6 0xf644014665991e1992828c2c5058624f2367c7570d9d413e05682e48f2b1e543c8826aa09b0e541c9805aa097176c2eb812f097e016a824c5430a8a2492823c3350666010a6e5c38f1b95411619282bf1f85410e8218a630626297a821c31f06322a6248ccb0f14ea2c745a08ad915862aac59483a50c2620b448c4ef78d1e3bdc34250419f2607a401a503f837a0b8c12e8244a07320b481c486d8eae21b4660503d8d7e2c2281dc1c905cd40e614e8ed29f0f2a7c7c38a84a06f010c251423b8476002a7c8c3a3074a2a7c1818325064e2a145348f91053a20cc4f18b06a06b1ea40e29033873a0ba2818c1e90ddd40be1b88173027140b63b8880287070e141c1805aa0571f84814c391071e016a812c8311f593ec6586874916113e264238fb084ab09547c441d7861e075c62c5023932a22a46be50218ffa1ffc14285110011407e1b38e62a02f0c341734fb39652179458e404b80963eca7e0c04b1f813f0e0258fc29f93012c7e44fbf80963efa7d8c04b1f613eb60258fac9f8b012c7e2439980960e62001c04b00053c1e0258f068eab012c3aa4c31809630c278ac04b1e293bce0258ef298e7012c6394e8580963a1261fc04b187d30f60258c3c9b2b012c6ca472980961ca2005c04b001500260258008801b012c0064bad80962eb26acc04b1ab131fe0258c7e9883012c62049ad809626b2634c04b18d1303e0258c0e9887012c6214b8980962e225dfc04b177d010e0258042807f012c01f4bb980962ee202dc04b00b52e0e0258b8296db012c5b64b8780962e1a806c37106d6402e0b98ea48e4f1c9c38750058c263252446c31f0b121ee208bc881022e2232800c6930d2a257a748c04b001a3a4247fc04b0c8a191c47f4fe78c221ffa7efc04b039e3bec35984ed1f853f5e5a283b115ad3f4e5e28d6e9d6f3adc5514fcb853a081c45b88e7144d3f1e1d882f29ad31d3c3658d688d131a2434684e70a693ee62a080d69f5721344c84f9f80963f1a7a8c15b07413cd60258b6d0e193c662b585730b4a035a74ac04b001a3a52787c04b1e0e1cdc6cb4f0b8a163c2629e85e117e6175c77cc14f18d53bd677a881b103a2c9a77acb2910422d02773c7af15553b361ed836b050a200a6e6c17b1b993ace1d883b915b637a4562451788b2145c2424dc79b8e156a74ecce70d7d3a6e40b8e8f87621fba73ec7110e160a1412049078096002c004800d120d39b63858e6d0e1d39de1d283131a8139b634c8e6385060902727c04b0bfe18047838e629c1f012c7d587da9bff05641724d939f3e2d1a6c6c04b108a30fa6c4c949111e15fc30e8c949adf077c36986c08abb116c2c388611ade15726c3c7a70f4a05e47594d7381a60c2a635c17118d5354e0bd81730bb534fe09783709a3306743464cfb8eca1fea153c2a70f3d33be0bb809e842b3c2c0258215008533b66b2878099bb062c7474cc5830a382265ac2250ded32ce2d18ea69963167c2b54caf89c2132a654c5770c26198264ec5e10bae053c09b4c8780aa183a635c095026d293602587ff149a1fea629c04b00121d522f6cdbd15ee17b458a4bf797de17842eb814f09ce183a5f7c4ff09ba14da5f3c1eb06052f2e1998373036a07ba5bec3df14b12dbe3248a5b8ed21fea52cc76b0ff92956145877094a3012c005800d001225c2526c1771771292e0208220948f0a24032c04b00c90fce2c383f294830fbc78c44b78d2e12da4fec3111fcd25de2cd8976934b20544d2476f859627f23b6c04b0296016a305c76d00e21dba303c60700ae182a0b0ce1f02c111962c984649233160c48c43f3861e0fca441c02f1e1116163928882805b00b472742d18b0a0b42367c6cf198928f63a48fb8896f12dc7e94a398b0e3c3a518c8191d3928b640c8ecc9457209474d48ad80f222b24bbc31f12ed289e41190208c4715f431149c190523be228dc58b0a3523be2888dfe90eb1e9470748618d963cb2306c6991f950cae1958f508a970b1c77a4445850239f2073c1af1e69038e04a8ee6810b012c0058009001a2492040c04b00160024006898280ff02544e0407580962f2a032c00b1cd9018e5808b4b1d062c42030c3351d8d013e1c387de8097354c814901f1456012c5258445061e28b2025cd53009640a2026c0d31391012e5258063132e31bc0328c0700ea28e4430804d0096013c65a8a5501ce112443a80611a12168c3d583410f8623bc0e486b101023fba030ccb514aa292c22280751472038c031899718de0194603808500fe290464e8d89095229642d78061144d039e03a8a3901c6021403f84ab094a168c64e406580ea28e43068a470d8e1b8c52a882b0f71018e6a9854b00ea28e451e80651482039c7638063144d039e5208341144e28f4031ccef00c328f40718a2d14961834523806300c234fc528882d01ce296c41787df06ea0e343c58a310ffe0e94308891881cf02f40c5861d01ce3a0a032c07514721b8c2a58a2d0c1a291c430808500fe018c03080650b461f0c255844910ea361c4bc882f14863ffc52d4a4b80ea28e43068a47202e295451e85770b1e29045138a35868234222a5c0751472152c2ba901714aa1c0e1948c988a97354c222c2bf00ea28e43068a4701c61b8c80f8329147a1f145158d091d8e20145208a27031623cc3818937127e301c43987b114b2) (ReplayFast.packedGroup 6 0x6f43d485df029a1f8484f50f38bba04a40058075050606f43d485d690a7214c3cf508ba1162c0a878ca7b2072297a877c013089e1a54355805709be43ae87590ed82f605cc2ee50eb801e002c03a81370506177c3d481bca1d30f841ef800aa1c7052c09b50cd80aa09126c9c58115da2c3c2bf8b28903b364c5a4881d169530ee5898b3718762bc2168c52105a11ca643089411a4d083e00986950d56083c25c8e8b0e513ade3d88b468e53427c2eccf070fc1101675b8a88860314f42b5420f8d561a54107807100de004c00790e307da0fa416485d91d160cbc02b8059026e1774308863f0c5e14443858245037a074c18089e90dc61b9402286dd0d8e0b8c85c90c1080a15d486587290f62215657d886d15f11ca68668b128bb3083c037807121c60fb41f486ab0d2a0e8c39485d90a221c2c42a844d213e439e60787e0a1b74134859c32305c521561648013089e40c487345d980e201bc009800f0bb2177409b805700aa05340a4844f0932125c3738687056e1f845a6885521c2108c86d830d21662d1c4d48b42a1672d3485889a921651766009800f0a7a176409b8057089e1264245856aa1cf06f402c82448e5301bc107807121c60fb416483e90d561a54009800f07461b1c36f8c43089e015c02c81370bba184431f862f0a222d3439490e1048a364c3f581bd132e074c60390db10da2ba464a8b0a903b207459650e58f5e2bea202c405022223ca871c6ab041e01bc00786452136175c09b87a9029643760a682e8a15b1f8420387daa13719142ee43e788b60c541f34409881a10243cf4d939b2643745a34d93900e2044595481f903e364a107c20f0dba083c00986df089e137c306909b215a184431f8d3121c2436c85a8b4715de2c443678b3ca1c32d2486fc7af160542b6107909b00261b7c22784df00ae1aac166800f0bba0d7486c509b8dbe19143b290ad213543764058b28a1b72d4c59950d980e201bc17182e9015e3bac19383eaa1af077c43650b995de42e45a150d5867e0b8a857cb4b16221874595502b964618745844f17968a2c3430e8b26841f40ac10780130dc61aac22790af00ae137c31f862f0c1a34c478b50d388b62c2a863d0c71625431659b8ad316462c245458b2f14de269485ece3320713c5e30886e30dca1a5403886c7218a42f42ba87c121a23c5c57790b996962c4459e8b2b166a36244304f178d8e1b8c86890b91e2d43468678b0c9e2f1a54166807121423c5c0de835b05c5433e5a28b31167243243ab8d3a9e2f1b9437183a30d8e074c0f983c3219643343f589971336301c69785571e2e116c4368ae89e2f2b4c5918af91c5a17cc78b50cd965a2bc45818b370be63ca2865cb45166221b459c50c5859a003c05790c505d137e66fc8a70a1932cc422d8aeaa18f2bc45a28b3f166e28f453c50c5859a0d6c0de81f305f2409a861c1f30379430685c8b4510162c9a85cc809217142f6038806f217a42fe6f483eaa17b0f0c42c8e22a1772cb45818577162542e64108b2ca16f2d144068ad6a057083c815862f2152427a815d02b213f427c85ac7ad21671ec457f50b195fa1ebc5a050afa15a083c009844f2136137c306860aa15b1aac34a82cd00e2004c29e86fd0bae176c25c8367089e06f437381f2a1572c3c30e8b28a1531f843ed838710b5083e166807100260f64322902b041e1a5437186ab0dca07cc0de844f06ce137c2ee50a79046208456850a5a14a429c533858315ed429e2bb857d14d942965838af30b1e29a2850c7b115e540ae84c84b9205542662ee835d0fc1083e35586950c8a0f6416680712142083c37381f3037a0d9c84c85dc841f1aac34a82cd0026113c37784df0bba0d9c1ae820ea1472a6c5548aa7154a349c55150a18d561a5432283c907b20b3403887f510ba1eac29e909b0932125c373844d0d0e07cc0de835b0466016c0a882e8a13f2d1c84ec7af1601426e009844f09be13942378512a133142c3fd4ef59dea2d0c5a388271655083e171820f0379425e1c8805aa12b18cc0b68686892b1254272844ea1272da4178509189de1c2a394c05b097e1ca269fcf9f1a7d423e0bb817106e5037e0b8809501bd42360898de70089422e2c6857b165a18b45894ed78a863b5a844c3b5076e2d92843c1cf066e0baa76fc94f128526b64258edf135942163d2856f0ada14346f5463983ba1d6c35f46358c7218d414bc00b052d0146160805084b31e7c3cc827904b21b8415a481f903e2b644068b48a107016c826904ea10301b40378770a0ff1eac16182c5006d21ee3d382e6831306240c5887a96eb04745ba4e4b90520c74725507d806a0c2a83dc281061527163b389c4a0f307ac185507787be0f84006506fa0de1bd283ad06d0c9641d2068c3e101a20c2a83ad06d0c920022839c5950b2229924dac3e1136913366fe84cc9037206c5a2507184fa1e7a837c441095a10fa14bc009001a24f212ac255052e0822836c0d30a8215ca835c3cd00ea0afc19183cb18a60c1a834c5410a7e24f2833cadd10522d12832c4c71cf932d665a836aa0c706045c05061801a0024005899299db1c5c676505f872a068282ec59b0dae414c81c42618442087c13082b8a0b70afc1928be6a0af3cbc057805702a2415a82cc3a100ae054c0ad90578a6a1a1a82ac261056d414e63387b8991f))))) (q (q (q (ReplayFast.packedGroup 6 0x5ec8ac4e6d8a7a446a6f0c0250d3a43cc1078ed7070e11344038de1225e3c1c7554c6798ce392a6f0c5451bc20022403c17300ce15142ed4387a29a113c02c8e7c81370a2c7098e6c804b083c355912d013642dc01287db0fc20e3c1c88359070e016c26f844d08963f8c84c8035006618443fb83eb060e1ef488e4025841e1aac04d90b7225a1a7436388070dba1b94371914d1fc63bb401290bea2bb26044b8893d1262005449089251012456e88490d999ce2f42012c025058e1eac2a18f6d80662f22776cfe307b20f2488380811f46003452880851d2a24c400a9109053a208c3a487171dd9201e10786ab013642dc89688071eda45148908f4f0a8600342ef835d025e0d9486c5159801a455e0048f4ea29f2e4489085d6a16f01c4141827d21fe1f647f185df00d20d74097844b216d451600485091fc5447634e9007229a3f8c856d0ad12bd43f61638ff09fc715147f150ad927a264c498892d0d9e24927b6cb912242175c2a18f4e900f44b41ed88070c8a23fc00680091e99201e1ed912d17224484883911c8137026c856914501361aac34e820f0d8e453c40386dd0dca1b8c87e8611225a0fb403887d921fe0e8c19d9153209a112c03482c51eda02a48a8862d227945563d890eea2a3430489187eb132e266465e8d652252428c3d88afb15f239145415129967a2ab459a8e451525448e8948b4aa1fb44b41f690ff224543ee2b9856b0b4e038a403c20f013645148a79151225a0fb403887d921fe1aac40391550932125c22690fb209a194487e9152a2ab43fc13e82870d561bbc19b8d7b22a600fc826844b00d20b140548f6ca1f71aac24c848b089237ec2b782c5011a3db2403c611228a44b48a783ed00e21f6410790ff0516026c35583a30d8e1b7c37090fb22a60ce42048515222618b442b9155100e2cf45a58b11166a1b3c577515595da2ccc5488aab161e28e453a4807900e437a8a9c2eb21c6177a8a8d12d07da43fc34e91229f9b2af47e68a7ca29f026c1e586ab041e427c37281ef065e2f2415f82e3204e447c20380fb1c4545068a08b029037206c5a58b47101e2d0a8a6c4df085e113a88cc56d22320c028a5d0db0646137c88f90e30bb9451604d820f07a21a7489a9144a2932c9c5918b25154644245445147a09a0ba28a2d12d2246191400680091dea29428a1c355158542de135805aa12b42dc84a882315b945065788579162544965818adf15fa2bcc57c845b1ad1427659f8af1168a2c4c7b48b368137026c107909c9b871ebc6e1509d8d3a44b41f490ff1a6a0f9242bc9ab10ae427279fc0ab013d215e3d689aa85f7207c1f283a30c5a03c488988570f3e120c186832505f62b6c5958b47152629dc82e8b4289070afc7ee830685f70f941d184410d8e0bec19284830932122c2b744838b6e283c2b784510f5a120a4d5cb4916762bb45878b3317a2116c6738cc88037006c4d5448395b22bb45948a91168229d401d90391e7e120a6f2cb3f0e2e2d1204dd12d0d561a7410791250c221fdc32286410fb61f646f286dd0dc644d43d585df0136438c6f68057029a3a2c83b82eb227f0d0489ed0ef22771ec489b513995622adc54b8ab3157a29f41f98a60a26f2bec5798a9d15be2be4533855d15f944d62a191338a8a44be4b88ef58f6226226f2d1250d3a1fe489686450c8218c488987d90fee1f6c308820f225e1eac2ef809b022a438c6f6814d0d3a2d3435583a30d8e34d41f1827d00d21e7c22482eb1dea3adc377830d067a1ee4877897512f625cc4548d65172e22e48519133156e3794530513386aa31ec1bd9131959a2b24569886115ad44be2a185451e9d44b603787d921d9042e08582fb022544ae3d88ab4a2531ec45815125841e449489485430a8a43fc03383e2a253176c2eb81730fb2449e03883e2a24b1aac34e820f07c2448c3d485452242177486ed0e321ba04da891c7ab0bb6175c04d91209473077c51c51218fb210bc035511f857e0b9a88eca510f5a3a4288dc63f001a00246fd511981a611ac01b47078e0e3aea88bc09501b139967328b3ca14f429c56b8825164d445619e82e4a227125c2728532a22337ec50e510f80120052886c58b160d442e01989c8a213077c5bd4c21857e3082883c6450bae44162a1854500d5440e7a487e09037206c5a48809168143f620690fca1c7023c871510196862b6c4168b2aa1ff150c2a28068a1fb102c34750c1a1822d2c5a18815165543ee13e828b209a101c272879ea1f3015c02c83a0a1ef2d2c5a1881715b543be5778b3d166a2c445a18a770aba2ab240dc8071035157605e855c8e0f38cc518420f841e004c38386950d56439c875800b026605ec2ee87d9097e08fc227870d0dbe1dca875c2cd050e08e40de50e787b60f740055095901242da705cce71c891c1e34e820f21de125c24584990d8e1aac373844d0dc61b7c87587d921e6002c84a817b21e6002c0b98177074615c42ed8b4d0f521c1c3b9870d036a382c1f290e71dea438487a899718de4134171830d0f723ade75b8afe9c172d340bb83a3079a0c1c42d830d0fb63bd487090f5132e267463788730f722d045488ac315b22d1c14e8e0aa1eb1fac3f48f170e9e40aa383c7a921e6002c87483d303e606f438387fb0bb22172879c28b05061c32875d0eb21e605ec00580750506) (ReplayFast.packedGroup 6 0xeac56d51798eae351a8bacabf07562b5287ec009026d0d8e08587e919ce0d8a085c10b0e9e1d2c59743638fd226646b2878716622bac32c8b0c82172cc43ab8b38804b042c01283598866150c69642358c5e144a012c02509d608d434e86ab1d1508d6085802509d608d42a1842f085a10cc88d835b0d5611241ac8b890bf60e3c742917b001a43f429d917510b6103c1b187aaa2eb45d43fa8512a1fb08d4085854322360d6c355802506b22e241c7917b0866310c66790fd07d50d6611a86ab0216150c88d835b086610bc01284eb22f217f402d87ab06ca0d642f0917b0c5e00328bdc28304fa09aa8bcc60f02b237827c0c3d5058e3e028bbc5e1029e183a88dc433085e150c38890f316c60d9c2f0817b223545d61ed8645001945ce11b8710a2e32c2c30e8b24a17f0fac1adc17b06b5375e32287691bad41c632083009bc30b0485f4235804a042c63186ab0dbe08d48388de0a2cb43cc11b915b8e1a1c442628772a0e317ec84f4f4f82ee314a776cb4916762a445998b4122b62aaa6f0c4eb0582459c7e4860f0006103442d449797120e3c7424235804a318c36f86e70d561a7408584eb0d8e0f6c1e482bb041e08d46f085fd00b608dc1b187110b96155211ac3db07920aec27582350bfa016c69685451f3e09ac205c2331e9d0d8e1b1835904d508d61ec83c91a5a15142e6823485f708cc4af42358f522d342758f9f22ce0dc402d823322be45944af420f8c820bea085c02509d61a74355810b21e6083c7458234841f004c10788ef02f6003211ac40b02161a7487986ab004a13ac83885cb18c61c2c38886df0ee64414776823500b617f424b516d8b8e1c2c2888772a0e3102c085869d21e634d4838499f933e2ada838c3e907d9215e402881d188219b224bc2bf1a0e459c42d88568817042c34e86ab004a13ac24b820f1d16102a68cc3e907c61fe641d8c84892f171c3fc870a8817042c355869d004a13ac10790710bfa016c6318f71092e102c2a285cb0e2208d47a7440ba1e634d41f483e31a32413420582e305d60b140575071804a042c838820f8a86083a838c10b0d3a1aac01284eb1bc337843d485cb22ce1c2c388860f00b61fd412e8be29bc31eac51282c51e9d215e727860e87d31eac51282c500cd083e00884c7041d0bee6318f7109160c02085c6ab0d3a0094275810b0b8a05ec6f0907105f60fa442b862f0bfa19bc335800d00b60a0c13e826b188a41341f2485782f6194469a8eec90a7211462043e982f6171431683e9171234d48b6466d8cda207c593881715a1207e40a881915ad19b65968b45105a2b721f4c60f02b2056c69a82eb06760f9217dd0711bc21124009810b02f6009435584eb05f619b45c485fb0ca201c41f482491882303c207826a8cdb0e8c363866d1036215a336c3a30d8e207c0bd83e51dda0fb4328828b04fa19b442942fb9bc2042c0bd80250d5613ac31f800d050609f417d85d1171145be409880f15ad10266468cfc85f700946f084eb021618b4307815b02b205ec31f800d04fa0a2c889807520e211242e286ab05d60bec19b84090ddd44fe2fe805aa0e33784224810b02f6009430886ab09d6190431887f70c8a41dc006911320e2000c307815902b60bac89f909e9bc3042c0bd80250d561a742758c631d161b7c6f0909f171217ec8b7516d87ca0fb46208c0f081e45b28b7cf070006216c683840f07da45b6141826aa1ef0b0c1628dfa9bc31fdc001909e8217009408580110a86378284ad09521ed45a657d9169160545ae17482e3064e02ba40fcd07103e215a8b4cbd115f1459e0ac815b05d13bb60378eeca25f0c9488f512d967a2bbc5888b3510c22d0a24ed04d210d042e355869d004a13ac3638c631ee23a2c24e848b0dce1b7c085909f171217ec81a8c41181e103c206826b05c60a0c1618248a1b71ebc55a503590b6000a205c40b081a1a32683c2bf21b515ee2ca857b14d1042e2758e8b0bc61104180912d171217ec5a6810b22c2457c81a80a122ca2bfc59d8a9116662aac5a085511a0e442281ad15f169a44bc2a2903522cb2d6c8b1c7af12f62bec57e8af915062a745cb9108a2c320d4620512f86b60f8c141827d0ba33c1c135410b8bf618045c484eb07c20f3c1ef81a30ba21ea42a2915f021602bc783832705c5042e1d1810b225d457e8ac87af16522d044168ad8a2b32bf457b882d159544be8979035a06a257a897c7af15fa2bdc5418a671596417618f905ca25b13ac745909e9a3320fc68c511d864e447a2e8c5d10c521eaa88dc511001941c61459070a16f42dc595881915b542de406880b15a1426642c8c449ddb01c41f64de1885e083a314c2c9059601aa2e8c35b0fb20024107c20f0bc10d6e03781730fb21782107c14f02e604da012c0251bc21a741078eab071e0e441ad805b09be1c42107c0250d3a43cc6f0820f213205ec8a285d10dc611247a745d1a13205ec6f080250d3a43cc2e8820f229a42dc288800d1dda18a284cc0250d3a43cc3558de1041e3b5c5c89099100e262403584bf1d161ebc74845d18d3a3784012911b0ff242dc38685d106c6155288dcde1004a083c76b8b91225d42fe7cf82e8a16f1c2c38787a506ce177a84cc5d70bba1e941b387108c5300243144eed8dba1dca6f0c0250d3a43cc1078de102f623bc00683870dc6)) (q (ReplayFast.packedGroup 6 0x2a027aacad3074a2a92723c02502621b74371869d18c645343558e8b00ae215c3d586e50a8a391a768d0a7220138de71b8ae1221a2bca74ed1171669391e02c80571ba643e441d833b190a1ff41738ce5020a3d742104dd385d20b8c1a080ae90af1ea42ef8eb11aed083e41c8f5482631b1c34e86ab02623dc484f85fb18c6122c37386df041e215c6e98b4116922ccc3a78a91158617ec275800310b6341c55581df1d3a2daa6e9c5fb0c022e242758003073a216c6838e470a7a43dc8eb82e3061a0ce4057808d0ae218fc32185c70012384c76886112116331c4cb8cbd0f5e374c8a44ed1a2c61ee2723cd07169a436c3d78b0315f22bf45418ed11539083e098909f18c61b7c37384750bf618045c486ab0d3a11043639161041e2d348af8e471436294c5618b3316822a445948ad9161e476c555839d16b5476e14e81df061e0e945bb88cb119a232461a8b97111e239c10383af1da600a45ee86bf10ef21dc3a988889c8f45843008b890bc62d7c86d81f9073a2d6c72380a123b507e680881f8a3b725d44b98c0916e2154457c8a8316ee2a72723ce4705d147665948aed1692364c58791b518da2f5c64a51d7a1ee451a8ddc7a921ed46a63a78d46a0832ddc8dd88ca96ef077c5bb5023a0e23684287846c9abb2cd45888b43165635745774f4d858a257a723c2c3058a3d325adc2bf1a6a15148b541f98f5e2a0a098c13116b6427c3ed87e11c8e201401286c7208246a45948b4916762bb434e84410d8e45342278aff00ae162c0fc8c43238614f42ef8eb1205a25e20fccb330eae2bb456183750d8e1bbc5a0852103f22c3c29e85df0bae3ac408a8c6b0c2218fc81690fd20f233848118aaaa3532d24402884b238645348ea504182622d6c84f87db0fc2410472388050d8e46a43708c4321be1ebc55a8adf15062bdc56583ab063a165c8c291688d9f2b3456986cf159146a61cb885aa08304c45ad909f0fb61f847238805004a211c42586ef0c161aac8a6844f09ca4754237823520821ebc55a91a32249410615f912f064a462c2a291a91aa2032c82051d58a7a18b42eb51d38756392a5adc131213e1f84723869d16b61b8411d4e739d7639cc3f34b5b8fb61f84723869d0dde2d6c50c51d1a252339c8c0517996462aec8bc8ad0a39f0afc8e6ce49204d47268e18b488d9f187436751758fd647248ba51cb80ca314c18451c98eae4702286c56d0a1a11b26f8c7170f01331e6f88cc7157d46166ad89969ddb2b0c8c28eeca38f151474c4e799cf22b1a8e1cac3238626aa8e2cac5157617cc55a51c387562b628e0cabd07562b4a8d6c179235946fe1d88ab0a36b42ac5a451ad82e21772663cce11581096612c870c933f331c6a38ac5133e2aea8d0c1491aed07fe26281fe9da30c5c76849df806600d44ef4167898a059a869c61d156d0e1e15f832505c508ee8a6844f070e1c2c3888e1300ae003c11d806f0ee540b60a68d769ed3131431785d682631a74012909f0fc233340988f69205a3e440a68d770f5511fe5978ae91c86434c23f4f918bb6177c32287d89ed3427c3f087db0d3a3da43f98b5b0e153da6098909f0fc2175c5adc4df1e0d0d46591865915c904c684f87db100a27cc66687e122c2009436387a90a7a15145a6813106a23d2462e86110c8a391c37791a916b62cec5768b33161e3da45a04b5b96b625cc45c87af23653d865858cf114e13a663d4830b00ca46d401a4c5d900646842ee43518d3a00940928e47235904c684f89f30a7a2d342a287a90fc20dd43ed8805199a4584355869d004a1104363806d0c8e40b40338f4b237e1bbc8a687110bba08940da8115026231745618aed16522ccc5878b4115b22aac290845b074a11fc1a888d111f531765ad897512f625cc4bf88a9120222e443991c11d320cf410c87af00722b7c62e8afc9d33410c7b08ab7161a2b345348f911d313d867b08aeb14e62aa48648d6c9ec33b2c3d78adf15f23d8453351c195762b4455183a506a146fe3f08e47889a3c1a129c78704a61dfa2c4ca671506391c565457b8af62c3c57f857d14e915ee2bd8af30b12299a655cd9315da2ca45998b0f19562d02816c64700da01bc81651bd801204b4118805a9d972a6c5518a9f0a423b2a6eac14d1ba946ee5cb8d6e9147228c4a551b9956e2a7c56683a51f0d46de54d8c9515493b2e54d8ecb154946d63d481ed061546ce57c8af315ee0a6456f51b1964a2dec59151af8f52380487f4e1f9c3e29128d6d14d070e384c00551ab95ae0e9455451a3a3462a728d4c325231d469e25f8f06a34b023401951a3874a2b2a88bc5f3164508ee09b823b0a221772709c70b050a1c423aac7550e9e2aa464d8ac08eab2af464d8aa486631dac70942318ed608c438641eb8eaa07ac181830b0662445a8d0c50b0fb1467e55883b1152d397672e8352a33b15bc0468dfaa3371a6411d870c826305c4098830b036a019a663cadd159a331c56851998ade1eac06986990065462e2eb918b0bbd465e87182e8a32b2c4459a8c9515dd464e3d4830b06060c9c7cd519196162c948ba8c6ca31f0c14181803303da314a8c6c3b91539462e0ba90e2a31311842ab475580121d54032830aa30f2ca453a858f15fd46161dc8aaaa3072b141dc8aaca3032b1459a8b3d155a1d5c5b5517f83e2091c146517d958a) (q (ReplayFast.packedGroup 6 0x2d047948aec85631ebc57e8afb15be2bdc57982d115f10a9e0ff909f0bf60a9c1588c4323f10ac60b382a7004a07fc2e4909f1712008c158920306be09b412585fb0c22178c36384491886140c4ee8a1b14a62ca457f8b4916662bb456c91750b1631944cd8d2f0a363e543c786628a07427c62186e1004611240b3802503fe17245c482b124060d7c2fd86110d8e140c8ba89970f5e31bc5418adf15ee2b2c2cb90108a070a9c86f435f871e2e92158c2a703fe427c2fd8b8902ce008c2e484eb004a0d7c40291f9181e0ac420f85031d3d0a9e0ff909f0bf62e2401186450c8e20c4889800d0ece0a9a5afc2bf22d50d7e5a686110d8e11243708c4306be45044b991c903f22d7a1afc38f1115059e0118433002607fc2e384eb16f2059c7099131001a191c1af8e7d00aa09743078ecb14321f721afc2371712427a123c2cd04660dca0ffc0230022150c2178433048e07fc2eb42478fc2177c75887ab06be3d220ffd1db004610bc21981ff220600941ac8dd5048d3d7641d8ded883e3d743fe4dd58c8e150c7c880111e92083c21786410c2210cc22086c70d56112471b8b611a6a454c15ec3412275091e1ac91db0c22008c217843303fe440c012920100e201b41238651085e150c36386ab08921b9422582bd0d1e0ca48e7468fa24643046638997197a3f346f99150857b0cec8269152848f4804219842f0a86004c0088449089601c429a86e50d1e182c2ef8ded00aa091c15e828d1a6a07c2347c5df10a237b46ea81490f821a3a900c6112262480c900447fa182004c23f920583de4022901c63f0c860032900c0130dca07bc860900908fd44c63178633001938b68988ad488ff448c7eb8997133634bc3638cbd229211042248e3708fe2cc47168af91d3a33f28ffc2c107020cec8ff4d298866004c22586fd0c1607c402d822f051a098c69451ff86d609e420d51db8dba440a6eacdd51bd942de85b8b4b165a209456e435986b2008a8ebc7e70eae476a881c023085e150c00891d7213e177c7589102a3fb054470151fb95be165c57b514197f622e48ba8af116262cdc8a08c94995b2a746568a66a2eb45d43f3516f9682205c56c5067a2de419a8fcd1f916922b6440c8b28a3f347e4409881115a147e6596882b15b947de22d85791a7547d64b988b9232947ce13d826aa3e33e7c1b551ef8fd6476c6708e46a3db2aac1d88ad8a3d7164457251e9926e198a8f1c313062e29fa281c5030a221e7a8edcad509022a9a0ffc5431d6207fc709800ca13b450484e4d679ace1f9a89acb2f167e2ba45858b25021643166c48658a04720dc5c24fed8e220da43d54da7859a369a7f2c0691fc90d861b0871088170b342054fd782161f9a6d8cce10e9636c2775cb37166231748624d5d966e2a545788b13155e2b741f98a7896c335745b0912c9c8f3f5c5544c5d95a60ec45524499a36e2a7a205c23f06e5008e09882c1004a008c2758c631f3e1aac371836b11160ba409a840b0ed9008e09882c1004a391c01184990d3a25e47f1844f00ae1aac7758d31204616c42d986dd0dca1f046e98ed123c60b9c3d580fb226a30dc7f68c5d23d206f2811c0230d5604c40128e471fc60b048ed87c10b5a3392759c1330c661772011c131004a391c7f18d3105821b1c34e86ab23b61b7437286e31d1637a402b84e51ba63acc011903d10b231143d58feda2463b4429e90b923c2477c3d883b11595008e6f48d311da20b0481187ab1c6e478c89a8c5d037a074c8f48c3701623fb459a8b1100462bba7f6ce370f62428457c802315bd31761b0823918ba426c7f651e983e606d470083730ba6200a8f3c7b115f1478e71b8fe30c1a1c444c4892d124a00544b8896f13260d842f985dd0c223ca2759cfe31a62083c81e91d508de083c30582351bd242547f182c1224647848f191df07623acc8f2c7b11595478e61b8329235a463a8f0d123021644943f487b1132e32f489651df953a1ec455651dda1fe090a7f6c64700153bae16083811dd63fb28edc13123af34c484f503d8c1a01ac765c70b1c261dca723c2c109be3e7c355836b1116378409a876d046e08cc8904bff95122b4470d8aa293d301c45ff4857a1162d2a196d1a5139108ee87c82e282630cb409886e30dca1b74355869d1c8e009422086c71d16318c8a6805713d208ec3ed87e110ae2014421837512f238dc81e914b1d962acc55d8abd1f9a362455b4ecb821635e44cb899d10e611fc5988a8b15a63cc4552447f9b0a32f48a4847f199233047659163a1922c32765ccbd1b0a3b2c7b881df08b62a128a5cac7166e2d1454a8add1c362aba81ecc371dde02c463581d30bba184484e810b0fce265c6038cbd0ab240f288bd1d11695443656a8aa7165e386c54651019c2607fc685508b958e2cdc5a28a9515ba3bfc55744178d3a1eaa196c1310dc61b74355869d1c8e00947458c630476016402b86e3229a318c35591010dc6453442b86e5008a1b74355869d0d8e0cec84582e7231614f42a280af065a105c3dd810508420adc13c827b037a43fa20bc33b17c2105c7ed91ad02210e6e2d68f3a865b0cec1738c37065a02c407d914b1e7618448609123217238dc86890a1123a0e6a880c05721f2422e42b8dd305d215148c54e479c8e04c441787db0fba13ac5c482670d3a3a2a7b8cae92212) (ReplayFast.packedGroup 6 0x34c8884ef3839e1a4477986b4865b0afc35a82e70d261a541964bcd8a7a45145e688c0a2d71aa43978fc2a2b71aa43978f15209a454e05682eaa2a3268489d81ed22b5283e2b98491892215b21dec62d060315d429e8301077a15b47538a0f0bae17842fe8c6aa28b14f469a5141a092355c492513f9f6a355c4c0513b836a2682889c2bf0a7a34d434986950d3e0cb443d510392e62fec4bd8b9715662af455f8757199219643f38451156e184429e88c11a69432e35380229c8f1fac3f38e470e9e3172858c10b0fd142a68f68b489fb32bbc56f85f315c934a68a28b9099f734a488348ab8c8a33ea105c023213e082c34890b0892f125c3ed420ba1961a7c34a86930f4e22ac84f8fd921522e241c78e8510b63c8c1058135081a3c027ecc5fb1a6131361eb83d5001522ae87090cb0d3e1a54349909f1f12310c8fc86df0d8e22ac800813500a231248d280a9074616dc84289aa9157432c34f87a7213e3e2462191f90dbe1b843638d31071a01441718c55061a1ee44b98bfb115618442e48fd9189122ae34a86930f4a47e4455806b026a02a462485e106920e8c753906d189922ae6f587a50bfe34ac42a88aaa197427c01190b1a15a1ad2626cbfb189a40ac5e8917099e70b3c67950ad9a6207445c450838a8640d6263843f0e16143c7654f918c1a08fc0de84c50e1a0a243b94795858204d43ca8b909e8b150c2ed85d7025e12ec02d4f43826a2e44780836d0bc23a7c0ad8f1b89c2183a758c33921053a460048e908ec71d8c7a24dbba1e636ea74fc5f9227d375675385729b8f00346298f1a9af713143b0870a918341b442a42a1911223041504d29898201aa655c4c10019321e02c8c8698ab47ec2c691ea987b2a245928e45154522ae3498695215a264c30e896e9147459c8b5485584ba15ca3cac5e109c23e7c2e8c88b06e20a0c1214359a0021eac35a85430392257a12ec6930d2a00ca0ffcb3319922cea098c543001a04cc2f0402595e22cb47c68b448047008c012825d0f2a22ac0ff879506b204c4011854304ba180421785e109d61b7414686e5002204dc03682bb002601bc5c486ab0d3a3b2c12485d08f2b09741ac8131085e150c01181ff09d600943ca820f22ed0b4616881ee8f2b07fc27580230d560d640988543085e10b4224825d0dba1e54372801300221a7401286c70bc2053c635813700b6183c037806d02d63b2c0f7824910aa214434487c1083a098c2104855a12a0aec13583751792452c8e891e10f6237cc55a4795996215ac30787c102b2056c175425d86b204c4224842d085e150c21280110d3a008c0ff85e3004a1104363909f0c0217ec2f08115026e01bc036825d1e1245845a687950ffe200c40287470ee242c45bc82251a6a21544ee8a5316662bfc5768b0f15562ca4655845b0a423ca46e3861b1739215686d87af15f22bcc56f91a30cb2228c1ab47959062000a12ec359026200440ff909f0c0210bc2a180230bc204dc036806f0bf62e2422480130d561a742758855206a07fc84f835902621aac009842f1712004430085430046178409b806d0f2a16145bc825d0fb91e56355824909d63c1c3ca8002974b3c1c8b548559886303c3778ecb055a3d0a3c7cdf31cf11a3e55f8ac7157a2ac46528a968ce32a145848cff153d17363d485cd1e0119ae03487708b8b2bdc2908ade8a073e7c1608dd288672a0c0ef8a9c857b3784160825b23e107c657485971649059e01b80330ae1008e0f8802503fe059c4028023041e13ac36e86e500060af21afcb25105a2b5215ec60f1da201540aa815b1eb907c6011816703fe13ac36e82bd004a1a7435586e503e23a2a15ed0c1051a19b20f8c013100a171c2fd866b0bfa18bc3389131212a016c765860b03e1091e12e871082cf008c37182470c8618fc320862d0046059c0ff85c90b8e171430884eb0bc60094363844f0d3a1aac372800d1d960af45c4828d06be34d420c843308ff2cdc54a8b3f15ba2abc563910917322dda219c41923de265c4cd88c9197a34bc081914919fa107e5418af9153a077c42a4419951e2cc455481df21950af637286c70c1e05640ad8d2d1a6a0bac19d868e85470e0c1b742478046091c151882f00050a9e5598abb156a3ca455e42a383fe13ac0128023048e083c307815b02b2191c32281670b8e171430884410d8e1a7435586e31d1600347098d3505450a960008116854738dc5b082bd05d50a364228c3c848f07fc14685fb1712091c219801313d2059c01184eb0d561b948b682a30492214c15d85d0854707fc14685c9004a3122123c1ff0b920094123428d82ce008c0ff85c70c2213ac012869d0dca1b8c1468c5513d21c2c23f844e848f04c41238f01059e2872146c0230dc61b9434e816703fe171c2e2861109d60094363866b0bfa18bc319866f0ce2113c02d8ecb001a004c84e860b1fae265c65e912d054607c462291e10f62468c7e641f1854a038420f81f104ba0a32151c6e51a51059e36e802282072acc5408ae715362ddc564402382ce190401281ff213e2e240119203054e17ec30084eb0022112435586ef206a0a8c607826b0502421c19b8d7b015e040c20c42b18f5e2bf20b3d09f02ce20140014167854e07fc84f85fb02ce008c30885e30882112415842d1850247ca158cb4d05622ca457f8b0f1666)))) (q (q (ReplayFast.packedGroup 6 0x9227fdc69121e63ebe38680e70d691cfe418902517121cfc7d7472785061c9c2e38ffaa3a720c48e9520b96ee2aaa900c3e107be22ac7484077949201dc51b4f4f8c823d3c9005209990e1e527a7c53d22f2283c45580530ece3d3a903cabd156e325455950fda1fa003466852018a7a19048bc88ab00a61d9c8f88dc6a3f70f7c3fe51f387c229428f8c64102ee05cc2f091ed941e37528f5c6310bfa066c34551e387b61a6403451db846e47228e9c75f0ff5473e299879e8e131e9409a870919e5472638687a706e5470e5b882f6a34f0cf48d3810ea3530cf408991a784260baa8bcc6410ff545de7e182e9015a0d228b7c3d30c8e2002458c5431161440e1ee90e7001a00244c44b87932e23244fe48ed91da2f422cdcb6d0c022e1c3ef45958b36165457b50f78a7a176c50780951e9143ae5c487d3055a106a869d0d322f111ce25c84bb08e543861d18fd09c9f393c70750978a2a1e1a839c23f037941965a18adb23522b1280dc15102a60b926d1cda321ed1e463ef87910fc13c6e2f081591e35404e16683709f8f0a0c1b64f43895a177266fc5d719be1772776cd8305ed3b9e117836a9c0f003477846cf8d9e17626e5cfe3131101f6164901280ef01f403b8a3f08b612126cac3830f9935f603584ca9aa3004c34b90648c1b12fc3064cef859e3d0c67780089a9b33b425f87109a7f1a5c2638d7b0ec604c2676c2c11a7e016a2e5c7a50b9645ca660c53d026a0b3c7a18c3306e6190c11e80088d331a641668d94994718346d384bf07052f361678f428ebb1d7423186bc96e70f5c1ea8e9093db0b047cf87cc92b3002474a49098f9a372c84b47cd86da0dac09787cc91631a5c4f647cd846e016a248c0d3092241b23c9cb8920951b3e25f84f082d705ac0a4c149033d16766a3829d19da266225ad07314ce167456f420b97f63f5a0ffd04521f20e1a08bc11721c1079e0ff86ce822f427c08b8805188247e45e7906722dd045e865909f022e1cb434886b503ce082c25a83970d9f07445c48eaa896b1cb43c981ff84ce1cb434881c91e0e12fc73e4117a13e045c25a81ff1676082c56181e71666045c08586c715b20eac6a389971332267465e8d6510e633040e982bf0d9e1b9c0e789ab225e14f48a28ba3181a1a4c8d246cf95b22d0484f90cb0d8e1bbc548829d0f021e1c38a85150f260dd478383f907fa17fc278830d063605fc3ed84bb065a29d442d81c905c216ac08680c712bd07fe08b820b213e432c15f84b503fe0c940e782e7070e0e7c7838c310bfe1ad43d286930d2a462c8d284b91aa230346a98074896b0afc191839705c61aa423ec1d117121f820ffc117057e427c36381ff132e2674637887308fa1a6c3a086a912f23f0c18683270af61ee223ec1e70416427c3c983750f5e2a0c57e8ab523a62b2a0ffc20b03ce042c3d78ab51a8e2b2a0b1c97512f6253c6b286f516722c94721877e822f079c085820b213e432c363816316662d045618eed16762aac1dc86e716d62bb44d58997132a266465e88a9129e35940ff86bf11be147422a845903ca045c38a8c311aea1bd43008521095a09568ea8b28822f073c5a08a53143627742dc86b50f4e40040438001121212d437a871b022e0d541ba901b0f25058e0f3810b0416427c86586c70d9e1b9c0e781630e2a30c43a08601073e3a1412a849d10960cdc0a58fc30f52176c3088cc7056226646b287af0b8a1dfa12ac10b04aa265c65e87af15f22bf455a8adf153a2b2c8d186bd1aea0c4c23e89a882c7073c35a87a702c60cdc6514163839e1ad434a8693021609544cb8995119232f4454879306ea1ebc57c86bd0d7e1ebc55a8adf153a2b2c51d89c3131235f422a845906263f1c043816316d11e4e3f08e850bf6216a367c1e70216082c36387af156a2a745418af90d9e339c67f46f9861a454c70346cf82162dac7738a9c8d1f2b045b58aa884ab35e4347420b83ce427c10587150e5a1a6c61887410d52042c097860107223a141608fc918923bf41b883a3081a43ac112885b09b2002c31785dd095a09545998b3b17a20c0437c44d980de18cc4674255821609544ca894f0df2439212ad0b104aa3f5a180c9531331095630883a31b7e176a0f3d09f21961cdc10581e70d2207c635a81d103922e2473e91a71d55079e84f8bcf0e6e082c62186df0dc21b1c12a87af15f207c418081e70eae2bea0f3c6c70dc21b7c62184d905da2f3c39b87770f9a432c8e487b9061a444c19681d117121f6c3f087931e0e13446a684ad03ce2a3418e8ad483cf2dcc4cb8995197a253c35f86f50df6093c114822b0e46256445881e7063a1b3c5684b73a2ea351c8bc861d1599136653e8ab1220640420f8d17709b21d5c5468aa715aa07c48f18b7716e61ee226ccd79132e32f421986be84ab427c5e787370416310c36f86e121961b1c4ee8a1b14a62ccc5618a9115da2b6459d8b2923860eac3ab8bd1132e266c4ce88b7119232f4697887316ee07fc6608ecf155611540e982bf0602444c5e680f106b20c343088a75010e00ec516818b000209541bc84d911010c061808d92a39325ec4b98b9717f6351c8ba8ad10c2218745e68acca2ef3f34673868e979f1cdc2fd8bcea06b1a4426390351dae45c62f0814f1e290ef667f8a90860315d429e914506020ef484286930d2a) (q (ReplayFast.packedGroup 6 0x1e942a1801b0a8a257c17f8b890f52005c0f8908121ba1dc40e48e0098e70e8c4014b4f929a258237cd219243a3a4210cc3d107a63a4200dc017213e07c4865801b0f4a0864840866b05fe2e2486e81c9235e1dc217fc743038e1ad210cc01b0a7a1ea43d2909f022e005c0f8903f22c2432c3fd880302c607a4377821918621aa43a087d501be0ba42ee88cf015a2fbc2839036843315142a187a90f4a1f8435a81c905b6201c87f803313920f8a0f4c7a50ff6058c40185450a861ea48b081e9039e35fc35a87410faa037c467416397121f4c0e886b482032af45608abf0e9216c200dd09f022e005c0f8903f22c21b1c00d87472102058c377821918e6176c2eb87f5095a142c5238a71169a04043f080df0e2a30c435482bf0df2436c3dc897512e6253c5b886f5202d04068718115205a0534635830b21b6040417f4a718bae176c87b9221057e037a2d8cac114fa338c5584219802e427c0f890cb003642045c485ff0e8607445384163822e427c00b81f1207e432c00d90810e8e458436386e718aa2d3c63985db0bae1fd408a90e3095a142c3b88a4704fe03fc2d8905b039e08643d3902d23421ad48d487152086058c3dc421998aa43f480e90430f7225ec5cb8cd102031ebc8d140ff8dce045c2eb8ea70bb647b48388c6b0b6e040407f814d04322f4e35487e0969f005c84f81f12196006c8408b890bfe1d0c0e68a718d6a1e9c34982170bc2438c81942178a16132a00dd09f022e005c0f8820d042e006c5388b4e81bf1f8461886a901bd2d3e2ed8115207e2d3c8b086c710060e8c6a983e321c60bfc16182c5205a35dc03487e1084a1aa437c87b912f625cc5cb8b7121b6405c5e9912f9662449e56b8aa916ee2a3a5e9cbd3224d405e5978ad5154e2ddc54642ff8d8e1eac34f9197202e0dd43dc897512fe22a4439835505fd3d26009917f195529c684f82170bb6045c0f885d7243248746558a710f561a6c3f08f49001212e47834a719aee18a402b84ca85ff2b0453e8e4b1561006e08b82170bae12b484f85db002e07c481f820d05fe006c40140df82960ba200dc6e721961b1c00b811722c22d3c08a85b1039e037c1d18d5307c6438c87e87a705860b1481686b500d2469c38a842520861ee44bd897312fa2e5c5b888a119a2006c8978a71154d44be4b98b7112f62e5c0b18fb12436449e3d7912694e32c2c5c68a70a1fb4074174904306ea1ee44ba897b11522e5c1aa8cd09e132c940c58a7099a32af45608ab3157e3cb455b42ffa432438c15dc1cf225d085e00b909f03e2045c8b090cb17121d0c10b8249073a074435a87a70d261a5468d880305d20d2490580a900cd09265c487430c0217fc8b09219243a1fec87e82bb0fae485c124862912cd085e5c487432196073435a87fb10061f5c8bd8249042e346a106c11722c236848f8820d0bb6175c87191ed05fe31ac6bf80e3029a48843f08ea70d5241c408082ea841b045c8f88da122c217fc300820d0dde283c63585e105fe35fc66842ff9b42487406982ff19562e8c019420d8ff61f5c3e985ff171236848b090cb0dce073435a921f22f61e9c34a8f091182092488c8217041a1594183503f906617ec7ac90812446151466a87ff1e9240fc52a52238bf620cc639503f8a161772335c5450a86441433541e9a43a07a40198035181907a619287a90f4a07040f4903ea443283c635809500ae3c6423384caa437293c50b8b3115ae2aa43ac8e76a24f2be4579921b224d487e5c487fb1b4247c43e9920aa24f2be45018a3b15e6350454e4d7f80de449a668ca0f19a216946bf80d6a43b0f7c401521b88c634528f8d1f11b4148661f08802a42f01bc00884c1026e17820f8d09f0e5a1a4486581f0a42b099c0a6805a987f20d461f52138bb212fc385521181020e947d1520ba2f60f8a8f9cb890fae072c1c351bd864e036286ec5450f52142c88285dd0392437263dcc7b22193e96287850b087e01aa41fc83f1f491bfe78a86ff0bfa46f26efc7691bbd46f609485dc9e17143c7855171812a35fc2f084e10bb53c263498deb09963c2281bc5b5206d3ebe76b8c871baf131c76b91711aa1346e3d38d1a93d71a447d7453ba33646f403441b98d2201c426289eb0e261c2c12081b90e5e004c29d8dd712f211ba8e7c1c900cd27ae26289ea849339a435a824904d52ee65dc87fea1231ffc14591f297730a2c29e91f1141e2ee47858c529e3f05b40bb81109af712fc8484cd1941e41c4635846719a1014e1e883d314a1005e08b8d7b002e1b7c08b80530c8a18c447f8767213e1cdc4188ccd199e2e242ff8263239d014e00b8ac30dbe2bb43708a911666045c84f883122c23d3c5d08ad9161e014c22d8f1ea3eb482c59951d388b64102029d1d300a60f8474851d387be014a78fd0411555005e08b80171af71cfc84f4bf187ba019c5e6c545179916063488d7a802f045c00b85338e6e3334667839d1711005e08b85330dbe1b8436386310c82160432386450c221eb459a8a9315de2944588845b0ece3c7c00b8aad1ade0c5c5cb8bf09e3f16045498adb063a47d43dc45338dbe432c08b909f0e6e2f3c41891d3199a333c5d08b890bfe180413182670a661ad43cf87a50d261d9c02990fd09963c7a907c43305e22a72906caf9086632b28cbc7a50d3e465c2ed42498d2a) (ReplayFast.packedGroup 6 0x15148e74c69841e0e8c1f78f67107e4544005800920c23a547cc83e7125906e634889670b3a005c37181b90a7a29c47d787ab0b4e41fc1f48c8917e506e64b3859d002e1b8c8658ef9206606e43b5876908e222c46348805214e20843ff83d31de131a62ce8ef912ce005c86586e518d23bfe3d88ef48373005c3fd87bd037134665448aa31dfe2b420dcc691002e1b8c86587fb100606e43dd8ffb08e245ac45887a9058a0b0c0348d189deb3dac55a4c69907631a43ff87fb11620f4c1e887690016002477a4e0b8016443a4b3c59d002e1b943718ef906520afc8898d391b1220e45e087fb204e23cc33589669b1340cc70590830f621ca657b872915e534e615f90cb0d2245ac69a832d0a8a150c63dc1c92215167600b86e51df21b1c6c490cf0b3a2d2c63d91d121823cf484a4c7b8b3a2d2c77c8b430e9e005c3728a930dc62bbc58090cf21961b1c19482bf1d1231cc53b88f30d3e074401d85931392034c4b88d3921822cac2908f0d08a245fc56d917d217a41922ced0cf0a7a362400b86e50dc63be4363859d0203448c08590571e7a32c484a84510d1e31ec38b8d15172e32f44cc89651af2040263dcc7b157d415e860810b0d1e382c895871702161ec454e85c51ae9382e3d88afa8d1f2ce45478aa91c161a3a2cec017219e1b943718ef906520afc7448c7311e607444e480d31a7216748914d399d120afc194853d1e7a167c88c905920ae0b922cec0170dc6420c3638ef9002e1b8c3728d890652433c085903321820afc74488f31392034c0198c7303a21a7c1768553219616e43d88af7156a2bec5418d390b8a167401d859915963c34228917f857e0ca429e856b087e1eec26084bb20d6016c826901b08393c3678686bca19f362400b86e50dc63be436390cf16862c045888aef16962cf489690b90af2116c4a4888f0ab602c48bf8aad050a35b41cd8a76a2ff0ca415f9051139220146cc88f2a19f362400b86e31df21b1c8679123206620246ab50cfa19e448a8b7c0b11391433e8418d212066202415f87b123c22ad457d8af307460eac828845b1dde2b2c05881d31e7615d4788508b91e62722690d1231d8a44d469090838f622b7a690c71702161ec457b8d2115e541465e48c3703a60e8c86c8b7a9d8b38dc5868f17219d362600b86e50dc6432c77c86c721d240d476289eb16862c445778a9316962ab478a874f08b6077c8c186c31d52362453b819983322caa81ac6910a7a29c481a83e90f56169c83f8c890ae53b1600b8ef921d21b9437190cb13d61cc478a8ec51d3e3b5c0cc90831aba414419d916aa107005c37190cb13d63c540cc90e90dca422c4049082a2a32a6489f9143867643f616188f2a1172b045868a8f15d643245548a7303be0ee47544199868216b4056819921193b1677c8017219627ac3548f150e5e43a437286e30d8e43048418b4516262bc454a8b2d155e422c290833b209a3b1417580ad14f1420e00b90e90dc6355e3d88b95224927ae34886b5210607440e48e7d098a27ac87f8d5700d127ae3b989eaa1ef32f432c8af2a1d31a4437290cb06520afc69a916b0a8a150c35a915103923db2639c32918e506b615f832921d230dc777918f035a032c813504390761ffc3fd876900a540ce3d88afca05b2bdc4108afc9ed72bf45418a9d1dfe2b2a615c83b18553be636e80169ddb252c18a80bd1ed53ade30e87069d5335b405e83151dda248a6ccc5ad1c45161e2bc858714cd364e0d680349833116c60c4cd1857e41ac8c74a718a7a29c42b6499fa3221d5c4cf4c739d12409a5dccacb156a2b7c54e904115052e568c68ab48caf167c29e865714e315ac75380fe86b32bec3ab8b0285f301bc02b85f90972337a135c8c9197a09aa142cac515de2a4c56d91d3155909ae32c810284932b2c56f8a9d23a62a0a00bd09f002e20140f8ce8503d23c1a09bc7fb026e1ffa0f4c7410bfe1f6a0e1d08122dd04de7858a5481ff175c77c85e080370dec6718d990fa1005e00d8eb7003607c459d90cb002e2d0408b86c7207e45845948ad9026e07dc3738aed0a4207a48408aff03860834785877114aa291c142827f0ffe03fc5c487d70fa60734135420d8b161484599874914a6286c4ee8b0f0cb2116c4a48cbd1a7621c469789650c3e186c24287870a3a094c0c482951d5219a20e1cb3316822cec3a487a50a7a19ac58781c30cb21ad465e8715172907a600d8117002e07c481f8b29168204dc3738aed0a4207dc8b08ad916662cec3a48a5313ba1b1c63981e9041a2c3c6c9865908b6250c4a48cbd115221c46978965090a1dfc28e825303121c5433485e30bb61f8408a8375228507a609b811703e2432c0f441378036045c00b81f121961b1c3778a9105f20924840813717723c2c50791712002058c5384137a1022a448b08ad9207e2b0c59d8b411aa604dc52a8a471a6a0afc8009171061504de287850b0a0a175c2f090370c0231ac09b8d77001e0bfe19389c88493006c54882f9002e1bbc08b916115b207c481f8ac31676432c5a086c7041a354c90c82490df2176c2eb84c10c52438c27f85070f5640dc34f911c85f3005c00d8b41022e458456c81f115862cec86586c70f4a1ea42a2854312be0bfc66888031aa6487412281c906b206f43a082f91f85354e5998aab23ea2e648844cd1a196))) (q (ReplayFast.packedGroup 6 0x16b41a087ca8dff005c10788390ff632ec14586ff219a0f8a4e8c5ad1fe9052634581490bb91bfe00b88390f8616a410787fb051608ec1f186910dfe1abc358914d21a5267e1a387ca91e721344e848bd917a2b1459a8b0116562c4456d857711e642dc5a590af22fa3aec60c899715de2324603855708c2118c6a0899f1559350645e8b2b11e62cd45888b4b216e2c042bb917d18322bbc19482bf00c233945b0cf931bfd267e52b8a1f13c23cac6a08a77061a3b1a479c8bd166a2c4400b899f1da223cc5b0828506520afc63d87a50d221a4c34a8f5112e202544e44b61966a2d0c57786cb165614845808b110aee005c0e7833f1bae2cf48968b610e9232f422089650d6e424638a877e9943077c62dc8cb186a0802479ced116862cac5808b110aee2b6c56288f3155a316c079c3a5031602f4188872b119a232445088e701e640e41ff803915260a3c6504dd78d22375a62dd12114ed267e5db88370ece1d9484890cd14a122f68f38c5b1c6e22f485b899f23222ad455d91c5156e2b1c5598ac10c3a3ca24cfc8bd18b638dc00b917f23222aec55b8ac70c3a267c5eb9206a323316c45e87b1231b42dc71b8af715e62b2c5818adf075630628bfc6910e4a454635786b1229a44aa63dc2bf1a6a3f7c2a2854318f62ef245ec7b111793fa663088371fd122f662d8017117a32ec41b8afd08e21a4469a85450a8626245dcc1c9177922f657b8acb104a2ad400b8a2b17720d0445e86911dea375e0e78fdf1df62ef43d487311bad44ae70990d381ce1c425dccab514562bcc56f845b08e22bf45dc8837068e1f1262dc01721a61ec462d4dff9bfe176a62dcc5b0b5e26ca62dd0b716062bcc57b8ab515960eac636899b1a5e18748528a2b14ce0ca415f8ce503163e4c62d8662a1a7434c895512186823b1a869d0d3002e4484479c329057e3b1c4798f9319ca3d4489ac6911a69320e704866897ef2fdc3d28c830a6e14146bf8802a243434c3d890f89aef167400b91131ea23e4c3d382c51aee015c02a814f0e8a44842eb4f518bb6178464384e10c1e3d443a2815905ca1e9c1629121a2421aba889c06f2102200c0b9835b0bb6178464384e10e8a132c887c6930d5d06960b681a4a1f32bf46158a2b21d70d1c7634a2ba3462a745658a67062228aa871c6911f5e0fa2869c017176e318441b87670eca16bc3ff90d3120e0f8486650d3906e005c65d88370ffe0e8c00b87c5061a1ec451550cd906e1ffc00b87c5176e1d943b388bd191607cc86987a50f5215142a1806703922efc86681bca1a705cc1ad85db0bc2138426586930f560b4c3594a2b95ee2bcc5658a9d14ce28ac63a872aa19f14f42cf856d196220e45264e2b90a216b47154cbb86521f12395c3111975085642685310d1a1a140aa8e9f033e01bc03682150f461e843958774a17b02f40ef8f10a14f3bd457c4dff8bc2321c2708f511bfe183a6eac53d0b46371c0b981771baa1782841c5a301c615b2518ca3115693e4e82c82e505ce43e490a499fa16e267a672c2bf0a8a150c7c98d9319c94166047814b015d3b1654a8e2914f528c65808b0323462a0c5338acb241e31d45184eb796022c0c5418af314ce3adc5654199a15e465200bc0171d8a066482bc82f03e13e1e71b8adf15062bcc2e28a6708b63e1a821c45b0a423e1e01d8f0c9ed72c8c4168ad2842f00442a282170bc13b1600b81991d8a210c2fd8cd503d21f6c3968c31029a054c46785dd09fe1a2a762c199002e1b8c1b18a710f7607c21e6cd4f08b618746b483ab15a10d8e37188530dba19b437290cb0d8e0a341568ec508fe09ac62e8a8b16462b4c720829d06c509ae085866d226a09ac4cb91ef1af2434a156c72d13d5058e0f881630fae346a146c6e521960ca415f8d890a8a150c88582bf039223cc81d832d015a30c20d0cb890c0217fc199828d181e0ab48758423079a068277cc5af1c453bc65818af710322b2a777cafb16163a0c5924e95861e33e26edc84111262e245ef4d898dca0ca40e18d348333066469cd1e71669337e1d18ff298d319c45cc8f8698572b2c4118f6a8d1321442d6819d068a1a240378fda87970f2c15b4a2190d615424b3c53d0bb6175c75390fa850f0a1c0fa472996861d3c5a5426b997a09ac338466b929e37ba2cec695144108ee3ff87fb1afe29520fec10b0e922cfa0e1c69f0d360cb20dcc2bf00da0f340f78eee8333005c77c86c721961b8c372859d03722b145a18b0115de2a4c0cc8c69167a2c4489687490af2116c4a4894b197a223c6c189650ab602c411d8aad050a077c6b6883b0676070c6428a770ffe1fec2d683a300a6142c59582f10a423c340fe87830e2a19ac3d2869f0bc2438c43d466b8a161ad40e4866b220e17843d5814f1aed08ee19482bf185627240e48fb704763f0a0ccc6e515261b8c57790cb0d8e410c3488adb053a0be455681df16ee0c3c4658d65186a080410381bf00761ad453b87151e2a330c0cc42f98dca0ca469c41b98b3a005c37190cb1df2259c0dc8c690e52083c41c87fb14aa4204282850b1afe0be48f5833b1e76413402d8cdf1a36074433f8ddb0d6931a600b8a710f7604da394c0170dc63be46c4447195f61ca456f41b992ce167400b86e50dc6432c34881b90cae083c41c87fb0ed61da423888b118d20f8c37f83e90d6a) (q (ReplayFast.packedGroup 6 0x2be45918ad316122cc48e0902b165e2a946bc8577132e26544cd8c07115234bc74185571f2e3e5406180c118d241242ed811506aa0d5c1bb822904560006440847908ba0002135c3cd06823b1c00b80970476040432b8805108a210c1e6802506822d8461481cf21a609aa614cbbd0bae453435986b70f4e1d047e14bbd8f4a150c5de4473868227447638ade804b0d045898b37167e2cb485d8b450e9211cc4b289e5039e448457886cb08b614840128d9d1e19279659b847f0d9a2a52239c341197a21847638af0879b2d841e6853d0bb6175c6d58473012a097469a44738ada32cc2b943cd96c2025c32b88430202005c1e68329057e33943e485db0bae34d482c8bef223e0b940e786a51e0e11cc7df43cd812e195c421810104760f346b18ac6879b08ec5b080970cae210c422880502021e3c4f290f5132e2674603887314460f345668b0714d230a481c8375150a073c19f8dd4879b08ec08080970cae210c40288450f1e279487a8997180e288c4648bf5133a21cc8528b61002e0f34421884515322a8c52f90390c3a29ec71391b6879b301c4648843108a20147d78a6f079a3c5a7d7c72b017a3a0c5684f17908a298c5328b7714ba389e0e7833f1baa37463ea8dd11e0d375617182eb0f5241642ed4a23a14a2c345398f171c4d27968528b13160627945118a7915ba2cb45a28aaf052b062c3958311119a2324450888f1a5e239c4ed8cf107f60ffc2a680a50c3e0ddc14a8c829b5714f484189669ac7429455d8ab71582298454b8abf0c3a36b44d24c29959a2c1c54f8a69062228b25facaf31596299c3958a9c96c3025c32b801717121f5c3e98b61068207445fa86b097ef03ec4e44b618cae025c3e987d7171217fc4218101002e074435886b70f4a1e9c34990d505c60ba422780430f7e41642f08bef0fb21a3e28384a88caf07c404b440f968a2cc4085868e8477025c00b882f0f8a0404727833b065208ea080cddb012f005c207853d012e32c42cf90cf185211443e187c90ada2014426830d01620ca419f81010d22195c6d187aa8203215c08581011af2265c4648e2923bd040655e8ab115822a5c53e83b103be1b346b1409782020cec04b46ff95ee202c58140978202103c29e801706523f045b087bf0ada15ac04b885917ee29c407f8e6f1b4611a42aa87d8812f04045b087bf100a3f04194840f002e20dc04b86ff158a2b6c5a5918119ee433237fc10116c220dc19f834106521bfa04bc53d1f5e025a518ca3115ed2d86080833f0652103c00b87c30b462d847688dab1baa40cc59a90d3222d40ce5b08ed102020cfc19487b1214d37560808329081e14f48194dab8ff604dc3ff8b6f0ed637525b0c40f002e1f0c2d18101067e0ca48bf81b1216e2d8459a8c7395de445c3698a9296c3005c0808329081e1f0c0d8833f06821bfe18691e7082b41bc3d88a3083631fec3ff88ab0ece375204bc53d0ada1a4439287ab0d62025c0d881668203103c29e80170f9234243e285a7007e201463486ff16c2213c81a912302022cd45a18aef167a1b2c87b82bf082a4144639804d0aca00cc0e8825d21c61abc6d5843ea1ef35dc88b4101a3ce40d4080906f8f622bda81ac40f002e1f145b0884f0dfe342429e913520673ebc4b38c632069040637f840f002e1f145b0884f18d21f242d38d09007e15d429e91230216040415f84151392434c02685650066097481987b120dd438e8a6844b209a016c172814b02b21772837ca6715be2bec54185c50e2e349c4b289631b0a253c8378e66882b073c1c38415044504063e2884f0f92169c684803f1aee0404869d0d30da61b2c54750d395d61b345404d7798d2073c111821f055207d25b0c6ff081e005c3e288050f92169c684803f0a7a21648bf8d77158a2b6c5a58e651a8e265c46490cd057e2d82866cb351bae3f165568b77152535de00b840f1a121bfc3e2885922fe20143e485a7007e32263d888c291db2a8c5bb8a8891872ad457c8af71596299c5818afb06b20dec1d58d47031623b44ce831b10e62a0c1fe81cf11851bfe20780170f92169c3e2853d107620dc6bb8691226a438c7d787ab191241fc5f9446d88da2fca207c0170dfe103c7a8c85117d13aa627186ae9aaf2be45798b0314ce2a745ca8adf150610cc22d8ea8881f005c37f833b18d2114c20790c11aae2cd45808b2b16222d0c5a590af0e5215dc3f38d4f132e2bbc603806301623f145568beb057e3d4461b4fc596022cac2bb8cf11d8e29da6abc0170dfe103c3d88c1b8676114c8608c6915f22bdc5798b0315fa18743a787e7132e301c4e88adf1aae477c5f582bf00c242942ac80b118363d464e48dd9880e073c1c34d579d8e2bcc8528dd898d307247e249d18e9e1b2c87b440f802e2f5437f4221881e088245ecb09161a2a143668c688dff005c45e8d57158a2cd45888adb0dfe2d2c7a88729212a351c4cb88c91f2627445564f938e562ddc53b8a930b5a300a7a8cadb16222cd442688f319763504577803f155a29dc6eb83f31525267e2d6899e9aaf22f400b8d5713a30ca415f8cbb13a233943e48f930cfa176a6abc8bd0dfe3d4484a87b12246355c57c8ef51feb16a462f4f51802e21344798cbb1a8200fc6eb91391bff32ec01f8dd70f622be41248af29baf073c19f8fc50446087c15581f49a83) (ReplayFast.packedGroup 6 0x20bc81541d9956e2ad455d8577156228bc4db80250c222a5c0538ac1105a0764563874f07621fbc4cb8c07197a3a0c67892070aae2984231846119962e7453e86cd0d7d07660538ac1152e2ac455b80250c22076482b91c483b32aec4168ab50aee0a9c692912114c1029e55a8ddb205500f60128611014e076401e89e90cda34dc1b182fd16262b345868329201230dc75d874f03a605e46298997197a1afc36386cb0d9a32ec6348ae1150a216488288c285fb009401e89e91a6e07642398329201230dc0f7800f05fa285407d8c450f920a3442c447383b200f401289e91a6e11cc3368611066601f48048c3703a602c40bc8c53220a30ac5968ad11d76265c6038de70aea1562615c0b10cda18442bb8559123e301c5cb89971ce61ec45a588c315e21b2c61d48c382f227a462985090532332c8f9807f0bbd11ce3368ad7164e2d1461b83ab18da02c44cb8c071d050d8e05381d9007a19b4012861108e60d8c5898acd153e391c4cb88c916ee0ae45424363814e00f40ec80250c22230c1b18b2d15a22a8c5938a89080a3a521b1c8c3004a029c0ec803d08e61e3c33686110aee0d8c11d8c2b13ca391c2bf8c15132e266c4ce88c9180e32f469788730206405c74185571c3e00742308d91224231ea6c8ca7f05962a6263dca05139a43c2615cb45224e33dc72348c3814e076401e847305730cfc01289e906c6073c63481f504363d2c15c82e304ca1e9c77d447383b200f4012861110b211cc73d88c297bb1b8c3e5403da0ae00f24e2c0b700590a6619f8db681e733c467a872a807b0094323864503b2184401e87b116222cac5288b430aee0ca41ef8eaf20b6402461b90ff1526074c05886cd0ab2247c5cb8b7b226a2cf201eced10f622c445958a57143e2b6c5288b43155a15dc1368249152603cc8ca8aef123e248c603845b0a421b2c4808d83126e34ec24286670e561d4401e81851b2103ce5958b110aee2d0c3768c5f0b5e03cc53b42498d9a0a745bb830f119623344648c35172e223c4738bdd05320ebc6c841d9804a09246ed89e91a6e42dc4e28c3701621ec45888b2b169645f40ec8062938b42dc30884731186332c3d88b4b15b62ab45498d4919ee2dda461c78f216e1ec45888b2b169615fc5774473a14a1ec45888b4b15b62ab46a58a768493376c12486dd1fd1092601286450c8e092441b8c8b0c223d7c85287b116222b6c5498aad14ee3c845bb424984920a166298065179109261ef900483ff0a1458840a7804a1844565824913d23bc45818ebb132e029c6ed8afd13a22b7c69b836303fe0ca415f8061201230dc63481ef039e3f720ffc8c908e62fd20b7c1d32011029e5658b03004a18447788ebb132e2c04053885915fa274456f86e3197611cc51540a79de22bdc01286dd03fe1a448bf872504d61abc3588efb0ca2113422481c903a23adc0bc816f00ce016c1a085af014e04320ffc6dd16023bc457b89c506521f248c68ec71d6e230c0e7849b03fe24ea4e2cb0115962c0c3088ef11d76265c4648a2b153a2ddc5418ccb2319092612490571601251614487fc8493009432386451f36184412489450d22271457e8af3185643e437281cf1c6e2b7c2e291b30d66116c365891f08823a4a4a2cafd15960dec77e8af708e22bec7ac90f90e920f7c82d9009150616240e986cd128a239a4e2c329226a0be463d8ec719c909265798837200a322c1ef8a2b1ebe0922393c72713893c3e33c8fda9abf1d3c6af47a185563c3a39ec7a10e7a1e6a815c7b1158929661e88a589f3700240068f9a8cd712b43355005906e1d9c3fe4ccb8b5e01043768e110ca205e40b78cca9f970024006800b12593ebe1a38c809f37002c4c44f978e922bea7afc6e90b5e31827acc06121f13c3e375879a9dfb2b2c4128af69cdb1f9487a41a18bf606825d2c2bf17490966392825899cb14f4672404d801e01320e1c69d038501e63218e6c803301e400c4d73904e417263ec6df1e1d303e40a8efc85971b3488441fd8eee07f2068c2cb01a12f7e1658d729127211c4498d5917bd26b642589ad18fa303a4e6c2f30186030484942939db60a4a14cc299139933be03790dc8037208c00d4c198fca47ba405c13519dd068642281a08aff15fc60c470790161c1a12cc69104b13ca61878fca99a3162c7944c1588c63052026c2cb00990a861918cd080f701ec15048a3857e228a2e8c2c10ba106268829118803300640c44f179d8e423277ec5771f2d39fe1608efc9c4f0f148ff42bd80b20af2403c17b100d37562a191c68bd3202c2f44ca98bca32a2520c34b1481368e3d48da29b5715e464a4d9d8ed6478a41fc63d107d23063d288c090ab1e9442a4d638afe40123c7c34b0f1d32ce31690ce984318c47ac4b618646308231ac6370c692206161903a8acf159c7cd475b885e3d7a025c269009507865bf887d16ca078442f47538e5a39fa32bc61f030a198a0f0c75303c21afa2c0c75b03ca1afa23cc61d1b511176418920109f90f361d184fc84d71c942c040978d221cb48a84025802e025c012823b8d221cb40f386b0804b005c1e6802502030d047604025879a2d8404b8017004a0cd43e485af057e31a461481cf1392031c019825d0a8634d2012c23b079a2d8404b8657108621144028101002e0d04012810b04d62af44e98a111492)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x216487482ee9a6f0b040f8838d145e348469b8d390fa617fc3008b89215a374c7e48545026a33cc3de8c49045e354e85f86b69a730e346988c310e821d0c0978ced189239fc11c83eb02f601bc4674d379a420e341608329051a31a417190ad186204bc73f4d218d221cb485686b500461ac21b7c5cf06dd336e3658f8c999738dc03090a498fb3b243344c7ba16e376c3364c71858e0c0a621caad00c22bba61dcb4b215e3a3a615caf100c22aba60dc4610d792fd622d8c7097bb031c12e41dd83ba2d925e5c6dd00a523a63c088e908012d6e58087150e2e2bec34887131bbe230c4698f9a945f20bc50ace8503d307a481449e9a04620dc45588c31f36191c3ff49d1978621cc1ff45f58bea26c60c38662928f0b1c66d49458e92148443086cb1a3923f61ee88d28e271c4c16781351f05234e099840b118b01b43238bf10263131c09847138ed608f46ce8697098e1c4a1b3c3670e1d230e1ed9102910f0b1c1828bcb0615219634b8ff0903b131c11f80668df316a45ee46cf8af22baa298c33b10a23b9415f906b060619d44d891ca83ff07fc55a8363205511f61878c5883ff0d8c0ff8d3886c7210c0f841ff86c60094318861103fe42547398997180e32f423e8329016e14c43478dab05711a3e3d88aee8cd74534765453195e62bf46af8ade88fb07fc012861106c618c484a8e73132e232423e85310571171e3728efa8a6342547398997180e23246d587b123be2b6c57786e31f2511f65808bf51dea16b465341ff804a18bc42686dd1a8232ec2398dff007e375c0ff4473909a16a429887cb1f823f521b1c0250c62448a05bc5a919310006000836316922c3c5998aff15862d3405b8473182a46d408b8b29213e310c1cb823b16822cec7eb8d4f132e2bb44648c07197a3a0c058847d057e0c8c1718c69039e272223ecb330aae118452989dd15560ee467882cb173a0bc453a8a91061a01046bb447396922ca440e881518862d021b1c0b700020a52153c1cf0dce1acc6348fdf08923d3214ad161213d02de0008ac3016e2c3c56c8b49022e46d45998aff169a47e460a83ab23b23aec4cb88c9180e155c2308249057e11445948e830162266c69787b1168e07c442d8737052a0a9c34a82ff169a2ca453a85b50086062c43242a78e6e1ac463e847c852b07c48f981cf1ba21f82124c3ab15fe2ccc52989dd155647d479589cd152229d4186804103af073c63482a6823f1cb40f3823b0177432c35a40b780022b645a68b2915862ccc50d8a5313ba2c3c57f85b903ae2d1c2998b4103e2092414a8a9106c6184447f87f70fe609b4239832714ea02dc59d86910e5a076490940b78d9a1d2408f8d3b017602dc231846116ca220c469822b1d9e3b7c26a4473857e286c52989dd1d5e0c1487f80b1226a047c59d436380022bfc5a681d7168e14cc5a08b3315b2092414a8a910d9a2ca4587801704762cec3a48363064e29d4021847320862bb2239c3270b6a2cec15f8ad9165214cc5a0882d166611cc2e382db0fc21a8c35685010f55171e3a486cd03e237443f082e90e2a416467185dd0cd6258a239c2bf03e214cc2ff860117121f5c0e88b5b16be0ba43d2808f042e178437c8bef0d1d0d8e15f8c6913920d8c063825d1fe2257a1b1d02719ca01fc0e883319712176a08fc749053a1b344168d3b0ab2118448f8c071aca2e5c49b8ce30f0e18e47678f9509b61c6c43e8e0910be06141d4811f110d0a560f881cf064a47cc1c38f070faa0a5447f82fd8fee416a14ac0170d6e1134614424996522d044168b0f15862ccc50d8a5315560a5436380172196184447f80f304da29d41248a910dce0cf4576853902c6083459d872d0d9d0a565618aab074a20b45878a1b13ba08ec59d833115220bf414a8a7486632ccc3668d5285fb20b459981f7039e0cf463482a700822bb4365820c854f088c10f827b03e9076e0c583110e5623144ed41d98b8e2e243e9833083af000485a40538d223ad2000c0530001018e66f87ea80a7014c57c8853014d014e42981db10a6014c4d190c1004a184415381d716562d2c5a187290fce265c6038cbd00c602c461b8bc903a61afc36681d91bb22a4a0ebc7b110a6075c60d42a790a6014c4d190c1004a18441538b1116022cac4f08a5716962d0c3948aad230615dc3f3857f182a265c5778c07197a018c67885570186030453b846116d2332c35f86cd15250a9e850805313461ec442990c115ee2c0c57e8a9d183623f4371899713a22b7a0edd02b1569014e42980250c22191432389a3054e0cec22987f903b6014c15cc7b11621014e36385751076320437187b100a62ab4549919515de1ff40ef891f08b6251a153c83b06760f3c80489452395076e41d87f906763e6c5808afd07a21ff43b5827f08e2108420d85af20bd076665d81d78d8e1b8c874803d9a4242e2000c0250c2200f45088b2315f2274c5248b09157a2b4c2bb81d916623dac15389e9166e34dc3d883ab1d762cd44cb899b133a23246038d2f10e63a0c2ab8c0f1f2a02c461b8aa50186030415c8a8b061e075c79882f106ee076c00042a795f21ec482b8b3483b32be46ed80a78f622cd201ec0250c2200f455b8ab515762ac40ec80a7158220b415389e9158e34dc3a78c37016238d474142a7956a00943228647120e0f7c80482890ffa) (ReplayFast.packedGroup 6 0x12de01e833b0f6a0004160838105ca37a40e881c91b36214c86087390ba2416425b8af915ee2bf457d8a8308e22c0c36680610c3a10cc43644b7807a214c3da80011b3637a40e481d106760b041c082e50e72174409a90590f62430459a8b01165627845a590af14ae2d0c59e8a9312e215dc6a78c15096e1b342128c43173a21b239cc38105820e143e6805b0eda0f1c1e281590e72201e52887958f623e6a39cc4c5220a177a25bc91d1b510e161c284b68d1f04bc78a44b78d221cbc25f84b7220a3b2a306c3451d8d0e16397860c85731a441e182c7065e219470c8c47060600cc6da8ca3070a3c52135d0a1162100f601e8af304d60ae224ac1cf21a909ae3da8d370001096641b8c8a843f275459b40dd867e1bb413040a79c32219401a8f6c807b1ed400082c11a6e00f405386dd13d2408c41b8fe91156037410f86930d2a09ac004825884d7191c5f842598d2a1a4c73a421f85821eac6e58543035a357c02d84cb0392002c8b3812f0c8e17720d6c7391b2d037641b86dd18c221945e5875f092a0962053c03d0f6a000469b8ed104d606b405387a50d261a5406e821f0dc61b9423882f9143a3b4417c86950f4a0b0443d82e301520e243ca861122a903760d687b5000200f41358d371da2073c06e8af915962bf457d8a9d16b62a0c3a48940843f1a5434987a50f6a000469b8ed1043e1a3c4038a1d86822efc02c8c871fc62e4428484ca900f1a5434987a50f6a0004160887b05c63f243e480a9071216cc3ca844d1bea1adc2748fbe8d1f04d416090d5067e32041c487950c8a191c3fb800906e609e4140821a843f1a543498031006a0be419f821e81bb029c34a87a5035a1ed4000803d04d634dc76881cf05f2037473d42f98d2a1a4c7d08015126225c4490898305f2249206ec57703a21ed400082c1026a1e542e886110c8e0b8404f80b101ba1564890891f172e1ec489640a7835a1ed4000803d04d634dc76882c11bbe1eac2a2832d039213b437190cb1f6e1c5405384708cbf015c32f40a79da239ec05387b116862bbc4a28b3c89db1ac435984ed0a06197e02a8744865b15142a1801512623ed44b889212282260c17cc7490e2e25020d6c7b5000200f413582c106520f642218c37035a1a4c34a825d234a04d415e8f7906e506b63da8001007a0f6461b80b10652110c0e98ccb04d634dc76882c11bbe1bf470c81990a8633946c981ad18d2018432286c72196323c19687470e2a0be432f847195f22bf42388b0085f32c8c17c8ad08cbf029c17c8ad715aa251456442f98d7e252465e888f12ca156c864845b19c62a02135cd3705821a443898ddf04d607cc17c852d8d220b040e4907285f30b046db426b8d220ca417c8c69033100f63da80011a6e0b0463d826b007a1b7450e865f214a14b434787a50d261a546fb8135177e3c0439d81d1190e0e24403917b1a5137de34a86931f4224f4493897112de260c30e89890be634925dfc2c10f2a04d46fb85d105ba027a347c2c11b961a3c00981c9177e015c8b3838b025e33b4445823907d601bc26590ec8d1f372c3478d5e9b9701540e88bbe9abf3e7c02d812f0ba114b632f826b007a1b743da80011a6e31a46ec80590d1e1e9434987c90b66357c226852d039e3efc6fa8795006d1a3e39c86af0d1e372a6ecc2c11f3e3f2417281d120b21742347c7391bb1197e135803d143a1b743da8001068237fc63487390d1e2be457b8acb16062bec54e865f132e32f46e586b7039e44842198adf08b631e26e5c4df089613ac6e5468f8f6a000469b868f0f622d2a347c03d0f6a000436e834104d6287469b8c7b05821f2489085751ce61a3c73dc7b116551a3e30e8e85014e18743478ad514fe39ec564468f876215fc3474e85954e2a9453d8a9b1cf71d5c3698d3c9ce71b740e78dd7020e40726ecc6af09be112c2758fe31ce9287636e87b500020b041948c690f9206643d28693143a16cc6af81cf03a21a9402189c900fe09742e887951f3e37d429684a49abf3f245eec739089a24ea50ec6dd065231a40cc86930f4a0b0450e81cf17ba272250ecdff0e721b741948c69223a24ec05484eb143a453a0ccc3290582377c37e8e191392150c019403d84d631ec3da80011a6e216401e8d5f1bb23bac4ea819915ee2b2c57e8afb15062c0430e87170d9a379614e8db093ab2b745a58b45167e2abc54a8de503fa250636682cb1282338a0ccc8591abe37640cc8ad115460ec450289d49bb30cfc6e641998c3a30644cb8c071abe06626e6ce870f89066630e90a523be06646788dd914c5357e42c83411c3a42e43d88af908e22bf201eccbb0d8e1b8c01e426b98f61ed40008d3705821a446af8e730dba09ac5e587250ec61ac40e481d11cf627b47cf805b22360fac6e680670a8a02ac4054e7b889a12fc22584eb1fc6260c4b78981127a24b449283b10afd39ce3da8001058234dc6bb8db693ab2cb42028a6d13aa39b26ffc341187512de348872f097e384c765910122da12dc2f081352079377e372833f1fbd37662bb861d1a4a1ec453b4c3b85823e7c7e482e503a202b402d41998aee216474e85f315b61ca48578c3b132e301c7a081991cf629da6dbc55510ca44ca6bbc6910582072411f8f910e621cbc6764d5f8d220ca489a8e1910ca33946af86dd0e4a31a477d910a9abf)) (q (ReplayFast.packedGroup 6 0x18fc39c82bf06521b7463487c90ac6272239cc6eb1b6e300a146c6eb1bf1095e0b182570dd200f42d1853d0f920a3416087390f55215e1608dd3025e17ca39cc3410582168c29e86910b3a1a4c20c91110c7e190c09a80090be63e7c16d8bdc81071a5404145f39f8e0dc2146c03d04ae168c0b186e9184d095e0b188572246058c42b828d0e7200f412b81b30a7a0b043d590b70be519ae3d1879904fe0ad22f9c9d50d261a5442a86110cd6265c4cd8cbd1a5e17cc5698a99159229fc36989e88be726dc4e585f315f22bec54188ab1539272e5918a890da630f22f9c40f0be6272c331818b1e1229bc4558a5e90ab1a54349803d1b9600dc42a49b7925a26dc3088dca93ab2cd456d8a9315de399459e8aad0da633fc1d890d8851b00f41468162939729ec72a8a5c936f2b947ec8a9b14ca103c72a4739807a058c2d38341203106ce29e82c10f561ce4194804d204e06cc3498034928f1a4c34a898891571b4c72248579082125c7d6860118fd1d8e6fd80d71b491d5629e90fb0bc10b361668eb880f30ccc5f3807906662f9c4a34257807a352412b466ba3ae31743f544198a7a15ac2b689d508d23392207c40f15be163c532440f8b16166453342ad8a7a15ac2b68ea713950a3629e869117961c948a687631fda17842ef920318c5095e0b18ddb007a095c3758df9007e375a12bc53d058e0ccc8038be70d261a5401a813501a61dbc04f83d7115634a431f8f1a82c726dc14684190cda103c4db816300860a3401e8419004a190c31f86110cda1d544cb8999133626744648cbd1aca34bc43985391a060ab42d18d090dc60c343e188590476095c6f99017241e364429b8451188631e43668a5d080a16c62c7818b0cce1df41ff45378952129c272853684af1d3c55a890715762ac41368256855b0a3420c866d004a18443aa8997119226dc0818c57007a058c4cc8d65133a21cc65e8d030e9e215c186866b13ee432c1568a310b621c544f58a348cd710644db81630cda0094308828d0eaa26744398d0310ae0c343a789971192040c62b803d1332359431f853d0ac21efc0f88a310b621c543358a358f624742335cc57144a1a443358a348b6316c43bf85211a322caa4fbc74f0206315c336853d0f86216411d91491f9a405c66d8cc91b220a7422889f69a072c8c56991c1151640e4537485782c600f420c828d136e19b401286110eaa265c46489991aca43f40818c57133634bc65e853d0e9e215c86582ad10b21f1c2b08a351dfe474251ac691116227ac3d5913f0e2a0b142d8892116ee260a156d0cb0e9e040c62b866d0a7a07c415687bb22923f3480b8cdb1992364414e8451140a27de6818ec490af315c33687c90f8a15d442c823b13ee45246c885210cce3e3c0c58a5c8a7344bc560416382c628d401e4163936e0a3420c866d02c6103e42b8b4513ca0f96348811e82c70a3420c89b70cda00943088755132e232408189991aca32f462b80450a7200f42d383e50c8614f45f0834110b21f24865859d055a058c207860b02164524290877f0f0e1c5414787e10bb20e7c1ce84f103463d2408991a5022126de01e89b71a93168c62f47ef85e638a48df47558eaa35248cf87ee9bf30d1c76049b7851a26dc6fbc03f164937965658a6706222a72592c6e5067e075a4fbcb2515a926de01e85a70beb0d1c6f3428d9bca1064012803d051a169c2b182bf0652422a146c28d2131095e4db89f714fa2984366829d19c640e40c5858f0bea1e1c12b83b387663822146c03d08320094321863f051a158c69bcd3717910a36194828d0f9137d65598f8f14f9379601e8419004a190c31f8ff91b6f158c6068d3780ea30da65ac06504c125be01e853d22691066336803d0a7a250469b8cb50aea169c2d1912312de36dc160859d0f560be46e586111c8e265c4cc899b197a35946978c572252428c4f491492246315c89490a3083237e46e6818b15f22bec2e28b5a9b9b106489485f31439372e01e853d2412259a6dbcd3710b236d619f8c8092df0b1c01e8cb50b46169c2ba8d3710b2250429e90070d261a544b780d31aaa0ca44e44d5586663202672c0e3195f178465785da996b32d44a08d3710b219b401e853d0f861f1c36386e30dca0c348918ce50c2230644cb8999133a32f46b288732252452485189e907620b042ce8be10f5637e4349869f210a062c8d28f1299cb00f43e186e30a7a15ac2b68ea70bc22f840714cb59a6e4262651c3a317a12c965928f091c86199a63dc3b11885251e31f86430ac601944a34c778e2a1f5465a40798c7e190c005807897cf0b1c1ea8be6988743646644bf18c022e246318c31039a1ada4b7c66d126225bc00a893d13062494035806900ce249c4968dc7031614843088b5b8cce32346d44a1d99fa3dc457349e995a629fc86b8ad493c32a9c54c8aa91bca29ea4eac53d0ad615b421a89cb81c617824a0c03d0a7a355248ec53d0ad63a9c2eb48ab859e034c1ea83d700ca0c1a3e6c0cf13951ce61638e89019e0cd4724863f189a27222cdc59b092d12de3eb9029097e3f8a1b7c075060d00d60198035060d09ae2d3853d1d12033c803863f1bd615ba082c36f22e500f6082803d10a609aa1e4cc770fd1041601e89a3007a0cec3da800105820e041728de903a2366c25b883b0ff20f247ae81051b99) (q (ReplayFast.packedGroup 6 0x1e45c8803307460f1c1e183c50d1201fc8a1822080ff2e4404185d719564572019cb91007a01f44288c2f18ae04943058079006601fc04185d71a5a12b43498fa1126225c400a8925127a24843a487171c8a3b7c37a407f807a2e44022868901b6065462b87a9044201fc82c833b110108862a190491f6a262449689931242249c22d8579217900ce5c882c7065e06840198c71188e150c03381b5211d049601e807d044208cc26283850572214461780450d1204943d48d9507460f1c1e290611f463f2c042895907ce3e62119ced717221a4481e868f0bb908861c286910bfa3a7c78a823722ca45cc2e782a283eb00f40e3c5f90bfa3a7c0d8c1d10a0505f61c289ec80fb00f403c909502fa06c401e807d1d3e05f403c9095179a173404181a103e901f601e807902fa42540d8822102fa182c03e803d00f200cc3d487a51bbe448c84a89d523ca42548ef83b123c101fe2ee8f0106e6453411c81af00163edc25c87448067150c23787a9172200f4166812f0baa00cc03f82350a4a016c2278233038e0dac1348fb680ff1ea48c78e99066a01fa019c543220a00ca166c7a9172200f42ee8f0106e6477411c81af036a002c4438bbd18e213fc06c80fd1e6508865c8817d007a01e484a808304421bf40d0869305430e8c130c931125a00544928993127a116c3658c42844305f40418b91007a01e484a81f583ea1a4c69641f5926224b400a89251326260c49e898108b61b2c63d41a181060b1c37e869304ba41f20bec03d00f21a440be85fd1d3e3c542e59173046e459404184c50b9e131c8e48bcd00d21dca0bec691007a2e4476b812502fa04bc2ea8f15207905f601e8125070a3b5c5c8869100fa177426280a713da0fac6bb90fe814f1ea40be8c4d014d05f6205803380663a62092ced717221a447b485db2096020c2aa83690e623f9206ac10b0cb501f601e807900fa425409280d5034206c40998bcd01b605f433f8eb30bb613648a684bb0f52138c0338373035e3eda0d0c1311aee019c2a282cf0aa906460988133179a102c033413180da01bc09840d5807a01e403e8125212a03540d0819103630e8c8f0419180f201f40998bcd05f2036c0be81911a5a1ea42a183731e02019c74f805b035e3acc2718dc4834304cc03786e50f86064c34185f91d3e34ac0e680db177a05f42f0835b09961a4c359419382663acc2ed84d9229a1e9475440d580de01b43b98133070a03540c8816d1e2a476c02d4125807a01e484a85ad032603542fa8045024a0d0478f4125807a16b42fa8193026601e45e6817d05f234b43d48f011d3e46b434384dd09b10356037806d0ee604cc34883850a6a1a1c2fe8e9f1e2a08dc8b291c880fb04cc16383d706e63c045e68e9f1e8a019c0da900880f3210c2fd8cd5092e013c1c8902909d22ea434586851d6616b40cf403d807a14f403c8641004a01f42d190710ada11a42338a4d105e20dc06a8c5307b62f3404182b280fb00f403c8641004a3c9403e88371e9e06c43e140d580de2e4c1ee88d3210101f601e80790c82009429e8a2f01063b4403e80d5034207d409288c51b8d07d601e80790c82009451788550599049629e8555024a0d9461941a1945e19041ed8713179a0be416640d5807a01e4320802500fa14f40418a2f0dca37e4156803f01aa068403881f504c21efc8bc850b0a1e1d520d0c6410a7a371c1ed8da10ffe291c13f8fe081ab020c03788c5222501f629e8083145e19041ec86fd179a2304349803680f3058c01e81a102c6268c03c80d5007a0094308816310a6088403e84148443058c01e8079004a190c31f853d065e088402682a10d2634d2110c32f1bce30bc37285a70ac600fc19591cb00ca088206ac03d02c603540d0c33b1a11035603c803d115600f429e86910f5625bc0b18079004a190c31f80d5067628941628343219627ac78a86a9072a0bac0ac918b098e01a41f681a0868700f40b18079004a363429e86910f560d0c1628a25067618fc3e4856106de01a426388b11d96112c356904d05d63ab48c5436f8c8618fc403434386763b04865915b13d503560b1803d00fb0d0c6f385a71bed01e601e80d50c8618fc03e807902c6168c29e8d090106183437187630f860b3c09a8009082617ca06ac03d00fa168c4a0807902c6183420c407d82c601e403e80d512820dbc30889a3082b430462b91231fae265c4cc899b197a359469791492252428c6e6841e86df035401e807912ce321c4a081630a7a020c1668693056604d45e685e1078a1384121838319e50b3629e8d2c856700dc0198572851b168c29e856b0ada11a423382cd0a7a059c8d28cc1078a202a0d0c773001a27e488887bb08350356429816280fb366c0b14079807a06cc01e8163065e311c06a83c30ede31c41638e490a7a01e45f3807d00ca277c260846b0bc2175c09781a10c1e139c27584ef0a2622c4305884f05661bac3d14257819e0cd41b78e4882c7095c012861102c600f46ed8739051a1b744558101082a2c8c5698b37151629bc55e87071669105685b89cb061a10545a589b719ee373a4e5c0430dba42dc6848c8918e523b655d88ed15a126de5628fc515b522ae29e86dd0d221c948bf87ab0d62168c1698c98851b1ce40b1803d0dd6300c146833f0b4600fc0eb473982c600f412b80250c86) (ReplayFast.packedGroup 6 0x199a0d8caeb08ee06c21a2c5c515f90d0e3d485d3176643fa196caf315fa2b7c7968af8860b2c8c57b8ae51b562c1a164c3050bc107b61ef81ed05920c2a195c3df20f10c162838435195d0be6840817310050b761ed8ee6839b07347c542cd83160c444ed41838306382215ec3df061509e613c80e68573074435842ab91fa3a42151c7151df50a86063832706090a360c28bc284ff0cf47ef427b95da2c3c59d8b2916822514599426b969e1dfa07fc0ff099632bc02b8c6a84d30b046f0838904b60dc2130cf030a6d08f61648ba28473484448342358ffe47f420e42339a3a1962117c5830d9a2fd210fc83b17d1085622d8d6f03be3bb2107c8430f8507fe55b8ab5152e3d04530419183222b2a0e3c2f11551068e80d81a2838b2bdc2c48afc836715a42b0809f05ba1f220d8c557161905f60be8afc834332b4579419f8dea0c043f44199801a002c1594195953e2a8c30e89e082fb1d2c57d41499d022cb2082c5ff20522e243008b6d046e041201ec03d0f52242439984bf0fc20d842ee403d8f561e4c5d387350fc10096019803d107200942d48e70804b00cc01e8631004a083c1ee83d907b63c9441c87fb196605ac01f8b25032a142c282814901fa17e42fe8e9f0a8a06c20b5c341178103f62f0813506ca054c3d540a78dda0d1c5254079909a1bac4cf4033807a00cc316859f004a01e405388511cb63b94156828d0831029e01e80330c5a009429e859f0ada32c403c80a7212a0b043d5843901fa11a462f81b30f5615548b882f881fb00f43168025058214f4658859f123a3a9c2fc85fd1d3e17847cf81351ba6071401b40a78c5a14f42cf856d196221347d587c7014e0ab407e868d0a5237ac69640a78c5a14f46588fab1d4e1784426859f200e09ac6f5816b0a521a32019c03d0066029c0ff885102f9029e01e80a710a200cc0bec33b0df1029e01e80330b52029c42686e90f9611cc6a0862f0429029e0d0817d033e0664019803d014e08bc32f81c71f3e1d140d8825f19e5071e01e8033033206840be819f014e087c06a90950dc60e8c2d4852b089a128422881c6845f029c84a86e3058208bc3d2869505f2448405b8135177e0e240e885f31aa5087e84a821e838f042c8588997197a1ec457c84330d89067e01e8691070a067c3988e9f19da08f43808eb307d5067e8799165033e35341f58e9f0a8a2074759417d8342066401e8033014e42540be81c6845f1ac435781c903a211346af42218dee2ce20facad5151a07a63668ce2838f1b8c160803d224202dc0e3800f0a8a04d47808bbe838f00f405382c105f21eac19681c909d9035684a8b3516962d0c56d8a93155a2cf406a8ce70595068601e80330b521c0a0cfd0f322ca0fac74f86332095066601e8ff50065064e349869500d106465668a991e82298a0a9c6930d2a01aa092c2cf1849029e2fd80a681b7077c03ec74f079100ce01e803300fa268c0ff407d8066268c01e8033109a1b7403e80db0c5e18cc0928153032a06447c2827d050632443cd873b19d906460c8812f20b22eb415e805b0a5e2f6c64841918582222c1b98f9f04f232420a9c03d032600ca092c033007a01f442686dd133e37da06dc07d006600f47c4884d01b60494038852907d62f340c981c70d1605ac0cf85db02a636fa092c03d0066036c092807d1f1206440c98195033217e42fe8e9f1a5606c20ccc84d1722066442b81c903a206820e6cb91047208bc0d0cf4500d106667cf838b0a5e279a0cac08120c23f2c0428fa31f320fcc4ac41938dba21346a04191807a049436e884d133e00fc40382ab192206442fe812f119d064615586dd175a016c3d081cd148e0872092c84d17961c948a68d3f18c6113c29786850b5a052206dc6dd007a3e24426806f00da1f0c06d81930eea17f433d8bad0f31036e5e581310322453463190ec80fb00cc36e803d109a32ea019c03d006600940ff862f0c6614c401e81ff0676214401286330c5e18444298195007e43f4592807d21de1ec46ab407d8d2201f406d812504fa43cc211819b1e290496348841d0836066c13f82791e2a1c3206dc3ed0ee627e420d407d8d2241341c984bf0e5e39f2019c03d00fa2144019862f0c66036c09281951c4e18cc31786112262002400590611f9602147d18f99002a157449841959c560d140ce85ad1fb61b940224125807a01f4428838507060b046f4833b1b36389c0e8905505ca016c0a8842281b7214477283c3065e19d42108c7104f6472a03ec03d00fa00cc2fc85c90c6618bc0fa82c11f3e17cc004407f968a1b2c84e407d807a029c01986330c2201fc03e913d070a0b046bb89ed0aaa43fc1f5407d80fe00f40539095006618cc317807d01b606540928fe3197645346c441958a8615142b38dd5074631341304125858e1eac34980830249036e01e803301b601fc339832921fa409c3e4869f0331049615081a081b70ccc6aa86731bcd01f6348807c80ff00f401986330b5a17d4022807f17c20d0478740a7908607a43ef407f8b5a18cc3178e23066a19e408880c704ba314c37e83d51d5e43fa03ec03d006618cc31782c70dfa386443285d3014d00ce092803d00fa21446178045006617e403f83c30d120cec87e8dd880ff00f40198e9f0bfa17e403c8bcd036100ce01e807d10a230bc62b8045024a)))) (q (q (ReplayFast.packedGroup 6 0x4163b4822d0ff500f6099840b007a019c3828124807b041401e422d898a2eec88291070f261f4c11b870e842f03fc06182170ed2230c7cd81310266102c2cd8067172212dc3848104842f030c07f81d910061fec7cd84c51776441488385e10fa60d9a02ec05d213d03a61f09077001200d202fc0a9128d01768b080e901fe017400080c3191e117484083d900bd03a602e80e9018603fc3d781e283d713f43b841e395fa13f45d083e11f3503a61b287af01d10706054887a81d32d3402e80e916a6030c07f801703c607ac57d8acb03e2070440183a3042e0c3418e8a8323e6073c0e58c28842f07c43a48a0313861b243bb87b912f625cc4bf8d65172e22e443981ed16f60cb40e9821703962a0c14e89c10c72051470442178c3e06142ac83ff01620a746068a82838307c415f81c1171218042ff87d703a22e94174808f042d07ae3d78af683c71ddc3b8880307c2078a0e5c1cf1ba20e1a0e0c50b19de175a074c0ff00ba0f643bb80c3191e420402f40c18f5607ac2f0405f871a3f44624812f026a0af45af81b504b6090a02ec05d0002017c39f8b4080bf01740008aab15b203fc06187770182017c1868311061e29d454882c1071a445405482e3039607045c48cfa80bf030c07f805d00021ddc0608b0f16662aac56c8b3b16522d3402f889b12860b2c54882c1071a03a20f5c13502a504b63a481ed0b0238245b2877f0e322dfa02fc4f300022ccc56c8b0f16522d344a782c1071a017c48f8923172e22541658a9101d3073c02882e301420cf41668a7480bf0e341608b3315b22ca417e805f0d9a2a440e7805105c6028419e8a7520b202f41668c490ab622641d186b92385017e3a4834b15b2294c50d85b9025a232c6b28b9703da2dec2c08c1b01d2017c48588bf045a1352096c38d05821d2456c8a15025a2e341788a7503be2a440e7833d05c504b61608a53143616e41d183ad1fa2312463b80e9044a04d4698890b09aa2e2421282fa81831dc40ec8e9080bb01743d7853315f901768728b4d025a0d943d78777138628ec5018af715f22ad45658a9d16aa1d240f5805d0c360302096c12d06c907b614d871b0f0104b63bb8b5d071a0b045a68b510f7225ec4be8b9711421ebc1c682c115ee2be45658a9d16f610cc0e7812c83b30f74401402f9c121e1a015c02f0056156c50341cd87fe05143a68cc483271e1c3c286c70db21c543578aed0d6211340e88192826f062c532412d80a20b8c050833d059a299a07fc025213e030c07f83d1106a1ffa07fc137039a030c14a81d9161e14f4036807101fe48741ef876b148e005c5ef8c9d03da2fbc3ec843517e615ac06785b7094a416c02140ff83b204dc58780ff0ed63684348872d21e503fe09b81cd15862b6455583a501860a545a081d9161e14f4594806d00e22cec00b8b330e9209ac11880ff195e2fcc2b684510912169453a831120fe40040968c310d6e073c54886cd10dd09ae5998017167614f40388aed0d96148413580ff08d909ae3a4806d00e200443498c9d095a1f64357871504d637ba118c011066104de09b909e83db01c407f81ed00d104de1b480c3052a04dc00b823083272e242ec413780e201b4061836b026e0f7c90e8a4717be064c8a2413785624394061807106d20dac1b98137106a1ebc1b7438395762a8c1d28ad086df2be455a8acb23462d5454e831306de1ee21b9c53d0aea3154838856d08ce03fa1b7c97b12e62e5c5b88d1505e6114480a436b83b20d921b4c1cd213d0cc62338f1883b3076484f42fd8c3e3d9216ec31316ad07660ec8553039a1ebc000423180da01c43b586910e5a36e48cd82311aa214ec87f8330857b0afc18191bd061507660ec91611595076606181d9052b1d9c5cf41d9839a2ad4061801715ee076430d8af9140628ec4e18aff0aa62d345aa8afd04762bec14a874907be07ac54e429595fa2bfc5aa8ab50186005c57c8a031476270c2a98b4d00da01c457d874903d62a7490e82bf20b6291c1858303064e16d406c80431f0e0984280917083d70c4c3dc897b12e62e5c5b88c1b1ced073606182c1071a073416e8b8883b30a540f58af915fe154c5a6826d01860fbc2998b5515fa076490e83df0e8e1dac57d8d3b20b6118c23082bd03f107ae0f58295852a2b2a0f5caf90aa62d3457f80c307b60bf45aa8afd0e262bec3a48d3b08c2118c036807107de0af4160838d11161ee40fc81eb16a10bf63b388311001030e01280c311fe191432381e38f5e3e6a061c02505fa030c61f909e8187030c84f41d995e62d540608ab481870bf41b482fd0e26190400087af018502ee39680bb0ea5030e17e87130c8200045a68af916aa1a44308826d0c822bcc3898ab501822df40ec876b0e5a484a060cacb1476270c54e91a306261ee44b98b7111720bc417981e30182030c441855686d31dac418872685fb009414a802505fa14cc84f436194562c0217ec02505f90d0e52e80f314f50bf632082fd00020f6c1a1864705821eac1b0900085fb190417e83658f5e2bca1adcf950a42146c66d845906b50bf65ae90e505621ebc17e4361826a0494624885d20410bf63208b4d0c222b2c57c87491a76118c23082bd03f21ee484f831303e20bf454e42bd9476270c5a6897b12e62e5c45c8b7b03a615640588b9d153a0afc15e435b851a) (q (ReplayFast.packedGroup 6 0xc54062440b8e363b520b7c3a302dd05b61a082bf1a2e39240b681a287e713ac8b386088687102c1a183f30afa2a0c57c8e5f15f90fce53783f314b9102e5428b091cbe2c321a1cd4b068629bc1f9ce5f14e50fb65578b13160629e456e8ac70afa03ca1f3cd091f8239ba1f2caf10b322d1459b8a9506360f1c2f28b0287b712c43ac86f4848f012c0ad86970d6a13ac217824700b50f5616e85970f710c6654d8a5f1546166453d8a05078e179454e422f863208ba1e3c29d0d96148401d818b0cd224dc49c88b71b0a359467484850d76336a1e2c6211a9d0f0e5a58617163d0eb67848ad487230e4453b43a795a22a8c536872b15750e4656d839115590e4e5688a89072629b21caca6b159e2a1c1c9c31b1ac10e465a590af170e12021c7ca7715b62ab45808b4b163e062c2c786171a663ffa1c5c0f3153a062c0798aaf1542206452085e51a650e2673c878f233d0dce3f487f10c420dca1c2ca69160e3414566437396222034566436f8f1e0bc21b5c84d0b3e1f0a093c2c5024e3cfa1b4c7e9132e266c4358d2f0aa22b2c57a8a6703161dea0bccaa30c2e2a8206bc0d702f215aa1b3cd79233e1fa21b2c33f0f8d0d7605e858309f50cc668b84111c910c6647d88b91ac50bfe0e8805a85fb115422c8b6685f717ac4d842cd9f662bfa163c7a90a7e364c17142bd8bda2c7c59585e516010ace2078ae50b2629b2158c49300890ab642187dd0fb60e3c6ac42ab99c6347c6bc42a989d61822153c05b1862365a14acb0116222c7c2f289108523193400b865084d72d045998b7b167509a600b8116847b0a441d38ed28463385484e42179082000a0ecc30f03be2ebc67f4163839206fc1f7865502c62cdc36386e30dba1aa45788b450cda148414e8b03042e08c4124906903b219843348611031629e411e85a71ca222cc557830f1e6d076636e8b45053a0fbc32a866d0dc62bc43638937127222dc6b284031f1e29e43a381fd0b4e0764385856b0ade142472642498caa2c4c70a8cd0847b0fbc32a866d168a41a42d38b03046233f4308856b1ca211447e98aae84632c0c32a85e5164207c40b1885a803324546048901126a121c00c8668845b0e5c42287dc8437210c3ee87db0c063c1a10bcaf1160615d42c885930b162d2453c8b2d0682302a0f5c6910e5a076428787731d4e384a0ecc6911d4e1c2a0c7c6911e2a1ad40e881c91cfa138402d415382a6265c86f810b16d6436a0a9cb53197a1ebc1658a82828f005c0a3881b02a62d245a08815102e2ca40c4c9ad15b1054e00b8147103620146209066828f054c0a38b47031e005c5a48b410c222cec6708997197a2aac0ec8188831f2bfc00b8b491682184459d8ce1133634bc4cc8d65132e32f44d6874b1556063c57681d9872e2ccc1658a91039e0cdc17187a7054d063e5948b410a4233f43bf85e30e2a0e5c3f0418996822bb43658b32828f0ac40a98147135a427a0a3c7af16aa005c0a987af1606184457d8ce1133634bc4cc8d65132e31bc0be8a3b13862bdc2dc814715be06243dc8b4d0c8618fc7cd811715f221b40e98433055230020c4ca9d061a0c6418b8a67150605ce02086e703ad051e2cb85211a261dfc33381470e321c6c2fb41538c22005c08b815316762d245558b4716822ccc60c8997180e32f41658a9102e61b2c57681050c5a18bc5878aff1e8229d42d580411faa19dc0f84173802e18445a48c19132e32f44648b3b16662b6485481171886041431685fb13562c3c3ae84611a72092456141538562427c5ac8611020a18b43d78153021630644cb8999119232f46b28edb13862b2c54e8af915e60ec41898c1b0eba27320a9c0171605041600b885b03e103fe19e82a6802f009400b40839596208c57e40178106005c727909e81fb003470540e38ed64872064c15f0282063a061cf9b107e2b2a060c00d0012002c49840178106427c06080170c62030c5e7903e8187005c2fd8c21018640943b840c3802e18c43ff85fb1842142c84d835d19a90306041909f002e18c4610828b0ffd020e00b8833213d005e0128017213d01763b391fa802f00948b080170a66457a00bc025002d00865808ab5153a2bf4541837b144e00843e8403da2ce374a00bd09f00ba00f429e80c30106030478587fb002e13143488ebe802f030c01e805d0106030429e823d00de03fc00b8c2d20ea12e42608d7c802f030c01e805d0106030400b853d047a0624234850708d6159408285d70c522fc417f40c18a7a323c163850b0181020e8b0805d007a030c0418f0b1afe3682041c05d007a030c037853d010603f45f9856b019208c42d28f19234a038c5c88b890bfe09a2064c03d018614f402e80fd17e605cc06481531a5906665698ae71f1e2a2a07ec53d0a1e141c07e8da082e716dc156413588821542099c59514ce163453641058b6e29c202ed09f018603fc01e805d020a0f92098c8ed1645049619e821a80bb00f406180ff0a7a0494098805d213d04c629e817702e60b245f9412580120662082c53d0f261cd411b838f19e62de40828da7056504161ee90e7001a0aca02ec03d01fe030c0f58da0807b427c02e83e500ba03fc0618125007a0aac3b484c51776441488385e1190e04bc09a805b0266257a01ec1051d2204c41ee803d03b104ce34b8d7a824b427c02e87af042d) (ReplayFast.packedGroup 6 0x77c51c891f0ef23a8a018c037052e011c0408c531a6e3e8c1d8800b0012003405380150062256418780648063011c053800d00160024018833f0dca32d2032c0db010900de01b8e0700ca16a47e585ad1f3201cc8308c531a6e3e8c0b380c198a634dc0058009001a00c45924065806e381c41c800d001600240328365124101960058009001a314c03280fd00e6418401b8e071072030405e8be11f31030604281df008e0204187800b0012003405380150d9a01cc830829d006e381c41c80dd0182223c2ac861105ea232c4648d6511ce1ffc3fd83a30e8e0ffc3c3817f1db903060ef830f119a0bd2023c0c10ff2030401b8e0710a2011c11b4111907a188471a404785ee0a5c042807320c2002c004800d014e005406e80468183087c12b87c100e64184005800d001200dc70389890b523f2c2d68f99014e0054629806502223e8c042845b1ada247c5cb886101820e642094257806e3d44703421f852e01cc830800b001a002401b8e070b523f2c053801501ba0214023c025078a290a01bc04704ae3f2c32a80a700160034004803700620c2429b8285043e0202184c25705ef1b8c7e54285808e005c521800b001a002412b8fcb131217942d78f9900e6418430980dd18a6019469280fc808f002c004800d014e005414b80850e9e01cc32a82970012002c00680a704ae3f2c04290610c3a037401b8031008e1f9c36389970a6e301c2d782851f3233c47d1404780e6418414b861d0fce265c65e807320c2306c30e800b0012003406e88e1008e314c03287e7182a265c60385590d7e2e7407e425780e641840058009001a029c00a80850d96095c14b874f2189095e0058009001a029c00a80850d96148403986550522418406e80171486184c6b1891f180e359449b86610bc627d44b8882f196e1f6c3a3909080e70c240058009001a01cc372892080e701cc2cf8e07001600340048989004a290c2f282851f46021412b85a71f32168c7e580a7002a037418a83c701021e5417b43098612095c1428fa300e6167c70385a71f32168c7e5800b001a00244c480a7002a03740428025148617941e68959062a0f1c1c88080879b002c006800913120c240538031196a0e461fb8412861301cc0058009001a1f043df830919ae2482184c33b01020c3412b80730b3e381c2d38f990b463f2c005800d00122624053801501ba02140128ed9078d0bde791897084af002c0068009014e0054039859f1c0e20844b8882d04733c8c0404111879e0c22039c00b001a0024629806500e6044407e4073801600340048073131208e43e341118016003400480731312044411cc82f0825044619f830d05da002c006800912b21e544b881110102002c004800d014e005414e803718a615c403986371c0e20b46fd853d148626242f2861101ba33ac7cc818b0cc624fc439903908020e8c11c837518923a943ef41118ff201ce0068009001637ec29e803718a615c432780731e7a0202039c00d0012002c629806501fa01cc0068009001637ec29e803718a615c43278989041e104a039c2970012002c00680a7002a01cc01b8c530ae2184474d8997197a1b1c372808519fe2562053c40b050a3e8c830800b001a002401b803104ae3f2c0888291134602040538959061e381c06e8989072216bc7cc80bd18a20a5c00b8a43010a1794309835d03be349449188251b0625c41e682f68723002c0068009131200dc01882571f96044470386e9134602041428fa301ba12a428a802518c2290c14b85e51032244c7ff40a784ae3f2c374800b001a002401b803100ca102c83083911f3216bc6d780a70f2e12a2205c2571f961ba4005800d001200dc018811118a6168c012857118c2193a1c8c00b001a00244c480370062095c7e581111c0e268c04082851f46314412c829682cf059c4ac43478c26349212bc00b001a00244c4847513461b7401882851bae104c36e88410e6e067422784e500b219aa0cec6b70f8a0b6c3ee4167842a0212088c5a902cd03f65e4898081bb0e442ba800b001a002401b803118a601944c480fd20c215dc2bc857d1c0e3f2c7cc8167002a095c088817f033a34dc06e80811f4600940b58959053a290c14b830f0c42205c1d884811c660ffa12bc00b001200341c8898901fa41842be834682cf1ba478240fd8722095c07e81670dba0daa0b3c00d0aea002400583911bf614f40b38e070c9e162c41b89911f95095e1c8841104ae381c2c7834786823e6212bc5750722095c79d808084af00342ba800900160e446fd81670c6a104420587a90c2210547e585931f32095c1a38fa312b233e40ef8084882b00342ba800900160e440b38037006239c43de8677095110462ba83910f8e104442184138f622942208c00d0aea002400583911bf614f40b3803118a6381c327858f1b163b0c7cc440b801a15d4004800b072237ec29e87a902ce314c032830d0f8e0c1c7d1840b1c0e193c2c58d8b1f9602046cf830f12b1102e18683910aea003400580090062314c4288679010204441888f98872300340059156846f0cec3e5418780aa08dc79a411ba16e2cac15e838e823342dc1c840ed8f5e2d5439b8dc2818b0afc7ef40a5807614842f28e530b7a16fc49b8939095e12c444e8d851aca119447b88f9112e102c5bf81870236029408c80f501da))) (q (ReplayFast.packedGroup 6 0x2bdc5798e371ea6348c64a436f905a148404043698fe22f8c0854365829e016a184cb0315ee2bd41a285e882ef0ca463481cf00da0afc4e48c2701b2157c69a406d857e0ca44e4806d02ee4812183cc69057e447c4e480fb1fb906e636c81f7116e06e43e085a714da00ec1838ad10636301467481bf204e1012183c5a714da07dc65e88c9116e07cc5518405062a46c410281bf1bd22aec17883b9006e2cb20f9c5a70f8243f415f902713921aac2af8d88837311d40fb80450db232f40f98b2d1cb20c2419d8c8506ca2a8c15f81c3066206e40e983070606351483582e305ca072435591a50a7e11ac6fe856a83730cec02681c316462cb472c91b10d86114481381c90d5606e4033853f087e22c42b584c30c9d0d9659186d920050c260f98b2d1cb22c8c36c8cbd116e2b4414e830919fe2a8a184cad108ea07dc022830883e711d40fb80450db222dc3bb87f915a20a740f98aa3061305b41948a6d080606fc81341f395a22c8c0fb8cbd119222dc17681df061e04c48a4820105821a442aa81bf0a7e15046ce806703e641ca17bc23f20250ac63ee86810fc104ce0999186852f1ea47b7425595da15e42c58255161d01ae1a2866080d321145f4406780ce01ac0348008850b2d2453a8b1d15562b0c58786211b5a326a132ce0d18ea0dba130c69504ba21d212fcabd15a62a943958a6e84b720ec5f54161937a266c6978621132a22bc0c6894f11521d2c1dc835702c216ec37d416182c21c6c37b4257864e392211cc737120505ce19e8172846f192c110c6490011084e3728452841f20fc41c8a59001218ec52d41fd81fa2fa20fac62123ed06c62cf820e835f3e5c57e40359afe1ff428887fe802b27945a2400f804a00540078167108220bc4228843006a0b041c68495008606bc0d885f3111600f4755872d0d221554007849503de0044049809905ca2f243de87bf07d61abc037826118c506c601281af02ce210c01a90a5105e38541c682c1092a010c00a8841108a2014095808f013a30c41728d3106521ef43df85e30c12139c27584ab0aaa357489b8c57183243444cb899b180e32f46978305143a12620d7c035071a0b0424a8043004a00540078167108615043d58555007a04ac04a808f18620b940288d310f7a1efc352860909ce12ac842403d85820e341b885d100aa016412f86091a6100560b382c1071a00f417287bf002900f601e8d310e861cb41c682c1092a009438a8167108220bc4228843100a00d4050905906e2222c2e8822507461a5487e81c90f7a1acc2208163032a2b745a28b3f152a07f437b8b4f0019065608587e9132a26644a78d650dee07d4110416394de2cdc58b8af91646042c2c785e506d1005601a838d05821254021803d1a621cb4012871502ce2104417884510862014172805106521ef40e486ad0d4600543d5853f086e429470a84a718ae3bac863810b183206548688997197a3dc432c8670819729bc5988b2319a62b9a01ec167006a0b041c687d3004a403401e81af04b60054065815905ca1a4c3de81399fd61aba065c015015e016c17284eb0f7a443a01ac2c1071a0d0417182e5004a02b405480cb04b6016c01a87dd09de1f7a01ac2c1071a0d0417280ad004a02a406582e3035e096c422882f006a04e4036824316da005434b805b00de210425e8d0a82730b0409c85f307d6222a00ac06b00d2019c00a40cb85820e3411b4035905e211442182c1071a0d0417280a9015a00941718239035e096c01a805b01962cb456e8495152a30c4349844b02c61aba065c2c1071a0d0417282e3004a02a4421882f108a084c70a88050362032a11cc2c1071a3f441b883d70271032e160838d06820b9405480ad004a0b8c61d84950392074461880351a621a4c27089c9019604e44458f8107463d5c38541b186820e340128843108a0b0417182e50152084c4178e151082201405680a1132e266c4358c071a5e448424a81c91862332c69885e3060a46cc4e48551016206c42ac8cfd15c1084e08085a7068205b407880cf04260ac4163856e846f40bc7e8421f84863f42108ce110a6d059e160838d0fba1f7c5f18c310e86053c8b381c90ba103f6417833b045a0e5c80780fd135a030207ec397045a0cec06ecc3101b71aa48a940c1818210743ff81551c0503061e983d11dc2108c13282b6814f0bbc5f48a6f20722b4a042c04515162b9c4b6887312d634bc1168ad3053a021459b8017105e2c5c3ee87db06ea178c4f18f5314de33ac584408592c22fec5738b2f134a2c240428025162d02164b58d2f0a4208b4569896117f619547ff8617154a1fb40b68abd14de34c42f18080806f20ec52c8b6f1f4e00da040c18b0b3219a2039c1010b4e05b407880cf04220ac42b84065862e38ba006c74903d1002e3688e4b0e9234446714009801600340048989002a1ebc7484047904e2fe2018cd590fc500560058009001a029c00a8031008e0a5c4048971102e08e2023c047010a00c4402800b00120034053801519ae00dc3668958808f1b1c01bc017006220140058009001a029c00a8c531a6e00dc040882d1046381c4b8821b0e5a37243b887fd07c61e2c160900d0fbd00de6298d371f4601cc83080850062002c004800d014e005406e87f91e4629444108e071ece16a47cc8fcb017a030422d89590ab6) (q (ReplayFast.packedGroup 6 0x2be4303828d05820afc16982c505b22ad454e84331c3602445658109832e0574084817102790a3657a8adf15fa2bdc0a88a67045f08bc579827d880a1eaa0a8c341209d024656f89c314ce103c18a803b040a2f94223402395ee01ac3488b01013602bc57e902d0122054438a87cf156a1ac435a8e8b0d8e1b8c011843115be2be457a84170d22171c54182bf16c62a7421987471c361afc5658949172e223c4cc8d6316d62bcc01b8b02815f1a443928e30812301ac3488b0101362bf48168151156a099c05782eb05c6024415f82c300ce2a740128af9057a09f489080ad15be0d1402d8f150d9639a42e386b116c600843dd874715961fe46ba8b0284fb2be454e8afd00d61a445338233150600842198315159620ec581874f172a0f22119c6e503ae379c359849b007d054657b809b1bd237fc7e482c11bc22b2c5339059061a0ca419f836d153a2a0c1d1903911ce23246c740af80d62c048168afd0136099c17582e30f8a024416181510d8e1b8c033805b1e2a02bc56f834515f239a46758b6315e61d1c119426786520cec133415180aa0a3419d8c2f05d6054420e842304fa0ada146c2bf06962c048168af71596099c6408021004a36f2133cb0115960dec54e902d15fa0cfc54181859c362be2035c06b01360612123c0b917850616348872d17c61f6c0ad805b04ce091c745406b905e21045818afd1b021cb44228acb105e2c0c402800f156a351c4ca88af013617642f1800f00d61a443718753047644ac57a84ad07d616f20b4cf8f1a3e351a035c84110862b7c57b884515962bf44178b03100a009457c8af50e9e1b2c1f580c30fce31945418999133635946978cdb00d615d42fa840e80d70d1456f8af715fa270c51d8a0300d6199c2f385eb0519030e56f86d3100a2104422884307d62bf41a28acb053a1d3c6b3409b85ce2b7c0618733004a2bd457c84d1138628ec501800f045a086c55a8acb15ee0e8454e91a301362a0c20a8b031de2185c6e78997132a26644cd899d197a22bc6b28d2f031a10644208afd068a1b2c3a78d690f0e094c63288df08aa2f0c43e818502d202fc42f4419867e086c3ed8c8b0f8e178c2ba806a882b0cfc4178c8087d33c741b7409b87422a74061873304362bdc1168acb001e2ad41738adf004a2bd457c8b770da6410446588c908b62e5c4cb8af319fe3ffc3a38b03196e20bc11b8ba901361ff21d0c0c30e66086c116800f05ce009457a8af900ae0afc34887ab07422a0c1f4882f0006063c3ed43e995be1b4c15f832915ee2b2c55a8b031de20eac60e857f132e2bcc0398a67081e0a5c01d818b063606fc36a43a18d220afc6ef42e78d22030c02b8059034d0a9e009843b1cf909be5658a83053a270c51d8a9d0866468c5bb830f1c36232c464837706f230d44738b7f040e40e443c41a78dc60a9a061c72f0d22030c22686e30d5d030e348872f0b8e2a0c580802515ea2be402c805714062b7c36980c31bc61ad436e84df08962bf40d38af7057a0d1481682e716061d3c30b87e718ca19944cb89951332266c65e88af1aca34bc35f85bf1f1e336c729826f0282057c45642e795f21a442e38a8315be1b4c01287111c261c2c89d876900120fa43d4841506820b8c173809300ce151c29680370741105656f8a67081e0a5c186833b078e2b2a0d3c6910e5e171c0618de30dba2bf435a84e509d6112c26f8adf00ae1054581816b1072083c709870b1dee069c3b48f330c7a002220acaf915061b4c580802515ea1d3c404810f15e63cf42cf8acb23760b3c3f48997197a1afc0e98433065203c481342cf87460ec48ef83292399030e0e48adf0d221cbc2e38a83004a2bd457c82cf0dba2bf406187470e9e2c0c4d0870b097a019c16287ab080a02645798bc908b62a7410a8d6f14ce25240b58413911e358c57b43358c2e16f47de87e6821f19646738f6281870b3c36e8afd03922be4348872f0b8e2a0c56f86d3008a2c040128af51342030c25e8067058a1eac202809901262bcc5e48659153a252410a888f14ce358c1a0810f0b5a2bda061c1c9037e2be434885c715061b4c0128af52256384c3858d2d080a2bcc32c894912962e5c44782031332358c57b80c3160620247b140c38ed2030c0b58c0514cd0b3e0e481bf15f21a4439785c715062b7c369802515ea1abc26f844b00ce0b146dc912b059e1eac4d083350e8e0e04579809917922b2c2098a9d03b22c0c14e875f15f90c2669783088827116c3108d3b0aea26cc2c3433583921cbc34886af0896019c16284df15f2171c54186d31b7244ac16787ab13421d1c579809d0132024c5e4845b06da0b9454e83a3061a21ba13cc7990f3614a43ad82790e1d01ce15f83351c9203c4611807280ff01fc4d68b2c80ff0e5c4298b210c26154c422841315e22f8c3ee8b370e6e01fa209c8450dc62fa21b8c2c106e110465cc8cfe88171e94386850b0e2110162a0853f00cd100e34a90c2869b2b7414e818b0b1e1ddc32a866d164238543318935127e22bc43985bf13c60d3481c43ed801e19541f680251c29092612485e516410fae421882f15ee185c581406b80d62bda1c8c61307210b3e1678ffc87a31bc470a8b0716262b847eb8c8d07a10f5e4cb8ffe87a72bac4168ac887a32c34566882d19f90f36463891b231227321c8cadf15ea) (ReplayFast.packedGroup 6 0x8c0128af515f216a42d785a30dd22bdc65d804194ce0a345414023804a2bd457c802115f6270c51d8a030dca008c6aa8ff9100a010457e81af00f22bdc0358d9b108a096c55a8b01057a2c0c0e787170c2e0e1c6b58375130a1f4203cc575100a16a441c859f15be2c0c1e28af280d72b2c0108af900822bf40118afb00d635544178b03100a0ccc37282bb018a072c4a38adf011a1b2c828406b95ee010457e80231ff215d46aa880506661b9457c802500422bec58082bd039e0aec0628717070e251c1ba80a9011a1f445338483186e262c4c6898f0316074c1d18cbd1a5e21cc5bd86690efa0ff2020c0231ff215d46aa880506661b940128af515f2008457d8841106e213c42682bd16062b2c57b82bb018a185c4a38da90152266c66e8a6680472a74372833f03ae073c6f38041007e008c08382ea80830cfc6f381cf0dca075c54e80251b3e010424d8af304661adc3d38fc3092a1d041ba8b010082299c0e7833f0dca2bd46f38cd7016e126c4028af7057a1adc1ae87151236261c3e84023839e0cfc372803f00463c1c3a085c70382251a011c10115e62b7c0128af515f2008457d8b01004601e412c8af70dfe2c0c6b18bd708f1008e0808af315be009457a8af900422bec57e81af08e221840b58e2b172e2c0c565899907620dca010c09b00d61a44010904d1596008c03e833f0b8e377c0e786e5208a379c02587251e2a1ea43598afd029a45342ef8af515f208cc2d685a715ee0af41c88af280fb2a0c035809b004241345658f9f156a0dd45808af900fa0afc16a8a9d015e2bf40418e1a80fb2be4541869100fa1eac011806b013600848268acb1f3e2ad41ba8b010ca610145e581c91f6e2bf40418fc31c360ca48ef407d80462b7c5418af90da6009457a806b013600848268acb1f3e2ad43488af308b641048ef832900fa34d46a189c900da026403380d9086205ac5e58af7057a0e4457e407d95e6009457a8af900462b7c035809b004241345658f9f156a2c04581880d0756043c2bf91250e8e2bdc3928bcb0dba213413c80ae8047026c0358691004241347cf8ab500462a0c3718acb06ea2c048908a6700fa2bdc0848d090f8a2bcc8528151106e00945818e150e0d05465338acb15ee062c5808efd038a216447580171a5e2bd415e89108213026c03580211f3e2ad416d80af04cd01f6035809b0042413456586911f3e2ad40118a832242299c18d86e30b5204ac61387c316060e24402807c80470cfc2e381cf208a05cc6cf80b706c100860108109004616a4653802100d6042401186e30b5204ac60b8acb184e2a7458183b1160220346f287c300fb213457e8af9153a10cc03e412b90721f0a084c02100d62c0404d816b068237fc55a810902a20bfc17141098b5a0d0457c82bf0f8e0e6c6f38a9d086620144268acb15062bf414e830f04c9008e010806b14ce00fc011810905820afc55a8a9d15fa2b7c5808af9164a434c2198a83007608547948af31e7a2b2a084c06b0042008c57e8adf0d222c0408480251a5a2bd40958b03101205740e4840515e6161c1e28af882bb00840118afd00d62c0456f810902562c0c40486911a5a0b8c1748de9065241645658a9d05ee0ec4202912482571a4469684951506299c010820f15f22b2c09582e305d20ca482c8a9d05ee08542028af28257299c541831b15f21b640df81c9180a10144598af316e222e422d8587241a156c194916e821301ac24a8a830042008c57e869116022ad40848b03002e20e410787ab15f22b2c041837b1c36477c1948cbb188a409c17286a90b3e074404982a70a8d0426010802315fa2b7c035849515061b64533809b02ba06fc095810882bb2c0440486d9004a2be457a874f021e2bcc79e8acb180a2eac6a3410980d62c04404849515061a4417186b506520cec38a8acb1b020aaa011c09b17961b7442680af089e1f1421882d30aa90086348809b004607440e480210e4a2f2c09e81090257057422741098136008c0e8805b0d2207240108725179604f40a8802515ea2be40e78af70892019c05582e5061a0ca42198185012310142aa4021804604ac16982c500421b8c89082b6804301ac01181cf008a04ac16c82c505a60afc1608091160240b4541809b03a2016c0df802515f2181c15e843300422b2c0848af515fa2b7c36c8a9d15ee01ac5808a67081e0c5401d8185040a00dc18488ba8257026c01181d100b607240e7815114ce04ac371822e825701ac04d802303a2016c0a88a670392073c0958ab504ce0b9405582b7045f2a0c57e8adf15ee1a440128af9045e2bd215bc1cf14ce2a0c57b86911a12009457c817715ea0a362198a9d062a0612095c06b0046073c04d81d100b605445338a8303922bdc348802515ea181c0958af902ee10cc54e8315030a06962028d2c830b2a745338af3034233d41ae4091813601ac01181d100b607243488b010e2a1f3c04886af027a061401286070256019c0aec4310aa904ae0a880ab02560b94445815d067606920c2c1d100b61a440e486af027a40b457e81cf15062ad4146806701560b94194833b153a0614565428d8d2210bc895413d85820b1473e842f00cd024651d806b16022bf438e89c30136008c0e8805b027e1c7c02488f50f9e40b40e78a83039206fc57b86910d8e1b8c1a28045004a))))) (q (q (q (ReplayFast.packedGroup 6 0x1f74024885b12ba1ddc391415b80361a4457d89470f4a05445658af91b86016402a81d1073a21a42ec82e305d2201418680a10152023c0468a6702b62c0c1ac81530f6e1b445aa8a83108e0e1c1578af7153a062c1d88ca50792265c0e9889d043a00e407a415b802e20cc3044153900a2bec0a98af7112617ec337867d15fa2bd42b68af3111a2ff44de41538bc619544bb86090c221874164896882a3006c6e1839702a226b457b88490fba1f8457e8b55100a20d4581815b0d22251c34a8afb010e059402c81d11a0e451c1718a9d011e0cdc2068f0102a5059657d8af90e9e178c00d8dc3138628ec5018b8915ea185c7e78997132a32f4457894f199216f42df8fa9085213e408a85d1156a063464b812102bb1bdc38d81e082b7006c3da8dc315f205444248afd072e1f7441a8b030e9e20145aa87e1135a2bdc0358efb0d5e2e2454184eb15ea3ac430b8a6702663f3c190918482a3006c6e189ad0036370c3da87430e823ac4533872d15f21cdc0d78afd15f603b4618871515ee04cc413804f039e1ab454183210f7225ec4b98bc5008634542288d650efe14542528344809f2bf44138afb072e341c8a382e322ce2a740a58337201e054c609804e8223112c0334109858a02ac17440c3904e1b5c18e829d13821ee432e83fe8107059c3968e0f17c6000c0ad818e80f31f743ef87431ab101ae3a182b88083006c6e1872d15f61c5457e88290dae05f4671896312c2253c5fd86f71a8e1fa411290e1156900be1d58afd003620a46e183751e0e392c26f88e511c622a45fd83531a8e08943a3870f02f9008e194848280431b647c7401b95fe009457c8af50046006c0178af700f2008458187f90b4616bc02086e304b500860178af715f2008c541806b15fa1b340128af500422bec40a861710da10cc1978d0900422be403581af15f6008c5418afd005e2bdc40a86cd004a2bd430b886d0866074c5798ccb179202c4088407995fe006c0178af700d6009457a802115be01e457e8af915f62014422883b16022c0c69386170416258203ccaff15f2008c0358afd0042006c19d8a830d9a2bec3e287c700f22dec19681f3086501e657f806b00462be40128af515fa00840d7801b005e2bdc2e2833b0f8e15d456f8a830d9a2bec4e18943129232f44a78871111e25947d48d631a4e2bcc72d8a670076111c46c87b2805f214419d86f9005e2c0c0128af51e7a2bcc310806b15fa2be40108afb15be28f41cd8a66805f214457c8023150601ac57e86cd00422bec7b38a67005e0cec79d8f3d0df215d40418af315be252410a845b111e477c2ad83cf1fe500be42881fc80372bfc0358afd00462a0c57c802115f62b2c00d8a9d08660b2c187894b197a360c4b2807b05e22c0c1d1802f107222940b581a0805f2bf4565829d15f21b340d78afb22b237c4580882f021202ba00dcaff00462a0c0358afd15960a7457c86cd004206bc0128afb005e01e48ac80c316020af419487171be2006c4b28ab5197a110c0a6c1d316f5030e57f806b159600bc03c915915ee2be40118a8315fa1b340108afb105e030c13b8a67021225944b68cbd10e62dec0b7903882132bf414e86cd035e1e1c1a285a31ce1030e417807915ee008c541806b15fa2be43668021035e009457a8af30c26311465d85751a76116c3718ade8113022444140af905e1ffc3fe90810a220a4203cc06b15fa008c41c807910462c046cc83291976086c354902680f320e457c8023150601ac57e86cd00422bec03c800d12ca32f40418c4480f301ac57e802115f61c5438b821b160100be0118a8300d62bf4565829d15f21b3401081af004a2bd457d8b03102e00bc4b28997001a37c46708d470e2a2c0430b8078805f01ac57e8acb1606205c0118a83053a2be43668021035e009457a8afb1386280c65e8639005e31142ba808315ee185c6708db11332266c4ce871b1aca34bc43980af1f1e299c77c8ade815f185c40b818b16b60bec1d99038810716a42cf832c80f32bdc1568ab4805f008c541806b15fa2b2c14e8b03102e2be4366802115f632f45bd81d301063454228802f00f1020e57c8023150601ac57e86cd004206bc57d8b01201237c41d1896117f645a203cc06b15f2008c5418afd0d9a00840d7802515ea2bec06183eb19321b8c6709047133212a46b29096805f2be40118a8300d62bf4366802115f632f431c8c0715962c0c40b829d035e009457a89c3140615d403c8af710b2185c0618ce11b6216bc2d1899913361c6c5338af31aca34bc17d862b005d01ae011802515ea2be40108afb00d620144208837109e2134581835915962bdc15e86dd0c2e36a44cb899b119234bc03d8c2706520afc2ba8c690cc627240c580b114ce04440808af280f72a0c54e843308f901ae608807d0106167c57b85a714ce008c5418af900d62b7c3698575004a008457d8a9d062a01ec7228cff16061d1c2478b01057a268c5658efd031602bc4668d0f171502be6978f7d0cc501ee0118a830106169c5338a9d062a2be4219806b15be00ec2cf8af70da615d43bb8a031292252c43882031b06145c103820517160bd413882510746059403d83a518b22ad45819023013708dc3ff408380d62b7c0118a83004a2bd457c8af308b601f454e82151ade299c4a485ad082501f636e8cba80d7) (q (ReplayFast.packedGroup 6 0xe1c54180930e6e0102049c01b1b861f7400d80071b86002c0188acb00720ba4171832720b2299c1c38a83061a2be403d8b030d8e211c57e80ed0c0618147978093011a1eac348815281db0a7400d88130f6a09a457a86c715f2370c4e18a3b140634c47558ab515f60eac6a38c43132e26544cc899d197a253c6b288730c723ea44e081ed028a0ffc27b906280732c0c00d88131b862be403d86c70f6a06fc0e786a903a21aac5418d59063a34c43f18eab156a211c57d83ab1a8e2bf43778c43132e26644d4829d08a222dc6b285750f0e082428a8039094500c6425832305c61aa40e880308017006c6e18af900f62c0c4d6800a80f72c0c3a7889315f9002e54e8acb0762006c4098b51000e1b1c57c83c90fd210cc4cb81cf0dce31bc17187b9067a12d2003caf90036370c4e18a3b02a22b2c00587150e5a1cdc3a080ed15f606bc57e8f071052001c0178b0300822a0c0e790451f862a745a8833d14ce32941d883c9132e310c0cf88c9085213e41798f77016a2da2017c83300f1001e00d8dc300161cdc57c872d035e03b40a88acb005e001c55a815b07460f6403d8a9d05ba10cc5cd415b8036370c0038ab502ce0544565800b0e6e2bf441487411e0e2be439681af15f61d0c38a8c771116253c3b6896300a207a40b9400782a22b2c00d87b51b86002c39b8afd10521d047838af90e5a06bc57d80ed18621c540ad83a3234605bc0618a67000e0c7c1f88fbb0f71030e05680c282df04cc12b8b4c82b72bdc0a88acb0036370c005873715fa20a43a08f070e5a2bec618871515f201ec541831d001a35cc4b28a67119202b4061920e80f700bc00b8af515ee0544565801b0f6a370c005873715fa20a4618813f0e823c1c3968afb01da1c5457c89c31476280c0e790451f862a745a8833d14ce04cc3dc897512f625cc4a78d65172e2dc41ed8f75025900be00d8dc30f6a002c3a08f070e6e2bf40a88acb15f22c0c42d804102ce2a0c55a81cf208a0eac7e18b5113520cf4099400b82a22b2c57c801b1b86002c0358efb0d5e2a0c368802f04162c0c0ad8af702ca2ad41c68d310bc62e242758af500b6185c0ac814f12ee0b946248a6707460c9c60f8cf700f5059600d8dc315f22b2c77d8a8300d6082c0ad8b03063a1b4435881c90d5e0d2c1d581650476025c89581ad089213242858071134d0596565801b1606204c6e1816522d217644cb844d18de31543dc415b908e356433587e30a5e3c1a017c01b00163bec54186af1b8601ac0a8815b16062b2c00d8dc30f6a000c42d8d591a621f840178ab482b70544565801b00163bec5418afd053a0c7457c86d10d6207240df86af1b8601ac0e08af702b635cc533816f153a10cc62d8b8a82df005c69a8327080a10c44e480c70a8d056e00d8dc3001601ac0e0801715f23bec54186d10d6207240df86af02a20e8c0ad8d35080a10c42a381e101322bec4d0830a82b70e8c5658afd053a006c57c86d11b862a748d181d9156a1d1c0d7838d1a62222c6dc83648017054400d8dc302b605bc581820b16aa006c6e1815102b605bc581820b00160e8c3488af9035e2bf45658205234605f455a420b999e33344188f0709d6139c35b81cf0cd5081600d8dc302b605440b78b0303821a4457d894703c20e8c1f083df001600246678ccd10621d9478384e70f31078657b8acb0036370c1508a6703c2333427e85e30c2225da0f0c01b05422b2c57c8afd000e0dd40a641c19ab227ca003cacb15fa20a43da8a6702660c7c3dc897b12fe2e5c4398b7b038a074c003414d803620a400b8af515f2370c3da87dd0fc220cc2f18af70342299c099831f12ee1ee4309897b15e62e5c0a68bde82fb251c1c68fd1111635c46d9808f0502014418581bf039e2a74541829d03b1002e0a8815b02de2c0c00b8af500361a4457d8acb1b86002c0e083751e0e13440be838d156905f61aa8353044e05f20e0c01b0d222be40d78b5515fa05440ad816f1606005c4a38acb1b861f743f0883315ee07041f986b683832be400d81bf039e2a0c14e8d7303b2299c54e81a18152030e19382e480170544565801b15fa20a43488af9035e2d540ad816f16062bec6e188d511ae22a46c28cbd18de35944728b7b03a606840e78a830186002c4198af683432bf441480170d6e1104001883315ee030c54181851ba22b7c62a834519b6121c1478039043906161f987e082fb08a4115801b16aa2bf457c89c31476280c090811d069e2dd443e84b31112117c68a8943129610ac43984411c961adc0b9c1cf150505be00d869115f61e945658af91b86270c51d8a0310261d5c0b788931ab22bf45aa8d310bb21f843ed8ab509a20dd41d58d47188626544cc899d11523594439835306aa07b4725822b022a2a0c0e786b71ba2137c56f85df08aa2dd457a416f95f2006c3da869115f61d5c56588130fca1a544a387a51b861eb44e18a3b1406059469885d90fc21f6c55a84d106ea216c1d58d470eee265c4ca88c911520d4c1aa822b044e04540248af50bb6177c2848e610d6e073c17082db00f6361c0268290809304745ba804909662574391819e82cb2bdc57c8afb0eae2b2c00d88130fca370c3d687b5138628ec50185e317122bd430b87e7132a22a4457894f0b7a16fc2578115007a2ad41d5818d192e0d4c37b837506ee) (ReplayFast.packedGroup 6 0x34bc19e808114cd01063a381af0e5a2d8c00240298036001c15f8a9d00722b2c18982c1156a468c6e1800b160600bc57b882715f21b2451d8a03150610cc907829d1ae6232c4648d83186a2e5c473897f19d233fc1d783d500521d4443b40398036370c0058b03005e2bdc4138af90d921ddc00382bf153a0b0455a89c314060e5c41a900f01061f7457d81af0e2a30c409f8159210e2a0c18b82cb1286252c65e894f1b06259402f920f076e0a4a005c01b000e0b0c1628067057e2a741608ab50f521e9c57c8dc3138628ec3f28b9500162bf45aa880f0e9e1fa44cb89951332232465e894f1aca019435e86bf150611440f281cf00821ac435987530e2a30c42248afb0f0204fc56f912500be147401c829e80832be400d8007057e2a740058b5515fa1d3c1608b95101e1fa44cb8cbd0d7e079435e8451156a23240328a83133634bc4cc8d65132a22bc3f287a90f6a370c4e18a3b04d21b9c57a8adf224a00e456589ad15ee31541a2861719b6179c129818d053d00e63a7880f0fd2265c46483ef06261fbc4d480b10aea15ba005c01b000e0afc54e82c1156a1e9c57c87b51b861cdc44982391092059457b8a83159609a40328af511920f5a003c01b0f6a370c00386c704d22bd40058af700722c0c30b881100820e341cb8ab515963aec4cb8c6f01122bf437086df15063154808408980361ed4003826915ea370c020838d156a00e4581839715960eac1ba800b15ee185c4088ebb132a22a41aa812302420d4c4ce8873132e32f43638af9138628ec501874f1c961af435f8a8304ea06a437382fd15bd01060058af7003600e458188110f6a001c1348af50c2e1b1c57c8dc300822bf43a787e7132e265465e88af0d7e01ec42d8089156a366c21988f1022a037c2f185be8113006c3da80410072002c6e1800700f6216c1f78af90d8e2c0c57e874f15ee20441348af50c2e1f9c4cb8cbd0d7e1af44cd8d2f132a253c45788a90f5a270c51d8a03031a022457d8eab0bc616fc2de8d130242048c27c842915be00b43738a8281131d3c7d4805f0112024e5bf83bb110a23741bf83550242013a044c4b108be1bec2e181a916e9017e38d82270ded013e43e88851c4a222446e822906fe0d4a023cfa90d7a16fc2de8c970242048c27c84b302b9010600d800b000e1ed436f8c5515be1b845418af700722c0c408826915ea370c42487911596178c18e86db12ea25cc4578bfb183a3dcc55a4039800e006c6e1803900f620c401c800b15ee006c3da800704d22bd43638af91b86270c51d8a0315fa209c0278acb0082073c1c386e705c62a745a88adf18aa0cf43dc8a6712f625f40c58d65172e34bc023836f0c2a18642f185eb025a3aac57d40418036370c3da800700162bdc01c804f15962bf41348af915061bbc0208a9d08660a7404487e10126182422684e101ce0b8c17486b500be0d22073cafd053a1b1c0df869f03b21d1c38581ae8127006c18b80070d8e2be46e19167029e06fc10088b316e22ddc5c58ab507463122044c74118621aa48bb407b8fba1f7c61886a922cd013e41a80830fba1d0461886a9009d0106003801b0f6a1bbc57e80391b86002c1348af9008201ec565832316c20f3c41a8c9f046a03dc20e407b9506002c57b801b104e00e400386c70f6a370c18e829d00f61c546188781018625940998d5a80f72a0c01c801b1b86002c57b87b5000e09a457a86c70fc2178c03d8609089a02241718b5f000a0c9c57d8a67029a0e8c6b940899506006c18e800b15ee209c3da800704d22bd43638af9138628ec0df869f039234d42028af3169a07e4309897512f625cc4be8d3b115e30d45cb88b91a5e16fc767827309f6195c044407b8bc61b1c8b380c30d3e07245338d35080a385c4bb40418e8e06bc39686911d561c343858d3509c210ec26485090c1201c464780e722cd00e600d8dc300162bdc0038af906ea0e341cb839d073e3c1c55a8acb186220ac01c874700822bf40d786911e6a1c2c22284df000a3fec0e782db1506386c1818a9c80832b2c3708ccd10622a0c273879f051e0ad44eb805d153900e600d800b15ee370c1cb8acb1056001c3638af900722b7c62a80410eee1b844188a83063a1b6c4bd8b970d7e19640e9843315e601744da822103c5010600d800b0072315456f8af71b860e5c565882b1e0e13441c68ab506ea1ed4003826915ea1b1c57c89c31476280c57e86ef068a010454e91a306261ee44ba897b115235945cb835504a61af446f845516e9010600d87b5039e00e456f800b15ee370c1cb8acb10560e7c618800704d21b1c57c83250082299c241831f03a630e46804041864a0aec0e780a9128e34d435a84310a8e1f3403340398036002c57b8dc3072e2b2c4158f0709a20e7c618838d156a0dd400386c715f211d437386df089a2a0c57e831d053a09bc01c832703861ad40df804103a62ec2020c327063a1ed40788303169a0e8c63387b880732b2c541831d15ee20ac3da813320a60712005c01b1b86002c017c02f073a0e7c61881c08017006c3da800704d22bd43638af91b86270c51d8a03160601ec0058375071a0e5c55a8acb0756204c3f48997132a267465e88a910e61afc35e835506a6048c090827503520bf456f86e70dbe2a0c7258afc80172c0c003801b1b86002c0188acb0072))) (q (ReplayFast.packedGroup 6 0xec032c8cb119a232461a8d2f1c7a081c1fa866280c70fdc3e28053105e2d1202ec00b000e1ebc5a087b116860104539858f00c62d140078ac1004a2c6c2f2805d00a6301c1cb8845132e32ec1b483b91551018e0078ac1105e1f0c65d8be90b462aa456b80f3161901765398655001e2b045a28053067621146848cbb1445014e40f8ad71a1a3aea020c6550016001c3d88b430f5e2d040078ac100822014422882f15ae2d1475d89971192301c0298101161a15dc2ab91210202458a029c6e30dca2cc457585391b5601cc5864041800e002c3d78b41068219543d88b43001e2b0452789d903e2020c6758e1d16362ce471b8b0d15d6179464082ef151e1b1c59890c91b5634f448d891f0eb222bc5cb85bf0b7a1b040908123096600b2005c0070f621ebc0058b470dba010447980070f621ebc5a386dd17aa014c8ef80070f622cac02087af168e009458f8b3515b6017441b8f5f04b2264453b8a0515262c440ef80bd14260d7202ec0070f62014c02087af168e0094890811a80a7001c3d88b2b00821ebc5a38025163e1b747468c271976018456d85750b46201441b8a77162242bc891818b052a24dc4998c0717f6018c41e4041800e1ec43d78b47166a009436e8aef00822014426884f106e2cac15e91230b160f0c02982bf00ba377c0e7838705761a440508157167a2eb46d4893b132e1104510405d865231a415f8c2715b62cd454986d3060e06fc4e480b100ba2c442d38a77031600ec18d86d523d1017622d857f1e220e8c8be81d318e1014e89180070f622b6c3d78b4723be0e3c1d881010afe2c42020c0070f622bbc3d78b47166a009436e807d23be0bbc53b803f164a2a4c01d86d3042a0c54588836b1346046c02088cb136e2e2c5c283a3013501060ef8c35172e081c67f828f0e8e1cf43248bb680732e645c540119e5e0044046850d233900a60c0812101ea15342df401b96ea21f40ea81aa80171cdc00588410dba085c0ce400b800e1ebc59980070f5e006c0e481cf152200e40148b3b10922b640e881bf11261cdc005869f2002082c5a491f900821d5c5c487e11a620b6c56180011a8e01344cb88c923e9002e00387af003607240e78a91007200a459d884915b2224c5948a1b13ba294c0e881bf0e6e1abc36382690dbe2c741668aed008233344188ccf02ce0dd47838ac309ce014c8fa8aab118e0e9400588a902460d52029c58b1a6a017420282b5161e1e7c30987471a79010600387af15b22d248fc80408053212400387af15b2224c59486910106014c402883104d21b7c50c8b4916662c741668aed095a00a430b858b0b7a24a44578c07132a3fdc75d8b0f1586012620286fc8073001c3d78b33000e1ebc39b884900360744355820b1692000c40286a5039e2a4456c8893165207240df8029057e00e40208b8912f234c40004041800e1ebc59d87571652286c4ee8a530f622c7416686171b52265445488af0b7a16fc25784b30962045401e8ac30756325c091812106a600b41bb81ab009100e635286ab03a2073c39b80390ec2010411d875b2255010615f838d1a622dcc1b684eb06c900e642487371b722d8c38585d918c62e243ad80710a4e0ad43ce402996922b6455590a903be0c3c62c83c911921d5c4cb8b3b1ffe2c74690811e803721244498737000e1ebc00d8441042e000c599880510622d2401c8aab215200a43f085e30b0a2cec3ab8bd1132e21ac65e80410d621e9c80082e9014202a4099855080831b1c37083bc8053212400387af0e6e006c0018831042e00e48548b49100a2ccc1ba838d1e0e1f5c56184d10896137c020802905860b1403340418f5e286c4ee8a530f621ac43a987a516761d5c5e8899511520d541a981150456089c2ef8049163900e600387af0e6e006c10b800310622d244028b3310922b6444982bf00822bb48a6803900521b4c3588a910d2a1a4c800838705760e348d280a9158616dc1d5908523b1010615f8737042e000c4188b49100a2ccc22088930dbe374422486b10ea6072c17182e90fc2061434a8b3b064e02848d285e3171204cc2a882d1121e0c2c5fd8ca280730afc00387af0e6e006c10b800310622d244028b3310922b644498b29229a00a435887530d26400459d8c630eae1f84698837515860eac6a389ab132e26740698cbd10e61afc45a830d064e28b453a4029800e1ebc39b801b042e000c4188b49100a2ccc4248ad911262ca450d89dd14a609a434e8a19163a0b340c28b3b0c2e0dd41c68da9158626541d58e3a80371cdc4248893000e1ebc49d86b7000a1ad45948b330d8e09a437086df16761a548008b1d059a2a44576801b169247e430b8757021e21b458781d303be2aac07880d30b6e421200dc08715222ccc4248ad911262ca450d89dd14a61cdc6668831199e059c43483751e0e2b0c273800b155601740f782b501a21e7c3b2800880170e945bb9041118e232c46488a9172e38f41a985810c3208ac17e40078036370c00387a700162c0c0148afd0e6e20c4667800305aa1ad2014c01b1b86002c581802f15ee005c00382c3058a019c15f8a9d0f4e2be43bb86c9104e00e456583130052073c02080650e2a02243738bec81132bdc413877718aa0d140dd4065839e2bdc77d86b50dce112c56f8c55068a3c1c2ec86090f72178c0ac897d05d6) (q (ReplayFast.packedGroup 6 0xafc01590fd004e1b940e1806180da272406c80990f55009e00e8329005643f40208063057e009c65d8c270b66072c18381d100c2069c1cf82e5015605da030c7e500161ddc3368ccb000e1a44012810b139238543f380b1132e266c6038d2f0ab20e1458385e5160900ae00e8329005631a403080ad015230c4033869300d61abc225805a80c30ca46348cbb057e0aec17287d51392031c12e813900cd00ae00e8061004e1f94020800b0eee018c3368ccb057e0ca400780070d8e1b940128e1500fe22044e4806d0162068c78b87bb010645d408589971332266c6c28c07197a35946978077060a00ac2ac8e2d0332271c570835b0d7901fe0078041004e00741948ccb00c60184372802500fe0e7c6188f0703860b8405486b5089601cc033407f8fca38540e1800b0eee19b415f800705c6068406e81d10392019c4e480b10f561f8415385e322ea265c603855907a23bba031c2bf06520e5c4228beb16c2038461782e30dc607245fb85b2803b00741a08063072e211403480dd0fb9018e031801d2242009c3f2804100161ddc3368acd15a22b2400385770c3a002c6a78ad280c7009c3f2800f0712010400587770cda001c0128e6d1c2a265c4cd88c9180e34bc03186e30dca38dc24c8305240e040c67e85e5150e2ddc58b40638082009c3f2800b0eee19b400783891cda26646b28997197a301c46480251c2a00741a080632242025c182810b00fe073c7d785f503ae041c43d82eb0faa171a03fc00b0eee315c08181991a7a19c2031c3410aea1f2200ec02700fe002c0078041214a007404d861d0fca1ddc336838918da265c603855703fe0644464802504be0e2c22d8a5f14ca018c371833f039e0a646e882330f4e125204dc7e507121ddc33683a71192265c736401d80fe010485280270fca003c0058777108a214c0418e15003a05245368aa315760ee45ec8cf0803b1f9470a83ef214a002c3bb80070f621ebc40a8cc7132e26544cd8c07115222bc4a78d2f00563a0c0ff8c0f1c3e007450085e5031a32a428c810b01362a9c02f8092813720546788f61192e058203fc0270fca0104007800b000e1ec45038a3f138e2c1c55b8a9f102a01fc1f7884510a6020c4868e1516161794670874b0113265445488af129e06342de805f1f5212c4049407f801e2adc01383b9001601045838815214a1f943bb8007004a39b470a8b05133617946978384804f0104007800b0eee009c5898b07156e20bc0418db5150a01fc54f808905de2fa43e28a69159a0c340c5882d074a0a741ff88e7119246e2044ca9f105e36d45428b0b01fa02bc7d88acd07460c3c45e407f804e2c4c4178db5150a020c585801700e62c140078ab700822c1c4e38a3f140e002c3bb8329057e32ec62286c70dc603f403d8b09015e27247d885b315c22b341ba8f070746031c290882d053a13440338787084a25944b18cbd1152253c767835500be2dd203ec82d1a4901ce6a1859c804f0104007800b0eee001c0138073010601f40578db503fa00d452a8cb702f60a4203ec00f165a01fc00a8faf07d901ce0128805108a20bc5968b3704920fb48908af0804f0094020800b0eee009c37281cf1aaa072c3a9882f04622bc43658b36804f002c3bb8027108a07f403f402785da0094020800f0016001c0138805105e2b1c5968a9516422cdc12485e518560d3453c40278082332c15f8329004a003c0058777010632ec36386e3038608c40578d3500f60e8c6a18375073e272461880b10fb6178c03e802701122c64543809b00e5009e5048b2306a2116c013409b8a42022458b845b0e923c340fd8f1081131ddc27d891f180e2e5c49b8f531c5901f64df8a3713fe2acc5728ae315d2184c79384fa80e701cc56a8acf15a62b443a4845b087901ce14e807308b6156c48f8923172e21cc430835f07f101ce7b58b1716460fe47648f5a80cb2eac6024063940a0d0a029c8171a8d0106421821b00f20e7c618400b800e1ec43d7800b16822d0c0078ac100822c9c1b18843005e2c6c0418b4500a62c3431080631a8232ec5398aa90afa03cc4d68ad680c72c3436386e30d9e4342029c02f168a210c041800f03623cf42cf86c70dca3114598853902162a3c2088aa88083001c3d8800b16861ebc5a08041004a2c6c30b861300a62d14586882f19d5014e0298611001e185c3098b45161a20bc65b80831b6a01763ff828b00ba0ca401a877080bb0a2c87e87c5080a420403983e280a7195419d8397108a214c58d8617168a403c10980c10459010600580070f622d0c3d78b41001e2b040208a730b1e017436386e30dca2cc40128a8f163617940328053108a03f40418b4521a22ce43e381f31552077c1dc83151c8a2e640e340538082001c00587af16821ec45a18a730b1e01740128b1b0bca019487e86e315d61b94547803b16621b1c32a800f15822b5c029818b06362d1441787c7010616cc59c840500c601ce0e18d3480c72b5c5478a17149e276455491ab00c6449a032c6e315d61b94547803b16621b1c0078ac1142e293c4ec830d0f7a0cec194808315ae2aa48d591271672062c031c1df00c90176003800b008229cc2c787b116861ebc5a0800f1582285c52789d900ba2bac04b8b391662009458d85e500c60c3419d8329067e2b5c55491ab151e315c893818b03be) (ReplayFast.packedGroup 6 0x5b478f80750cf2102c2b6401399d60d0400387b1166a002c59e8013057e0cc400a816d1072448a009c0070f622cd40058b3d0e9233ac4028a930eee477c00982cb070232f456d80d512ca05ac0108b2a80230d0468d801105820b8c0e481a4802b33ac40280cf20a100461a08d1b19d62014372800f0d8e0044009804d01e20b1c69a4013800e1ec459e8a93166a002c8ef91d10596448c4a58ee91b0626da008c3411a36169c00780070f62002c008801301b63c52009cceb100a169c1a086e5008a009459a8aef0d6a07440e4912b080a3a9c3d58d350ad646ec16c8611097a044c02d8679032e2cac15e89b7077e33f2008cd1b0d4e1aac8a682e30f520b0c8dd8e13085a15bc2b580cd11de0022007c00b001e007400a80130d8e1b940088025008a0d0467585a7100a2114421882f02da009c00f8eab00820aa40c74041815a3a5a00fc6910e5a0e243bb83751e0e452c00f84df097a00148dd81c90121007e38587110e8e08941b38997132a266446488a91aca04c41a98df51561004e00a801d00161ddc080803f00d2007c1948013039e0e1c1ce802a8027007c61382bf0652007400a801302020c1c02689c904ba05da015c1cf1e71007e00e8101002a01a401587c5105e00fc0078097036200945928026802b0074007800b0eee1b8c8908d090b4606c4186833b1f820ca419f801f100a20bc019803908a211a423391bb0082155400a80b10ada193c0ba907f04c2361c0d9812705be30c40c286b6802b0e240058777000e005408590b1132e266c4ce88c9197a34bc43981310fde297c0bc8aa5153216c435e40418712201400587770f4a10140e487531ba21ac435982e9002a1c5422080a1021642c40b18997032a32f41128bb50d8900e610885370ad615c40378fb88057007c4178033003a00440d8800f012e007c417833f004d007e19f830d003a00440d8800f00161ddc0f880830f8615d42d18c5700ee009c00f861100560d7c7b5882d07a61d245318a99137627ec5198ab114fe2b3c6c885210076077c4a1894b1e1a22bc4a78d8308b2063402f8fa905e22dfc844402b80161ddc007833f0f86168c62b81b100ee15d4186802b00722af45698f5501963b2405340398016001c01c806d010900ae005800713e228a44d78a7d14fe2a2c52e8a8d150e1d240c585e50053198c49b8935197a22bc4a7818d008d009e00587770cda001c62b807708fe042c01385e500c5007e041800f00ba32da009c0130d2a2ee2008c0110d2a0b0c0e490fd0f7a01ec1cf8c3100061ad2008c0250dca1b8c363800f00161ddc0038011061a1ef419d832901060104159802b0cda0d7c7b5874900ee20b41e98a6315322ac453f8acf1b22007c29083b5128625241d1894f10e23f9c7d48e670a9e00a203bc13117324522015c0070dc60acc01286e50d8e002c015803900ee27c451489af14fe29ec5448a5d151a2a1c54087490bca14840408937119232f41798d1511be012e2c080b9016a0bf201cc3a307120e0c3ff8611010a00e41d28ab90bca012a042cac915aa2b3c6c885210bca38fc4a440778d8e002c036801f153101b614e803903be2e2c46588c9172e239c5bd83ad07fd00e618c8aa080571b945918abd14de39045698b1715163d540c590390bca31f200fc00b15aa2b4c53f80391b21004600e8a0b003a101401286e50dc61b1c2a9800f0016001c15980110d221a4c34d869f0386346c43d8067234a08b41ba8f070142021c84284d10f761f6c2f1802713ca00d46f585730c22192c004826d003e0d7c7b58029139e2914506838315762b945448b15037238f2014c7490eee20b41e98a63153226ec4fd8a33156229fc5678d910a4200ec18a81df12863c347bd88af129e116405c818d00be2e0200fc00705660094007800b0056007c4e98a1114922c8c55e8b17005232f47aa8e3c803f002c007802b000e0acc3a4804b17fe003c0058007003e25244a58d2f1b0633f4081404b95762ac45308a7d156628141e3402ba21a2afa014c9d314922a945378ae7165e2c5c5458a1d114e029200fc025001e002c00f80850331007e005801f1ee22a6a00fc6bd0d7e002c0038cfd08aa116449b8935127221ac44e88af1aca154476d801f08f600ac53e8a7f14f629745438a0500522da2015c02119fe2a62013c00b0eee1f94336838900ed004600e8405004a1b9437186c7001e002c3bb806d0f560b1403380990096201441787bb00560e24008809b004e178c03b81eb01ae15ba03bc00b0eee001c08590b1132e26644cd88c9197a359469781310206066467e807719fe05e204dcf0705aa1f5404d402797a60baa008c40500161ddc05082d700223aac013810b216202c44cb89990ade232465e8d6508a204c435e819880970b14055804b05ae3cbc3ef404b85d6012c1cf8c310fb502ae35482d50fb9012e1758f070096026e22586b481330e5c4228c4f045a3cbc35482ea80ff1ddc2048cc680ef002c0038a8b150e2a0430b8e3880db00742028d3480c72ae45678ae302d22a1a015c66d0dca1b8c53c8b21165a0f9456e4027800e0acc00587770216009c308856b08a200ac44f8899172e2fec35e91c1216100ae1c986170729009e00587770216001c1599175132e26644cd889d1aca34bc1c983950332179471c8663026e2b2200ec01d0652)))) (q (q (ReplayFast.packedGroup 6 0x2a456c85e30cfa19bc05080530ada265c2bd8a208027003c84f839d0e86004c3f0401d8dce0cf475640138bc6001c3d7800f213e01ac1ce81d10e860164220800b005e2d240088b3b0e9626b44348ad9100a19f433783ab00a6265c43588c900262a4400e848b23ea0afc45182e9034241b4050857b0aa10076007800b0eee1bba009c6c70dce26ac227853f085a15aa008c0070f5e003c84f802f1692002c378872d0d22020c1cc880515b2004475585fb0cfa19bc6ac8603163a092c0e8806b1cd21b1c750801d1586004c54886e716662bb422781f5086210b42b58b0e803b45cc0c3850b0eb5004e005829d000e1ebc00789dd14a61ec41d58053132a26644548d6519c61e1c26d872112b622141bc811d06a9004600780070f5e427c1cc8ad901062014348802f1692002c1ba838d073e2b0c1d5801114ea004c548829d06360fe447288e311522fec1a98d47044a1d1c5c14013800e1ebc007909f071a2b0c1d583750d221cb400581cf1df6001459986e7003d004600780070f5e427c1cc8ad9005e2d241c68ac30756020c3eb839f06ea2014348872d001600440098aab003a2a440e780051666007e8a6874f0e22014c1128e5c803b0dd414e8f3113de238c1128bfb17061d1c6a34013801e001c3d780131665005634881c9206202ec07880728027001c3d7800f064e0afc84f838d001600bc5a48083100a0e6456c87d70022025c5768ac307563c1c3bb8d690dde114422d8ef3161e112c3e685a1080a4662008c38d15860eac78383750d221cb42d5844d0a5603fc00284f115222ccc0e482db05c212f414e8e1b0e9e019c5558053018e2674086887302fe0ff2007c0112242001c3d8800f00262a4c00886e3002a34242d1830d06760ca43e18adb23be201400f801d22460ec400580070f62008c4648997125d008e1d88e6a803f004437180150b461f0c402800f1a120ca48ef80070f620cec56d830d0026010c53b8a9300161ddc59580390b1e062c59a802508a21b340ef82bd0d82250c4a4894b181234bc1018d830cd233a417a851501ca04d41f34015801e001c3d88a7700262a4c00886e300161ddc588857d002a2b6c00f8b2b1da2062c0118cbb10b2005c58f82950c2624dc49f8c0710e6156466f90388047002c3bb8ed1000e1ec45958adb14ee2c442be91df0232005c58f82bd068d007e00387b1001e2b6c2be80110dc616a4613812b23be448c6a5862100662c7a00ac00f000e1ec453b8011067643f400a88510df1005600780110dc60cec22980070f622c440058777218242bc00780110dc60cec229912307de001c2be87b100262a4c00a91df057e007c4cb8c0722de156200fc00f0016001c3d88ebc802b001c2be87b1143e295c00580bd19e20c544918c071b06265c7148f77171a1f9c1e08b3480270044371800f0016001c3d8833f039e0a648758de7016e342487e880514ee15d45958b110026114c6cd9123215e00542ac8c07132e31b44d29183167a1a440624015816202f48ef8387080e30da009c0070f622c44595857521d629dc14c8805067e002c3bb8adb10b2062c00b8295163e0af449b89350c26301c4578d250aae13ec2de91df08a202c425682bf070e30dc1958f4b0fea1fdc0748223093e144a008c0070f62003c0098b1100222bbc59a80151976477c1778a77007e08545928a92802b001c3d88025163e2cd42bc800b100a0f14891883916560af43098cd08027004400780070f622bbc0058777020200fc0098adb002a2a4c19f81cf03ae088c0158263070d005600580070f622cd43658025020229dc0fb801f002a22ec00e8d2f16560af41b7401d8b3e04aa009c007001e1ec4577801106763cf42298b35004a0072008c00f000e1ec4577800b0d8e1b9459a8a93002229dc009801500460cec79e883b1b162cac0f9852123be077c01382cb006e2cf2013c3150076164c4a4894b114221c41018d831cce081c178854f051e0e8c71080f48047001c3d8800f0dca2a4c59a86c715b6007c4598bc5001e1b1c00387b1166a1b945498adb003e22cc5b88a770636008c19482bf038643f413e4023800e1ec40078a930016477c4db82cb03be33fc17882c1167a1d1c1d185550d32101200fc0070f6229dc18d803b0016301467481bf03a6077c01191de802b001c3d88a771526009459a800b0eee448c394801d1e7a2b6c84a80150d7e33fc0e991df20120ca481383a3037e01943f4401580161ddc00387b1166a009400e8f3d212a448c5cb8999002a0b04832401da246002c3bb80070f622cac15e90c1003d00565cb89991296080c00387b1166a002c3bb872922462a4c56d9095180a1fa40df82ce8027001c00787b115de004453b86e515262cd4588821523be0ca415f81c321fa0182008c0070f62003c0128b1f0dca2a4c59a86c715de002c3bb8011162215e422d8013123e301c5cb89370cb21b046b7872903a6477c0b5900916560af41e78f5315b5004e00387b1004a2c7c6e089b9224605ac59540118dca0114012800f000e1ec459a86c715de002c67588050022004c00a91df003a3cf47748b2b057a448c00fc3c31c710076348837519d620141a086e515262cd456d8e1b158a0b042aa916b080a072411f852d08060a2438640158b4e33ac1a086e5057e345c06780f10662095c8b589c9036a) (q (ReplayFast.packedGroup 6 0x4241748c31234a02a40478d31056229d462485fb0c0619f43378025163a133c2b68f7f161e15ec4cb86211a96301c5558dc1171e2dca00ec00f000e1ebc84f80131586059c4258ad9100a0b041c6800b005e2d240088b3b0e96277452987b1003e34c42fd8d59163a092c0e8806b0d6a0ba4171830d003a2a4414e8023132a26744a788731f5200941fc814506f90096160838d05d20e8c8548c49011e228a011c0070f5e003c84f801315860e34160801f1a6235640e882e30bf62c743028167109620140088b3b005e2d240058f7f137a42a458783271fde1bf200fc00f213e001c3d780131586059c40282c1071a002c0178b4900222cec3a587150e821d0c00f86ad05d21db46248371074608947bf83010ded007e007909f000e1ebc0098ac302ce1f4c618884b100a0b041c68011167600bc5a4800b003e254c4cc8f7f074642a4624812f01be2c7435989bd03920124587401f801e427c618813f000e1ebc0098ac302ce1f4c3a187410e2a212c56c880505820e34005802f1692004459d874b13ba294c3d88c770dee0e8c1128f7f19da0dc44ce8b1d01be1db44398fa90d660b940e7830d15220a741fc824d06f9004e00580070f5e003c84f802f1692004459d874b0026265c01940138026002c00387af001e427c0178b4900222cec3a58655003e008c35786b50d8e00c40e781d11522356401d899513322674454894f1aca21cc02f802515b2205c671871919b2002c14e80070f5e003c4ee8a5306aa0fe41fe831b0282057c43f4025872e212c3f14023997a003c00387af00222cec84f802f1692002c3bb87150e8230c43a18f07027e008c0e78a91004e0094402881716662b64165819b1556312c1e58cbe804f0e8c1d583b915b22aac425819b1895009600580070f5e003c84f802f1692004459d874b0caa27745298f7f033e26544cc88a9129e359402f802519c60a7436c80270f09009600780070f5e004459d909f005e2d2450d89dd14a61ec456c884b18822c7425884af0125008e00f80130d66001c3d7800f213e00c43a08f07005e2ccc08b8b1d0046201403c4023801e427c61887150016001c3d7802f1692004459d874b17a2067c0128994803f001c3d7800f213e400400f874118621a8c7838108803f001c3d7800f213e00bc5a489ad15b20eac00588172002021c59986930d2a1e9c3d28cbd180e2324009834b00222cec4ee8a530eee006c621826b08a2008c2fd8d59163a07441ce801f10d20ba41718549084e19f4054919d14ea2c3c142862308c60c940168a908047001c3d7800f213e00bc5a489ad15b20eac0088b3b0016205c59980130036310c3a58053132a253c02f899d10e622a480087a70f4a286c4ee8a530bb21f84268837506aa0d4c08a822b0452008c35b8117163a048408e8b7510fa117c444402386ea073c1708a91013e0a748fa80c707f20c6c53a401b8d8e1b3435b81cf1521004e00580070f5e003c84f802f1692004459d874b14362774529877700263564011801b20021a8400185d90fc22ccc043803b100a13442268375132e26545768cbd1152253c3658d6904d60d541a9805f08aa11640d482750549006e00387af001e427c00d8023805e2d241d581888037006c00780070f5e008c58e909f0882062400580070f5e003c84f802f1692004459d874b14362774529881700a6067c4ca871b0e3222bc4a786fb045200dc2e185c10c4e18942f74037801e001c3d780111676002c84f802f16921d2c4a786fb045208ac50d89dd14a6048408e8b7510fa10ac444845f1665006e00780070f5e008c58e800b213e00bc5a4801116761d2c50d89dd14a612cc25884af006e06fc0e78a91135a2b641d58053132a22a44a7805f00720d4c1ab81430242006a01cc00b000e1ebc007909f005e2d240088b3b0e96014c4ca894f00be26646b288a9053a0eac40b84af096212cc32a8a1b13ba294c11586f316ea1e043c283550db20de42914037801e001c3d78023163a00dc0088b3b095e12cc84f80131ab2002c0178b490e96286c4ee8a530d6200c401d89951152253c02f803904562dd466c835480771d2c0298f7f15b220141cb87e2806300bc5a483ab07722b645558397057e00c201cc00f213e33641a94037801e001c3d780111676002c84f802f16921d2c38a8c310d5a00944ca803380a60622012c13f001e001c3d78011167612bc25884b30016427c0178b490e96286c4ee8a53115e253c02f86f710fa08ac114885f16ea222431385bf0a9a022c05980bf14ea2aac056911c8047003c84f80131ab2002c00387af005e2d240088b3b0e9619544ee8a5303e226b4865880515b2014c4cb8995133223244a78d6500be008c38a8c310faa1ab437a813f095a0094548829d19c6064c36c802789a613d42914025800e1ebc007909f23aa2c3c4d68ad9002200bc5a4800b0eee1ec41c38aab028e27f42eb8a7501fe2ef2011c00b000e1ebc007909f005e2d240088b3b0e9626b456c8053133a21cc4ca88a9132e22dc1d581f1100a432c0098d590caa286c52985d90fc23bec358844d09be0dd454881bf15da09548ea835506a60a7436c8c05161e08a41fe84570191004e2208013003f001c3d7800f213e0e740e8874300b2002c0178b4900222cec3a587a50f4e1a543499001135a176443482e9234a) (ReplayFast.packedGroup 6 0x2bb400d8449161e001465481cd1675008e56c8a91053a40043bb84750db23b8c6614021801e001c3d78ad916e247d200bc00f000e1ebc5558ad91522427c008800b0eee04141668b1d22be2ca400b8aed0db200844b28cbd19fe2cca00bc00f000e1ebc56c800b15220a74004909f073e04248008057155600443bb915f165216e400b8b0f003629d41a490fd052e0bac03381591f92119c2248eab0fc22b0c21f8b3b0e2a0e942568ed30dea2534471401d801e001c3d780111652286c4ee8a530cc635ac499401b873e015c2d280ad05d21ea46d191bb08ce112421f80050999005e00780070f5e002484f839f0212400456c801100161ddc8af8b291436277452985770c26349453a80ad00a20ba456182c300ce112400286b50d662cec38a86c71ad625846714009801e001c3d780111652006c00b8b1d004a2c3c3098b4d003a427c0e78a9100162ccc01186cd1a7a0afc5768009004e30c435186a90d5a030c69a80430b6a1402004c0070f5e003c0128b0f16660044594801b002e2c74309801d039e2a4400586cd169a34ec230846300460afc16680091586072450d89dd14a6427c3bb839705b6457c56c89c9016213ec48d891f180e22bc5cb89370b7e3b3c35f86570246218c0ee4027801e001c3d78011004a2d3400e8b0f039e2a440058b330d9a2ca400d8017163a184c69e8aed1a761184231845100460afc166909f039206fc4ee8a530fba1f84402883515b20a740138609018629d40c5831b0cc624dc45b8c070402156431189c4804f0afc27584e7206e0c9c17289c901f203ec2514025801e427c00d80170012001c3d781c9039e002c3bb840500460afc69a855520021a8c02680d305b60b7c3f0809f029e04ec32582f88047001c3d7800f039e2a440058b330d9a0074008801b002e0b3458e909f00122b0c5948a1b13ba294c5558cff1286252c457894f1b0647d456c8397106a020c3ee8b3b0e2a30c402f8fa907b61bdc09f8b7f0452325c30c8b64803b003c00387af00161d1c00e8b3b003f1d24599401d801e427c00d8017000e1ebc0048ac3039e2a440e481d1037e002c3968691010644ac3868835088a398c1208ad900e20a743ad86af0d8e0074555830f166632848fa401d9a6a038c20291928037003c00387af00162d24750800b001e001c3d7801116522d2440a8009213e006c59d872d0d22079c8958b1d059a12b419a401b8de2002c00780070f5e00445948b49102a002456181d1213e1ddc3d8801d07de0e5c00d80130f520afc58e8aab028e2e241dc85d70fc212b438a819e803b001c3d7800f169200445948a1b13ba294c84f800b0eee2b6442d83ab00a607c44ca8b1d059a22a4457894f0c2e325c37b8d1106a5006e00780070f5e004400481d1213e0fbc1cb8013163a2e243f086a3003625e4855401b801e004400387af03a2427c1cb800907de004c58e8b890fc21d04758813314ea30c409f871500162ca440a8ac31436277452987b119c2265c4ca899b180e22a44a78d2f00be1bd437b84ad0452006c2f88e5710ce236c1bf801d0776013c1aa862b022a2c3c29e85de803b003c00881330d46001c3d784f90aae25e4587401b8cc6060c33040138016003c00387af00222ca440a8ac31436277452987b10bca185c04487e68013003c00387af039207440088b29213e002c3bb8167071a0b04004872d0e8239fc59d8d5f0eda045458e82cd05ca004c42d8b49081a185c3a58c770b7e22444aa4013801e001c3d7909f00121cb459d86a302ce073c54881bf001620d456c829d002634d45998aab0e921b340ec4013801e001c3d7909f02ce20d456c81d103920024396838d1cfe00443a08d5f059a2c7408a8b3b0e2a20140e78a911652002c2028b0f0c262ccc2df874903d235944954009800e1ebc00782c1213e0e340b381cf152207240e881bf0022002c3bb8d311712004c00d8ad910b60a7400e814f00b613ac27086af0d8e002400f8023013a402c70288028047003c00387af037e073c0e881c9213e059c1c682c100160044009801b15b21ddc42d8a91053a0074698814f00b6138427586af0d8e002459d8d3516662aac3a481d8803f0b041c687f30fea3b3410f4009952236ec388870b203e1d1c3b48b33227600240ec817106162aaa00ec00f00161ddc84f80070f5e059c008801b10b62b6400981d11a622e2458e85e305820e340e78a9103922ca44ee8a531892324c2e885f307461fd41ee8aab00121eac385830f09e610142568b0f169a184c59985bd115e0f3200dc0070f5e002c007909f0022059c00981d11a622e2458e880505820e340e78a9103922ca441a8b490c2e006c62485d1074610343f582e5132e056465e805b09d61384357870b0d8e1d1c5998cff11e22aaa00dc00f000e1ebc0088b29213e34c45c48b1d0c2e178c0b38805001604540a785bf00b622bc27089950fce33843a3870b1675004e0e88d3117122c7440282c1071a073c54881c9037e2ca434890010d4a2ccc59d85d1003602540478013106a2d845a48aab0c2e435a009cb3b0e921ddc56c885b053a0764555854b07b241ec1214011800e1ebc007909f00262b0c00e801103a21a8c6ac8d308023002c3bb80070f5e003c84f802f0022007430590010d261a543d280131586059c4258ad9100a0b041c68b3b1692))) (q (ReplayFast.packedGroup 6 0x9401f800c802f2aac36c8b330e920b2c4a48cbd10e22594733877f0f0629d4402828f0672377200ac6b10d6e1a4c63187e0801b0e5c19b838703ad000e004800f000e1ebc0088b29213e002c3bb915f15b2041458e82cd000600341ba838d073a0e7c7838c31002a29d400d8a91064a005c35b802b089a00fa00bc00f000e1ebc84f8003057e002c00880090eee0414166800d073e30c41c6839d1e0e0054594915f15b22c741ba8a7500362a4419282970aaa2cec5998fdd15861b1c373801715da16dc308856d0419005615f8327223a02a480086b50d6211342258067206200540de83030506091200dc29d0b1e062c4f188eb1a5e0dbc3318aed0c22184c2268b0f0d6a1adc3d284912001003600387af001e000c15f801100161ddc84f8105059a2b648af80091652286c4ee838705d20b8c54880a1061a0c9c14e8a75026641640c5801b1586007481c8401047a0ea41bb83791c1200345e3401d800e1ebc007800b0eee427c008800300120afc17482e3064e416400d8ac30266028408282cd11ce21ac2a8800d88820034599401b82ce324c42d400d801e002400387af213e006c618810920021acc363813f0e2a001459d8ad900222ca400182bf05c60c9c53a818b0266002c1c38a91053a0c343bb8105059a2c748af8a1b13ba1d24006801711d225944b5861906ee32f469786391905006e00780070f5e427c00480051676000c15f82e905c60c9c82c83870022002c3bb8105163a2ca435a86b70f4a1a5434986c716661bbc8d2803d1586005c3088613141e2c3a00bc00b0e92003c00387af15b200445948a75031604cc3bb909f020a0b3458e915f1436277452980288007002c3bb800f213e001c3d78011020a002455580171862000c00c82e905c6061400286b50d6e2cec34a90011666023c0548749007a29d41a480231585006661887a70d6a0aa43f04003801e427c00b8c3100123c1c00187a705860b1408886b48007001c3d7800f213e0e345618375002e30c45558ad90022002c3bb915f001200643489001003e2ccc59d80031c361d2435b8a910046007453a4019800e1ebc007801b161e2aac56c909f071a2b0c1d28f0709a20dd4005801100121ddc08282cd002e30c48af8b290d6a1ac43d58441089a1b1c2028aed004e29d400c8a91053a0c3c4f78f31044a239c0de88c912090066003800f0f5e0044594858b001614843bb909f020a0b3456c915f001207dc80e80a10aa2243c48a801911a2359414d8353049e1e22013c18b06220fa200fc00f000e1ebc56c909f071a2b0c1d283750022002c3bb8105059a457c0048b290d2240045998b3b0e92386c548801d14ea062c188802307f637444758aed1a5e0dba00ec0a92039006e00780070f5e2aac56c909f071a2b0c1d28f07073a0dd400b8c3100161ddc008810522be00242a989190036400459980a91c364074548401b801e001c3d7800b0eee427c008810500120b342a9807316522c743098ac322be286c4ee8a530d6a113426f8aed1cfa33f459d8e3b1269005e00780070f5e427c004839f021240040108b3b001600445948ad90eee041458e82cd1556005c0128a75026600745878311031604fc8af8a1b13ba294c00d816705820144696885b22ce02840a58405003e34c4624837121ce1c541d1822509e61bdc4a8895512ae21ac44e8d2f10e61544077866907fe135c1234021873e01543968eab000a459c161813c803b184c03e401b800e1ebc005800f213e00241cf81092002005c59d801f15862b64555802514ea0c44008813300aa1ddc08282cd1652006c3d582e90142076c58784051666008c359801d088238042a88245121e06f45b889048037001c3d7800f0012427c1cf81090586019c3d4800b2002005c00d8b3b003e0084561802514ea2aac008877722be2ccc0118efb0d66007438a8449085a1fcc13d85b70ad5008e00780070f5e1b1c373802315d9009619e91528047001c3d78011001e002c3bb909f020a0b3456c8b2914362774529831106de24dc4648cbd1972237c02586bc803b003c00387af213e00241cf81092002005c00d8b330016007c5558ad915860e9402a813f00221ddc08282cd163a457c5948efb0d661c54220801d0c221854309861910062c3c0518d7f004a29d4011831108a203ac246821d03a61b145cc878c804b049413f81b7050d008e5558b29143627745298a7502663e740c5831105d202842a88bc7122e147c4e8401d800e1ebc008800f00161ddc84f8105059a2c7456c915f1652286c4ee8a531ad624cc67e8aed01fe29d4099818b0039008600780070f5e2cec84f801b1586005c004839f0022002c3bb8105059a2c7456c915f16521f743ef871502b20bac19e8a750266062c010801f0039008601a86111fce29543fd401b800e1ebc0078ac3002e002484f839f02124004555801100161ddc08282cd163a2b648af8b29143627745298b4910b63ffc30b8083132a01fc59d88af129e2bb43a58c970dce0a8c37b4017802e003c00387af15b2002c548829d0012015c55580110eee457c5948a7506923f245618021074a238c7694017801e427c00b80070f5e2aac56c8a91061e002c14e8009073e042480080110eee041458e915f1652286c4ee80ad00a20ba456182c3074a019c010893312c2238c79883770046) (q (ReplayFast.packedGroup 4 0x3c84f8003072e002400880170f4e003475580bb00421822006c0070f5e003c00b82c115860b1416187a90f4e2aac84f8003072e002c3bb87b11676003438a8c31003a403c00a87df169220143a583b90036067c58e84ad028e04a464e401d8002003c00686a7213e1d0c61880070f5e000c1cb800b0eee1f4c5c4815502b22c7424e801b1692007410c8dec803b019c6fe8fa50ff5006e00183ef00161d2c0094017801e427c0018397001200448a382e30672416400e8017003500763968691000a02ec0c2401b8006001c3d7800f0012451c84f839705c60ce482c8b3b001a1c54618916700290036007909f00060e5c7a3800100060fbc00387af001e002c5a4874b0026045c58e4001801e427c00387af00060e5c00480111652002c3bb87b10ea6003400d86b10d6e1e943d39001089a1f740c2914705c6023c0468d07081a051c62482c90ae6000200dc0070f5e002c007909f00222ca40048003001a1d4c1cb87150e8230c43a18d0702124004359844900ce0b0c634914722ce3ac482c8015002f304c0b340158016003c00387af1676427c001900f16921d2c0088b29102a2aac1f787770f622b0c00983b9163a067c0a38f42801b1d4c59d839715da14842c580150e2a1d04618810920021acc2208d07001a005c548400d872e) (ReplayFast.packedGroup 2 0x7909f0012000c1cb8001057e42ca000c001001e427c00387af00060e5c1f780090022002c0068741002a001435a8b3b0f4e1a54800807b05d22ccc134808f106a1d2458e803d00262d2200ac00f213e00343a080570002000c1cb80090022432c00c8184801b)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1602 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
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
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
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
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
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
  intro h58 h90 h106 h114 h115 h123 h125
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1095575 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3261 u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z973,Z3956,Z973,Z973⟩,Z1613,Z2365⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3375,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1148 71),Z4036,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1821,Z2475⟩,⟨⟨Z563,Z3656,Z563,Z563⟩,⟨Z1365,(R Z4121 u106 106),Z1365,Z1365⟩,(R u71 Z1991 71),Z2736⟩,⟨⟨Z745,Z3866,Z745,Z745⟩,(R u90 Z1508 90),Z2229,Z2881⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3278,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1002,Z3976,Z1002,Z1002⟩,Z1638,Z2394⟩,⟨⟨Z421,Z3437,Z421,Z421⟩,⟨Z1187,Z4068,Z1187,Z1187⟩,Z1846,(R u114 Z2573 114)⟩,⟨⟨Z596,Z3722,Z596,Z596⟩,⟨Z1395,Z4139,Z1395,Z1395⟩,Z2028,(R Z2778 u50 50)⟩,⟨⟨Z787,Z3897,Z787,Z787⟩,Z1531,Z2256,Z2910⟩⟩,⟨⟨⟨Z187,Z3301,Z187,Z187⟩,⟨(R Z1051 u69 69),Z3996,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1693,Z2420⟩,⟨⟨Z490,Z3545,Z490,Z490⟩,⟨(R u121 (R u90 Z1249 90) 121),Z4086,(R u121 (R u90 Z1249 90) 121),(R u121 (R u90 Z1249 90) 121)⟩,Z1889,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u6 Z635 6),Z3784,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u90 Z1417 90),Z4162,(R u90 Z1417 90),(R u90 Z1417 90)⟩,(R u121 Z2106 121),(R u114 Z2796 114)⟩,⟨⟨(R u90 Z873 90),Z3916,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1558,(R (R Z2301 u41 41) u61 61),Z3098⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3318,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1095 70),Z4018,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1760,Z2456⟩,⟨⟨Z527,Z3613,Z527,Z527⟩,⟨(R u90 Z1312 90),Z4103,(R u90 Z1312 90),(R u90 Z1312 90)⟩,(R u70 Z1940 70),(R u114 Z2686 114)⟩,⟨⟨(R u7 Z691 7),Z3826,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1462,Z2201,Z2835⟩,⟨⟨Z911,Z3935,Z911,Z911⟩,Z1579,(R Z2328 u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3266,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z977,Z3960,Z977,Z977⟩,Z1618,(R Z2377 u106 106)⟩,⟨⟨(R u1 Z379 1),Z3382,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1155 71),Z4040,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1827,Z2484⟩,⟨⟨Z574,Z3665,Z574,Z574⟩,⟨(R Z1373 u123 123),(R Z4126 u115 115),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1999 71),Z2745⟩,⟨⟨Z755,Z3875,Z755,Z755⟩,(R u90 Z1512 90),Z2233,Z2885⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3282,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1019,Z3981,Z1019,Z1019⟩,(R u1 Z1653 1),Z2399⟩,⟨⟨(R u90 Z450 90),Z3467,(R u90 Z450 90),(R u90 Z450 90)⟩,⟨Z1194,Z4073,Z1194,Z1194⟩,Z1850,(R u114 Z2580 114)⟩,⟨⟨Z610,Z3737,Z610,Z610⟩,⟨(R u90 Z1405 90),Z4144,(R u90 Z1405 90),(R u90 Z1405 90)⟩,Z2045,Z2782⟩,⟨⟨(R u1 Z804 1),Z3902,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1537,Z2266,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3305,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1056 u69 69),(R Z4003 u115 115),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u114 Z1722 114),Z2425⟩,⟨⟨Z504,Z3575,Z504,Z504⟩,⟨(R u121 Z1257 121),Z4090,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R Z1900 u69 69),Z2652⟩,⟨⟨(R u70 Z661 70),Z3791,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1426,Z4166,Z1426,Z1426⟩,(R u58 Z2131 58),Z2807⟩,⟨⟨(R u114 (R u90 Z880 90) 114),Z3920,(R u114 (R u90 Z880 90) 114),(R u114 (R u90 Z880 90) 114)⟩,Z1564,Z2306,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3328,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1103 70),Z4022,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1777,Z2461⟩,⟨⟨Z534,Z3617,Z534,Z534⟩,⟨(R (R u90 Z1320 90) u122 122),Z4108,(R (R u90 Z1320 90) u122 122),(R (R u90 Z1320 90) u122 122)⟩,(R u70 Z1947 70),Z2690⟩,⟨⟨Z709,Z3830,Z709,Z709⟩,Z1471,Z2214,Z2846⟩,⟨⟨Z926,Z3940,Z926,Z926⟩,Z1584,Z2332,(R (R Z3233 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3270,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z987,(R Z3967 u115 115),Z987,Z987⟩,Z1623,Z2382⟩,⟨⟨(R u65 Z402 65),Z3388,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1168,Z4045,Z1168,Z1168⟩,Z1833,(R u121 (R u114 Z2519 114) 121)⟩,⟨⟨Z578,Z3708,Z578,Z578⟩,⟨Z1381,Z4130,Z1381,Z1381⟩,(R u71 Z2004 71),(R Z2751 u125 125)⟩,⟨⟨Z769,Z3880,Z769,Z769⟩,Z1517,Z2237,Z2896⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3292,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1034,Z3988,Z1034,Z1034⟩,(R u65 Z1675 65),Z2411⟩,⟨⟨Z474,Z3498,Z474,Z474⟩,⟨Z1204,Z4077,Z1204,Z1204⟩,Z1866,(R (R u114 Z2589 114) u122 122)⟩,⟨⟨Z619,Z3756,Z619,Z619⟩,⟨Z1409,(R Z4154 u115 115),Z1409,Z1409⟩,Z2054,(R u114 Z2786 114)⟩,⟨⟨(R u65 Z826 65),Z3906,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1541,(R Z2270 u106 106),(R u58 (R u57 Z2952 57) 58)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3309,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1069 6),Z4008,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1746,Z2433⟩,⟨⟨Z512,Z3589,Z512,Z512⟩,⟨(R u90 Z1296 90),Z4094,(R u90 Z1296 90),(R u90 Z1296 90)⟩,Z1905,Z2656⟩,⟨⟨(R u70 Z670 70),Z3805,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1449 u25 25),(R Z2139 u41 41),Z2812⟩,⟨⟨(R u114 (R u90 Z889 90) 114),Z3924,(R u114 (R u90 Z889 90) 114),(R u114 (R u90 Z889 90) 114)⟩,Z1569,Z2313,(R Z3182 u61 61)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3337,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1118 7),Z4027,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1797 u115 115),Z2465⟩,⟨⟨Z551,Z3623,Z551,Z551⟩,⟨(R (R Z1344 u25 25) u59 59),Z4112,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z1952,Z2700⟩,⟨⟨(R u71 Z723 71),Z3854,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1479 u125 125),(R Z2221 u123 123),(R Z2855 u115 115)⟩,⟨⟨(R Z948 u115 115),Z3945,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1589,Z2340,(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3274,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z998,Z3972,Z998,Z998⟩,Z1634,Z2386⟩,⟨⟨(R u65 Z409 65),Z3432,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1176,Z4064,Z1176,Z1176⟩,Z1839,(R u121 Z2532 121)⟩,⟨⟨Z584,Z3716,Z584,Z584⟩,⟨Z1385,Z4135,Z1385,Z1385⟩,Z2019,Z2756⟩,⟨⟨Z778,Z3884,Z778,Z778⟩,Z1522,Z2241,Z2906⟩⟩,⟨⟨⟨Z141,Z3296,Z141,Z141⟩,⟨Z1041,Z3992,Z1041,Z1041⟩,(R u65 Z1682 65),Z2415⟩,⟨⟨Z480,Z3512,Z480,Z480⟩,⟨Z1213,Z4081,Z1213,Z1213⟩,Z1880,Z2604⟩,⟨⟨(R Z628 u69 69),Z3761,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u90 Z1413 90),Z4158,(R u90 Z1413 90),(R u90 Z1413 90)⟩,Z2062,(R u114 Z2791 114)⟩,⟨⟨(R u65 Z835 65),Z3912,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1547,Z2276,(R Z3077 u59 59)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3314,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1086 70),Z4012,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1752,Z2445⟩,⟨⟨Z522,Z3596,Z522,Z522⟩,⟨(R u90 Z1303 90),Z4099,(R u90 Z1303 90),(R u90 Z1303 90)⟩,(R u6 Z1920 6),Z2666⟩,⟨⟨(R u70 Z677 70),Z3810,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1455,(R (R Z2193 u41 41) u59 59),Z2818⟩,⟨⟨Z902,Z3931,Z902,Z902⟩,Z1573,Z2324,Z3204⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3352,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1139 71),Z4031,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1801,Z2471⟩,⟨⟨Z555,Z3651,Z555,Z555⟩,⟨Z1353,(R (R Z4117 u106 106) u115 115),Z1353,Z1353⟩,(R u7 Z1971 7),(R Z2724 u61 61)⟩,⟨⟨(R u71 Z730 71),Z3861,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1484,Z2225,Z2867⟩,⟨⟨Z957,Z3952,Z957,Z957⟩,Z1609,Z2357,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3263 u123 123) u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z974,(R Z3957 u106 106),Z974,Z974⟩,Z1614,Z2369⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3376,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1150 71),(R Z4037 u106 106),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1823,Z2477⟩,⟨⟨Z564,Z3658,Z564,Z564⟩,⟨(R Z1370 u123 123),(R Z4122 u106 106),(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u71 Z1993 71),Z2738⟩,⟨⟨Z746,Z3868,Z746,Z746⟩,Z1509,Z2230,Z2882⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3279,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1003,Z3977,Z1003,Z1003⟩,Z1639,Z2395⟩,⟨⟨Z425,Z3439,Z425,Z425⟩,⟨Z1190,Z4069,Z1190,Z1190⟩,Z1847,(R u114 Z2574 114)⟩,⟨⟨Z599,Z3724,Z599,Z599⟩,⟨(R u90 Z1402 90),(R Z4141 u115 115),(R u90 Z1402 90),(R u90 Z1402 90)⟩,Z2033,(R Z2779 u50 50)⟩,⟨⟨Z789,Z3898,Z789,Z789⟩,Z1534,Z2257,Z2911⟩⟩,⟨⟨⟨Z188,Z3302,Z188,Z188⟩,⟨(R Z1053 u69 69),Z3998,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1695,Z2421⟩,⟨⟨Z493,Z3546,Z493,Z493⟩,⟨(R u121 (R u90 Z1251 90) 121),Z4087,(R u121 (R u90 Z1251 90) 121),(R u121 (R u90 Z1251 90) 121)⟩,Z1890,(R Z2619 u59 59)⟩,⟨⟨(R u6 Z641 6),Z3786,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1419,Z4163,Z1419,Z1419⟩,(R u121 Z2107 121),(R u114 Z2797 114)⟩,⟨⟨(R u114 Z875 114),(R Z3917 u106 106),(R u114 Z875 114),(R u114 Z875 114)⟩,Z1561,(R (R Z2302 u41 41) u61 61),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3319,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1097 70),Z4019,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1763,Z2458⟩,⟨⟨Z528,Z3614,Z528,Z528⟩,⟨(R (R u90 Z1317 90) u122 122),Z4104,(R (R u90 Z1317 90) u122 122),(R (R u90 Z1317 90) u122 122)⟩,(R u70 Z1941 70),(R u114 Z2687 114)⟩,⟨⟨(R u7 Z697 7),Z3827,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1465,Z2203,Z2836⟩,⟨⟨Z913,Z3936,Z913,Z913⟩,Z1581,Z2329,(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3267,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z981,Z3962,Z981,Z981⟩,Z1619,(R Z2378 u106 106)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3384,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u71 Z1156 71),(R Z4042 u115 115),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1828,Z2485⟩,⟨⟨Z575,Z3670,Z575,Z575⟩,⟨(R Z1374 u123 123),Z4127,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u71 Z2000 71),(R Z2747 u125 125)⟩,⟨⟨Z758,Z3876,Z758,Z758⟩,(R u90 Z1513 90),Z2234,Z2886⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3283,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1022,Z3982,Z1022,Z1022⟩,(R (R Z1661 u41 41) u49 49),Z2401⟩,⟨⟨(R u90 Z453 90),Z3470,(R u90 Z453 90),(R u90 Z453 90)⟩,⟨Z1196,Z4074,Z1196,Z1196⟩,Z1851,(R u114 Z2583 114)⟩,⟨⟨Z612,Z3738,Z612,Z612⟩,⟨Z1406,Z4145,Z1406,Z1406⟩,Z2048,Z2783⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3903,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1538,Z2267,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3306,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1057,(R Z4004 u115 115),Z1057,Z1057⟩,(R u114 Z1725 114),Z2427⟩,⟨⟨Z506,Z3577,Z506,Z506⟩,⟨(R u121 Z1258 121),(R Z4091 u106 106),(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R Z1901 u69 69),Z2653⟩,⟨⟨(R u70 Z664 70),Z3792,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1428,Z4167,Z1428,Z1428⟩,Z2135,Z2808⟩,⟨⟨(R u90 Z882 90),Z3921,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1565,Z2307,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3331,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1105,Z4023,Z1105,Z1105⟩,Z1783,Z2462⟩,⟨⟨Z537,Z3618,Z537,Z537⟩,⟨(R (R u90 Z1321 90) u122 122),Z4109,(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,(R u70 Z1949 70),Z2691⟩,⟨⟨(R u71 Z714 71),Z3831,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1476 u125 125),(R Z2217 u123 123),Z2847⟩,⟨⟨Z929,Z3941,Z929,Z929⟩,Z1585,Z2333,(R (R Z3234 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3271,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z993,(R Z3968 u115 115),Z993,Z993⟩,Z1626,Z2383⟩,⟨⟨(R u65 Z403 65),Z3390,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1170,Z4046,Z1170,Z1170⟩,Z1835,(R u121 (R u114 Z2522 114) 121)⟩,⟨⟨Z579,Z3710,Z579,Z579⟩,⟨Z1382,Z4131,Z1382,Z1382⟩,Z2005,(R Z2752 u125 125)⟩,⟨⟨Z772,Z3881,Z772,Z772⟩,(R u90 Z1518 90),Z2238,Z2902⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3293,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1035,Z3989,Z1035,Z1035⟩,(R u65 Z1676 65),Z2412⟩,⟨⟨Z475,Z3508,Z475,Z475⟩,⟨Z1207,Z4078,Z1207,Z1207⟩,Z1869,(R (R u114 Z2591 114) u122 122)⟩,⟨⟨Z622,Z3758,Z622,Z622⟩,⟨Z1410,(R Z4155 u115 115),Z1410,Z1410⟩,Z2059,Z2787⟩,⟨⟨(R u65 Z828 65),Z3909,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1544,(R Z2271 u106 106),(R u58 (R (R Z2972 u26 26) u50 50) 58)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3310,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1073 6),Z4009,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1748,Z2434⟩,⟨⟨Z516,Z3591,Z516,Z516⟩,⟨(R u90 Z1297 90),(R Z4096 u115 115),(R u90 Z1297 90),(R u90 Z1297 90)⟩,(R u6 Z1909 6),Z2657⟩,⟨⟨(R u70 Z673 70),Z3806,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1450 u25 25) u61 61),Z2170,Z2813⟩,⟨⟨Z898,(R Z3927 u115 115),Z898,Z898⟩,Z1570,Z2315,Z3198⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3339,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1120 7),Z4028,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1798 u115 115),Z2467⟩,⟨⟨Z552,Z3637,Z552,Z552⟩,⟨(R (R Z1345 u25 25) u59 59),(R Z4113 u106 106),(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z1958,Z2710⟩,⟨⟨(R u71 Z726 71),Z3858,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1480 u125 125),(R Z2222 u123 123),(R Z2857 u115 115)⟩,⟨⟨(R Z949 u115 115),Z3946,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1595,Z2341,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3275,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z999,Z3973,Z999,Z999⟩,Z1635,Z2387⟩,⟨⟨(R u65 Z411 65),Z3433,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1178,Z4065,Z1178,Z1178⟩,Z1840,(R u114 Z2568 114)⟩,⟨⟨Z587,Z3718,Z587,Z587⟩,⟨Z1392,Z4136,Z1392,Z1392⟩,Z2022,Z2757⟩,⟨⟨Z781,Z3885,Z781,Z781⟩,Z1523,Z2242,Z2907⟩⟩,⟨⟨⟨Z161,Z3297,Z161,Z161⟩,⟨Z1043,(R Z3993 u106 106),Z1043,Z1043⟩,(R u65 Z1684 65),Z2416⟩,⟨⟨Z481,Z3514,Z481,Z481⟩,⟨Z1214,Z4082,Z1214,Z1214⟩,Z1883,Z2613⟩,⟨⟨(R Z630 u69 69),Z3762,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u90 Z1414 90),Z4159,(R u90 Z1414 90),(R u90 Z1414 90)⟩,Z2063,(R u114 Z2792 114)⟩,⟨⟨(R u65 Z837 65),Z3913,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1549,Z2285,Z3095⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3315,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1089 70),Z4014,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1754,Z2449⟩,⟨⟨Z524,Z3602,Z524,Z524⟩,⟨(R u90 Z1306 90),Z4100,(R u90 Z1306 90),(R u90 Z1306 90)⟩,(R u6 Z1921 6),Z2667⟩,⟨⟨(R u70 Z679 70),Z3816,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1456,(R (R Z2194 u41 41) u59 59),Z2819⟩,⟨⟨Z903,Z3932,Z903,Z903⟩,Z1575,(R Z2325 u125 125),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3353,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1142 71),Z4033,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1803,Z2472⟩,⟨⟨Z557,Z3652,Z557,Z557⟩,⟨Z1354,(R Z4118 u106 106),Z1354,Z1354⟩,(R u7 Z1976 7),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u71 Z732 71),Z3862,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1485,Z2226,Z2869⟩,⟨⟨Z959,Z3953,Z959,Z959⟩,Z1610,Z2358,(R (R Z3258 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3264,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z975,(R Z3958 u106 106),Z975,Z975⟩,Z1616,Z2371⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3378,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1152 71),Z4038,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1824,Z2482⟩,⟨⟨Z566,Z3660,Z566,Z566⟩,⟨(R Z1371 u123 123),Z4123,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u71 Z1994 71),Z2739⟩,⟨⟨Z749,Z3873,Z749,Z749⟩,Z1510,Z2231,Z2883⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3280,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1004,Z3978,Z1004,Z1004⟩,Z1640,Z2396⟩,⟨⟨Z434,Z3443,Z434,Z434⟩,⟨Z1191,(R Z4071 u115 115),Z1191,Z1191⟩,Z1848,(R u114 Z2577 114)⟩,⟨⟨(R Z602 u5 5),Z3733,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u90 Z1403 90),Z4142,(R u90 Z1403 90),(R u90 Z1403 90)⟩,Z2039,(R u114 Z2780 114)⟩,⟨⟨Z790,Z3900,Z790,Z790⟩,Z1535,Z2258,(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z189,Z3303,Z189,Z189⟩,⟨(R Z1054 u69 69),Z3999,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1704,Z2422⟩,⟨⟨Z500,Z3572,Z500,Z500⟩,⟨(R u121 (R u90 Z1252 90) 121),Z4088,(R u121 (R u90 Z1252 90) 121),(R u121 (R u90 Z1252 90) 121)⟩,Z1892,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u6 Z647 6),Z3787,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1420,Z4164,Z1420,Z1420⟩,(R u121 Z2109 121),Z2803⟩,⟨⟨(R u90 Z876 90),(R Z3918 u106 106),(R u90 Z876 90),(R u90 Z876 90)⟩,Z1562,Z2303,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3320,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1099 70),Z4020,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1772,Z2459⟩,⟨⟨Z529,Z3615,Z529,Z529⟩,⟨(R (R u90 Z1318 90) u122 122),Z4105,(R (R u90 Z1318 90) u122 122),(R (R u90 Z1318 90) u122 122)⟩,(R u70 Z1944 70),(R u114 Z2688 114)⟩,⟨⟨(R u7 Z703 7),Z3828,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1466,Z2205,Z2840⟩,⟨⟨Z916,Z3937,Z916,Z916⟩,Z1582,Z2330,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3268,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z984,Z3963,Z984,Z984⟩,Z1620,(R Z2380 u106 106)⟩,⟨⟨(R u65 Z396 65),Z3385,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1158,Z4043,Z1158,Z1158⟩,Z1829,Z2486⟩,⟨⟨Z576,Z3696,Z576,Z576⟩,⟨Z1375,Z4128,Z1375,Z1375⟩,(R u71 Z2002 71),(R Z2748 u125 125)⟩,⟨⟨Z760,Z3878,Z760,Z760⟩,(R u90 Z1514 90),Z2235,Z2888⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3284,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1025 u5 5),Z3986,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1670 65),Z2409⟩,⟨⟨(R u90 Z459 90),Z3472,(R u90 Z459 90),(R u90 Z459 90)⟩,⟨Z1200,Z4075,Z1200,Z1200⟩,Z1852,(R u114 Z2586 114)⟩,⟨⟨Z613,Z3739,Z613,Z613⟩,⟨Z1407,Z4146,Z1407,Z1407⟩,Z2049,(R u114 Z2784 114)⟩,⟨⟨(R u65 Z821 65),Z3904,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1539,Z2268,(R u58 (R u57 Z2947 57) 58)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3307,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1065 6),Z4006,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u114 Z1731 114),Z2430⟩,⟨⟨Z507,Z3578,Z507,Z507⟩,⟨(R u121 Z1260 121),Z4092,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1902 u69 69),Z2654⟩,⟨⟨(R u70 Z667 70),Z3801,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1431,(R u58 Z2136 58),Z2810⟩,⟨⟨(R u114 Z884 114),Z3922,(R u114 Z884 114),(R u114 Z884 114)⟩,Z1566,Z2309,Z3158⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3333,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1110,Z4024,Z1110,Z1110⟩,(R Z1795 u115 115),Z2463⟩,⟨⟨Z549,Z3619,Z549,Z549⟩,⟨Z1322,Z4110,Z1322,Z1322⟩,(R u70 Z1950 70),Z2693⟩,⟨⟨(R u71 Z720 71),Z3832,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1477 u125 125),(R Z2219 u123 123),(R Z2853 u115 115)⟩,⟨⟨Z935,Z3942,Z935,Z935⟩,Z1586,Z2335,(R Z3235 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3272,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z994,Z3970,Z994,Z994⟩,Z1628,Z2384⟩,⟨⟨(R u65 Z405 65),Z3403,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1172,Z4047,Z1172,Z1172⟩,Z1836,(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨Z580,Z3712,Z580,Z580⟩,⟨Z1383,Z4132,Z1383,Z1383⟩,Z2011,Z2753⟩,⟨⟨Z775,Z3882,Z775,Z775⟩,(R u90 Z1519 90),Z2239,Z2903⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3294,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1037,Z3990,Z1037,Z1037⟩,(R u65 Z1679 65),Z2413⟩,⟨⟨Z477,Z3509,Z477,Z477⟩,⟨Z1210,(R Z4079 u106 106),Z1210,Z1210⟩,(R Z1874 u5 5),(R (R u114 Z2592 114) u122 122)⟩,⟨⟨Z625,Z3759,Z625,Z625⟩,⟨Z1411,(R Z4156 u115 115),Z1411,Z1411⟩,Z2060,Z2788⟩,⟨⟨(R u65 Z830 65),Z3910,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1545,(R Z2272 u106 106),Z3052⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3311,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1074 6),Z4010,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1749,Z2435⟩,⟨⟨Z519,Z3593,Z519,Z519⟩,⟨(R u90 Z1300 90),Z4097,(R u90 Z1300 90),(R u90 Z1300 90)⟩,(R u6 Z1915 6),Z2664⟩,⟨⟨(R u70 Z674 70),Z3808,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1451 u25 25) u61 61),Z2177,Z2814⟩,⟨⟨Z899,(R Z3928 u115 115),Z899,Z899⟩,Z1571,Z2320,Z3199⟩⟩,⟨⟨⟨Z315,Z3341,Z315,Z315⟩,⟨(R u7 Z1122 7),Z4029,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1799,Z2468⟩,⟨⟨Z553,Z3641,Z553,Z553⟩,⟨(R (R Z1346 u25 25) u59 59),(R Z4114 u106 106),(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u7 Z1962 7),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R u71 Z727 71),Z3859,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1481,Z2223,(R Z2858 u115 115)⟩,⟨⟨(R Z950 u115 115),Z3950,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1602,Z2342,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3276,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1000,Z3974,Z1000,Z1000⟩,Z1636,Z2388⟩,⟨⟨(R u65 Z412 65),Z3434,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1181,(R Z4066 u106 106),Z1181,Z1181⟩,Z1841,(R u114 Z2570 114)⟩,⟨⟨Z590,Z3719,Z590,Z590⟩,⟨Z1393,Z4137,Z1393,Z1393⟩,Z2023,Z2767⟩,⟨⟨Z784,Z3886,Z784,Z784⟩,(R u90 Z1525 90),Z2243,Z2908⟩⟩,⟨⟨⟨Z162,Z3299,Z162,Z162⟩,⟨Z1045,(R Z3994 u106 106),Z1045,Z1045⟩,(R u65 Z1685 65),Z2418⟩,⟨⟨Z484,Z3515,Z484,Z484⟩,⟨Z1215,(R Z4084 u115 115),Z1215,Z1215⟩,Z1884,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R Z632 u69 69),Z3763,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R u90 Z1415 90),Z4160,(R u90 Z1415 90),(R u90 Z1415 90)⟩,(R u121 Z2102 121),Z2793⟩,⟨⟨Z840,Z3914,Z840,Z840⟩,Z1550,(R (R Z2297 u41 41) u61 61),Z3096⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3316,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1091 70),Z4015,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1757,Z2453⟩,⟨⟨Z525,Z3603,Z525,Z525⟩,⟨(R u90 Z1307 90),Z4101,(R u90 Z1307 90),(R u90 Z1307 90)⟩,(R u70 Z1935 70),(R u114 Z2684 114)⟩,⟨⟨Z682,Z3817,Z682,Z682⟩,Z1457,(R Z2195 u59 59),Z2823⟩,⟨⟨Z905,Z3933,Z905,Z905⟩,Z1576,(R Z2326 u125 125),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3372,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1144 71),Z4034,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1804,Z2473⟩,⟨⟨Z559,Z3653,Z559,Z559⟩,⟨Z1356,(R Z4119 u106 106),Z1356,Z1356⟩,(R u7 Z1978 7),Z2727⟩,⟨⟨Z735,Z3863,Z735,Z735⟩,(R Z1506 u26 26),Z2227,Z2878⟩,⟨⟨Z968,Z3954,Z968,Z968⟩,Z1611,Z2359,(R (R Z3259 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3265,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z976,Z3959,Z976,Z976⟩,Z1617,(R Z2376 u106 106)⟩,⟨⟨Z368,Z3380,Z368,Z368⟩,⟨(R u71 Z1153 71),Z4039,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1825,Z2483⟩,⟨⟨Z568,Z3663,Z568,Z568⟩,⟨(R Z1372 u123 123),Z4124,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u71 Z1997 71),Z2742⟩,⟨⟨Z752,Z3874,Z752,Z752⟩,Z1511,Z2232,Z2884⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3281,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1013,Z3980,Z1013,Z1013⟩,(R u1 Z1644 1),Z2398⟩,⟨⟨Z448,Z3463,Z448,Z448⟩,⟨Z1193,Z4072,Z1193,Z1193⟩,Z1849,(R u114 Z2579 114)⟩,⟨⟨Z607,Z3735,Z607,Z607⟩,⟨(R u90 Z1404 90),Z4143,(R u90 Z1404 90),(R u90 Z1404 90)⟩,Z2043,Z2781⟩,⟨⟨Z791,Z3901,Z791,Z791⟩,Z1536,Z2259,(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z190,Z3304,Z190,Z190⟩,⟨(R Z1055 u69 69),Z4000,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1718 u50 50),Z2424⟩,⟨⟨Z503,Z3574,Z503,Z503⟩,⟨(R u121 Z1255 121),Z4089,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1895,Z2647⟩,⟨⟨(R u6 Z648 6),Z3789,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1421,Z4165,Z1421,Z1421⟩,(R Z2112 u106 106),Z2806⟩,⟨⟨(R u114 Z878 114),Z3919,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1563,Z2304,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3321,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1100 70),(R Z4021 u106 106),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1774,Z2460⟩,⟨⟨Z533,Z3616,Z533,Z533⟩,⟨(R (R u90 Z1319 90) u122 122),(R Z4107 u115 115),(R (R u90 Z1319 90) u122 122),(R (R u90 Z1319 90) u122 122)⟩,(R u70 Z1946 70),(R u114 Z2689 114)⟩,⟨⟨(R u7 Z704 7),Z3829,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1468,Z2209,Z2841⟩,⟨⟨Z919,Z3938,Z919,Z919⟩,Z1583,Z2331,(R (R Z3232 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3269,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z986,Z3964,Z986,Z986⟩,Z1622,(R Z2381 u106 106)⟩,⟨⟨(R u65 Z399 65),Z3386,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1163,Z4044,Z1163,Z1163⟩,Z1831,Z2487⟩,⟨⟨Z577,Z3707,Z577,Z577⟩,⟨Z1380,Z4129,Z1380,Z1380⟩,(R u71 Z2003 71),(R Z2750 u125 125)⟩,⟨⟨Z761,Z3879,Z761,Z761⟩,Z1516,Z2236,Z2890⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3291,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,Z3987,Z1032,Z1032⟩,(R u65 Z1673 65),Z2410⟩,⟨⟨(R Z469 u106 106),Z3479,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨Z1202,Z4076,Z1202,Z1202⟩,Z1860,(R (R u114 Z2588 114) u122 122)⟩,⟨⟨Z616,Z3749,Z616,Z616⟩,⟨Z1408,(R Z4153 u115 115),Z1408,Z1408⟩,Z2051,(R u114 Z2785 114)⟩,⟨⟨(R u65 Z824 65),Z3905,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1540,Z2269,(R u58 (R u57 Z2949 57) 58)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3308,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1067 6),Z4007,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1741 u106 106),Z2432⟩,⟨⟨Z510,Z3579,Z510,Z510⟩,⟨(R u121 Z1261 121),Z4093,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1903 u69 69),Z2655⟩,⟨⟨(R u70 Z668 70),Z3803,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1436,(R u58 Z2137 58),Z2811⟩,⟨⟨(R u114 (R u90 Z886 90) 114),Z3923,(R u114 (R u90 Z886 90) 114),(R u114 (R u90 Z886 90) 114)⟩,Z1567,Z2311,(R u58 Z3176 58)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3335,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1116 7),(R Z4026 u115 115),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1796 u115 115),Z2464⟩,⟨⟨Z550,Z3620,Z550,Z550⟩,⟨Z1330,Z4111,Z1330,Z1330⟩,(R u70 Z1951 70),(R Z2698 u115 115)⟩,⟨⟨(R u71 Z721 71),Z3847,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1478 u125 125),(R Z2220 u123 123),(R Z2854 u115 115)⟩,⟨⟨(R Z947 u115 115),Z3944,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1587,Z2336,(R Z3236 u59 59)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3273,Z35,Z35⟩,⟨Z995,Z3971,Z995,Z995⟩,Z1629,Z2385⟩,⟨⟨(R u65 Z408 65),Z3430,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1174,Z4063,Z1174,Z1174⟩,Z1837,(R u121 Z2531 121)⟩,⟨⟨Z583,Z3715,Z583,Z583⟩,⟨Z1384,(R Z4134 u115 115),Z1384,Z1384⟩,Z2016,Z2755⟩,⟨⟨Z777,Z3883,Z777,Z777⟩,(R u90 Z1520 90),Z2240,Z2905⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3295,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1039,Z3991,Z1039,Z1039⟩,(R u65 Z1681 65),Z2414⟩,⟨⟨Z478,Z3510,Z478,Z478⟩,⟨Z1212,Z4080,Z1212,Z1212⟩,Z1879,(R (R u114 Z2593 114) u122 122)⟩,⟨⟨(R Z627 u69 69),Z3760,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u90 Z1412 90),(R Z4157 u115 115),(R u90 Z1412 90),(R u90 Z1412 90)⟩,Z2061,(R u114 Z2790 114)⟩,⟨⟨(R u65 Z832 65),Z3911,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1546,(R Z2275 u106 106),(R u58 Z3066 58)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3313,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1077 6),Z4011,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1751,Z2444⟩,⟨⟨Z521,Z3594,Z521,Z521⟩,⟨(R u90 Z1301 90),Z4098,(R u90 Z1301 90),(R u90 Z1301 90)⟩,(R u6 Z1918 6),Z2665⟩,⟨⟨(R u70 Z676 70),Z3809,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1454 u25 25) u61 61),(R (R Z2191 u41 41) u59 59),Z2817⟩,⟨⟨Z900,Z3930,Z900,Z900⟩,Z1572,(R Z2323 u125 125),Z3200⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3351,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1129 7),Z4030,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1800,Z2469⟩,⟨⟨Z554,Z3644,Z554,Z554⟩,⟨(R Z1347 u59 59),(R Z4115 u106 106),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1965 7),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u71 Z729 71),Z3860,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1483,Z2224,Z2859⟩,⟨⟨Z951,Z3951,Z951,Z951⟩,Z1608,Z2354,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3277,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1001,Z3975,Z1001,Z1001⟩,Z1637,Z2389⟩,⟨⟨Z417,Z3436,Z417,Z417⟩,⟨Z1184,Z4067,Z1184,Z1184⟩,Z1843,(R u114 Z2571 114)⟩,⟨⟨Z592,Z3721,Z592,Z592⟩,⟨Z1394,Z4138,Z1394,Z1394⟩,Z2025,Z2768⟩,⟨⟨Z786,Z3896,Z786,Z786⟩,(R u90 Z1526 90),Z2255,Z2909⟩⟩,⟨⟨⟨Z163,Z3300,Z163,Z163⟩,⟨Z1048,Z3995,Z1048,Z1048⟩,Z1687,Z2419⟩,⟨⟨Z486,Z3524,Z486,Z486⟩,⟨(R u121 (R u90 Z1246 90) 121),Z4085,(R u121 (R u90 Z1246 90) 121),(R u121 (R u90 Z1246 90) 121)⟩,Z1886,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z633,Z3764,Z633,Z633⟩,⟨(R u90 Z1416 90),Z4161,(R u90 Z1416 90),(R u90 Z1416 90)⟩,(R u121 Z2104 121),Z2794⟩,⟨⟨Z845,Z3915,Z845,Z845⟩,Z1553,(R (R Z2299 u41 41) u61 61),Z3097⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3317,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1093 70),Z4017,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1758,Z2455⟩,⟨⟨Z526,Z3610,Z526,Z526⟩,⟨(R u90 Z1309 90),(R Z4102 u106 106),(R u90 Z1309 90),(R u90 Z1309 90)⟩,(R u70 Z1938 70),(R u114 Z2685 114)⟩,⟨⟨(R u7 Z688 7),Z3823,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1460,Z2200,Z2834⟩,⟨⟨Z907,Z3934,Z907,Z907⟩,Z1578,(R Z2327 u125 125),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3373,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1146 71),Z4035,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1820,Z2474⟩,⟨⟨Z562,Z3654,Z562,Z562⟩,⟨Z1360,(R Z4120 u106 106),Z1360,Z1360⟩,(R u71 Z1988 71),Z2729⟩,⟨⟨Z739,Z3864,Z739,Z739⟩,(R Z1507 u26 26),Z2228,Z2880⟩,⟨⟨Z970,Z3955,Z970,Z970⟩,Z1612,Z2363,(R (R Z3260 u123 123) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1095575 ok1095575)
