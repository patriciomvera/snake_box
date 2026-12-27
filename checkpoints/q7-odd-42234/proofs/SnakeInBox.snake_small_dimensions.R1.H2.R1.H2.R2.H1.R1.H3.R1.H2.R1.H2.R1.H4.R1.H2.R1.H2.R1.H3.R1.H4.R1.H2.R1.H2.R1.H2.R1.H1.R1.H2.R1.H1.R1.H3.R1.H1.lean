import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2472455 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3391779) (lf 286725) (lf 286725)) (node (lf 3288703013) (lf 102265856147496) (lf 3288703013) (lf 3288703013)) (lf 7969930299079227113608) (lf 61029808136231)) (node (node (lf 927837191354318982) (lf 3162439) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 31339638579237) (lf 131954818023496) (lf 31339638579237) (lf 31339638579237)) (lf 16040714439) (lf 68726792478797)) (node (node (lf 14832345237) (lf 3539303) (lf 14832345237) (lf 14832345237)) (lf 35738222026797) (lf 1794139) (lf 1657386792662171696)) (node (node (lf 1324083581899038754) (lf 14228168788) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 1613893) (lf 6510338127) (lf 141304224653501))) (node (node (node (lf 172037) (lf 3162411) (lf 172037) (lf 172037)) (node (lf 15906349229) (lf 116560312827956) (lf 15906349229) (lf 15906349229)) (lf 12175328519692063694914) (lf 136904835916005)) (node (node (lf 46732801187861) (lf 3178833) (lf 46732801187861) (lf 46732801187861)) (node (lf 103366442524836) (lf 136354072559706) (lf 103366442524836) (lf 103366442524836)) (lf 132506252353743) (lf 132507057873069)) (node (node (lf 88521290514576) (lf 3441009) (lf 88521290514576) (lf 88521290514576)) (lf 95509714830349899919622172) (lf 999920078253801626) (lf 132506789224625)) (node (node (lf 1384489) (lf 16912523388) (lf 1384489) (lf 1384489)) (lf 117111478853827) (lf 1585320401457348640) (lf 141303889133792))) (node (node (node (lf 368657) (lf 3391797) (lf 368657) (lf 368657)) (node (lf 16040468655) (lf 15436529766) (lf 16040468655) (lf 16040468655)) (lf 7315497029) (lf 136905372803241)) (node (node (lf 1269787) (lf 3359067) (lf 1269787) (lf 1269787)) (node (lf 66524279119913) (lf 138553901154406) (lf 66524279119913) (lf 66524279119913)) (lf 51132995625029) (lf 1957999)) (node (node (lf 11476983971) (lf 3473785) (lf 11476983971) (lf 11476983971)) (lf 4362592315) (lf 68725718556749) (lf 25233924152)) (node (node (lf 101716705222823) (lf 11274616849) (lf 101716705222823) (lf 101716705222823)) (lf 4899528771) (lf 6913040483) (lf 3383707))) (node (node (node (lf 1679517) (lf 3350935) (lf 1679517) (lf 1679517)) (node (lf 91880723694654925561987088) (lf 13422362688) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 7449747535) (lf 61030076801099)) (node (node (lf 4093878299) (lf 3514795) (lf 4093878299) (lf 4093878299)) (lf 34638710399003) (lf 118761551593620) (lf 110620845065368920025317422)) (node (node (lf 125905424130211) (lf 1187845) (lf 125905424130211) (lf 125905424130211)) (lf 11806208975238779568176) (lf 123709890928797) (lf 1794235)) (node (node (lf 58827831861283) (lf 15033171985) (lf 58827831861283) (lf 58827831861283)) (lf 1477224663142154308) (lf 1603340847750594596) (lf 3227925)))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 1204357) (lf 1204357)) (node (lf 7315234853) (lf 119858042454056) (lf 7315234853) (lf 7315234853)) (lf 8560262142083443753096) (lf 1612345298024710182)) (node (node (lf 401425) (lf 3408201) (lf 401425) (lf 401425)) (node (lf 33538661720085) (lf 123159530176596) (lf 33538661720085) (lf 33538661720085)) (lf 53331750412361) (lf 62129722662957)) (node (node (lf 12819112095) (lf 3457387) (lf 12819112095) (lf 12819112095)) (lf 33539064504349) (lf 52232909905995) (lf 132507192107241)) (node (node (lf 127004935774371) (lf 15033475168) (lf 127004935774371) (lf 127004935774371)) (lf 46734412128323) (lf 778319) (lf 901182))) (node (node (node (lf 1220741) (lf 3309867) (lf 1220741) (lf 1220741)) (node (lf 3288719399) (lf 126455917625396) (lf 3288719399) (lf 3288719399)) (lf 1053962173398221003) (lf 132506789404873)) (node (node (lf 117110136283283) (lf 3342673) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015777091751) (lf 128657893703776) (lf 105015777091751) (lf 105015777091751)) (lf 8265082710607389065360) (lf 139104396091621)) (node (node (lf 2617548835) (lf 3539313) (lf 2617548835) (lf 2617548835)) (lf 139100906021045) (lf 68725987057755) (lf 9445818464107209818288)) (node (node (lf 26940786663433) (lf 1491079) (lf 26940786663433) (lf 26940786663433)) (lf 125908377182403) (lf 141302345490649) (lf 3219847))) (node (node (node (lf 630789) (lf 3522869) (lf 630789) (lf 630789)) (node (lf 12819226791) (lf 16912924796) (lf 12819226791) (lf 12819226791)) (lf 13758980293) (lf 9150666052579048063144)) (node (node (lf 87421711769747) (lf 3539291) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120705081) (lf 136355548954736) (lf 8120705081) (lf 8120705081)) (lf 1531274456545771588) (lf 7584211047)) (node (node (lf 55528088969251) (lf 3219847) (lf 55528088969251) (lf 55528088969251)) (lf 105015911309487) (lf 105181121531399715726917660) (lf 141303956054201)) (node (node (lf 128104984289445) (lf 1490961) (lf 128104984289445) (lf 128104984289445)) (lf 6912811079) (lf 7181492323) (lf 3195149))) (node (node (node (lf 647185) (lf 3473729) (lf 647185) (lf 647185)) (node (lf 132503030849705) (lf 15301640256) (lf 132503030849705) (lf 132503030849705)) (lf 6375989319) (lf 13355929156955920744490)) (node (node (lf 6241394717) (lf 3342691) (lf 6241394717) (lf 6241394717)) (lf 34638576115739) (lf 778323) (lf 131407411994831)) (node (node (lf 99517413531813) (lf 11275378728) (lf 99517413531813) (lf 99517413531813)) (lf 1597507) (lf 139103053717661) (lf 208915598770268)) (node (node (lf 10994736881380318601250) (lf 15435874321) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 1477224663142154248) (lf 130307766132933) (lf 3424537)))) (node (node (node (node (lf 1335431) (lf 3227943) (lf 1335431) (lf 1335431)) (node (lf 11611234469) (lf 128654135607336) (lf 11611234469) (lf 11611234469)) (lf 58829979623499) (lf 128108608413863)) (node (node (lf 1450129) (lf 3539273) (lf 1450129) (lf 1450129)) (node (lf 11363446580124630417428) (lf 131955623329876) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 62127843418185) (lf 68726792429613)) (node (node (lf 14966841503) (lf 3309933) (lf 14966841503) (lf 14966841503)) (lf 35738221977645) (lf 12765570287955624935450) (lf 132507192074449)) (node (node (lf 127005338427555) (lf 15436128358) (lf 127005338427555) (lf 127005338427555)) (lf 55530505183301) (lf 123160269373598) (lf 7382745150))) (node (node (node (lf 1368199) (lf 3178801) (lf 1368199) (lf 1368199)) (node (lf 4228243499) (lf 138550545711156) (lf 4228243499) (lf 4228243499)) (lf 5436448843) (lf 128108608430249)) (node (node (lf 270357) (lf 3473749) (lf 270357) (lf 270357)) (node (lf 12349530278) (lf 126459138850916) (lf 12349530278) (lf 12349530278)) (lf 696403) (lf 139104396091565)) (node (node (lf 2886000675) (lf 3473779) (lf 2886000675) (lf 2886000675)) (lf 139100905971869) (lf 51133398294557) (lf 811059)) (node (node (lf 10920688686960707141640) (lf 14228185172) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 125908377247941) (lf 141302345474257) (lf 3285391))) (node (node (node (lf 9887797121271134814212) (lf 3506491) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1450033) (lf 119859250413626) (lf 1450033) (lf 1450033)) (lf 14832738501) (lf 9150666052578913616040)) (node (node (lf 120407060603027) (lf 3277149) (lf 120407060603027) (lf 120407060603027)) (lf 136901614297257) (lf 1531274456545656852) (lf 7584210991)) (node (node (lf 55528357437477) (lf 3441021) (lf 55528357437477) (lf 55528357437477)) (lf 105015844126878) (lf 123709890977997) (lf 140754200232120)) (node (node (lf 8560118009301034123428) (lf 524305) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 127007083520195) (lf 7181459491) (lf 3326221))) (node (node (node (lf 1433745) (lf 3391811) (lf 1433745) (lf 1433745)) (node (lf 1080961229026295952) (lf 16643981376) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 14027448523) (lf 1941613)) (node (node (lf 10805813403) (lf 3457381) (lf 10805813403) (lf 10805813403)) (lf 11584834534455804051482) (lf 123709622493385) (lf 1080995317913600174)) (node (node (lf 6641602578041397330052) (lf 1491077) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 5033746499) (lf 9298167940976811278492) (lf 1711436585126035516)) (node (node (lf 1053944579064430763) (lf 16107044881) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 128106595147973) (lf 129757943210180) (lf 3162395)))) (node (node (node (node (lf 1597603) (lf 3424553) (lf 1597603) (lf 1597603)) (node (lf 12685025453) (lf 12215287860) (lf 12685025453) (lf 12685025453)) (lf 12175256455500821782594) (lf 1071984270166769830)) (node (node (lf 1220629) (lf 3342667) (lf 1220629) (lf 1220629)) (node (lf 103916265447573) (lf 125358956118106) (lf 103916265447573) (lf 103916265447573)) (lf 101553901283135817486237712) (lf 110016824881924623227781164)) (node (node (lf 53330676293661) (lf 3309935) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311901) (lf 14832853147) (lf 132507057856721)) (node (node (lf 8486285992611741450374) (lf 16107217008) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 97926681079912863791333380) (lf 53332690051153) (lf 141303956250849))) (node (node (node (lf 9740205152083120300036) (lf 3195187) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 7449600047) (lf 14228570196) (lf 7449600047) (lf 7449600047)) (lf 5436448837) (lf 136904835899593)) (node (node (lf 466977) (lf 3408215) (lf 466977) (lf 466977)) (node (lf 35737953542185) (lf 138553766936676) (lf 35737953542185) (lf 35737953542185)) (lf 745555) (lf 9298240007368016167084)) (node (node (lf 6644129827) (lf 3375481) (lf 6644129827) (lf 6644129827)) (lf 1135011022429847708) (lf 68725987057749) (lf 3080313)) (node (node (lf 97318121824421) (lf 15704580202) (lf 97318121824421) (lf 97318121824421)) (lf 8412670172895966150788) (lf 9445746397716005191840) (lf 3449251))) (node (node (node (lf 1286277) (lf 3162431) (lf 1286277) (lf 1286277)) (node (lf 35737416605737) (lf 128655343566906) (lf 35737416605737) (lf 35737416605737)) (lf 1695823) (lf 61030211084331)) (node (node (lf 981871590655615122) (lf 3408225) (lf 981871590655615122) (lf 981871590655615122)) (lf 136351858458792) (lf 121510330671253) (lf 7449960527)) (node (node (lf 88255274378863047984037892) (lf 3383707) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356228129) (lf 139103053766869) (lf 2072795)) (node (node (lf 8560118009301034107016) (lf 14227767313) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1035941177349128326) (lf 59930162520101) (lf 3260687))) (node (node (node (lf 1695879) (lf 3227973) (lf 1695879) (lf 1695879)) (node (lf 3959840803) (lf 123158724870216) (lf 3959840803) (lf 3959840803)) (lf 13893198023) (lf 62129722712109)) (node (node (lf 10805813397) (lf 3408231) (lf 10805813397) (lf 10805813397)) (lf 12819341499) (lf 123159866671304) (lf 62129856946225)) (node (node (lf 25841275035683) (lf 1089600) (lf 25841275035683) (lf 25841275035683)) (lf 13356277955) (lf 6510338139) (lf 17249050813)) (node (node (lf 3288703019) (lf 16912449553) (lf 3288703019) (lf 3288703019)) (lf 128107132035269) (lf 129757741613220) (lf 3178785))))) (node (node (node (node (node (lf 548869) (lf 3424547) (lf 548869) (lf 548869)) (node (lf 4094042157) (lf 11274813480) (lf 4094042157) (lf 4094042157)) (lf 8560226109437932765320) (lf 1612349146651181126)) (node (node (lf 1187857) (lf 3227975) (lf 1187857) (lf 1187857)) (node (lf 31339638579221) (lf 136352864600136) (lf 31339638579221) (lf 31339638579221)) (lf 16040845519) (lf 68726792478765)) (node (node (lf 14832607389) (lf 3359083) (lf 14832607389) (lf 14832607389)) (lf 35738222026781) (lf 52233044189259) (lf 13577312605488510795824)) (node (node (lf 1324114368224616482) (lf 14630469637) (lf 1324114368224616482) (lf 1324114368224616482)) (lf 42336097181763) (lf 6376087631) (lf 1153060608667254972))) (node (node (node (lf 303109) (lf 3195179) (lf 303109) (lf 303109)) (node (lf 8707709976289488486564) (lf 119858847760436) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 120410282221763) (lf 128108608659657)) (node (node (lf 10182981059645553156100) (lf 3211601) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 103366442524820) (lf 138553095848026) (lf 103366442524820) (lf 103366442524820)) (lf 132505178579145) (lf 139104127639781)) (node (node (lf 123156108132496) (lf 3457393) (lf 123156108132496) (lf 123156108132496)) (lf 95509714816837451367415836) (lf 1810525) (lf 9445818464107210014928)) (node (node (lf 26940786663461) (lf 1187975) (lf 26940786663461) (lf 26940786663461)) (lf 125907571876035) (lf 12986944728738600452128) (lf 3162371))) (node (node (node (lf 630801) (lf 3424565) (lf 630801) (lf 630801)) (node (lf 11745452199) (lf 15704965226) (lf 11745452199) (lf 11745452199)) (lf 7315628109) (lf 132506789159081)) (node (node (lf 50031738724379) (lf 3391835) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120639541) (lf 131957099724906) (lf 8120639541) (lf 8120639541)) (lf 51132995624981) (lf 62129856929895)) (node (node (lf 93469629776035) (lf 3506553) (lf 93469629776035) (lf 93469629776035)) (lf 4362592303) (lf 68725718556701) (lf 25233924152)) (node (node (lf 101716168335497) (lf 11275477032) (lf 101716168335497) (lf 101716168335497)) (lf 56629748359235) (lf 7181475939) (lf 3178761))) (node (node (node (lf 1679533) (lf 3375425) (lf 1679533) (lf 1679533)) (node (lf 91882494582086001678942224) (lf 14227767360) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 5302214727) (lf 13355938164705535475786)) (node (node (lf 6241361947) (lf 3539297) (lf 6241361947) (lf 6241361947)) (lf 33539064487963) (lf 120960574849172) (lf 132507192090855)) (node (node (lf 99517413499043) (lf 1089553) (lf 99517413499043) (lf 99517413499043)) (lf 11806208975238779568160) (lf 139103322218701) (lf 138554170359994)) (node (node (lf 10994520702001000833058) (lf 15033573472) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12101424440460528091144) (lf 1603336999258325028) (lf 3277077)))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 1335429) (lf 1335429)) (node (lf 7315365933) (lf 123156577386536) (lf 7315365933) (lf 7315365933)) (lf 1663051) (lf 1612349146650951718)) (node (node (lf 663569) (lf 3424585) (lf 663569) (lf 663569)) (node (lf 93089501971846011145191444) (lf 125358553464916) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 62127843434569) (lf 68727060930637)) (node (node (lf 14966595743) (lf 3178861) (lf 14966595743) (lf 14966595743)) (lf 68723570860085) (lf 52232909905947) (lf 141303419363565)) (node (node (lf 100617059377319) (lf 15301640197) (lf 100617059377319) (lf 100617059377319)) (lf 55530505150531) (lf 123710025195727) (lf 770110))) (node (node (node (lf 1351813) (lf 3326251) (lf 1351813) (lf 1351813)) (node (lf 4228259887) (lf 128654940913716) (lf 4228259887) (lf 4228259887)) (lf 1053962173263995074) (lf 132506789404841)) (node (node (lf 117110136348821) (lf 3375445) (lf 117110136348821) (lf 117110136348821)) (node (lf 104465954168998) (lf 131956428636256) (lf 104465954168998) (lf 104465954168998)) (lf 8855378520966094717072) (lf 132507057823949)) (node (node (lf 2885984291) (lf 3359091) (lf 2885984291) (lf 2885984291)) (lf 139100906021037) (lf 53332555816989) (lf 9445818464106941382832)) (node (node (lf 26940786647049) (lf 12483354682) (lf 26940786647049) (lf 26940786647049)) (lf 117111747322053) (lf 141302345490641) (lf 3227907))) (node (node (node (lf 368669) (lf 3359035) (lf 368669) (lf 368669)) (node (lf 16040452263) (lf 12482773050) (lf 16040452263) (lf 16040452263)) (lf 15906480331) (lf 8855486620552901755048)) (node (node (lf 102815008792731) (lf 3178845) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639529) (lf 138554572243056) (lf 8120639529) (lf 8120639529)) (lf 1531274456545771540) (lf 62129856897103)) (node (node (lf 29140078338083) (lf 3375485) (lf 29140078338083) (lf 29140078338083)) (lf 105015911309471) (lf 105181121517887267174711324) (lf 136904835801273)) (node (node (lf 128105521160357) (lf 1491089) (lf 128105521160357) (lf 128105521160357)) (lf 6912794691) (lf 6913024067) (lf 3244301))) (node (node (node (lf 647215) (lf 3522881) (lf 647215) (lf 647215)) (node (lf 132503030833321) (lf 15435874368) (lf 132503030833321) (lf 132503030833321)) (lf 7449731143) (lf 13355938164155175485482)) (node (node (lf 4093878293) (lf 3375461) (lf 4093878293) (lf 4093878293)) (lf 34638576050203) (lf 680007) (lf 131407411994799)) (node (node (lf 125905692598437) (lf 12080021509) (lf 125905692598437) (lf 125905692598437)) (lf 4765294659) (lf 9298167940976811344076) (lf 208915598770236)) (node (node (lf 102816082649251) (lf 15436226662) (lf 102816082649251) (lf 102816082649251)) (lf 1477224663142137864) (lf 130307766132901) (lf 3473689)))) (node (node (node (node (lf 1597575) (lf 3309863) (lf 1597575) (lf 1597575)) (node (lf 12684992683) (lf 131952670539816) (lf 12684992683) (lf 12684992683)) (lf 50033081278531) (lf 131407143297191)) (node (node (lf 1712273) (lf 3162443) (lf 1712273) (lf 1712273)) (node (lf 11363464594523139899412) (lf 136353669906516) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 62128917192781) (lf 110016824881924623630630956)) (node (node (lf 999903581619609754) (lf 3342701) (lf 999903581619609754) (lf 999903581619609754)) (lf 35738221977629) (lf 12765561280206010400794) (lf 141303419363537)) (node (node (lf 127005875298467) (lf 15704342533) (lf 127005875298467) (lf 127005875298467)) (lf 55531042054213) (lf 123160269275294) (lf 141304224751857))) (node (node (node (lf 1630343) (lf 3211569) (lf 1630343) (lf 1630343)) (node (lf 7449468971) (lf 12483739706) (lf 7449468971) (lf 7449468971)) (lf 5167996997) (lf 136905372803301)) (node (node (lf 172041) (lf 3490133) (lf 172041) (lf 172041)) (node (lf 104465954168998) (lf 128658162139236) (lf 104465954168998) (lf 104465954168998)) (lf 6107603027) (lf 139104127590605)) (node (node (lf 3422871587) (lf 3506547) (lf 3422871587) (lf 3422871587)) (lf 851282596235411612) (lf 68725718605901) (lf 679987)) (node (node (lf 10920724715757726105608) (lf 14630838362) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 7822338331541218279556) (lf 123709622460577) (lf 3326211))) (node (node (node (lf 1286289) (lf 3522875) (lf 1286289) (lf 1286289)) (node (lf 35737416622121) (lf 123157785346106) (lf 35737416622121) (lf 35737416622121)) (lf 15906480325) (lf 1925227)) (node (node (lf 102815008776339) (lf 3342685) (lf 102815008776339) (lf 102815008776339)) (lf 136901614280873) (lf 121510599237829) (lf 7449960551)) (node (node (lf 55528894308389) (lf 3473789) (lf 55528894308389) (lf 55528894308389)) (lf 35738356260921) (lf 139103322218715) (lf 136904768684216)) (node (node (lf 8560081976655523119240) (lf 1187904) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127007486189767) (lf 106993846205060452603936802) (lf 3162383))) (node (node (node (lf 1695889) (lf 3490115) (lf 1695889) (lf 1695889)) (node (lf 1080961228892078224) (lf 16912449600) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 14027448519) (lf 62129722712165)) (node (node (lf 10537361557) (lf 3506533) (lf 10537361557) (lf 10537361557)) (lf 11584834534455803985946) (lf 136904298930389) (lf 1076488969238724782)) (node (node (lf 8412490009117514285188) (lf 12482723845) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 6644359235) (lf 9298154428528259072156) (lf 1711436585126035516)) (node (node (lf 1053944578930204834) (lf 16107315312) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 119311039013063) (lf 129757943210148) (lf 3195163)))) (node (node (node (node (lf 873787397950718084) (lf 3457321) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15906250925) (lf 102266661453876) (lf 15906250925) (lf 15906250925)) (lf 12175328513094859710530) (lf 127558852591782)) (node (node (lf 3557007381) (lf 3457357) (lf 3557007381) (lf 3557007381)) (node (lf 101716973625493) (lf 126458467762266) (lf 101716973625493) (lf 101716973625493)) (lf 101553901350691461298487312) (lf 132507057873125)) (node (node (lf 6510092321) (lf 3342703) (lf 6510092321) (lf 6510092321)) (lf 68723570810925) (lf 14967070923) (lf 141303419347153)) (node (node (lf 8486322021408760414342) (lf 16643981317) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 97926681115941660810297348) (lf 53332690051105) (lf 141304157634800))) (node (node (node (lf 756683911430455428) (lf 3277107) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11879702699) (lf 14631223386) (lf 11879702699) (lf 11879702699)) (lf 6241787981) (lf 136904835899561)) (node (node (lf 466953) (lf 3424599) (lf 466953) (lf 466953)) (node (lf 4362543157) (lf 128658296356966) (lf 4362543157) (lf 4362543157)) (lf 680003) (lf 8855504637150434525356)) (node (node (lf 87650737709102135901454371) (lf 3408249) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1135011022027194524) (lf 53332555767837) (lf 25233924152)) (node (node (lf 101716168335525) (lf 16107233392) (lf 101716168335525) (lf 101716168335525)) (lf 8412670172896167501956) (lf 9445746397716005126304) (lf 3482023))) (node (node (node (lf 1417349) (lf 3211583) (lf 1417349) (lf 1417349)) (node (lf 62125695672361) (lf 131953878499386) (lf 62125695672361) (lf 62125695672361)) (lf 5436465227) (lf 59930565173323)) (node (node (lf 981886983818403986) (lf 3440993) (lf 981886983818403986) (lf 981886983818403986)) (lf 1531963) (lf 120960776315076) (lf 7449960495)) (node (node (lf 88255274414894044026257412) (lf 1105925) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 35738356162593) (lf 121510733455517) (lf 2072763)) (node (node (lf 1400875) (lf 14228267092) (lf 1400875) (lf 1400875)) (lf 1646665) (lf 55531981545509) (lf 3293455))) (node (node (node (lf 1433759) (lf 3260741) (lf 1433759) (lf 1433759)) (node (lf 1378133375302656034) (lf 125357748158536) (lf 1378133375302656034) (lf 1378133375302656034)) (lf 14966972619) (lf 68726792478821)) (node (node (lf 12684894365) (lf 3424615) (lf 12684894365) (lf 12684894365)) (lf 855787295844155546) (lf 136354476007636) (lf 62129856716849)) (node (node (lf 56627600613411) (lf 13422362629) (lf 56627600613411) (lf 56627600613411)) (lf 13624713411) (lf 6510338139) (lf 16980484317)) (node (node (lf 3020251173) (lf 16912621692) (lf 3020251173) (lf 3020251173)) (lf 128107668906181) (lf 1062977070777794724) (lf 3244321))))) (node (node (node (node (node (lf 548899) (lf 3457315) (lf 548899) (lf 548899)) (node (lf 7315267629) (lf 109962437656616) (lf 7315267629) (lf 7315267629)) (lf 8560262138234951729288) (lf 1612349146651181094)) (node (node (lf 139273) (lf 3342663) (lf 139273) (lf 139273)) (node (lf 33538661834789) (lf 138551887888456) (lf 33538661834789) (lf 33538661834789)) (lf 8781650092566125297862) (lf 68727060930661)) (node (node (lf 8117414157133615939732) (lf 3391851) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723839311931) (lf 52233044189211) (lf 1657386792661942320)) (node (node (lf 1324114368627269666) (lf 14630821978) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 46734143692867) (lf 778331) (lf 7449862207))) (node (node (node (lf 565253) (lf 3244331) (lf 565253) (lf 565253)) (node (lf 1433647) (lf 123157382692916) (lf 1433647) (lf 1433647)) (lf 981897982156300482) (lf 128108608659625)) (node (node (lf 99516339626131) (lf 3260753) (lf 99516339626131) (lf 99516339626131)) (node (lf 101167217803412) (lf 125359358771296) (lf 101167217803412) (lf 101167217803412)) (lf 132506252353741) (lf 130307900350669)) (node (node (lf 123156108116112) (lf 3482023) (lf 123156108116112) (lf 123156108116112)) (lf 103916399665325) (lf 53332555817045) (lf 9445818464107210014896)) (node (node (lf 22542605918217) (lf 11275395112) (lf 22542605918217) (lf 22542605918217)) (lf 117111747289283) (lf 1585320401457250336) (lf 3187075))) (node (node (node (lf 237573) (lf 3473717) (lf 237573) (lf 237573)) (node (lf 12819226795) (lf 16107618416) (lf 12819226795) (lf 12819226795)) (lf 100344827939109294114947140) (lf 136904835670185)) (node (node (lf 155035032059931) (lf 3440987) (lf 155035032059931) (lf 155035032059931)) (node (lf 4362543145) (lf 136355146301546) (lf 4362543145) (lf 4362543145)) (lf 46734814781461) (lf 7584211051)) (node (node (lf 1351717) (lf 3539321) (lf 1351717) (lf 1351717)) (lf 4228341807) (lf 105180088500219139439820828) (lf 141303956185305)) (node (node (lf 128105521160359) (lf 12080021521) (lf 128105521160359) (lf 128105521160359)) (lf 5302198343) (lf 6778806339) (lf 3211529))) (node (node (node (lf 918828892453732484) (lf 3408193) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 91882494649641645491191824) (lf 14630469696) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 6375989323) (lf 13355938164705535475754)) (node (node (lf 2214830101) (lf 3195235) (lf 2214830101) (lf 2214830101)) (lf 33539064422427) (lf 990910679573102740) (lf 132507192058063)) (node (node (lf 125905692565667) (lf 1187973) (lf 125905692565667) (lf 125905692565667)) (lf 11806208975238511067168) (lf 139103322218653) (lf 2072701)) (node (node (lf 10994736874783114616866) (lf 15301640209) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12101424440460528091144) (lf 13134568224772871192612) (lf 3375385)))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 1597573) (lf 1597573)) (node (lf 90673421238059478307651620) (lf 125355600674856) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 50032947060803) (lf 131407277777095)) (node (node (lf 1187977) (lf 3457353) (lf 1187977) (lf 1187977)) (node (lf 11363464596172608782372) (lf 126458065109076) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 62128917192783) (lf 68727060930605)) (node (node (lf 12819095707) (lf 3195245) (lf 12819095707) (lf 12819095707)) (lf 68723570860077) (lf 12765570287955625001034) (lf 132507192107217)) (node (node (lf 127005338443943) (lf 15301910628) (lf 127005338443943) (lf 127005338443943)) (lf 55531042021443) (lf 123710025195679) (lf 7382745150))) (node (node (node (lf 1613957) (lf 3457325) (lf 1613957) (lf 1613957)) (node (lf 7449485359) (lf 131953475846196) (lf 7449485359) (lf 7449485359)) (lf 1053962173398212802) (lf 136904835915977)) (node (node (lf 810733704834072708) (lf 3391829) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 104465954168998) (lf 136354475212896) (lf 104465954168998) (lf 104465954168998)) (lf 8855446076609906966672) (lf 132507057823917)) (node (node (lf 3422855203) (lf 3391859) (lf 3422855203) (lf 3422855203)) (lf 139100906021021) (lf 51133398294605) (lf 9445818463007429755056)) (node (node (lf 89462576903014139050622984) (lf 1105984) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 125907840344261) (lf 123709890961617) (lf 3252619))) (node (node (node (lf 630813) (lf 3391803) (lf 630813) (lf 630813)) (node (lf 16040583343) (lf 109963645616186) (lf 16040583343) (lf 16040583343)) (lf 14027432133) (lf 9150634525732254580904)) (node (node (lf 120407194837147) (lf 3195229) (lf 120407194837147) (lf 120407194837147)) (node (lf 101717107974313) (lf 138555109113976) (lf 101717107974313) (lf 101717107974313)) (lf 1531270608053633044) (lf 62129856897071)) (node (node (lf 55528894275619) (lf 3391869) (lf 55528894275619) (lf 55528894275619)) (lf 105015844192430) (lf 105181121531399715324264476) (lf 140754200363224)) (node (node (lf 101716705222793) (lf 12482723857) (lf 101716705222793) (lf 101716705222793)) (lf 6912860231) (lf 6913024035) (lf 3260685))) (node (node (node (lf 148439304618000) (lf 3547567) (lf 148439304618000) (lf 148439304618000)) (node (lf 797232803100295312) (lf 15704342592) (lf 797232803100295312) (lf 797232803100295312)) (lf 7449862223) (lf 16040960235)) (node (node (lf 6241361941) (lf 3391845) (lf 6241361941) (lf 6241361941)) (lf 32439015923739) (lf 778311) (lf 1080995317913796814)) (node (node (lf 125906229469349) (lf 12080685108) (lf 125906229469349) (lf 125906229469349)) (lf 5033730115) (lf 8265136760400524181660) (lf 208915598639164)) (node (node (lf 837765199746654370) (lf 15704342545) (lf 837765199746654370) (lf 837765199746654370)) (lf 114912455614661) (lf 128108474179749) (lf 3490073)))) (node (node (node (node (lf 1335443) (lf 3375401) (lf 1335443) (lf 1335443)) (node (lf 15906218155) (lf 136350717116456) (lf 15906218155) (lf 15906218155)) (lf 58829979639883) (lf 130857454854342)) (node (node (lf 10403094675) (lf 3195211) (lf 10403094675) (lf 10403094675)) (node (lf 11363464596172608667668) (lf 138552693194836) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 62128917192777) (lf 110016382146554406048989228)) (node (node (lf 1318945) (lf 3162479) (lf 1318945) (lf 1318945)) (lf 68723839311925) (lf 12765570287405265141786) (lf 141303419363505)) (node (node (lf 127005875364007) (lf 15704563818) (lf 127005875364007) (lf 127005875364007)) (lf 55531042086981) (lf 122610177917086) (lf 141304224751841))) (node (node (node (lf 1122313) (lf 3309873) (lf 1122313) (lf 1122313)) (node (lf 4228243495) (lf 1491008) (lf 4228243495) (lf 4228243495)) (lf 6241755211) (lf 132506789388489)) (node (node (lf 466965) (lf 3539285) (lf 466965) (lf 466965)) (node (lf 12752183462) (lf 131956697071716) (lf 12752183462) (lf 12752183462)) (lf 5704933443) (lf 139104127590573)) (node (node (lf 6644097059) (lf 3539315) (lf 6644097059) (lf 6644097059)) (lf 1135011022429913260) (lf 68725718605853) (lf 203416228479026)) (node (node (lf 10920724719606218145800) (lf 15301927012) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 8412634141899923931268) (lf 9445746397716005191888) (lf 3350935))) (node (node (node (lf 1417361) (lf 3178813) (lf 1417361) (lf 1417361)) (node (lf 62125695688745) (lf 125356808634426) (lf 62125695688745) (lf 62125695688745)) (lf 15906611405) (lf 61030211084387)) (node (node (lf 120407194820755) (lf 3318163) (lf 120407194820755) (lf 120407194820755)) (lf 101717040857256) (lf 121510599237781) (lf 61030076833871)) (node (node (lf 55528894341157) (lf 3506557) (lf 55528894341157) (lf 55528894341157)) (lf 35738356260913) (lf 123709890977949) (lf 1153058409375531192)) (node (node (lf 8560118005452542083208) (lf 13422362641) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 127007486173379) (lf 1876069) (lf 3211535))) (node (node (node (lf 1302663) (lf 3178821) (lf 1302663) (lf 1302663)) (node (lf 3959857203) (lf 116561655005256) (lf 3959857203) (lf 3959857203)) (lf 14966989007) (lf 68727060930667)) (node (node (lf 12684861595) (lf 3539301) (lf 12684861595) (lf 12684861595)) (lf 11584825526706189451290) (lf 136903762026697) (lf 1974385)) (node (node (lf 8412526040113556504708) (lf 12483338298) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 6644392003) (lf 9298167940976408625308) (lf 17249050861)) (node (node (lf 1053944579064422562) (lf 16643981329) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 128107132035271) (lf 1062977070777794724) (lf 3244315)))) (node (node (node (node (lf 1089541) (lf 3506473) (lf 1089541) (lf 1089541)) (node (lf 12684992677) (lf 12080119860) (lf 12684992677) (lf 12684992677)) (lf 12175328519692063703115) (lf 130857387475110)) (node (node (lf 5704491029) (lf 3359055) (lf 5704491029) (lf 5704491029)) (node (lf 103915996881045) (lf 128657491050586) (lf 103915996881045) (lf 103915996881045)) (lf 123709085573321) (lf 139104396091627)) (node (node (lf 10625756967207516209168) (lf 3375473) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 68723570810909) (lf 14967070875) (lf 141303419314385)) (node (node (lf 8486322024707362447494) (lf 16644087928) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 97926681115943859833552900) (lf 53332555735073) (lf 141304157634784))) (node (node (node (lf 900799099506311300) (lf 3309875) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702695) (lf 15033876576) (lf 11879702695) (lf 11879702695)) (lf 7315529805) (lf 128108474212521)) (node (node (lf 2214764553) (lf 3473751) (lf 2214764553) (lf 2214764553)) (node (lf 66524816023605) (lf 131956831289446) (lf 66524816023605) (lf 66524816023605)) (lf 6107586627) (lf 9298240007368015970476)) (node (node (lf 11208532131) (lf 3424633) (lf 11208532131) (lf 11208532131)) (lf 1564735) (lf 68725987057741) (lf 25233924152)) (node (node (lf 92919941079177) (lf 16644104312) (lf 92919941079177) (lf 92919941079177)) (lf 1630279) (lf 9445746397715736690848) (lf 3514795))) (node (node (node (lf 1679493) (lf 3277119) (lf 1679493) (lf 1679493)) (node (lf 62126769446957) (lf 136351925076026) (lf 62126769446957) (lf 62126769446957)) (lf 5436465223) (lf 59930565173291)) (node (node (lf 1286173) (lf 3473761) (lf 1286173) (lf 1286173)) (lf 34638710399027) (lf 990910679573102740) (lf 7449927759)) (node (node (lf 88255274414894044227608580) (lf 1106053) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 35738221944865) (lf 123709890928845) (lf 1925339)) (node (node (lf 58827831877675) (lf 14630469649) (lf 58827831877675) (lf 58827831877675)) (lf 44535120453701) (lf 59930162274341) (lf 3326223))) (node (node (node (lf 1695903) (lf 3293509) (lf 1695903) (lf 1695903)) (node (lf 1482805) (lf 126457259802696) (lf 1482805) (lf 1482805)) (lf 16040714443) (lf 59930565189709)) (node (node (lf 14832378013) (lf 3457383) (lf 14832378013) (lf 14832378013)) (lf 1548349) (lf 136354006204616) (lf 62129722499121)) (node (node (lf 56628003282983) (lf 13422862408) (lf 56628003282983) (lf 56628003282983)) (lf 13624729795) (lf 6510338127) (lf 16980484285)) (node (node (lf 4094009387) (lf 98967321215016) (lf 4094009387) (lf 4094009387)) (lf 119310502109321) (lf 1892455) (lf 3277089))))) (node (node (node (node (node (lf 141841429446660) (lf 3178789) (lf 141841429446660) (lf 141841429446660)) (node (lf 4094009381) (lf 116559507521576) (lf 4094009381) (lf 4094009381)) (lf 8560262142083443769480) (lf 13208364209366475784230)) (node (node (lf 270353) (lf 3375433) (lf 270353) (lf 270353)) (node (lf 29140480991253) (lf 119860995244116) (lf 29140480991253) (lf 29140480991253)) (lf 1712209) (lf 62129722662989)) (node (node (lf 10805829787) (lf 3441003) (lf 10805829787) (lf 10805829787)) (lf 33539064504365) (lf 51133398278171) (lf 1657386792527724592)) (node (node (lf 100616656707747) (lf 15033171973) (lf 100616656707747) (lf 100616656707747)) (lf 55530236715075) (lf 6376087631) (lf 901214))) (node (node (node (lf 1122437) (lf 3260715) (lf 1122437) (lf 1122437)) (node (lf 3288719403) (lf 125356405981236) (lf 3288719403) (lf 3288719403)) (lf 1053955576194228418) (lf 136905372803303)) (node (node (lf 117108525670547) (lf 3293521) (lf 117108525670547) (lf 117108525670547)) (node (lf 103366241058964) (lf 126458870415456) (lf 103366241058964) (lf 103366241058964)) (lf 132506252353737) (lf 130307900350637)) (node (node (lf 1335331) (lf 3506545) (lf 1335331) (lf 1335331)) (lf 103916399665309) (lf 53332555817037) (lf 8892402629997261095088)) (node (node (lf 31339370061863) (lf 12080701492) (lf 31339370061863) (lf 31339370061863)) (lf 125907840311491) (lf 1585320401323032608) (lf 3195139))) (node (node (node (lf 368645) (lf 3506485) (lf 368645) (lf 368645)) (node (lf 16040452267) (lf 16644489336) (lf 16040452267) (lf 16040452267)) (lf 14027432139) (lf 9150666052579048063176)) (node (node (lf 155037179543579) (lf 3490139) (lf 155037179543579) (lf 155037179543579)) (node (lf 66524816023593) (lf 138554169589866) (lf 66524816023593) (lf 66524816023593)) (lf 51132995510293) (lf 62129856929871)) (node (node (lf 29139809902627) (lf 3187075) (lf 29139809902627) (lf 29139809902627)) (lf 1432179870104240174) (lf 105181121531399715726983196) (lf 141303956185273)) (node (node (lf 101716705222821) (lf 12080783412) (lf 101716705222821) (lf 101716705222821)) (lf 56630151028807) (lf 6778806307) (lf 3178765))) (node (node (node (lf 385041) (lf 3440961) (lf 385041) (lf 385041)) (node (lf 91882494649641645356941328) (lf 15033172032) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 7449731147) (lf 13355938164705535279146)) (node (node (lf 4093911069) (lf 3309923) (lf 4093911069) (lf 4093911069)) (lf 34638576115755) (lf 6376022087) (lf 132507192058031)) (node (node (lf 125906229436579) (lf 11274616837) (lf 125906229436579) (lf 125906229436579)) (lf 11806208974138999439392) (lf 139103053717709) (lf 68726792364093)) (node (node (lf 10994736881380318609451) (lf 15302008932) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1477220814650114056) (lf 1603340847750348836) (lf 3408153)))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 1204359) (lf 1204359)) (node (lf 11879686315) (lf 126455112319016) (lf 11879686315) (lf 11879686315)) (lf 58829040083011) (lf 131407277777063)) (node (node (lf 1319057) (lf 3490121) (lf 1319057) (lf 1319057)) (node (lf 11363464596172608782356) (lf 128657088397396) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 53331750395977) (lf 68726792429645)) (node (node (lf 14966579355) (lf 3244397) (lf 14966579355) (lf 14966579355)) (lf 68723570860061) (lf 12765570287955625000986) (lf 141303419363561)) (node (node (lf 127005875314855) (lf 15435874309) (lf 127005875314855) (lf 127005875314855)) (lf 46734412161093) (lf 123160269373646) (lf 7382745150))) (node (node (node (lf 1122439) (lf 3522861) (lf 1122439) (lf 1122439)) (node (lf 3154468903) (lf 136351522422836) (lf 3154468903) (lf 3154468903)) (lf 1679437) (lf 136904835915945)) (node (node (lf 954848892909928580) (lf 3424597) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12752191671) (lf 138553498501216) (lf 12752191671) (lf 12752191671)) (lf 8855446076609772716176) (lf 139104396091597)) (node (node (lf 6644080675) (lf 3424627) (lf 6644080675) (lf 6644080675)) (lf 139100905971885) (lf 68725718605909) (lf 811091)) (node (node (lf 10920724719606218145828) (lf 13422878792) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 125908377215173) (lf 141302345474265) (lf 3260675))) (node (node (node (lf 630829) (lf 3440955) (lf 630829) (lf 630829)) (node (lf 8781505959783715651750) (lf 116560715481146) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15906513101) (lf 9150666052579047833768)) (node (node (lf 102814874558611) (lf 3244381) (lf 102814874558611) (lf 102814874558611)) (lf 136901614297269) (lf 12544200348022960848916) (lf 7584211023)) (node (node (lf 29140078370853) (lf 3416479) (lf 29140078370853) (lf 29140078370853)) (lf 105015844192414) (lf 123709890978005) (lf 140754200363192)) (node (node (lf 6789194545579406164104) (lf 12483436602) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12027736546106405347394) (lf 7181459523) (lf 3293453))) (node (node (node (lf 1302673) (lf 3359043) (lf 1302673) (lf 1302673)) (node (lf 1080961229026328720) (lf 16107044928) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 100949364644900102929465414) (lf 1071986469458493610)) (node (node (lf 6241624093) (lf 3424613) (lf 6241624093) (lf 6241624093)) (lf 11584834534455804051498) (lf 188022797254726) (lf 1080995317913796782)) (node (node (lf 125906229502117) (lf 1490949) (lf 125906229502117) (lf 125906229502117)) (lf 6644342851) (lf 9298167940976811344028) (lf 1711436585126035516)) (node (node (lf 1053937981860438178) (lf 15704662122) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 119310502125765) (lf 130307497435301) (lf 3522841)))) (node (node (node (node (lf 1597587) (lf 3408169) (lf 1597587) (lf 1597587)) (node (lf 11879686309) (lf 138549740404776) (lf 11879686309) (lf 11879686309)) (lf 58829979607107) (lf 130857454854310)) (node (node (lf 10335977619) (lf 3260747) (lf 10335977619) (lf 10335977619)) (node (lf 103916265447589) (lf 123159932829786) (lf 103916265447589) (lf 103916265447589)) (lf 101553310987325458780586000) (lf 110016824881924623630434348)) (node (node (lf 4362346525) (lf 3285391) (lf 4362346525) (lf 4362346525)) (lf 68723839311917) (lf 14967087323) (lf 141303419347177)) (node (node (lf 6715398561535624495238) (lf 16107044869) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 97926090784102505085681668) (lf 1843297) (lf 141304224686305))) (node (node (node (lf 4899282953) (lf 3162419) (lf 4899282953) (lf 4899282953)) (node (lf 7449468967) (lf 13423263816) (lf 7449468967) (lf 7449468967)) (lf 7315497035) (lf 132506789388457)) (node (node (lf 270345) (lf 3359063) (lf 270345) (lf 270345)) (node (lf 1515577) (lf 136354743648356) (lf 1515577) (lf 1515577)) (lf 6107586627) (lf 9298240007368016167116)) (node (node (lf 3422904355) (lf 3252619) (lf 3422904355) (lf 3422904355)) (lf 1135011022429913244) (lf 53332555767885) (lf 2039929)) (node (node (lf 10920724719606218129416) (lf 15436144742) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 8412670170696942895236) (lf 8302034753247350751392) (lf 3416479))) (node (node (node (lf 1679505) (lf 3277117) (lf 1679505) (lf 1679505)) (node (lf 62126769446959) (lf 126456320278586) (lf 62126769446959) (lf 62126769446959)) (lf 8707854109071898132676) (lf 61030211084363)) (node (node (lf 837756402579759250) (lf 3375457) (lf 837756402579759250) (lf 837756402579759250)) (lf 136351858475176) (lf 119311307415701) (lf 61030076833839)) (node (node (lf 88253503491431971867082756) (lf 3539325) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738356260897) (lf 121510733455565) (lf 2072811)) (node (node (lf 8560118009301034123400) (lf 13422960712) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 927851487757353094) (lf 59930162520133) (lf 3244303))) (node (node (node (lf 1433735) (lf 3195205) (lf 1433735) (lf 1433735)) (node (lf 3557187619) (lf 119860189937736) (lf 3557187619) (lf 3557187619)) (lf 16040730831) (lf 62129722712141)) (node (node (lf 14832345243) (lf 3359079) (lf 14832345243) (lf 14832345243)) (lf 11584834533905444192282) (lf 136904298930377) (lf 62129856946257)) (node (node (lf 1368103) (lf 524293) (lf 1368103) (lf 1368103)) (lf 97322144410151951708749891) (lf 1826911) (lf 17249050845)) (node (node (lf 1417261) (lf 16644186232) (lf 1417261) (lf 1417261)) (lf 119311039013061) (lf 127558718357668) (lf 3277083)))) (node (node (node (node (lf 73733) (lf 3522857) (lf 73733) (lf 73733)) (node (lf 15906218149) (lf 109963242962996) (lf 15906218149) (lf 15906218149)) (lf 12175328519691929477186) (lf 132506789404901)) (node (node (lf 5704687637) (lf 3457359) (lf 5704687637) (lf 5704687637)) (node (lf 846777897163456660) (lf 131956025983066) (lf 846777897163456660) (lf 846777897163456660)) (lf 132505178595529) (lf 132507057873101)) (node (node (lf 123705863954589) (lf 3408241) (lf 123705863954589) (lf 123705863954589)) (lf 95507501207548606221221916) (lf 14698504347) (lf 141303419314353)) (node (node (lf 8486322024707295297670) (lf 16912449541) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 112713432342723) (lf 1585320401457348688) (lf 141304157569248))) (node (node (node (lf 237585) (lf 3375413) (lf 237585) (lf 237585)) (node (lf 12819243183) (lf 15302312036) (lf 12819243183) (lf 12819243183)) (lf 6241755205) (lf 136905372803273)) (node (node (lf 1261038684136964104) (lf 3490135) (lf 1261038684136964104) (lf 1261038684136964104)) (node (lf 3825639465) (lf 136354877866086) (lf 3825639465) (lf 3825639465)) (lf 1744981) (lf 9298226494919463764140)) (node (node (lf 11476967587) (lf 3449251) (lf 11476967587) (lf 11476967587)) (lf 35738356244527) (lf 68725987057693) (lf 25233924152)) (node (node (lf 128104447402149) (lf 16912539772) (lf 128104447402149) (lf 128104447402149)) (lf 43435608825923) (lf 9445746396616225063072) (lf 3547567))) (node (node (node (lf 1417373) (lf 3309887) (lf 1417373) (lf 1417373)) (node (lf 62126769446953) (lf 138550948364346) (lf 62126769446953) (lf 62126769446953)) (lf 6376005711) (lf 59930564976683)) (node (node (lf 1946378261) (lf 3490145) (lf 1946378261) (lf 1946378261)) (lf 34638710399019) (lf 120960776315028) (lf 7449927727)) (node (node (lf 99517145063587) (lf 139269) (lf 99517145063587) (lf 99517145063587)) (lf 96716463925156082222497824) (lf 139103322218709) (lf 1925307)) (node (node (lf 58827831894059) (lf 14630920282) (lf 58827831894059) (lf 58827831894059)) (lf 44535120437257) (lf 1603340847750594628) (lf 3178773))) (node (node (node (lf 1695919) (lf 3342661) (lf 1695919) (lf 1695919)) (node (lf 33538930286643) (lf 128656283091016) (lf 33538930286643) (lf 33538930286643)) (lf 14966972615) (lf 59930565189677)) (node (node (lf 12684861589) (lf 3506535) (lf 12684861589) (lf 12684861589)) (lf 35738222026805) (lf 136354476007624) (lf 1657386792662171728)) (node (node (lf 56628003266595) (lf 14227767301) (lf 56628003266595) (lf 56628003266595)) (lf 111063963566275) (lf 794719) (lf 141304224653533)) (node (node (lf 7315234859) (lf 12215189544) (lf 7315234859) (lf 7315234859)) (lf 8560262142083443769540) (lf 61029808365639) (lf 3359011))))))
set_option maxRecDepth 524288 in
private def p2472455 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x8c010801f127625043db87bb1082206c14a81ad173225aa5d0c11b130e25bc00080b9004600845d0899b1752267c5dd8baf12d62e9418a8294977b06cc4b34bbb930e1e644cb8bab12d62cec5db830512e61d844c18bb98b0a1e2a5d5c02300420c5414a88411756210a5dbc799132e008c00f8bb312ce06cc12f8bb590360d843dd88689767063c5c3898e976300940108ba697571edc3dc886512a21e241b086f90ed52ea6011802117522ec44b5829104ea2eaa5d8c795175f00940118021003e2cec167875109e613dc4bf897b0962133445687b7102e22240d98bad87ce259c1e4818f131d2eae3ad897297531e545d2c0250042211c3de88b3174a259c168875109e625fc5d3c4b109992e9642087b7102e008c00f81b297470b3c1574ba1823602e40248045004a008439e893b0f6e22b44a6878b09d216142668983018e1fc43d287610eb2232c4b9899f0a8a2e7e182876c973b1eec40d4b9b8e6a20fc4ac892a97332e2c4b34b97874a136a5cac6b500c92e4e29c84d097231db45c7c93b171b253c4a64b8b859a0aba5c4c2cf0ea22e1e3cc8b858f121b244cb4b838af61e2a5c0c023003e1fe63fc81b29023204440d4b3f8d82185a145c93b0e79000605c828b00010aae17f82ee800325bc4b381770002266c0c1c2d1056100060c1896f12ce05dc0228001067a08d40c0880f0f521fcc06282e905c22cfc4b582cd0555060e4b7896702ee01140008b811706060c40787a916fa1fcc4b5827501892e0e5c087330e7e24e43e088f7116e1cc4413804512be2df44b58275018a1fcc3d487890faa1b7c0364b81804600845be8b7f12d521263df884896ff1cfc49d894f10820a425bec2cd05612dee3de88b296f3178c5bbc4cd16eb23c449288b096e713341488b7191662dbe470884696db22245b5c94f11592da6169875296cf178c5b2cafd10892d8e364878896c305b41504b5f8d0a262a5aec60316b72cac49c4b57927a2d5649f892096a714a43b64b3d878e180a599c5c10bc5204649289408f5b1d6c4cf4459867a0ad220fc95f000201b40c287d705cb24dc408428b85ca05dc05c804512be008c00f896f083e266c14581b7102e1edc4208b3312e603143d687f3056a11643d4833d0faa01b411b878896672cec4b5889d8046008413a8290851705dc4b78b5704522cec4b5804512be227403687d50f521fcc062827516a60a2c567c2ef12b71f04425489d88b21eb444e89728f5b1eb415a489d92ee0d741ad8b3b12d609d4145895916a9107e05c8023003e107c0db87f990361eec5a2441f817201144af80010452107c4b980c50fe61ea43ea880f0e8601b40c289390f8222dc59e876113051eb64b0895b06960d24040441f84520b944ad8961003a068401d80b9009201144af80250046008400f8001083e01b43e987d50fae1e943d487ad0ff222843f988110e86031c0c289391276250425c87c10f6e1eec42588b7115a23b4446889d06b60d7408d825f05de261c4cb849b0e620fac26685e312f625fc4c584a709e22d4244ec4b9008a257c08e857909de18043c3441f96b6107c1ad835d0e8624e43e0884b116e23dc17787310e66209a20fc41f0f82225e49c873e883f08a40248047008a257c001889d116e23dc59e80c70fe21fcc3fb87a50f521ec43fc8831101e225c08e826516661b2c20f8ace96b708a40228001030a203c3d487f30e86031c49c84b90b061f0445b8b5989de11ac3c34b5786b625da5aac84b05de2d4e1ae897696a318d45a7c3af08112d361f38b4b966220725a4c6210e992d1e3678788968b250439f4b4387ce2cc63de888e910713d43a64827879a13bc236860285db1f5c175c93711050b961178b3105ca0bb417581770172011c022895f0002209c063896f09722d0c14587c1116e24ac59e806d0faa1ea441181e50b921cd259ec4b90b060f34277428b8046008441f893905162cf44b54b43845e257c000818510221eb43eb806d0b061e2a5a0c3bd0c352cfe011802105162cde39f8b05960a210259ac025003e2cd2413c22f02ee02e4023895f00021fcc3fb87a90f621f54407882700da079459b896b12de2ccc47b87c112722cf659d874313352cee16782b096731e643a64b378172008c010828b107e1f0447b8b32966b0f9c22e83ea966700040c283cd0b921b543014b31808e011400080c503c61fdc48b8826965f09d4185828c965b20fc595c95911ed2ca61c985e2964f17042f04b258d161a340284b2389661cd2590c5f70be6114c3568064963f17dc2f9845307652c3e2408b0e963b170c339866496370624317861a963322b447684cd0bc602640a282a6962f170c33d8662962b170c33d8add0cc62c4e4a58b1192b2240a587c24d01012c362e1866a96171b0c5534b0991ee256440a4b0791da2c164a7893a9607027c5124b01924a23f256dcadb000d2bfe04c84ca95fb1eec4784afb8726132257acaf5116d2bc60a68af095f31e9c0034af78f6e22b42654af58f8222aa579c09f051d2bc6003815515c92bbe3ea8aed80a21ea43e44aeb8d861812574c7a50f46001a573c00715cb01443d189470f8d2b8e3e9894711412b8647b860295bf1a1456ec3150ed52b6e03687a712921f5256cc7d500d92b5e3b48ad58f722542569c18f0c352b46164873c959f0f342be848d08dd) (ReplayFast.packedGroup 6 0x325e15e827505fe0a3264ac57f0f0d324e04f82949923063c15a4c8f8f8e0142646c2b715e5322e36289f299132b5c49e4c8783ae32160c789ca990712c4640c09f099531fe16589c298fb0e4c2ef4c7b85861cf263cc09f18ef2ddc2ef4c75877a0e042014c73879213ba636cc6d128531c639689f298df027c4aa8c6d96f6132a635c3150ed931a61c985df16ea132248cc06d0dc21f6c46a891898cf07740f0850f0a1a030c20b841115cd31965b285e098c70d043c64893928e224a19bc37b08920ee219ac33700be0cd2630c18f03ad317e227844d0be1317637381910c2d316e066852098b311441d94c5788a20ee262ac6e70e55314e02a805701261afc3964c51857e313e01b80be989b1d64625c57b154131261e98614979715dc3c5484197962102623c2bd0e793116583873898871cb4120872298832f5c39c4c3f924a223261cc6710be130962bc85a0981b264c33d898a98172dac49d4c0982ee185a5a1cb430c0530060bb82b097f71f0445b84ee97cf2ebc3044bcb929e205a5e3c93f11752c263048b0903652eee57a84ee976f256445b4bb384be06da5d7cb2b11d5107e5d7898e8003107c4cd8c2500012ebe611898a970301b41a387d9122e2172000c00112ed212e2e487ad8792180a000c41f1336008c010873d12761edc42087ad083e266c39e893b0f6e253449c87c1109625bc000896b17020cf43c587890b0a260c3ac87610eba267c4b98993060a1dac32c82f2975b05b431b869b0be52e4e22f8be697030ad41578177059a2e044b34b87804a00845c947dd80da1ed43ee441f92de107c5c38c0b12ed2eae5e58ba297530c2c1784b8797522e8c59d8977067a0b144b3818f131e2f2c5c38986975325ac15d8976971315fc59ac6c90f0d223e47b8959110d107e4b78b89083e25dc0118021111e046c4c384f312fe2ebc4b58bb111661ef442387ad852a0c543d6488f8042007c05f87eb0f76206c4468bad12d62fec61f87ad85fe1eb220fc96f083e25dc08d8987022a2fbc4b580250046008400f87510e9a3004168897b12ce2cd40db8817103a1edc3de8841115a223c14a83eb062a121c4cf85bf0a46157c268897e966b008c010835d04be0a544cb88450c4e18cc3dd898f131623c4611441f92ee007c01080bf0fd61eec446881b12de0094011875118020b444bd8967166a0f9c0d981b704a60f2420f4b8992de008c00f8bbb130e1e543cc8977133e265c6048ba912d62e8c59d82cf17120cf40bb84f312fe2edc5d882fd06ba22b445882a10f6e1eec40b88f1035a2f1c4b34ba98046008400f8315052a2eac420833d06b61edc40b82af056a0b440bb8ba897131e644cb8795133e0094011801f17462cec1678753067a05dc5d9896703662e2440b898f0f6e18844768c0c98131e544cf89770042007c05f87e70fd21fac3db87b90f7622b4433881b187e25ac6048c38987f0c545fd4bbb92de2eec3a48c3d97960aba5ddcbbb023625da61dc33d055d2eee4bb801f004202fc3f587bb10361fa43dc88db10ce25bc0118c3912d62fec18a899f0f26265c2bf878b0b4a1e1c19e834306aa123436482af083e2eea61cc023003e2e8c59d82cf067a05dc3a9836305fa06cc15081bf12cd30de19e8ba2986b22b44a788d898672fcc4454c318e661332617c6dd0f0d30b6167875298571aac032481f8f7e207a614c69b0e4d206649f8818984f305c3b64c1b8afe1e3a5c2cb77165100060008b851336306c612c2c912ed308e0128023166530860bb82b4983f0ebc2f84c1d8d5e1ac407c806497bf1abc5ef4c1b8042007c60cc0bf18231fb43de89430e792e16000896f170a0cf45d1896b182225da60bcad51085304615d8bfb05c20c543d6c7ad12e5302e15b8025003e0aec162896b12ce2cec0c7874f131e19144bd8c1107922d0e5a188fe98072b544574b85800225bc6018c0b170a25da60ac6c9182717043014c1182ee063c322863b131e25ec4c583c9181f17043044b85856e0aec162896b12ce2cec0c7874f131e19045c24c0b981625da606c98b0d0a179a605cc0305760b144b589671676063c4c7878b170e15fc4c34c0989e6301e5d8897e980b170436486049807300c4bb4bbd831e185a5d6c0250046007c59d82cf02ee1d3c5de81b3175a25ea601c01f004202fc3f487b910ce300a5d7cb3b02ee2eba601c365008a257c3c587890b1216141168bce98030094011801f0ea21d34168863f0c5a18e44b38977132e263c4c5825f0b8206dc2f18bff97c2205a5fec18f16f92fee0118021003e02fc14a8bf997ca1f9a5fbc24901012fd645785a717e71ee446d4bf18c4e1d325f7c2cf0ea12fb65f2886497d705dc59d4be98b0216945f3c4610f0d2ef6011801f0c8a2ef25f2c94f10812f8e4448be1929e23b25efc6b100c92f7647087ec97b718fc3a64bd98756136a5ebc7b912791fc64a387f097ab24f449f886697a719145b44bd18f1611b43c44bcf80da031c3ea8bcd92921fca000c00112ed2f2e19e8bc2979313d43a94bc78046063c0b6898f13162f163428b26978715fc3c54bc1804600845bf4bbf8b0a2e8619e878a97331b3c3c3400192de000405c8ba106b60d5c5cc4bbb85a22ea60d6896697330cf40118021003e2e6439e899b174625ac14a88410f6e205c0d68967174b0b441574b99867a)) (q (ReplayFast.packedGroup 6 0x191431680af002a066415889ca99c30d7c4f785c30bc223c43dd884519c21d3a672c3c919c71b4c3014ce185fa026415b8299052a271a66fc88d0e5533763c98cdb998e27ca66ac35f13de170c4fd867b199e2544665c7b911de1782575c9f30e4e22363608c94896f13dc27989d713b612c41c98b770bc90d7e4f785c30baa024c048805700aa051425b87b70fce219447c888d13ee274c6658aeb1386054c4e38cd5054a0a8404c82fd06521afc4e582af067a0d7c08d878913c61b0436289f30f321ca266bcc030ee13356038806f13960d44157435f858a02fc0d5835e999722344fb8ccb16ab2d544e34ccb82a6326c4e14cc78d8a3252575c091011a073c0ec81770c8218bc4f98aeb13d52b5656a88ee998b0b3c1504cbd892a1bfa651c4950e0d2c66048808d05a20762446c4b70f6e1fb649d87388f4f1b4c30247a385961d0a25bc4b713a5181e29184e2896f27bc4a686071386328c4fb8b190f4e12dc0a989c705fa0adc39f89410f76223449e87b910ce05240a888ed199e27ec19489cf0f7a170c4b080830236045c4f184f113ae00dc3d147bd86820d8a25bc6071386054c4e38145054e328c4fb860713861e9c15b873f12861ef43f689410f76223458c814902a223b44f785c312c2020c04c89d3096e02fc08d811713c613c44eb87a38f52001c3d187a50f8e0144572c67d106f0e442ef47a9870e0f041f344b78c0e270c0a987a713de328c4fb8b19056e1cfc04c89d3127a1ee446d8867029205444a6892d11da230c2e18961010600dc0d580b713ae13c44f18cc706ca20dc25b89fb0f521cd43e387b189762ba225bc4bf13de258404187650afe16842d280ef087601443e387cd0f4a1ec43d1885711a2001c191854b096e0b8420b8514906f27bc4b0808305ba273c13d88370f4a1f1c3d4881b8eb627ea3d4c5c30cf60c642ef8769087e01423d3c6071386054c4e3814505422c6465189f70c0e270c0a28153138e0b2c39f89430f7a1fb44a087bb111a206c0a489610106274c65e89e309e2275c01b82a50132272c57283c1078a001c3d382b10f5205dc3ea81b504a601b2572c03707ce0fa421c8ae4997b051465e8cca998316ec65fc7590b292b96165814902a225840418ccb13a6278c27889d7006e0e1c05f8007022e2b9258ccca313ee181c4e18153138e23b4456814513de276c2588cc9163232fc15282a101320bf426582cb0e7e24f44a187b90f7a219c3f68cc513a52c664f788ad0c0e270c0a8814902a6271c47689db1992170c25889610106335c4fd8cc119aa2c641c680070f461e943e380510a6233663ac89de9983332466084cb071a32ea66ac9ef115a23b430389c302a2052465189f70b86276c6648cd5056e335c4fd89d305fa13f439f89430f7a1fb449e87b910ce278c049809100e601c46628cb70bbe27cc338879718e21ca431486f2998b05240a8896101060e3426380070f461e943e38051022e331266bc9db199212c42e18961010619ec2ef838d1976132c2a18ae699ab165c27d4cd38c1e0ad2668c5230702138a667c67b0ed5333625a8ae699970bf466389d29993170c33e83950bbd331e165811b0e8624f44a187b90f7a219c3f68cc586ce06ac05f4cc18b86177c26884c90cfa3312651c8ed19463302662c4b51975330e31387930e9d33064f785c30bbe19c433d867313f632e665c89f2997f12c42668cbd81320a92638c093012219c43398c7099772584041809d15cd32e6049809100e601c43c9872d195f1ca431386f29947181c4e185dd02a6271c4a6814513960b3c15082fd1746328c3b589fa994701c4037832906a12d5616789ca95c32d543f44607828a0244046860713d6328c4fb862f15c1328e30389eb11da05144f78091011a328c6578ae0996f170c65ac6730bbd32be2e1862b0bbe19cc4f94ca38c0e27ac0a28091011a272c0c781d3039e18c415b82cd13ae1d0c4e989c707220e1c49e814d02aa1ee443389610106001c3d187a50f8e014408b831308b20d8a363c6c710552be608d836695df1ea41c68af890572bbc03647b5905610643da889899331afc3934ae1990a074a303c9ef0b86181c4f986730d8623b40a285df15c227dc39c89390f8223dc302812919452b861c085fd1932275c1c989db09e6278c1e484950dfe24744ac8ae09933024c048808d00e601c44d1864503a6076464c84029947258439c8939127a1f043dc88f71242181430186ff0e020dac22e8c9f0452020c56c4607828a27bc2e1860719461d244fb873912721f0447b8caf138e053436989610122023404186050c0605dc0e9864313ae0f0c1e38789046a2b6a659c66b0cca10dc20c4cb18cf62b72657c9ef194632b616689ca9947170c048808d039e07640bb87450c8627dc4eb873912721f0447b8ca299570b4c0ec46078bfa024c048807300e2181c3388ca98de61ca2653c09b051d327604f8ba68c0f23b40a289ef0b86177c64e89f71942181a652c33d0f11328616489d28c0f27bc2e181450702181c4eb8c9d13ee1cec49c87c111ee0e1c3d68ca119470f243044ca18dae04a40d089610302203c64fc7a915f13276048808d0c82076464dc2d11395181e2fe80930122023403980711346190c39581d3080607643608177077a0adc30388f70f8224e439d89f719330b440cf801907b1) (ReplayFast.packedGroup 6 0x1f2444a890313b6157c4fd8d3d0ed21db44f980e11649240e67884c901be10cc062841b05d2198439a48fd8c3e17c23bfc9df00a6015c2b6857113c635544fb84f513ae12e42bc8d5918e21e4c049809113d60f2427788bd124a23f468e877f0e5218cc34e89e713de17044814c718f26189c638874e9ab315e44f98cf70eae27ba3e0c6210f82279a6aac5231aa9355e31b89c29aa7148c46d8d529aab278c6ab893f11b635526abc93d0e7135562bd8d538b42046c4e94d518d521ca25f9cbf30e85321e1658c871385237e47088de9a9f19d43b44d4d8802275a589cb130cc918361d485f10c1a0dfa6a5cd430b41352633885f29a8f0bf43b64d4586161db23dbc94d0f6e24ec5684d43976e235a6a0cb910e7934fe314863513d617044f34d3d8126024439d893b0f6e25343c387690d8219c43944d358126024469a4d3b8e761a146444d399656252a69bc95710920a3248ec959123934d668e872a9a672e8c4e34d31903e06da697c5a10eda34b65c688d89a571b0c2e486029a4b02646924d2985ae0a92693c3570b4134961c084e09a47054c5934d2182a6178a3bfc09301221cac3bf87269a3f024c04887930c4e1caa68ec6c10f0d346e33885de85db0bb40364d199a262fcc39c4d178236168268ac09f0521344e24a859e91f724fc47d4d1182a60a345b28b289a1b027c636cc6d0e7d34261de8bfa9a0b22e44a7892c9a0712c41e4839315eb13bc57a84c89a03024c04680731346015c4b283d90772100a67fc07300de145c2ca4cf58592046c39e85a117e72fcc49e4ce5896218e431089d713d60f245ddcbbb19e133860a9829499bf00dc0a98bb299bb054c5994caf84be06d23ddcbb712711ee604c809f0546271a384ccf101620d8a25bc25f0e010d7e3e08709096e0d7c4f785c30126023c65789e309ee13cc4eb89db013e12c41c98b29138e23bc47887b90f76254445884c90a46337c4f986c519ba15dc2dd87490f2a0a8c4fd82fd199d337e0498091011e1e6439585bb0d8215dc66ec79119b70cf4660cba3139532be4f787c10baa024c048857f19ee27cc66f80930122015c02a87930f0e1afc629c6c10e4d1f061af89ef0b861f044f1857f19ee27cc31f8caf13ae17845d789028f831f043a2835f13de170c049808f00e601bc27b84f313ae276c2588393165223c43dd88b10992148c66047c193de1d141af85c30126023c4fd867b0bc223ac47787c10f7223dc4a88c5319b627cc4f186c50f0e1da42bb85230b75336629c876898a718fc62989d691db12c4264470993de1c2427b89e311da18fc66d4cd58122023463ac2d118c123b638484f713c627bc2bf8cf90e1213dc4f1857f09ea276c258835f13de170c049808d11da335445588b10f821eec45b88f109de31d42f24cd589ea276c27b89e319e214e42928cd913f51c264eb89ef06be1c244ed84f313c6336c27989e318e215fc4e58ba1055d32be4f78093012201cc038867111da1d146574c71812602443a4874b19bd2bae0c7818291db19ec638879313f51c262e184b107262e1225bc09906be33543848ce1096e27da3e9c2d30e9d1b1e2bf859e896f27bc2e1835f096e278c4fd805700aa175435f80930122178447588ed11de1f043db87b911ee247c4a88ccf0ed203bc29c853d13b613d44eb87d30e8a2bac4b080830d8d1f4e4f789610106314c4f986c7892a328c37f822d04061b1a3d2c7a50fa601b2629c05700aa175435f89ef0b86024c0488c530e52189c36087ad13d5311662285e0990f024404682b7190d240e3138ce513d521ae0c98b3a8e1327bc1af809919aa337467f85c310d6340c4f1875913be15ec67a875b139e34044ed84d70f0601cc02b84291a1223ac3e088b7120624ac4f789a312ca12e42778735077a09d44e5837f138e02a400d8d0d0e12343c4f586d31a0a1992687c1930c393436049809100e601c439586f31a17064c30d4d0993de0d7c683c5c30bc1341617387909a03170c25985251a0133d602b805319e9340e66c8093011e01cc03785011a0613542ca85ba9a07140404c8093011e01cc03789db096616542dd85231a03132c45887bb11e2178267fccdd13de21ac04c85d512c2020c02b805513e61aec36287830eb61d6429184d5139e277c4ed84b3099622ac3e088c112062c742c28c6699bb27bc66a835f0eb61d644e789df19ba278c3cb89f313a633f63628cfb86821e2266ec57b19ba33e64f98cf78d8a1e1a67ac4d50ad933762e1879319ba27da679c73d12761edc47685e099ab27bc33d867313f627cc66a879713a633be4f18ced8eb61d644e789df19d30d045c14cd590d619c44f7867b13f619cc4f98093012201cc0388c710e521e0c37984d50c52189c27e486b93de0bf443589f719da19c433d867313f627cc6748329139e274c66a893d0f72219c6774cf18962132a677c2c9012602441a0878906c61b0408d87290f2e278a674c86b13ee0bf404c835f19d133b643589f719d70d7c6704ce9938e0b0c673cb37052933864f785c319bb178447687b71276335656889d2997331f41c98b7690d70bf44f78cd510d619c43398cb890d702641af89ef0b86337425b89e28f7f1efc4354cdd85fa33544f78cdd06be27bc2e18ce10bc223ac3e088f719ce275c67289eb0c4e336a673c74b00e2268c029896509ea))) (q (q (ReplayFast.packedGroup 6 0x17ea6d6c27514652c8e1c98b230bbe2bf44984da982a636a46914dab8b82170c55d4da996ca0a326d3c37b084d341655084f514ed2ebe3018baf0bbd24f639a8d0509dd2456014802d09c51f1e4f58d8b13f60d7c4fb89e70ada148c3e389e30a9e276c25887391aba24ec1c9894f13ae25343b4868513e618a46bf47c79b1627ec1af89f713ce020c4b085230afe1ce449d893d129e24fc4a688db0eda1da42cf85a1192a2f0c073820b0d0a19ec3478b930472014437087c7128e24526d2c2750519368e2648da196ea178a5b6c39307c22db4264435f9b160d7a6cfc4cb1b3b02c42d04d9b8b42336e0588cf086bf15b41af854f13c6148c4fd857f13a6046c2d088d9129e25346358bc319b6271a6ccc6d31929365e31f8cf89b2719ec3b44d4d929a253c46c8d169977097c3834ad78bbe23be56b88ee91e3024c04683bd07923532456c8870ae700dc1f4435f93f60d7c4f5856d19fe024c047805300ae148c4ed85750962364c2de84f713ae0f242b989e711e227cc4568cbb0c0617246c34d95813e25545bd8cf099771b0c6c348ad896201c44d188f9129e22b42658099013e271c4e58b3b059e1d3c152863b02ce0662478c9eb09620f242b989e701260244319872d0e5619c434d86c113de1724478894f11f2180a478c8ad129a241449684c909961dc43328735071e0e1409b81fd197515ce04980910b820e4c26488ab115a22c44ac894f124a23dc44488f10c060f9c2b986c1006e27cc4e186410e55364e1af89eb012602344d180730a4616bc3cc89f31b26275c6ca89e70b821a146c48769077a2544200893f070223bc2ef4d958c72102420383a307b1364e1af89eb13e61b242b685230792364c4ac894b1a9e361a6c9c8f70c161e240bb833d056a272a6c8c193056930a604980910dc630a26b2c4f51ac9363e34283931a6b1da4457cc030991222e49f88ae86bf15b43ae856d0a4627bc1af86210c5e189c31689e7138627cc4eb85c30ce6222c2ac89db096231a2445c6730b8627ec2b685230ed225444a6893f129e23bc44588d90bbe0e4c4ed854f13c6125468980370f8313b41f4435f86be15b43a687c10f32363a3e0c9ef13e615b44e986c51a6a1e221afc7c10ada0d7c2d78d8f93c6274c2bf8d8d8f1634d61a0877f8ec2273a1afcd8b0efe0d7a5aac93f11dd0d7e02b80551b161af4038805300e61bc430a8b550aea134c1af4b55934601cc27b83d706f20d7e2f8835f13cd1dfe3a789fb0ada148c3bf8d3513c6153c4ed84b10ed2254449f88af0996027c5aa4d358afe34d26c5c7590ad91fa649f87e89b131a1460a8d390ed1361e3ae89ee9aef25446a9c93f11151dfe04980910ce21ca439686e30c3e27bc33d89e68ef717c44f345738b821a1463e45719aee27aa2b6ccff0126023c02980570efe15c42b685730eee16f22b8c77b13ee15c42af89e313be15e439c893d127e354a6c2c4ef0c06360658088bc99f3024c04689a300e6101c20483a107b1339604980910d821b4c394869d13dd32a66b388688ef733942b8855f13c61dfc4ef857b0eae1dec4f78cf901260244038807317e232a26bec11b06c535a608d836499cb1ddc2b8c77f13be33fc049808f00a6015c2b885bd19ca35f44fb4ce599ca279c3bf805300ae15c467f8093011e16f46b48d8113e627ec2918d838d0a2d726c0c79913a60b244fb48bb8ed222ec4a84d7f81260244338867b0e4e1b8c4f74d6999fe024c3bf808f00a6015c2b885bd13be27ec67289e70a4635f44fb873b1276253c4a689d30ed22e7c33d8d689afb1e644f989d30b0a35b26bdcbd70e8535e60c486169aef1b243014d75971e1cea6b9c6c10f1135c619e82ac9adf188430b4d6b8f6e2e7a672c9df19fe024c3bf808f00a6015c67285710b7a16146b589f70f3227cc4e98d6d8f1633dc1a08d699ad2273a6b5c9d313be16143c587870682273c6208ce513f6277c25c85850a4623144a8850d0ed2195c6b4c75f13dd22ee49f88bb09dd359631c8b4e9aab2cd44f54d518d9227ca672c7771aaa27dc672877f13be33fc049808f00a6015c29185bd13c615b46a889f31aca2d3c4eb857b1a312d3e049808d169d354604980911aa135966b289eb0c4618944eb89c30126023c2de89e30af6344c46d893f127a1d0c16389d29acb024c04785bd13c6358e3648b6e9aab1dfc4ef8cff0126023c64489f30eae27bc6b1862113d61b0c6b28d549acf24944914d658f2a16f26b1c77f0eee1d326b0c3c9092a0f82672cce50eae01c403986f09abf15e46894d5d8e72356e60584c89ab3188c60f4ce58d821dfc4ef8cff0126023c6728d5596de278a69ec635183d33963cb85bc99131aa404980910f2618cc3964b6f8af61e1a459c16d0fe718942fb47b991662dbc147477f8efe014c02b87f313ee13cc2b987b913ce1d5c1af48b78ce6341a3dcc7f313ee015c029877f09e615cc27b89d713b6277c25c85af0a46161445b89c7139601c40378523059e1d3c67287b906520d445d148b7813e33c467288ab12b222dc27783bd079227ac638cd1d0c291fce4ef85850fe51f5e3eb806c96bb322439c4b2587922d7439c4903971e1ce23f9c77f13be12e42d7808312c2148c650873d127624e44a78959115a2534461892d116e143428787870f1613bc11c846b06e201b43ea89490fe6) (ReplayFast.packedGroup 6 0x290c33d8a3e9c670b2c01b81b69c631ae403283b10bf138be0c8861c9c5b18d42f84e2b8c521852714c11b0b45389e23f83d88f4f17243d34db594662c2e6e8878a937f291467b8a42937b1b0c33149bb9b5626e633d85de936f170c2ef49ad935a2b0c33d8ab4936b00ac6da4591805600a4152458f8b2201f42c749b380f201d42c949b196162aa24d7c2c513fd26b633a8685156526a651f89a1143124ce49989a90ed126ae270810109b526a63b5830b144a14a45114985802a26124d3c30b0d0a268460b876a934b018406b49a3806600c430e4935827e24d24d0c153165d26160548965854a0a8c4aec21d02e525661da84da926724cc3b4494f89ea18b43a9494984ea0ae40a9828c928f13d449fc6390ea524de08d82c506cd24d610881709267294c2948a509263054459349238b46248c383401b9332006a497c981125d24b64bc892c925725c449549259342249248bc99d122d24364ca890c91d325f447448e792da239a472c99111c923864c688e091ab25a446a48cd92ea2332463c985118d02064b2808090c32594430402f804e00ba01ec027007900e6042803881032574040401380260202008c0110101003e0078080803726ec00d492f9362006a496c9ad003524ae4d4801a924b26fc00d4917937a006a486c9b9003523a64d7801a91cf269c00d48e5936e006a470c9b5003523564d2801a919b26ac00d48c79366006a430c9a3003501de03b801a80eb01d400d40338066006a018c031003501e603c801a80a32184028400790c2001a036c8d500d9229e46a88a68f9b245c3e647b3922e1eca3d7c9170f5d229648b88a490f7245c43d47ab926e1eaa405c93710151f8649b87e08ba725242e948039292200a461c949121923064a488cc912b252444a48239292208a404c949101121664a388589043251c410486f927e21ba3ecc93f0fb122fe4a7892c86ef253c1bb47db929e1f6a44fc94f118521364a7884c907b256441e480592b220123e8c9590fa121b64ac88c0841b21b4106485390da214a3f7c86d0fdd20b6470882c91372384463487391c222fa237c92508dd111649284448fff24943ff413b924a04ea39ac9350e6921c6499873490df24bc39a483d92561cd241dc9310e69174e47285d2907323a42e9482f91ce174a237c89f08dd111644d844486ef21c41bb482d90e60dda402c86f06ed09ee41d827a900720e413d4801907a09ea106c82f04191ffe416820c8277201409d47db900204ea3ecc80302751f463ff813a80db1f6c03647cd8fb201b2028c7d100a11f2e3e580508f671f3402840078f66001a3d7c7af000d1eae3d580069647170c5914baf8b822eba712c73d1559372e0198dca9c470b0c6864dbb8b8236ea6cbc4f51b2d3726361884a99ab00cc6e4434f8c460d3a132c08904c9098e044826284cf0224133411d810e0472051c02101450986044826082b7008c0ad41578046055a0aec02302b905660118158873300941cc4397804a0e5a1cdc0250735125e04584968937022c24d44998116126201cc01f007130a630f8c2898b300b462c4c578c5e3352257c02d18ad0f6601983d887af00cc1eb43b7805a0eda256c093095d12a604984a88957024c2564273812612aa056c029015902be01480ae84db02441364271812209c2091c09104e5048604781208077023c091402f805e00ea092c08f024900f6017803c961f00cc587419d806206720cbc031032d0ece01683b284df0244137419b8062066a0cfc031033d06660188198877300b41dc43b5805a0ed21ddc02d077505d6015817482e700ac0b94171805605c26d3c4491b4d0cde01683369c4318ec3a94e1f82360aec1b14e1d80c60cea70dc4fd0b69386639284770e59385e1bc861a921324944844e119c221cf270ac1bd08052d060bb8b409c0f0a34421c93f108524162c28a868fab253c48247c99c161b6403687d512921f2470386830d020142709c3ad0be938464a6893a9c1f1a7c35080649c1b03b43b6439d87d20fac1b5839c9c1714fc704c31d0ed9381e3b58769063a0c6c29e80509c0b026c18e828e9c0703b414747cf80a223543e74e018b0a37fe25c84ee9bfb19c42fc4dfb8cea1daa6fcc529150d248e491892511b937de5c688b89beb1704545487d91aa21f243cc93710f137ce04c828e9be3228c43bc94910ed37be3608ded877a18526f5c5290ed125364a7894d0ed537a622586bc9bcf1b4c3c34ae389322b8c0364de58aee1e1a6f0c3bd1bc1378e5ad87389bc3121c2004ddf8c761d3a48ec2fd0ed523de48e88f69bbb12e45434ddb8e021dac5c6891e9bb30eb42f84c2b8ce21c1a35cc6ad18551ade35b80630d7122064a388809baf17842f385c5072d37560c782ac9ba71e246e8c34114691aee030805f0d750d3e1e9861a869b0d3c03d834c9b9f254446d853f0eda039c2d04dcd94162aac529825f06820d826e5c3d708e612043934dc986962c3a6e3c2fb0ebe091c0f74dc58ad2159c03245638ac615940324dc38afa169422e84ee9b83018403183329b7f04441a84dbd892a1b0c33a86fe9b771cec5ad86089b730a9415080ff015d36de52c830514d92c7e58f8db5805a17da634c5c118d136ce32087d2925b24b439a4db182c217ca5f1cbe307cd2fde0188bf69b5f00a401684e095f712cc57d45fb8c66)) (q (ReplayFast.packedGroup 6 0x3c7e259873d12762dac44f84c90a1a1e2c3c3843308ce3a8278ec3451e371b6c3c44f198dc6185278bc38109993c5629d853715d93c4e1608eed84ea3bb2788c291098b1cbc26285e2999b051c0a78ccc9e1f14942598275057e027c64088ab116a21b4424850f05c20a3a786c6210bed3c2e25a8ae89e1329a43108a6a9e0f2f941488099113e137c78085230e5e143a34bc69700a2244a782c4950d8a1bfa781c9e910553c065f08be50bc634941484eff8b9e078625e88be82772c0413a85c9117e12f474086050dae1f5c3d581e1028e04ea77ec4870e513bee2938ef9891e167a77bc1450be53bd62fb85f11de7087c0b84ef198be12a2777c25f06c13bb61838eeb829e0a32774c1b7036a04a40c24ee784be24da772c4bd15b53b7e12f87049d1f2b0c24a8a7e9cdb008401182909a1338f47368e8f1a123a3274bc34114e5342671e8d091ce9395e5eb87a29a1338f472b8e970eae3b9425c8d0914162ab455482c11bce389476f8aa69dcb2a1c5048aa1153a12c41608de70e7a2a6c76fc939176e3b662778ead9bde1e1a684c4b91a1217f46f38ede9a1312e43c5878706821b047568cf71db2298c2928a711a121aa439185f1090e0e04771c59f1dc330d42644d098f0e1b046848a1297f72fec49c4ed9957e3af45078abd0582149435487230e7a121c4a188df0b3d3ab63c386c114222b1455d8d0985821cf430a8d0912713a5e76c8a2514463ab474b4ed984ea3b8425c8ed9155a1ce449d8939117e2edc27787870bfe1d5c5538aa90c3e33dc5554ee1950e2a842588739127624e445f8bb709de1e1c2ff875715362a7430f8cf7153d3b6625c8ed90bfa379c3ab8edf9d7a3b5c5624ed989721e1c3ab8ed90c3e3b742928ee10c461b1476f4ee18a4a388c5644edf958a29fc68c8ac29dbb2a3c76dccf715213b6625c8abf1d7a3b5e2928e2298cf213c4628c6705dd395e71e8e571ce93af65468de7151d395e71e8e571d7a398a76ac34114cd3b4e26682911da30e040a285f69d7b1d5c71e8ebd1bce3a445364ebd897238f475e88b916d61e2c1a08ed09d7b3b3425c8ebd09dd3b467558a629d9f065c00c813d163d3b363c58ecb868229aa764cd431a253aae04f852509953a3e7368eab1d1e3b1e5578ec59d2229ca747ce8f1d613b0636285c91d730f246c24e8f9c7a3a3c7314e9384be0ae41b04e8f9c7a3a3c7488a649d1f3a4c7488e8b1d1e18843a6874f09ea3b043548eb90be20ea42698783043a0b540b8813d1a16185c761c48107ad3b0667b8a6e9d7b0ef468e8eba9d1f3a3c2e48a6a9d1f12e413a893d117e20f443883bd11b220fc44d878b0f0e000474786c1028a3aec75e8eb91d7e1b243ab8ac29d7f1d5c55d4ebd99ee1b4c75c8abc9d77188430a4eb98d523ad631985f29d5739b471e8eab15462abc5188acd142e3a9625c827505821cf449d8be5113e3a9445f4eab9d563ac67398a249d5b2dbc36286d3145a187c5144eab9c7a3ac47568eaa9d5f2f5c63d4eab8f0e1b043ab8a110b9233dc5078eab14253ab671e8eb11d5e227c5f2872f0f0e1b0475682c11d6a1d5c39e8a9d1272172467b8bb715362a7c2778eb78c3e37b275ac2c1113a1e2c1a287871d4a27843ab8aa90b9e174436c8ada9d4b0b0444e878b068a1e1c397873d1272250c5db88df09de3a141b9846b1d493ac613a8eb1142a282425c8eb3917e1fb2758c2751d5e22fc25c84bb1306277455082c10e7a25043c58787068a1b043ab8a9d19ee1b4c36c8a9f15361f5c30f87ab0c2e051c0f0817702753abe49d8e9f1d5b1e1c3608e9b19ee1b4c5648abf1d571aa430f85f10e4618541d783b11d0711cc2544e6d9c7a3a0c7364ea986820bfc70f4ea784aa1c12752c7d71d1e051c3d54ea38bc22b6433e8aec9d430d144154e9f85821cf274ec75715393a6e3ab8ac49d0738f47418e569d33189c3a74e839d06398a3ffc151060209640ee87fe9d073a0c739ce7317853a5e3ab8a2a9d073a0c7334e958eae2842749ca031d230d045e14e839786054c13a84b91d0620f4438893d11ae20fc44d80011d1f3a141a2878708d61e94748852b0a4e323c1838e8e9d073a0c746ce4914e53a0e7418be51d193a46748850e9d1b25247464e9185c23a3e15f8da49d1b170c745c75714d93a0e25c88b909de236474285c50b823a0c1764e8989ea3a1e316874c85db0d143c3846b05da0f3a742c08b010e1692741c3c50b8e171472483450002274456d4e8182fa05ec56d49df93be004c0078011118d39fe1cc8e7d800e21fa440c37308ba13241ee8439110139ee13a88be9cf338f43c54e7790da2c4463386649c8f391c06247f58f561fd23ffc67f0ffd39d63c58e7386822872738ce4914c539be3ab8a8e91030e6443a888115d217341e74e6d8f1639ae1a08a689cd305dc0da4e678f1639961a08a029cc739245334e618eae2aa272fc87116f6320a72ecb6b1905396e23183cf000e221272cce3d1caf39245324e558a6e394e1ca84c89ca3170445f4e4f951215e45434e4d9116320a722c5c51c89392e5388e4986821e2a723cbcd15b139162e38ada9c87390c16382bd13f9390e50182c11439390639e8e3f93fe0b0450c494985fe252271ec57f0b0a2a5a626cc4d155938ee5568529154138e623a847f080d1236249848d105538de16589fe9c6b) (ReplayFast.packedGroup 6 0x6da7f6cd75061627844c382751a8a1dac6bd884f1fa23fae0768fe9966e0a3a7e8c44304ea0c2c2a288cb11a61fc47e880509f933f245e14fe78022245a7f2c84d05e13d0e13a830b1c1625444a5884312b63d0a7f1ce0b182e3812791c58104ea0c2c7f1894b12b60bc41778f230f113f8e2c0830b1a8a1dac29e8acf15da1f3c56c89110f1209d418586db04661b441778695109e210c4d04acf84ea2b3a7f0c9d912fe140454982c10e7a3f7e13a830b12762e345f2884d1a8a382c178853d1f693f261a08fc914053be629e8ef89fbb259c4e0834504ea0c2c39e893b171a2f944268d451c161dac6d2853d041215fc57687b3191e1f3c3c38ad90fee208448887c90d9e031c34a82f5029a07927e4cd09057e3f227edcad50ed53f563698abe9f9b12242d24fc9868227442808fd5081f0c2c13a8843051e38146d281471dda39b440c83451fb6254c4a589551212256c46f840f0f0e3f247da8c8f05ea20847e687a49f931e1c1a0834504ea0c2c29e8f650b42167c0368ad9017a123440988351f923cf2207c34504ea0c2c2c087850fae2b643d58aed1e7a103c34085cf0cc53f6e1858275108638144d08eed1cda0d146a2876b0a7a323c3e787a5122216043c387c90d9e1a527ecc65d03c93f56280884f11b625447e18845107e2e74000857f0f0e2edc185876b1a8a14f470583450a021f247e98b9308d61b3c2d28fd51faf1d745214fd586820d1419e830b1faa053c10280b7184206b27eac275191e1f3c3e587f1106a2444132869502a613bc05b84bb018e06b43d5813105e93f4e1a287cd15b21fdc6a2853d06161dac705827515da3f460ff8f389f87254413a8e6d1f7d0efe7e1895117ae0efc39e89f4877f3f0c4a8884312aa237c4a5895b17ae354c40c83be9f9f0ebc2fa4fcd8db207921dfc2751c0a0c2c6d2814704ea0a3c77685011f9a148c29e83be9f9b0d041a2827506163d940368ad9102620d479e857f0b421e1c67b80bd1f931b4c132818503693f0e6a28e0b0a4614f47e48fc31086354c5eb83be9f97137c54943bf9f9209d47368eed06160a3c04c8aed13420d1439e8a93156e2b642718381075e2a0c24480371f760efc1f14fc984ea0c2c4fa89d91e5627947e3c08501161cf449d894117ca30fc147809909c60e041d78fc587d627527e1c001068a14047df8849128a1cf464a87c91f831d745624fbf909e351429e8e0b068a09d41858da51dda3ed40a38aed0f9e0bd456c88290b0207943e487869f7b0ebc26d4fbb9b4a3bb47dcc14715cd3ede1d484da9f6b3bb43d987f7018d3ec659b8f129f4b34247d28bc31f5a282c7d882bf0f123ece13a830b0da21b7c1198aab154e0bbc313884f10a6210c4ab8da513421dac0a28d4915493ec650589e1130e140415f8faf97a23eae13a830b0f9a1e943fb8fab1a8a1dac2a08543191e2b3e77681ff159e20fa7d5c27512a2252c421895b1f560bc27d6ca0b04ea0c2c55682c11c4a24ec5c6884d0ed60bbc3c486590eba2aa25c3c5810a7235144a88bd7170e31ec50a4b878a022e1a7d5cf49018d2e1e29c8d4512a2210c445827506162e1c1c482c113ea2b645e680c701420a4c26581471ef90e2629c8d4512a2222c5c3895511be2f5c421830b0e7a36947a48eed13ea051c1c44fa59a120d047d28a669f532c0441d4d118b8234425acc58916b13e9e2c48c2e9f4b14e47d1cd951a893abe75789509e770b0413a830b127624e45c68be5109a35143b58f131b4a3d241478443028e130c64787cb0f5620f43f888210b9e3cea7d0c1e505e93e7e29c8f9d9a8a2544421827506162bca1c4c3891ecb16047b243898f4a0e2456c4f9b991e0e345744f99872a20aa7cbc5c314553e5651686c914513e4e51586c514593e4604e80be9f1f15fc5124f8d8f4a2b6478a8f8b1efa31b27c5c09d0713323c1c48c9e9f1311ac2774f879e4e20f42f1827915dd3c9e2e385c5193d34266848f270eb22aba7c2c6d315513e0e5e680c69f0310fc2664f7f95561b145544f7d896a327a7bdcac117122b2a7bcc14103d93d3e17f8f4e9eef1ee46784f75872613327b9c085011206da7b8c39309921cbc5944f6f845a08dc0d7482f917e13341b7882e9ed71cf449d8b6b1ed53db639e878b0b021e2449d8be51e9221345b58147004609d47b6884d16d6053c0a38153004609d429b8f15199a1f3c56c88bf0db61b7c119882f06de0bbc14484cc9edb3db425a84c906de22fa7b6c7af0f561fdc3eb80c704660bda7b5c7a50fae2b646478f150f560e2625a838909913da65eb884e9ecf0e042fc4f659726167a7b1cf5303c93d861788f2305dd3d7e1c985e69ebb1b245354f5b94d23c2431986c914dd3d6655a86c515653d5e53686c514dd3d561c984d09ea712d47a8c5cf10dd3d3e04f8e1f17da0a3a7a6c4b110dd3d2e15d8a029e9309d41848f4781420a3a7a2c013001e00c27a1c28f01be0bc27a0c03703693cfe33284370cd53bce2fb85f1027a3bca79ecbcd10463cee0f28f39818e0bd279bc82315b13cd634d8f309e6700dc1f54f318c3e17ca797c75d158d3cb62e1867d0cc93a8e2e186db1d453cae0a98b371b493ca60a985e69e4f3424762c7591d893c9656586c91581152e4cf89f90b42169421d805111a6152a791c233179d3c862c38eff1e3b174464f8f1d15b1)))) (q (q (q (ReplayFast.packedGroup 6 0x3efa7a7ce3b0eca0e2405c879f0afe1e2c13a82bf1fc60d141a0897713a23d3c5328529200235127adc3af09c13d3e15f8501206e1e1c1a089d112ee09d415f8fe306163d6c3a984f514c23d3c4a8895510862f1c46f8eed1df23a847dd846b1f8712ec2774f4f806e0d044e88977057e3f0c4218f4e9f87351429e8037068a0afc7e18fdd1aa63fe27adc34113a225dc18582750c4e3d6c5358da90d221b743478ea0a06f0d044e98979061609d43a48747206e0a3c59789a10132051453484df0ab62c8281bc787068227444bb83451092255c3e490358eba29b2819c25b0d1a1c02818c02100460a4a817cd451a5a167a804c28f1a8a026429184dea00325444a58955108621b446f8b2f1dda051c80050038da2079441487cf1ffb1d744f64ffb811612327e9cbb7110d3efe17a814703c93d3e42789511f7e211461f90091fa5399e15d8f4e9c7715fc71d8e669fdb0ef47f0c4b109dd3b161b983ce9c773b1471d8aa30af63a327efc86d11ad3f7615f8ca71dda2bb2749c34105fe3a4a7d6cce914dd38ee05c8e3b07113d8623984aa9c770afc3c98e3b0f161e245e8857b13ba299454f8ea91ec21b4443387cd10861fdc65380c69c771e4c1a08a6514de15ec625ccf71d1524ce27a8fbc8a9711e421343898a9624cc50a82bf07112e1e34d85f087132ab450a830b04ea38ec1c48a93189614e46a2894b12b60bc41778789170e1e2a71dc9f513362ab450a827520622a8471d8b831a8a0d144a8894b12aa210c43688df165e3bb40a390029af7327c80549338a9635ec4c389e114160b0449985011fba2a247128fad068a3cea499c9331cf13f7625f82c10a023fb26bdc2c31af52e1e1198b869af7152c6bd8fdd1ffa28227eec5011fba2f0a6bdc54b1f3e35ec1c48b831fc22a1a7cfc5391ff50efe5c78d4487130e247cf83be9af7152c817857b206235ec39e898313ba3f7a818c4bf077e2f0a817c4bf0f160efc7fe8d7a9d4b187c35485f288df14ac752441395da323c56c8ae90d9e104c237502d958a170c55b502b9d3e2b3280ec4951a2603a42d2454b8a962abc8088e628cef124433b86fea0231d6471e4ea58186143a74dc50f086a14522a5c57f0a96392a417ccf71d35152e8088a170afe20bc2a58ea51545152e50b82c118f624ec5f28ca7097e250c46f8fb10a02152c49c8bb70f161e1c1608be5133e27e413a875d158e1b6480580b1203940a601b83e69e2f1b6478b50118afe40447334e95942633dc74a50278b4a10ec2d05025806e4022811c1950c3940865f2901d8522051c80acc9f097622fc1b984eea02315fc3ac878b06823a9453242ed8bfe0bb27b6c0f3012a02b27b0c27505fe387c178884d10c9380e13a8e029e2f054c751482f905e2abc5568a0b05822a2413a80b9013e3a7c49d8b6b17ca0a440a28153154a1d643ba8a970bf212cc78b4f0f8b8e17142218ae69daf09d47b04ccda016407421d8aec905f33347b6882f1412285450384b31dad20be3c5834114c61e2c7879011154214ec29b882e9edb15ec4ee8a09150e3db45504ccda02a15fc3c58341140633347c6c759152933363c583410a7614dc538882f813e0afc3c583450f0e09d463d8fb11276250c5b58be511be22741488e8502a6051c7c687cf185e1b64666882e9c070c24701501f9e2a2b6280ec78520161bfc80dc44315d9406656c9017904607927b6c5811f1a0d147b650158afe1e2c1a08a030f160d0453190118f160d041a2901114e1404e0a38290a0230afc04f900f18f63e344a188df1ec9329e13a8309194d3d3e13a8f4e9edb027c15f827518f624ec5f28f6d0521403e0458087010a169c05f87e911b53e3604f82bf04ea31ec7d8893b16d62f9444e8291028e3e32582c2c10e7a2c147a44fb185823ec272bce5712a14036186876b03fe0bba753c6d11d4d402e1a28ad8817302e47585009972611ac1f450078d2224c2802c3411da93ffe3c583450eda1da42cf8f65061a10f44154fa5818e0bca76ac3051af934264e3800f00260044473440f881a143205ccfa51a12103c76a8a0b141214a42bd8d4512aa237c05c85a09dab0afc2074df98a7237e2207cfa504ea3424185840f14162824294857b1a8a25444aa884311be3674147440f9f4a103c76a8e789e8724ec42682f10a0a1e2a77fc275061614bc7ff4933955a2cdc5568d75061609d47768aad1e562a5c1a289e1130e0b6c4998d45088614d457687cf15b224442c3828b1f763bfc5cc8694881f3e94684840f170627744c18f431e461e2a207c341081e21244ab8d450a522992207c34504ea0c2c7368da51dda051c20785291a8a252c4aa886d11be3f8c2bd8e852001103e4ee840f1f85400e7f190018af63d942cf8ad915da327c21884bd0a1935ee5508d7513ba260c59b8d7b1f7d312e29c8d4512a22f5c39e8c4b0f153ffe6a2895110862bca1c4c389150e2a4c7fec5291ff50e261a283889ff735d46a24ff995b23fde24483c507d13f262be8ad89f4b3e942808d091f92282c76a82bf179f27844c3827506163fb45568ff512a2252c421895b051e0bc43c48bd101be3ecc5e74ff584ea0c2c6a2876b08862b3c7f780e301da0bc41478ff39086213a420c275061635143b5844310823fbc07480ed1c0a3fc65fc80be9fdf15143d988d09083053c77682051082) (ReplayFast.packedGroup 6 0x3bb413a830b1cda381485b84b9201225444a58bd710da1d044fa87d71d421eac299840ea01309d41859008a1732d2c1f250b7868a2a844ee8741201624ec4268f3ca0af2b24185827520ae2a4474f893b17ca40da82bd0b720ae1e2a85bc2c1166d415e160830b1e562ad44f8899704ea0a3c04c90af153e3a547ad8a809d2b12e4160873b127624e45c68bb71a8a13bc3c380ed0a660f241e2905685db0bb474a50b5899a312e5bd887095e70aec57947db8962281a176c27518961f6c4fc8acb14e60d0417f82b905d91f6e3ed8759216941f61a0907ca16b09d42c4858514ca27741a082ff057241f44338865108621346d2828f1dda0bc48538789028e037c56c86c51e7942ce2c28a9ea1630fc41bc83b4a15f153c26f509181d204727bac09f1ee9312e74690871c92312a843ce4914dd2dce1c98b72916f054c45b508196e213327f6c78719ee1b2455d4135826a3a5650b8e95142e16143ac8a0890f7026426642ed9fda41f209ac2ed10f604d48408acc826b04d48439090a15b0b7c3c450ab95fa20ea854c08b01121c12853c345214b1b443c44b958d662e52851cf7302a62792843c75905821d042c2909f12762f9413a8e6d128230fc6b387c114ed20be07c85be826b04d44175085871e0f8283ac6a3005600b42fc4cff99fe41d278ec029005a26042af84e499ff023c0498cff0b7d04d6160874112721e1c367878b068a33dc13a893b17ca39b45db8941187e2e743ab8a7f13da04d243dcacb0fb62b24160873b12722edc49d82750f0e2a044f88997210e13bc45f83c108d61d5c78e8ac285db0bb4842887b159a42462c28759154133362e1883c90f7413c1608741127625045f08b6b17ca333443d904ea0eb023c04985bc9f03157c26f487b858209d43a0893b17ca39b44a08b9d17c20f6c2cb8585212212c445f887b02a63e042e285c71ee641d243dc2c10e8224ec13a84b1117e2f947a4858516d621ea84fc75913b921ee258809f190613341b7843f0732152443d88d0a1230b043a0893b17ca09d484f90912139428621c8ea0a12313c42af875921222a6284fd09b213b1d64543509b89e2157c7de50858fb62b2a815c1b7036608a41324e6f8b9222fa3edc58521090bb61768e6f13f22b34815893b12722edc3c58787068a1b0436486cf15b21f6c5605099892e425e02888a8a12b145428680c3212714b4573508d890e16fa83aceed1e922b9a7c0c3950d0e3ca2737d04f105e0afc3a0893b12822f845f28b9d0f161e1c67b86c90d9e423483a82bf17ca329c13a8e6d1dda2dac7378f80a0eb0afc65382751cda3bb40a98f7320ea402a7c0ca8b13ca027c64184b11f023a82737c2bf17ca39b45b585d51cde027c2588291099a22fc0a3836f000e20e2846c27509e2157c7de908d2123054c847c2910132137a846c75715650bb65648acb05da1e2a845cbd71d3d0bb6176908992763a7a176c3db13e209d474f8939176e1e1c84384ef117e0dcc1765087897242163ac8a9ea10340ac542893b12822f946b38c3f21020b044cf89f90f81420e5c9846907d11f0665380371dda162484187890da22b647ee84910f81420e3c28ea109221bfc2208f32a10340ac49c8bb7128230fc5ce893b150a2b2c566899f13f21e2c3c383450d9e04d656c8be5058209d401b8fdd09220fa480a84eb028e22fc09a81b2a0ff0b0415c8a70a0fb0bfc777503d92922a62666cccd17a21e24368903ca0f304c40f2503d8582329c4cf89f90b2e16143ee8ad911a63f7481e8ab920f210fc64e8546a0f7027c2664ccd97ca3c4c6b38b6b17c20b044cf89f9194e16248058ccd1d4240f455c90798b0a2a8c6418a9520ef13c42a78fbca0eb40f475047db97ca2f844cf89f91fba40f455c86230c2e18540bb83bd17ca0b0413a84ef0e5e40540a387db05be0a3281ec1530d0e40f2837c7bf20dd41ce301872f09dd41c63138752a0df0b14802506da0ca41ac647853d0d161da2835c53f20d30c3c3b6501da03a3be4415506791b6373c77c8c8ea0cb0c34831c68d0ed541862d08cdb9116336a82fc6710be20e044764d9b9116237c6cd505d9a5a1da282dc265040a4166186876aa0af0d143ee8ea112360c3437090558d061daa829c6210be541461628d68a09f02e4758504d8b9a05ec302504b86f611241da504990ee2bb40a88dd6a08f1d645114d7d868235f2822cd2d0b45410e1e483e09fa73f4c1f0504182a6345281fc09f052213447b3c1451ecd3ece25984c89f570f047e14e3b823203b42d04dcd8132138a5e7c22b03690e262ac84de817302e41c48e3b130e27845058dcd155e299c1a082b9179e2a245e887891f663eaa5e7c2b9068212fc5e78e489f570c2c13a82bf206e21244ab8d450a5e3eaa7ecc1391fb140f679385e0979f2f3c2808e3ca077210c147501784ea0c2c81b4fbf8f9e20a418582751f7d373650589e104ea0b6c3c98a6715560d0417f82b91b9a3fb64338865108621347768da505de2f443c4814704663d3e56c86c5202d3c8e7f686149c772f0c7328e3b1e9e40f479150018be617e431c83b29e470c2c13a878b20763c8a7f1cc171a893c8e15f900104ea3f8c5c1897f1e4540f618582750682298c81dc5391a8a40e64a88843206f0afc579500f982e0a3a800c9d90a72027c8074ff997323a827dfcb2f1f6a)) (q (ReplayFast.packedGroup 6 0xa24719490f8f2e157c78e8f8119fe16e460e878287370b041768275209e0e6c4fc89d90f2e157c3ac89dd17820b0413a82fd05c21e0c35489e502a63c1c145439b86820bb4827839b14c6243c8274bc18abe137c04c8fe8921f09d44878e9f058209d449d893917ca2edc147828d0f0e02640a38acf0d252d462538b50959f12e4277901508d6402a1cdc275121e422c1cd490f85822f021cdce9f0f0e23141708307061224e45db839b10eb12e427785150a1e11ac21a8ea089d3061413281ae87370c1c18482c104ea0e6c805887501321a4c274487592722edc810893a873724e45db8941187e1e1c37a86d908c2119c235902509de12ec1cd84e9a13a2a521cdc93b17ca2504160859709d20e6c14880990d27137c2af854f15450e6e0a381530f562ba448787cb10ea1a4c1cd844489d324ec5f285230a8e232c5748147211d0bb617683831426399427449a7813e3fa2274c9c1061609d43c590a70f122f443628a1109d225444a5884312b60bbc03688290f823d2c59747c1825607ec0f244e992ce270482b840f8eba28221dfc0b5052504be097815887070bb48278383081e0efc27482bf134e1f04000830b04ea2b3c7a787c1000235142978fbe959f01ac2c38fae8f8300043e089a7934e0c2c4f28b6313d218844e8907d10ce21944218b8d165e1dac0a28d488f830c2c13a859717a23d3c6bb44e9877e103c2cb84e909e613dc15f827506162fe400087c10b12405c424895721811f0613a830b17f229d42c28037108225444a988431aa6359c3e044e9881e0efc274830b04ea40e41a089d112ee42da274c2bf081e0d041df830b04ea298c274895110860a3c04c90af0b0a2992274c34113a225dc1a2830b04ea165c6a2876b20ca1a2c33a850b1c06038c41f895b05ea1624805882303ca04e4274883c8a173fbc2c38ea0877f103c4cb89f1077e142c2798acf1521142e4f889970a162b3e15f830b04ea2b3c4a8894b1086256c5978eed05de1e245e8814704661f5c03687ab10523d8a567c30b04ea35143b585410a862b3c3e78aed12223cec34a89a1107e256c177878917a208cc56c4f3b84ea104c4218f531f75104e42784128a170afc54889f1132e0c2c13a85971e7625444a5884312b62cbc1478eed05de0bc43c48bd1028e026411987d700da1eac8578829153e07942858f509e7727c44cb8d778b0a3fd25fcc08713b22fe44ea440f881e1e2a282c6850e0d103e84382bf068a3924185827512ee274428289511296210c4ad886d165e0a3c776878719ee051c3678ad91046079417a80df15da3cf464f85331dca103a282c30b0ed619d43458d4520ca39244bb8ff9068a09d470180e3108a20fc5ce895b05ea1e1c36786f92032051c09881ae877f0d04537438385da413c1df8f3b1f42161415f85051aee27d44cd8f4312a2210c7df8b2f214e2f44549814707062b627a1c5051fa235de2c282bf061609d4801895110862cbc0a38f430b1235da801c9f51336400c85bc58921812fe604f903717f23142801c9f51336165c54984f1150600dc4204fa1857e3e8479d850513ea266c18582752006161c82b8f4f92a2252c421895b165e3bb417790a70f12051c7a750578b0e351483285330a6a2bb48538ad8a0073cec28289f513360c2c13a8aa1200625444218fbf051e2a4c04c90aea0073cec2828fd193ea266c2cb8ff51f7f429c7d74fa1857e3e827dac6850dfd3e8679d850513ea266c1858fa11092255c6a2876b20ca19d47e08aa10b0e40227d0c5050616161413a828f01322a848578f43a06e2a4a282c30b04ea0b043a0893b12822e345f2884d1ace35143b5906520620a348538e030d1619d40a3850505de0bc43c48f431f6a400c4ee45059c0609d418590310f0a42a46478fbf104214147d04f3b861609d42cb8ac9132e27c41608f2b1d3e3ec449d8b8d17ca21346a2876b1c06110c3e789110d2a1034209c2ef0cb21e22206c93b171a3514185876b08862f941608e03109a0d1475085871e763f421dfc2ed209e104c861878b057e0efc85d8b2f028e10345cc8d77868a27d480583838fae27d44cd830b09e22a0c7ee87ab0d1612441c1876b1aee3cca1dfc30b04ea0b043a08f2b217624ec5c68d450f161e1c67b90a70a461b2482b89e5216e3f1c1df50c386162b244cb89f105823cac74f8fb112762e345f28d450ed61e2c3c38e0308863a843e786d912221a5282bc6cf1dda09d4736830b0e8224ec5c68d450ed6380c3458ea08827413c1769057057e104a860cd4520ca42f62a185411d41402629985351d41104e85d90090f16103685e84b9081a0efe4fa89d90e8214bc1df440d8f0e1b3c59781471dda09d473689a72016104c3a08a931e9214bc7508c9f1a8a10342e9c94b10da1432209c7870d9e402c3648cf7068a09d41858e6d127625045c688bf1a8a1dac2e983731c0614cc37b8412a17b0d143c38cf721821b2485bcb2f028e3bb44fa90b70e82061449d90bd101d43063c386cf19ee0d1459781471dda402c85e893b0e82405c54950bf90a6255a85ec27506162e344268d451c063cf285dc30b1092255c4a2878b0f0e33dc6a2876b20ca1d043678ac50d16266c4fa8ea10a6a1d745505009861609d41478099215e40243c550b7810a02244fa8741102206d2804c7870d9e33dc1a28b2f028e) (ReplayFast.packedGroup 6 0x1ee42664ff9894e101a7fac37907b13f4636087249f8f1bfc7e2cb570e7508be117813103c53efe0b685f29f770c5415c8fb182a63d0a7d7c5c30d8a177c7d0c4b71f0f2f8448f4f63892e41244514f518632045c1b34f4f8ed61da418c8317087642627a1cb5510863cf62f08f3b8e620a32796c10b02413cae21983969e4342ac2ef4f1f82da1a9c35282a1054a03fc0324f178b8e09dc4374f07862a0aec57882949ddb30043044e9f8f1235c60bb8d709b130c6c348876a91ef171c13b88be8b331a142e086c90f1223dc2cc8603175e362447c88fb004a10fc5f08b8d12422c9c3b590a90dfe03bc1038c8f17261e922ccc6c90f1223dc19e87870b821a142cc8921123e2d5447d8bd7171a2c9c2ef8c23180a1da43b58177087e03bc1038e8b09ce1ce443789f5050a27244e28e95859e0ab22ccc6c90f0e11a41e4878911ee170434290a90dfe1e944508e950bbe2bf44a987690876166424b4e9588d210e42bf84969d172bb45a848f78d921a1411a822b180a23dc3804e65861614bc5b2c28f16e2132a5a8c46915b121060c782d103a9142e18a82bb10862d5414a828d01361cc413b85e10bc61a3c348838715cd10362c38c2e8737187c6f7413b873604ec185834104ea0afc4d38a70873704ec17686f5209e0e6c285840c89cb0b04795440d86160d041a282750b2e0afc27284f116ca26848188eed051e2adc4f28a7b1d3e00dc49d840d171a3a54420450b8682165c5388a6309e2142a453c17710fb1b8c30b450b857e175418583450dea09d474f8fb1127625045c68be5187e35143b59031194e2cbc3388443028a3cc4285803710fa1e1c841827506163a7c49d8be5171a35143b584430a4640c47d88fc71d4121f601b90251e061b4c34a891110fa229c24d839c8a17275453e8ea10a1630ba1cdc13b06820bb4827907f14e20d041858f2b14d225dc53189d113a6165c0178b5114c200dc3a1893b12823ec41cd4b65857e0c2c13a8845107e21245ce895b12ae25146a2876b08861d0c4cd89f515062adc01b8153199e1a440d981b720b620c4419882115da038c83c82f489cb2a4c7958a8a898b00a401684e4873710345c68c3f0f0e35144209025201104ee1a082ed209e04ec539834104ea0e6c17e84c516ca13dc530809f206e12c44238b7b099a0e041c98a690d5218cc2f844c587360d0426283410d260bf43cc8bf114c629ac3a682bf0c6629a40a98da5108a2bf45998b738702136a1cdc34104ea0e6c5b284f712f2274c53082bf013e12c47328a6902a62dca732c7990d5218cc3c185ad0ac61cb410b85f296cb1e641a0827517e229ac3a682bf013e18cc31f8a6914c2054c1c9887585222d94599439b873613162798a6287371e6467f8f1d14c63e042af878317be1d3407c87190b7d04ee17686f504ea413c1cd84c505fa04ec56682c110ea269c54a48759d3e250461f8b9d12762f947d882c1194e21d209dc341027629c26e6c38111f92c161d888fc921f022c0428fc482770bf416082751d3e24ec5f2828d028e39b449c8bb71e5604ec4f28759153235dc487413b86820bf416082751d3e24ec5f2828d028a04ec4a04acf8b0e1e1a349c55f14c504ee3548f3104ea2f947368c3f0eb217cc2fc8635070227447458a6b14ca298409d8037078e0f9a262c341068a1bd413a869313f2267c56682c11d3e3ec449d894116d62f943ea8b9d187e329c43a8a95013e269c262829105be2ae40a38c831cca2b3c0a28f311f4e2b02567c6710d362b3c5634875933e27e41a0834509e22a1401b887507920f143eb806d05ca20d41328ee890eb0fa41f38b9321411a4e1a08a710d2621d2567c6d90f0e1194333469386823ec458282c104ea3a7c49d8be51cda1a4c291855314ca27442598f1f0eae22fc7908a6c8d271bd41a283411f62131458282c104ea3a7c49d8be51cda2dac3cb87830eb21d5c3548a9915662794259809f134e22fc26586930ba2161c73248758f2e0d04531855f0eb21d5c3c186710d520b0413a8e9f12762f947368939176e21d4795828d13ca2a646bb8147121f2b3c3c3487585823a7c49d8be5194e1f545f08fb104ea0b8416f88751aee054c2f3890f052230761c08dcc90eb0b0474f893b17ca329c13a8e6d12722edc4a08b9d113e2f847d8878710ea054c2f382911ee60e0404c8f1709c62a3a43ac9e510ea2a621cdc34105da413c1cd8a7104ea0b0460e82fd134d30761608275134e307474b4e659d42402c21f8f7d0999307637a834506820c1c60e84c5858209d40a9873b1276250449c8be117ca2e747368291098a3e1c45f880f1066171c2e084e8983b1a4c60e87591aef161454c4c1d858242243cb86a90f06148c13a8be516d640fa349c2c11d3e1e5c170830706120d0413a893b17ca227c73687870d26148c2a98a6517f312cc28746938f061d643ab86a915322acc4f284b30db23a6c750439b868229c41a082ed209e0e6c3498a62921f25fc4ec87850eb21d5c5438a8f0b0e3cb475046938582243c13a873b12762f9414780990b0a1a4a487c2c106820d1413a8309060e243c0a9873b12762f9414880991f0209d45f28291013242bc5e0c5851545243e17e857705821bd42cb890f13f227ec55c802f16a22a1401b873b1282250c5ce8c3f17ba420c3e6806d0ffa20d408e8265017e))) (q (q (ReplayFast.packedGroup 6 0x34005800912f2453c8a885970f3e431c463897122ab30ec5dc5151801a0024005859111ce452402e898d0ea21d3c27984f5131225f408d857f22aa006c24a85a511b623648a88b8d09722b7c46390c7124945564c4857f0236452402e898d12c60034005801d0012190431388d511ca054c01b91550b42236c40c8d5303661ea48abcff71d01454602e898d001a002c0048819178e31cc4c891430c4e235466f801aa29f453c2cb800d0012002c48b805d131a164447384bf12f245244b1801d0e7a24ec5c69151124a0c5409a833d2216045c6358add177236243478feea2ab148c48a5153868620aa8a8d14f005a00a42af84e2a29f0034004800b122e16444738979005a00a44c4811b229e249486388c70c0f15e43038cf4a29f45244b883151876442a8a6cc6b1249452e29c88eca293002c004800d056e164447382bb12f1451e3ae88c6a28b1d5c486514392e2009c01588418c5e21028a0c2b7055d44fe0c78dd52272073a89ec2a512d944ee2e687aaa27308fc137513785b20ac2899c09f223544ae09085bca1b30ac44b849b58492066209ac2af12e101760058009001a04d44ce90d911ce00b4015912b136a18ec46a8383119a01742fc512b826a2674016802b0c6617da872c25f062a376a86cc971005200ac16782a49bfb097c1b087f38ed6118e5c68864826b00b401587f3132217e42fb861f08c61cdc014805d12ea37f43b2877d054e04d26fec00d001600246fe8924a0eb065415a4dfd9bfa00b401585f90ce20034005800908c6235486c8e1080bb016c02e875f0eb61af26fec7f3132200ac01685f7001a002c004861f0bf2118c46a802905fa0a9c4738dfd121a41d4492830b0ebe23326fec00b00120034338801b21b21d0c4a08d67125a097c36287008fe700b40158dfd001a002c004846311aa436439d89411ace24ec5c6897921ca006c12f87f30e021b0c48690750ed624923f9c979001a002c004846311aa439400d825f21b200a401582fd054e239c18a8741124a250483a8d670fe543964bc800d0016002423188d521b200b4014802b0bf219c435489250e7624ec5c6876b15ba0bf4153896c9843308430250d9856e0b0486c4463801a002c004846312593cfe36487008fe72654361870088c7002c004800d0fe6239c15e84628fe725c4014802b0cd70b341524463801a002400587f311ca00a4015873d127625043ea8b0122560bf415388e7062a0c4418982ff124a41d44ca85c90cd6006c36184630c0919ae35490e488c70034004800b11ca26542e48963003a180c89a913302623cfc3358c8f08c61e92899c1a12266203c0c05135846a1e22899c963003a208c576822f1e7d44ae016802b1bfa44aa896c235225944c64b1801d15cd44be0998129051944b61148360a2571cf44a08b011ace24ec3ea8be5001a002400587f311ca06844b88963004e0074015912b003638444929075132a1b0c2e48fc70e02198c332860504a2095c12e813102ee06040e782e508620b3441287cb11ce329c11747f3805a00ac3f9512b801a002c00490e50d523844492512988ba126a893c38515cd4496014802b06520a9a891c109024144864b1801d0c1218142358ad915da0e5459985df0292110c7be84c8a23f14bc3b6511d8f262fc288dc4b30a5e132a88cc79917e1445e12f84950e093bae1888eeaa22b0c44146820184020d82889c53918d544464058158a21f21945c68c6aa21b0c541b04fb9829e3ee27a3c3131e8d442e39e8bd506c544262c483c509dd441e36287889e1f258c00e88ed0bce3c3c2f151058c5e1d4a881c38d0f55440664f8b50a1ff0c5404f8539051e210c87ec95118d543ee86489889f9b15f47e650f98c820b5287bc09f1eed43d6006800b00120c5417f892521e71d6c4665083801a002c004863f0c5a420a840c153210143c6807876aa1df1b1458e50ed832e1872875c6d90f4943a63478f2921cf10fc3b450638636418a872c02d005618dc2fa50c7805a00a4863485786421ecc42b4135801a002c004813511cd438e27b897d21c30e4c3dc4f1d801a002c004892f09e63c7286fc5410ed143761b68418863f1ecc42b831ea1b71cec41e8938a1b316444b650d78586269a86ac439087623b2869d0d106c603a40728cf0a1a303bc0758cf0a19f16245cc50cd86163842865c15506220a32864c00d001600242918539122a24ba863c55909c5175e5c685d70ed1431626382908baf2dac45f85d709914106820898ca187054c67950c18c2a42ee30d86e7032d42de2e285c715d142ae02d8027005642860ea81d9047a09ba840c39316520a44397908099bb003400580090c4e19044728cdd11a94276006800b00121e644bc801b0b321a1456e899112a218bc84ccfbb11a9423e3648ddaa107420c00d508b8b8a171c57350898b761d142db4d118c6634444c650838b32239237ec6fd036d3b262588ec918e541f6016802700ba10147b08408a0f3046c641905b986a168282bce810c11412632287529a23003400580090c4e190431f88e511aa34444be4f9b872a3e6a81fc83d129540e61a08e66a06315fc6da50218d220c5c3b94d0782aa341a80cc6a70d4a019235fc06100be1afa6c0cd810c11223e1e480370c12223c1f450178c7e102280ac3cb079a2b6a801c32f066201923dcc4b1013e) (ReplayFast.packedGroup 6 0x34005800911aa17044a08b01104e258c00e8e809e1f02cc0d94915922a2604258805d131a1404006800b001223544bc85c1010245244b8912b059e245c39c893b128224e45f08b6b173a30fc5808bb7104e45a48b686050d821b7c8b58149164e06cc0d786710166094412f8f0f19e226642a190430e521e5c4924f9984b205440d74f0f80ba26344b1801d04b2094c0d58f991e1d45b68b4800d0016002446a817d02f645ae4b1801d202945a6258805d131a0034005800911aa170439c8941160224e45db882712762f844a1914912c600746dd860302fa3a0456c838d105a22542ef84370cae1072890c05d131a12c4266838d0b82258c00e80bf022e3a040d981b502a2094c890512b801a002400588d512f202048a4805d131a239c16c809f22c222248b388e909ee44aa8b3c3c9072640a2895d14912f20034005800911aa239c04f9161123e222404082d90bfa459c00d825f07b2121c713c6c90e090f6602c802d004e003420484010e8e0f64713807d2255459e01680272086405a8b2c4a7202d24562a78914a2c72f84594516180ba26340a98be117ca348c59982950522082c89ec3132279457e17f915f12d93dc601b8f70a2bf00a4015915d85fa0a9a6d4c2ff04ea36a28acc5350ed944f602e898d12c6007422090e3871a0a7c64750d9863a026c14a50ab918e1d64492508182a642043988b28a13b0cf4820c6d30f113c1e0758ae69a2301744c68153001a002c0048f290bc62ccc33885c3132224343718f190c2e0ef40bb83e1035e337624382510e4d16461c385c50bc50a7e00e827715d10206014802b010225f4688913c826b1d5c492408192f20034005800919ba245c09a829f003642ac46a91490e8625046b38081005a009c20184871dbe1b04364861513210206006800b0012337448b829f0036452402e898d0e8625045808971077a30544c883d3055e02042c8429f853e25c4157859192ea25e40058009001a164447382ff026a337448b805d131a4524013802b067a1cf4272894512d21efc0ec825106c102064b8834b06920202688c135001a002c0048cdd122e42744c08979229201744c68971004e00ac1c9874312762f845b58be51a2225a40ea818f1e0e239214fd04100160024006802b00520a7c473813519ba245c84e898112f245244b880270e7a24ec5f08b6b17ca438c4be8d1112d207540c788e507924362871d09d001a002c0048cdd122e04d44b890e3077a43644c882af056206541e9834b0101438e01680270806101425384faa1b3452402e898d12e230046dd508382ee0752821c05d131a121c253897d0726410a820c2fd2082002c004800d224a239c09a8cdd122e01744c6909d130225e48a4897112c6009c00e802b0e7a24ec4a08be116d62f9458090830f2e436434e90e312fa34444b481d5031e26440bb85c10c0a1b746dd8b290dbe0f0c0a68adaa1c700b4013800d094e100c39184810dc60f6286cc00b0012003489288e7210601744c6909d1302452466e89170e7a24ec5f0813512e200b4013802b132a170c86c867118fa430c4748969094e07540c7840302ee23941de8dbaa1b3002c004800d224a239c84187972292337448b873d128a1efc09a897912e20abc19e834b06920d8404082511c31420e8a4800d0016002466e89170e7a25143df898912f225c4157833d1c3d4106014802b00b60164152833a9ddb2e4c24d4135805200ac89e9149001a002c0048cdd122e1d0c49d8be516d62f8402e898d213a26044bc813513323bb44b486430c5625f447283931e0f17042ef8b290412053404f8f069ee30f0c1f34f0797ca2dac4b1801d099a13443998f0b08863d1c6474eed80ba26344b1800d0016007400481531a2223a431488e516660e541c68eed04ee1eac04f829506220c4c3e54eed80ba4102688c05d131a054c4b1801d07262ca47b88f290e62171c2e284431e8e3bac5734135a2920034005800919ba245c3a18941173a01744c68979026a23540a9825f035e05dc86c4135a2920034005800919ba245c3a18135001a002400586f51a2223944a08b0100ba263402d8027005644e40e78177180934464b8805b004e00ac89f4cdd80ba263484e898112f245244b8800d001600242c888e722b2262468889250f2a1d443a784f712fa027c1c984b1099a22ac4588b2b15fa2e7466e801b19be25a48a188e50b820f247764d11a2b226240058009001a164447389791a221e648ae801a9a2345644c4805d131a003400580091a2223a427b90830ea934468a48979213a26048ac898900160024006859111ce0c5402e898d12c600741c98d1121c61ccc04f84cd115622c445a888b176e30fc4248951221231ac56f8d890a82150c0288f0711520f0424d83e09a2301744c6839300160024006859111ce0c543aa915d1332337468888f30e662dec83d515d80ba2634006800b001216643428adf1322254484cd143213143fe29c90fea2b3002c004800d0b22239c4b8909d130225e48ac8925055e0cf4004800d0016399c879515980160024006859111ce42744c0897922a314e48a7cd9518d543fe87f8733190142764bc800d001600242c888e7229e454484e8989023615fc8ac8793124a43ec8adc5a11a5a31aa84ec00b001200342c888e7097e01744c68f1d09e6249484e8752a2b3)) (q (ReplayFast.packedGroup 6 0x24944ca85c30cfe13146798916898b0034005800922863c7446a898904b224da09ac00d001600244968bd71086206402e898d004e0554004800d00160f644c891491f161cf44ce914311aa096405981b6804f0024006800b053e24bc1ec8991229213143e18925004e2d543f488191aa62f5c6048009001a002c497805d131a450c78e88d5131204d400d8cdf11d213d4316907c826b046c02e898d001a002c004914311aa054c4b1801d0c4e447427a897d006e31446888ff7036606dc04d8391045220aa016c009001a002c14f892f0f8604d2013c009001a002c14f892f098a1f0c492802705fe43ca013c95110ce0024006800b053e24bc26287c3124a09f41ec8991010200b401480270036266416c8daf1312245427150438b0a33da6d7c97107b226440c7886708b2387a4ccc00d001600248a18f1d11aa3b9c4c4402791b6219c004800d00160a7c49784c50f86249486388c707b226444b1801d004e450c78e911d11aa262427a811b1c3e24dc2bc897d04563bec2d08fcd0a5620aa013c86704fa25c41ec899101024524013802b05b2063c31581d304a211641b047c384fa0f644c880810f8626644a88adc933302041ec899104fa1f0c8a4800d001600245eb899918131cf448b499980ba2634006800b001242623e1c05d131a25c4006800b001219c4342867b1332243437187c3174f18ac5de47c38dc625c402d800d05b2189c78c8617032a09b43938dcb07e636ba262c00d00160024496429f801a002c004892d013e01744c6827d07b226440409149005a009c006800b00120a7c1888f8b108a2f946b38b9d10ca24ec26288d505b20964258893716ee262447484f70c5a102424384a7174e006a14fc09f00ba26348a4800d0016002414f81530f8622d44248949052a233418a875b12491f0e04f84b10f8613325bbc39316ee42023e1c05d131a0a7c040827d03420b64006800b00120e4c4748c830f8613dc4c490fb0a4a42aa3e1c09f00ba26348a4829f02a60f644c8808104fa068416c800d0012002c1c988e90c5a1f0c48f8817005a009c2048487174e2664253898921fe44744924ba780ba26340a983d91322452412f8705035e26063608c0892d31e54473c4f70e991f0e02e898d12c600745b58be505220a543998313099a0e54871429fa29225a4262893b12862f7414f44c5801a002c004897101020b4448b91490e790a7e04f805d131a2dac5f2829f05223d1c0a684c5072a0e3489844c596d62e9a14fc09f00ba26344b1801d0e6613341ca8393071a0a7c3e18c8f0072045c05f43d980ba26348a4897900160024006897101020f6416688e705a2245c39c893b17ca13144c0809f1f1625143df8939176e25045808b6b17c217044b1801d0962209c2668395071a410c0a691310626434c08b8367193e08ac56c504380ba26347c58b27052a44f41484f8b8622055414a4607897215e427744c5801200340058f8b118e02044b883d912f213144c482d10c0e245a7c5c05d131a0034005800912e202041ec82d1122e1ce449d8b8d059a239c4bc90c7124a0c54667875d1219131602e898d001a002c004897101020f6416889170e7224e45db8941160224ec5f28b8d059a239c0d089790b8245244b1801d122a1314278897d079236ec30182371bc2231c8638925062a44bc0c0880f1026327c25d882700d9378625c858518e52456006800b0012148c2af914c87b30034005800911aa25e402e898d005a009c1ec8989122a12fc2588f8b122e1ce44a08939128630fc5db88df09f6046c8b388e9208613bc6f085a4a0870f642bf89889f17245425883d913120034005800911aa25e4040914912e20b3c473809f023645843f388b911b23144474857f010200b401384ef0b4a0ef424384010e96100a48ac3d9131201744c6800d0016002446a8979010225c40168029125e245416788e709c636bc0a9811b0a4613d44be83c91f16249486388c7097215e46a584ee9f170034004800b12e2020416788e700ba26344b1801d0a1643f248ac009001a002c49783d91312245446390c7124a00340058009122e25e48648f0f8afe33d248ac00d0016002448b898912f2181e01680290c0d0f66040800d0016002448a88c707b224bc78789170e7224ec5c682d9001a002c004802d005200ac15384e305fa148c2af876d12493c3e2798dae87b301744c6800d0016002446a8979010245244b88f0f07b223d457e884912821d0c4ce82cf11ce054c04f90f505293c3e4bc8081229225c4006800b0012205c5ce89410e86267416788e7013e45821ecc05d131a12e4006800b001223544bc85c1010245244b88963003a0f640a98151029225b416789170e7224ec4a08939128625145b58b01176e2f743df88271e1e36ec30283cb1f1633c429890929f17258c00e901504a608e40da80bd06c93c3e02e898d029205444b1801d02fa069456c87a5224202747c5852d15d90f660068009001601744c684b911aa25e42e085fd010245244b88963003a2ccc594838d11d23c3c4ce82cf09ee239c1ec809f094e458400d88b911f2097c4138e81035d3c3e02e898d001a002c00488d516660e341ca85c1097225e48a48963003a1ce449d894112722dac5808bb7104e410c3028f991e1e3dbc6788ad90a622bb2821c05d131a1ce449c8bb70972) (ReplayFast.packedGroup 6 0x24ec5f28b6b00e201bc03985f10be60e040a28d571a1232744ed8d1901320a4413a91358eb6273a6abc5f3028a17c464389d700ae3efc0b389c31aae0ecc1bc8037036605dc30d4d57875221840548d1989be0e242b64b4f8a4615b42a789e30afe3462200c8f1169e355c39c893b17c227ac3e38b7313ce024c04689cb22c244d420051618c222e8415a51358c5227cc67b89ef07021e1c04189610da21b3c56c8f270bbe1a146c5c75713f5355e4788b4f0f8e2dcc4f389eb01260244046808312c2101c20483bd0702321c39e893b12722f845db84ef0e5e12ec3c3878b0d820cf411c89cb056a063c4e185df0bc619c40a48727193e27cc3678ad896e7024c04785770afe16dc4f14b4f91e227ac049808d0c462d3c203840913b60ef41c08cf910e6250c5b94cf9896223c44f58093011e13bc2bb857f13c616dc29184c916d624ec5b9cc870e7923c6049808d226a1ce44a0893916022edc5b98cf913ae23c44ed84b109de0ef42038635166a27ca67ccbb7012602440418961079231cc839872f09761b0436486d30dba18244f989ef0d363a046ab872696e7279c5b991610a46362c4f1916f13f523c62fe8cf90c6a0ebc4f988f10d9241ca89ac73912722cac2bf89e300de01c4039858513be023c2bb80930b6e153c4ed84b10aa627ec29185890106258439c8d5d12760e045b58b8d11e2132c3b4876d01d611041058aed15b21b7c89a860a96e7279c8b089e30afe279c5b99161a2c233fa5b9c9e70e7224e45db893b16d6278c8ba8b730e7224ec5f08bd70b82020c038806f12c201cc2ef85e3041245dc4ef875913f632546e7868f1f4e45b28bbc73912722edc49d85c10106258425c8bb916de22fc2778239025a40528bac07100de01cc4ed84b109de23c41c084c922e714e429289fb22e31d644ef516f8afe020c4b0873912762f5c5c68dcf0ed232547d386910d1e45b636f882a9e1f137c291856d0a9e3c3c4f1516b8bc61cc414851618e72274c39b916113f645ac49d8b8d0a4615b45cf877ea2d7274c049808f00de01cc2db85771b1a16528b4c4071fea10228b0c941160224ec5f089d30b82024c046879713e6301460a83bd079223c44eb8381080e178c0948941160217f42ea8093011e020c6c587970b6e27cc32485770d92301460a81a10f1e0f341a1806d102606028afc305146531960a98c6512914576320914d85a21d3a8a4c6730cc545163df8360a2870ac44da82aea27b040462c9131802e02ba87ec2a5054203fc87e512b85424496192832700c9448615282a10be617dc07f845321fb088403250fb8afe1e1c277846b079d43d611590a4a1e718bc5b450e38ed21db4345830f191d415e5958bb720e613bc36e872f0976415a839cb2b176e41ca864c2d3005d431e3398c7ca15711540818064897b12f43d550998a421d8408380f101ad424e11e8726a103227c2868bf90f16119c06f82390f9a1f5c56c87f70f563c9c0628279117d391e28a850d01c6391a83ec7f7018940663c1900389c617bc1534fe396aa210c79d85e29f87129c27885b49e8b18ac0c68616906f1a3c41b485986160c6c1a38859191d122677c859f0b421224073882a9e3f35d43b6859b8b36442a78ec78917a208b456c4227927625145c6884d0f7e1db4806876b05de2f441b0844315da089c56c4e31804a008c2f34e0f8c2e18541e881930065371602889130d2936e62ec8f3a9b5f1cec5838cb69a23046429d85a099bf0fec62c4c0984ba20aa5efc36b1f8500260049002972b00245ca4b7780124062590c0091e3d2bc60048f44936700247184077801201da03ac00900e901e60048078806300240184033801200ca4d1c009134526760048dc48d73002435c45638012158a4ccc0091c1d26560048db8932300245ef498d80122c82032c00900c9262622983b492fb16143c34979889210924bac21904dd25c600489b292db03d406b41ed842207b24b1c45f15b124be12f9050922b0a8c15382d302e51dce18a877291d30e541c68af091ab1cc43c387890c0618141b58133046a4402463c06d10011f0e253862908050f66593893107b11ef60a883d982922b9a040c4b1099a054c02e838d05220a5439890d10bc21eac10587ca80bb053413b8290805b18fc473402b89ee3a1a014cc0b0999009e04f8b76803b0b443208754801b190459c400b9fc62cba004c08112e2009c4b689790056045c014912512ea457c0169149001a002c00482cf122e01744c682cd11aa1d0c4a287bf12762f841ec8963003a0d045e8878906c208b43ee825f15b2246c3708aed1992009c4b68979005244944ba800d0016002449790c7118e01662c28e48805702044b8802712da25e4014912512ea457c8a4800d0016002416789170e8625143df87bc8053009c4b680290056457402c44c59146016e01b8f3322520f9a02cc00d00160024492808112e2009c4b69149059e245c02e898d0e8624ec5c68ccf121a016c02c802900560a9c3af8338805b4524006800b001202044b8802712da0b3c48b805d131a1d0c49d8b8d12f200b4492829f8d2204d618b876a805b0034005800912e20204013896d059a23544bc9149059e245c02e898d0e86250489289750ffe4512013c3d91322452402e898d001a002c004829f125e009c0aa813510ce25e43e18311005a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15c62fe85230f8e1da42648623232d089e89a89fb016a024c047835f0b76274c2588577166a27ac039806f0b2a01c41138d090576027c4e58c57138615c46c3422780e201bc11383511981089e039806f0ec2165205ac9cb044e27dc037807100e644d44fd80b50a5e277c59689eb18ae271c3cc8ca09b0f0c5456e89511116210c7dd84cd052a279c1c081451e19271e11389f70f3227cc4e98b2d13d6315c4e1825f226a27ec4e3806f00e201cc05a852f13be0b3c7918d8713ce1a143b589570f7e30ec1b04d87a26a27ec310875309ee275c01b85711bb61dac36089510c2e20647344b2da26a27ec11389f713a61e644f989c700de01c403980b50a5e277c364859913ce2cb44e1825f1b0e376c791c3050efd361e2b889fa994301c403780731a120bb43bf4b2da26a27ec048808d00e201bc03982d10c7638840ec81d709ee05140b6817713ae34241e4809f062a182c5968294938f024404682b7058a0aec4e189c718ae27ac2cc89e702da18ec0ec422799421cf449c84b116b2089a6bfc3170d1a3842113d13513f6274c037807100e602d429789df0106089c5d98ad90f121b6c6c34227897e1cdc05984fd226a27ec39e879b13a6089c4a287bf016a15042a180930122020c4b08aed062e38448c682050d221a0c1b089e713de0d0c31a8c290fae1c9c4f586c10e62250458089610c0618141e581330f55355e346876b04061c026aac46d1f112d665db8b58844f44d44fd873d00de01c403980b50a5e277c2a182270efd2ece041834315b1089e0418961060a0d04113477b82ce0a9a05ac4b1226a27ec25f808312c202d44f9879913ee274c05982c915a213f4636893b013a2dac5c684c90eda1da41c08441041619c45768b7313d618a46bf877a96e7020c7d38ad915eb0d0c1b7c6df0f1102d605a836f13ae2bd439c89f70c7218b44f38f2313d52bd62588093011a1ce44fb835f09ee2dcc204840707020ef457a436f816a01bc03880731aae277c258913513f61ce46c789f713ce274c1b785710ed2254444588190992320c1c089c70bee05b40a289c30dfb00dc1628bb28ae319d46c3436f86be1d143108b731aa902d6258913513f612fc0418961127625045b58b8d173a30fc58084cb0992320c3b68769013a0e0422089c7041619c4342805113ce21fc2fc85f1028a05b44e1836f07b602d41e489eb0c4227dc27e80b2816b00dc1f480b50df90dbe4f389d70732188c1b7836b0ae135b6062836d0a25355e04785010ada024c039806f0b2a16dc2c2913513f612c44e98d5713ce35b44fb84f70f32275c6c789f29adb020c4b08ad10592463a6abd13513f6274c04785010ada024c039806f0b2a16dc2c284b1097e35b44fb84fd0f362b4431a893b22de2dac4f784c90d36355a6b6c7991ada27ca8ccc769232f0e0461c5195813e464e63591919806446a8c7cc6d12762dac2648787071a42028c6c671226a38444fd518b860a1daa8c4c0af054d461e18b8360a2e3117c23686fea26b44d4038806f00e616148b84ad38c4a2b4a8c2c25f06cd460e15f87b8a30316ec03780730b2945fe2e38156a26b274c3c58341226930c61c98b06934f0b0c4d3809f186145f61028360a2f70ad40e282ae960f1ce458385e2a2f315642b64de39bc637228bbc4ff09c145d633d85e09c1b2f945c6831d1c1a0a528b7c4b30a5e24ec5c6889f0ed2458628686570f0d425e27f84da9a6b0f6c27f4c99a12e126256bc68515ad015e33a8d3480ab024c048805500ae347c64c501388c60d8a791c7950b3227ea6decdbd0a72247c5c68d4e9a330f245d74b4f87262b5a478c4b11d7110061618da484ab0e4c2978da2816723c44f5840113ae2d3c059862513860b2c3a1894310e609547918faa84ab2d3c47889eb016618944e182cb0e8625045ce861f13e610044eb82551a323c8e5a788f113d602cc30f807100de01cc39b85850afe2dcc4ef89e319fe154c3cd425585ca258401b87ab02f23ba412f89d282f309540bc81b49e1f09dc8094d1991e227ac5a780b30c4a270c165840113ae23c44f58b4f0166187c4f98b990c4a270c041874312822e7401b87d70da209543c78235036902ce4e588f113d6279c39c89390f8e2dcc200893b13ae2dac4a08b9d187e2edc05989db0f160cf44a18bdd056a0abc0bb818f056e274c4e18f0f006e06d404c835b017d02ce25883932212132426680ed016a02cc4e583eb0876020c4b0878b0f0e0cf411c82b515b205dc0c789d315da3e644e1427b8f5e09ea5a7c40113ae23c44f58c870e7a24e45db8941187e2e7449d8b6b00e62d3c4f387c716e634644ed87870d8218541eb837909b53466041896109620e4c27784c9099a0ef41e080ed0166272c1f5843b0c3605dc0c789c30f7a06ca5a7c40111e227ac643873d12722edc5a78b730f0e1b0468c8fb700e637b61eb86149a333c8c4ed4cf99bda13ba5a7cd1913f610044eb88f113d6321c39e893b171a2dac04980910106258429187690eda19c41058cf90f161e1c36082390e4e27cc3678b4f0d162b644ed90d115d933e668c89fb11e227ac643873d127224ec5c685230ed219c42b68bb70afe13b44f1854f13b633e46abc3810be13466038806f00e6346435186a913de27cc67b85850afe2dcc4ef855313c5346620088f113d6321c39e8941173a) (ReplayFast.packedGroup 6 0x1544f38625011e278c041807100de25840398d65075e27dc2fb88b3028a34246438c7b12762e347068769192a2f0c56e8e110a7a08e442c4c29811e278c02a89e71aca01cc2bf8c29032639f41eb8c709cfb01544f3808f13c60ea47fa4c2980aa279c6b280730c360f5c00c83a916763bd260ec207040606ba5aecc1d13ee2d744e7873912762e348c589d296bb023c4f1807100de01cc3b089df0a522d7260ec9c3183a27ac61483bd00aa279c31086151a671b0473e4c29938630744f5805513ce35944eb803720ba27cc61489ef1a660f9c1c0808f13c6274c44682c5011e278c08d805513ce18842fb81451aca275c01b835f0c2e05dc0d984e3103a02645ee80be9a67023c4f1808312c222245c68c95178608e419e89cb0f9234ca82ec9c3183a27ac02a89e70c42023c4f18d6513ae00dc0388073092a0fa46a989210dfe1b0475d861707ae00641d481971feb2eac77a4c1d93a601544f38d6513ae0d7c04789e3058a046c1e48037010625842bf8c1c9d0f18843a94e7d811e32544f14d97827e05ca6c6c3151f76362e4a8876a9aa32f845f28f3c9a7f0d8c1b3822b04c534d673e83969a3f005409e89949a030e4c29c8ad6968b2bf45a24ce58b8e04a42f04c8b8b8619cc6224c57811e15fc4f14c1b8dbe1e2411a918096332f842ef48d5802e02b227dc5390ed225444aa88df016b15fc830405593a6306c05a86c1011e278c04980910afe13ec4eb8b191386015440d89db13e623544f586271a3e185439389fb077a2f9e33888ba91ab023c4f1857f0106258446a4b1989f6275c05a8c1b0d82272c0498091011a315c16889eb0d9217041e489f30c822c6439381d7028a19c40bb8be70bc1015605a84fb13ae023c4f1811b0afe272c60d835f0d821754041896113860b1401b881b13e601544f583c9183b415c3f28887017e30741f3405586be024c048807100de01cc313872b00aa18541eb83790ebe136c1a88749055d206e01b82c50236097c24a85a511b6237440c8d531ace06dc79985dd194513ee05a8c1b0d82272c40d84fb18ae13d42ea808f129e18b474382cf1b1a273c3af875b00aa1e7a40dc08f13c6046c2bf89cb183602d4038806f00e6276c6728c8b059e34248279079139e14e440d4ce58d82023c4f180930122315c32289eb0d9233944f989fb0e4e14e4338905d0b41322e4ed808f13c6046c4e58c1b016a1b042ea8d010c5a34d44f78055191534064f586c913e618fc6808019228534d6258808f13c615fc3168615077a13bc5e388db0b4214e46c54ceb901e061245dc57f096214e445d4bb3a02e3fd42034ae397ca0a5227dc9eb1b2e354205ac08f13c627dc05a89eb0e72250c46f8c1b0d921b7c36e80830afe02cc27d8bb30b4a13fc1ed8ae29767023c08d89e289f71ce44a188df011e278c08d9026892708141058366891b110c21e85a6816b023c4f189f718361ce44a287bf1286237c49d8be1010625842bf80b3016a27cc36786d119d6046c1648cf509f6169425f84930df61bdc1b3836501de2ecc2468877040e375a675c08f1a6902d64fb80b3011e306c36080b50c5213fa05ac9f70126024439380b50ce233aa60dcc1b068234fc4e751818b8218128b7c2bb21fd42f60b9813d16753e2633d85c3199e1784791c2fd028a0a82786c13d02e539a6163873a9b1b023c8274c1b811e306c4f14d878d12323a672c6c913e61e4c6724ca1812202340ec813d03ad02d6047809301221cac393869d0f39023e04789f713a60b2489a89fb1942273c18280b50b2e020c4b083411b0d15b60748362811f32844e789d30682023c2b68093016a276c2798bcb0b6d361e8858e110e7a045c49d8945171a1efc5cf8bb906c2110c1028fee9943328469fc07100de01cc3c385850ec2277a650c9d3194244d44fd808300e201bc4b080730d821d843af89df13de1b1436986d913e627ac3cc89f71a7e1614164873d1c2224ec18c8317171a1da43c5853315da2eca69fc093012219c433d87270c3e279a67fc23715b1330629a853315d9328665089d2923b19c448e4ca18126023c2b685bb194215dc6c64ca18126023c2b691809813051c64f456d816a276c2a7856c96e712c46ae4b2d8632271e2a1876c918f15041c784c884af095c60447c78d1a097438045718be217e40e5864e844f18843a740b5816a33fc258913513f612fc0498091011e020c4b0822713e615c42dd85770f161e1c36082390e521cac33889c713ee13f43e386291a7e190c31a893b127227ac4e189e717c22e3445f8b59188a401c6918769029242f446349c78106258427b86330c82189c4eb89e7138627ac46ad16710030f2482b88868ae312fc05a8cff06be13f411389f3096244d44fd85710f8f1ce44fb45718a46024c048808312c224ec4a08b6b171a2c0426487690ae219c44f5872d0e5234fc36088d5117d089e89a89fb016a33fc25884bf0126023c0418961044e27dc27e8739127624e45b58b8d176e2d643e389d3059235fc40085770b76148c2b887690eda27ac345831915da2dca400c3db01061e2c3c384ef06820d0c36086c9077a1f5c03689eb0c2a0bac31183cf13ce00142e28801117d1f1e258913513f6089c4fb873912722d6449d8b8d16d602d4049808f0106258464190630a46150c2a08aed0b762b642bb86d10f0d)) (q (ReplayFast.packedGroup 6 0x14c01e4b0f80a62c3a032c05300c946be105831ea35b12c486d51ab8c521b941e98618a3532ee4551455780a6156c2ab8064a34f12e42bc8c72a2eb170c8ba51a580c202ba8d1c21f054d3f9e02980131fcd468664f8aed04ee27ca8cfc053133a1af28cec05302da3efc2fb845321f944960299124a337040c19c5197a00a118c8c5518f8e72367e4a188df12762dac2bf84b10a72367a8c6c5391b2545e61258196a2ef137c27184f1076945ce029855d0ac20192466c0530022003c00988cca293014c1d78fbd0be217dc4d58455043e019289ac47906fa109287fc62f0c2d431e07c8120a18719d451550958c3e185a830c52f0ed1417e3118616a0bb1b4c515505b85922872828c31704ba0d8280fc49107220f827ecc0c50a253f4e321872c9817170c86d473f98161cfa7d7c671090e1c8a5d9cbb3039b014c0e6802e9ef312c46c74f63a09e286a7a2c59914593cae12682ac9e0704441574eeb841e09b2771c10702413b860c481d49ccb0e4c5d74e5b832a185a09bc13703c936a61e48d9b8da62eba6b2c86d0f161e1c286823908ce24624dcc5c3137134ce31f84f707fd34262588a209a0f40fc3b44cef94aa054c50049a9935227fa676ca5b0d0a2952671c5c10bbd32866fc8a890a5e2a5a64dc57920f132267d48d2a990f046c82d8c8098ff062c1564c5789620f241c984951fa631ca624c24b00df014c03748818e5e220242cc31510b104ee13e813a870706841c14b718ce63eba4ddc4b316e102e613e80b88ddf194c4dd46ed8cfe341a2b7c6ed00fe1bba2b5c56b00c215ba614c08b1ec52fde259909490b30c7442c413b834204ea5a7c5c1169d2e663428dda8f7b008c3de48e9804623a25b8c2751cc90bb613e82ec960b0b048614af1931e3c0a4fdc5c3229127de15c8da893e70ae477549ef8d562c124f3c3711cb5278e2e48ce293b7170c86349d78dce3d124b1c08b12c5274e1b68f2a939f07fc7ec49c384863de20f6c13f03d923960298011001e004c472492d9b1e28da049c0530022003c009892c811f3124046c053001e004c00889a280e728540c78abe80e3014c5fb406f80222bc202ac5391a81014e04789e313a601544f3809313ae014c31c89f70c6a27cc31e89c304be01cc038806f011a3424721873b128a1efc49b8315139e27ea029c053226a27ea4b0c7ef1169014e02a89e700a619c44b085f313b605144e9807300e201bc0468d09062a023c4f182bb013e0a545b890fe939705141c085f492c3024c4eb8055183e279a059c5cb0796180a048c3af09c502364b089f7016631fc05982b70126275c02a89e7012202340b6863d03b12586059896113860b144e940b393a602cc4e549cf811e33ba059c05513ce024c4eb808f13c62e644fb80b3075e30a44fd80530ce217c431e86350e86270c4f9894504be41743df89ef0ebe273c1828936985301544f3809313ae0ebc04789e313ee45e46cd85f10c7a18d43a189c313e6251412f811b0f7e0d9c17e87a10f0502ce5cc89f713b6023c4f1873d1286237c08d80b2973301544f3809313ae023c4f18d650c72258416789db1386046c05988db11c6222c3df8b9913f632244f9825f187641425ccc05513ce023c4f180530a72417a456c01502ce2652059c08f13c601c4037807318ae45cc2d04093816627dc4568ca10122024c02a89e70c6634cc39349eb879240a24efc6371f7d22b64e9808f13c622b467689fa915b407c4fb88ad13d627cc364808f13c6274c038806f00e641744f7875d0ebe277c4e7857b18c522b602a89e7115a3b841d483db011e01c40398b990f3e1d5c3788ee297332e6402a89e71dc218842f988ad07520f6c03880730e9e0f5c643861b193630a40cb4ee387ae3aea770c08f13c627cc24a88ad13b60e0404789e300e201bc0398ee31dc227ea771c08f13c601c403780730eb2277c2bd84b30a4a3b8a82ec67500a53b8602985390cea27bc3ae89df09663b842bd85290b3d407e4f98739011e278c4568381128230fc24a83eb1286237c2bf80b70b493fd658087ac9cfb00dc16281b6915b22b402a89e70be2366e6508b999732366c4f74c8780e6006409e8c869b3727cc0478cc713c532b609e861a915b02cc4fb805513ce18cc4f9863b138618844f583c9011e278c24a857f0d9241cc45640b3811e0f6c39b80b2973301544f386710d462e62655c0150159328602a89e70ce21aa45cc4c718d9a407a61ec995002a450a5ccc05313f52d762c08b9889f714e41af405380a6276c04784fb13c521864a88d9b12a91dfe576896286bf35d43b44083861643c2029c05513ce1dfc4fb8b5d0c760d7c02984e30752326c650808310c1014e5ae877f13ee258402980ad1936020e00a808f13c601c45ae877f13ee01544f3863b0106024404681d7187a067a4b0c05513ce18ec048808d18e11dfe04789e300e201bc03989611a1231ec49d8b8d1bd6277c58d877e990b1604617496180aa279c5ae816d0e7224ec5c6876b05fa32b4150408396ba01544f3808f0106321400b83a9116625848bb8053015932160418b5d190a01544f3862500e6321e1eb861a98e305b46554b1b86161daa4b0c05513ce01cc1af896109c60ea443083d71635258602a89e700a6258426b88b30159258602a89e70c4a014c5b480ac816713fc059408396ba) (ReplayFast.packedGroup 6 0x4994935810d06a149ae19b926aa4d3025494b40f181e20482912ca93159a12c49125265a4d24ac493252bba46a48fc2cc9240a4cb0d349538249049a18743ac92b5067a4aec1fd864517964992960c145198932d655c8ac7196a2b2a95fc9ad0ed54af603d807f0b25499695e92650b694af63cf923517de4a6a95dc34d254e0924126861d0306192a958d2690492093411f92b50e521d1c158834ca4d34a9c124824d0c3a4ad4934864707f64ac295cc59915914ac6124824d0c3a1d6419e8bcb0f3616d49525269a54e0924126861d00f60cf495883810eb20cdc95b8643134a49a295bd2571c861cec49d8be117ca1e24928926314be28c45398949142d26961db83bb002e269295ac3f9089a0eea958c34d049209343ac823f00f60cdc936833d2562018403192a924d24ace06b809516fa05cc15352b18eb20cdc1dc83bb002e0fec1fc87290f3a2f2c957d0990b6d4aa6030806306714a9e1f88379076d49b63b0926ca4f729a418a8a26a4db49ec9398011048a01c493685ed028549ce088810d254e1482936c75d00f649cc93d80151b4e49b41fd92a10a424a5c26f526da4f6369c03d8019002a49b41da5237935a4aa455c4f05a46e2f8448f8a37148628f47828a44a55b26b42f3876b14aa0c2c51352ab96aa45d2939c76124e507ae0f58142a5532b1c3398acaa53b471c39d5273a4f649cc2f6929d254f1d746d352a58f161e2491f86c924814a8e8278a32a4e700641dc8337253e49ca950c33d17954a7694e929f82220434290529d802201c41228142a51f4a3c94dd04f2533295452b859914b54a5e07980d6a52b18cc31d904f2527295c5298b8914b54a465148a25171228b2947d04f14bd4a368278a5720822962944cab925122b2a945c27517514a2665b8ac6a50f28a45158dc9143d00a60148738a50b1724302528394b629bc5168e6715554a062588a38a4ff12c4548527d951e1724546527b8ec249e603f927780fa0d4293ac9b1209e46ee2588a4e83e300641d991bb0286018c0f85273802a49b2938cac724df379c560522da45a2a2a936c06101ae49ae19e926997961482933cb5511f6498c93052658e8e0ac2931cdab24b949865598ab114f6497e1e489e2a4bb178c3778a2b02a6284292dcac720822b0292cc78924a6494401186ef13da29b480d8a2aa4af2b148208abe9ad325143df8d69208249043c54d6994da35a45545255a4a21e22929cdab0f1249445838fd59faa2b12928cab30da62ac2927ce430e854936136879d0e51492e924923da47a2b2a924cfed1b35491e16982a09b3726b455e8ac3156a48e46cd52458afe2aba921d2410b3248ba920c57f154d48fe2bf8aaaa47b2abc5c48ac0a477379c5615239957a0f245404dab9b562acc2e48ab0a46f179c51f5225a44a2b224d8c9b1246b2b2c5638cc7155d26c691a8789178626c2912cac515264894556523595222b2455585391ab948ce2bf8aaca463170c582522f8afe2a92916c539154948ae2e18b06a4532b2c67b8ac6a44f2a945548daf1559489629c8056a4472b743b48a63244314e4533521f87ee487622683b2a43710ec7f752198a9e13c425390af242f431c2db5215958214bc54d5213879212c41f08b3110e148460a982b90365483e8c0920d96b61cea905c17d0daf1b5c3025209889a11442df4c898b9232221cfc39f0806111c1bf4ee182be3b82903c2bd240b35d456f52038c6e4672900c4f123ed47fe0b08b1ea3fb189430b51fb81862b9a777c2c71ddd47e633a90e4a3ef188c8a44fa1916e19cc7d051f586162c6c85f82f0a3e7323c3f880c4a3e30c2c6fd51ef906a34fa056c4e1135602b24ddc09f149626ec53951ed862a0d8a8f5c6850ed13e4608b8f90a3d31cac391821b04d9479e5ce8c3f036a0fa412884870e55479640587caa28b45144ab51e3859a37526edc25f1bb5478607d8120a3bf0c1476a8865171a2d4a894c3e722520faa137c1d703aa085c13751dd80ca0ec426d4995932a02bc02f81728ff30b2c01b87f8a3b7185c0ca808ea3b311cc1eb51d784da372a8eac16f21fa17e28e9c4b1127943ae36d90eaa10b43548424d27831e0ac21a9c57f0a72474c3b683530e7a250c46f8d2717850d4e1a98bc2a3a714e42bf895112aa2f5c46f873d17860d642d047178e3e1c5c111501b862a219c4a8910d06c62b7463582051e3a03a480d51d18592046c88551cf86c22fb414651cd85a200ba8e5c64509ea0b443a951c9859a43f28e3c2c9146947161648a6c9e5b16fc79685b4a387084c0f851c182c217da804c9490b822e6a761c6171d86186a660c93b171a429c6609009237f1b3c5675009a0ca40243d290e29983429c49d8b8d20ca2f443d28ad91982438a8dec73105dd46ee0c981870c9d1c7638e85b8a373188c047432d865a0cac03251b7882220aa8dac2d7054146ce32b8e469627170c667867b162546c62c28eb8a2fb0f2449e49198f122f4448c50ab841645f2100c207040138fe15b82a51c7d014e02990aaa193014c86450fd80a643f2895c0532255448602991208013014c0044b9580a62e525bbc05316ed2c860298b209367014c4d9401180a60042007c053001d004e0298012933b014c4ce46b980a61ae266ac05319a9158e02985629333014c4cc499180a626424c6c053131900be029802e807b))) (q (q (ReplayFast.packedGroup 6 0xcf41c0925725e647462ac854f0a460cf415382fd23a14a1e9438a2ca2472b1c5428ac11b922b2a66fc23f0bda26c42288c5919be40041fc86230c7a18d43ac9122a5b3413c93aca4f23763572891c451224604042ba879b0b7a0424863512388a20cf41c092750aaa448a965ca4f05da2882891c79b224616f293ac57524ea040e08182a6924b28545648a2f23f229c2470c30514c508fe3ae823e8037245c47089251b06006a93bc10d012e01d2858c30b060a28724dace43135e29c24d4cbe51351091652a8b9f14d108fe4d882450ab2134c2a78523067a0e0493b823f0c7e1914316925306a30d343cf8bee847f49dc11f89b108a242c412284d30ab2153c2918381076a00644da8351069a1e7c03e87510de20aa4168861d0c9526d63208627136a0cf41a68b3b24a7413c52c8a5514be19ec9295277847e26c422890b1048a13642a7833d24ee0e8496592a506a20d3403e810d0de2343c04b89a2a597091493b83f9136215642a7855709b20cf43ce8248a4ef26c422890b1048a15642a7823f0aae1364965927724d54b2e19e8351069a1e7403e82490c8e1944378818f0c3909266b98729042e086413582a7246108fe4d884512162091426985590a9e01fc1268249047e49ac98080190742187496c834d2616192c3cf92caa6171904394874722854c064d882450a9e01fc9358451216215642918381076a4c0431f862d067a4a92913c57f244d4c0611f8249049a1e7439487ed0c3a36aa3f6d3090fda48dc98051d18e7224ec5c6876d155e47445395309956e2b3456b8ac8848b1d64122530795162dcc55b530591e62bf45bd894126071ce44768a92848b0cf45e583811362114419b92a7256a12bc1dd83fb0a460914982863f0c8a18b498153058a46495419e9305246e1da44a88b550f161e242bf86c1090a004c084879b0b7a48fc5548cb715494c16314864300320cf492b9253067a0d348a182b70e7624ec5c6876d0f1236dc33d9250848b26c422883bb254e0e04291824d04921874122863f0c8a4c0e9818ab9158e2b2c50b8b7114e54c0e91b833d24a736ac929424593620e04291824524ab2a545b98acc848b26c412692a7049218746d583810a460cf4122923724a71da44a88b550bbe4952122c9b108a2093495382490c3a08fc12283bb07024ad419e86430e52495c29192530f3a05142aa80650446351c4a88b5517ae1cec96d8789058e49443778a10a6032f845c68769196926c63ae89b0a5ff449415352fd91f61eb297dc7a50d16323a97ccbd51ddd4ae655b8acd25722afa4d8c76113614bde2799294a3e329745628acd159247c451752f5a09e29648838a5a96872b145418abf142a172436983c9006e2d0a979d2570e7224ec4a08bd7171a30fc3c4905d13d641049788ac093d729fc50889eb15754bc68208a5704ea0c2c2098b1aa5bb413c96e8a5ea5df28641768a329c8339049594ba9a4ae390449d884d0f1241746d68a331752496a976c6f1011947d630f86230c4a4bac29080c124b247d43c48739127621347c9928b14b21b1452d52eb88920dec1d951f594ba2b145648a2f04ea19d48fa52e994ae1b2452d52e78e724ace52e82ed145d49b605480a7066a088c032525994be0bb451849b1a54226c27f2c0a5012d26c67f2835100fe369c936823f048a0924126834d24b217b419e83810a0214843ac92691362137c25f83a9075e0ec4959807701a20ac403282b703ee088c96684ff0c3a165c92b925b25cb0bf43a18e11127625044a28b8d187e1efc6a3890f088600047f780e906c64b6a971ca590cea296a89bca6114d637245374fe580fa369c94f49b1869a49642f6926d067a0d4403f824d0492369c29080c124d244dc00b80d105624b3430e89b120022cec94a874b0e8e11342da49b1856e17b41c092e1054e0bf4954812107660fec1fc86350b6e48944d887430e6646ec7f2893aa5c3495c39d893b17ae21343c492db20ba4b7c4b989cd2036297a96fc27505fe0bc289bc35100fe369c2909269049209342f680772132035c1bc83a3074e03d430e82a7226e18cc94a8273211144de1a8807f067a44dc3cd82730b764a9289bc35104920d3431b9136a5bb4b741768a4f14b2293452b8a5b1b7a294a96eca2d1452287c5128a2b1b7a288244ec89d12e54b6e536904114d549663b09258a5b31e743948646a4b31d6492c524b8c5e492a677ccef14354b5e5aa88fb0bbe498296aca5914a6331c52d52d3a5a6148282ed05d145136a655b8ac5159a2a0c55f867b1b514b4e93484dea5a30afc4d052cf8cf63842966c3f125894b2e1688750a5931b146db52c794da1b4c5355259a4ca0d449509258a4e718a4963526580fa49ca92cd26500fe01ec12682491b4e148493484df24b20fec1a692b30c8e4b1e30e92c586f20f5a959c74b05614ac64a089530e72462c5385231a09e296452a8a5f14ba280450d867b24614966932807b24d2137c1fd823f0492093403f926d067a0e041a692b109e64acc962837924b14b1603f83d724b318741589257056e1ce449d8bd717c2496492d52c3958e1b4c56052b380f649a426f84f307f64acc1bc861d16fa1932959c07b24d201dc8bb80d100c64aa495952b1a4d61ca43a2879ca52f296452a8a5d1b5e296a935c3f9089a12a2932c76124c943b631790eca4cb) (ReplayFast.packedGroup 6 0x91c03b816302850fc623e8da684930fe41f883fb2656146c998401b849e19441f883fb0c920e04387852309b2155c28c801b0d82183c1248965056e334c3c3424982c6050c10982a68037025c981801b066e058c1244cd3a44e48fa387c38109be02a43878cd3066f343c4d142499c7e0922127c3370d8212bc328824f1bca4cc2127c649066e183c1c09225056a093a19bc4af0ca20fc432483810c3a0cdc8d293330b1a162c0468195265d4cce32893318f361c7a997c24f2565469682792d4866f0ee403186490ca20fc430e8f0d066e12bc1fc83fb07024694996932b012a14842c6858b25da0654387532b934638bc957858d0b1600428d2c337095e0e0499591a5012a148491a857725aa392498292211db946968d283b8a657192432883f107720e04997801526554cbe0318173265b4aa4153532b8c3a48dc4d1813d054a0a9c9129235056e4ca617e8e1080ab1d7402a53278b1a1c7a992c57f14794c4e1858a18a56f0c2c17a5273992a299a931d269054d48c616c82aea43336b450c4d2194ae4904766497195524c745e140558eb208fc1c0805512e218a43218f690aee34848a0cac51bce2afa690c577070245043c5873b263a39ac49d8be10dde49ba4b8c05512e208fc1c08d210e1d0926124873a9a43162c2c68d2122f61932690cd2100de0ad2690c6e7032a49ca4b8c055047e25c43148d209ed3291c1248e379c6e1cea690c5770702495c39c893b17c21e2c3c3931d1cd61b4c3778ac092e315dc1c083b5085e25c43158c659b5236ac39c893b12822f5c5f08c3f121e1e2c3c39251160e177c011820925861bbc52c8abb15523e9c6e78ea092e30e04326870f076e13fc28b84df246202a46c889708e3f0fec1fc85b483e707cc51f470f948e093e39c824992762f8451f8a4903e7290c71a89b680ab08fc02a93170702092463283fb07e20fe431486430b6e16d452492570e1e1c7c0cd8ee3256e390c6e8931d1cd6498c50d419b87720cdc0318521213212140838015001e066c0f9824e98cb4c5c1c0904b076a0edc290844d2552030474b84d7135218ac92b8739127625045f08b0124c24c6c52f8ac1158e1b4c6e949a985ae0a8c4da89a912761ce452e8ab7158a28545668a71145e170c33d8c6493532f8490c8dd113523da45638a171462170c690521994aa296467785c30bc53a5e29085b7020e4b4a124c381038a0fec1fc86290c8616dc6d5925704923b8c95b8e43263a1cec49d8be11cd6178c3778e9719dd39ae7358a549dc7137c054909926264862124c3b9066e01847718520838b412c1da8521089a0ad415781c50c9a3644308860f032a00c424280d5001d015602a82490c524c8e5198db51ba24c869208bc320822aa2124c05507020ed41db806100c6113422892a9049218ac5238739127625045f08b0124c24c6c8188aaea63736ac71a85de8493412c29083812462193498d84d7054e05140b9813d002a035c03e9273049235ca98dd23125a601ec16b924d054235cc0a282499ba24c7452e922b14a9015611f917b0f3a08fc98d83fb07f218a492b80550a4612bc26c85570e72092449d8b8d261e35a674b8a5e80ab495c3ce80550e7235a498fca5f15822b1c53986d319f535a64a08b0112762f841c08d69056e471415686ef02ee4c7a6b4c3812642369c23e8729056a09440bb8d68a6434b4c03e807b056a1bcc0bb872904a235a292bca5d14e20d0492b4d69927625046b48be116024c74377931f8f4e2ac298eca59068229b202ac381056a0abc0bb82b700aa2ae45608acd158e1b4c907531b847e0ed43268063089a0ad4307819524994c660a98a30a62f153c257531380fa369a931d2630cf62bf44a089530e762c6c52e4f6994aa2adc5348a2725be3da439c405580aa4c4c98acab7151648b45b94055958a36dc547805515514c4e33d86ef26232bf44a092b10e722972987c2450eda364c6db423f8ec208fa986d30d0d921b1455d530d957a1b4c561530b8c6618fc1da405795262b14564805715994c26536867514dd4c16982930915162a4465b8a8ea6134c149838b73158a32dc5645303956e2b142e19308a603177c57e8be112a6247c3808acb1b262b0a97aca111e6629fa979c57f15514a1e82086810db62bc25c8ca430cea291211fc75d047d26c65c88738847f26c428b823e922f1554032457596d623b21a8c4b1152908fe11f85ed1362148c19e838106a2005c1d183a90eb215d448b86210c764bcc92c92cb11da22ac4458b2b12a24a1c97a92f114b1015e2588056a5e70d341678c3ca4b74bcc3b6925aa5e725444458cdf0962133a66fccdf151d245e3ac85ed0a460cf41c0891725e6495c481927523a24bd66a28a2d1a9e28aa979c52307021894946d2b324ea0bb45b98a20922f148c081918924aa351c4a8888b17ae4c0a2bac35113621d6411f83a90bda11441c086370c3e18cc19e85750aaa005c2918917067a495c481927523a242c43b64917867a495c0578916a3a32dcc54a4cdfa0822a3248bc2a5054e0adc39d893b171a351c92d45758aea4a34081c10102050d4611f89b119be153c269855925e6245c31083512529245e2a7833d254a0d34312854f09b217b419e92f50aae0a9428c82a70552025c109814323a2245a979c9b119be08fc2f686370c3e18cc2ac83af09b2)) (q (ReplayFast.packedGroup 6 0x19d452d8b9f14dd06763ac819ca6cb00dc774536394b2293452b8ff592821b4c2e48ff4a6c3374c51953579c923d743c3534d85da09c667d8a1c833b006c1c0875d04e218d430f8637033a4d320f8ca4103e2290a9a6ca470e72250461f89eb14821ce44a08b012697278c956c3c9146d067600d82710c3e1d740ce92ad12e24d243698d20a55b14041c086350c3e18dc956485d8da617244f187a70f0e08d423487cd10ba0d1c3d68a050276287a956c597097e495c39c893b128225145c68c3f16021efc48789eb255a278c82083c9265b29341a08a60a55b263c52b8a0f14d60cdc1638ac124db0c148c58b9f06c642ac34081171fdd390607483669c372b1c554914b151d067600d82710c6a0ecc975861f0c6e06743ae85ed047e0e0470d92eb24ae390c39d894116023904935c57721871e1c3c586118c224c72720c52101824b8498e833718431b4c2e48c209c374cb493485210aee495c39c89410f0e30fc4f5878b0c231b4c19b42718eba006c13886109a57295c58d8a289a5319d43804ba981320a9a308c6110bda2ea431292ac975334ac523935116860e0470d8d291751386e243926b0e7134a63cd85b509ae34a2695c3b3089a4d443cd8b431c352ea67209259090a12b449d90c30cea2e345258add14352d0e2bb8db48c23291c311930d0e721e1c4a08b01148a290452184ed1a55147e86385b884e308fc8bd82708a3b29643d38a56895b296c1768a2c890b29641768a2a84e3006c11f85ed0eba06745a18ba90762193c9a584ad1b2241d413892ed03ea01e415a926d0c22183c04b851f0a3a1212861ce4321620bb470890c314594d2e00d823f0bda1d740ce8b4317520ec432783811b2241d413892ed03ea162c03c82af056a49b415b86110c1e025c28f8485090e49ac3a18ac5150628545668ac914e219d47998cbb25eb2cc4493526b9282359c61f92f524d61b143c486ff0cea35a2935ca811e66284a5d4c3810f362ea4926d2250e7224ec9a68b6b15962a448a58aaa97530ecc226864f20ea4bb42c58e1a96871d7400d838107f60fe41d786230c7a1e6c9a5870f0b6907c6369933a833b01ec00d81f10c6e187c3ae807d1b4e18d42f6935716861bcc0ce85210b1a49ac926879d0e5208648da92a2833b01ec0ce80c101aa01d40a191c3236a2ea49afcdd114654b968278c5b94b2294c6cc8a56968701ec30f863700fa369c11f82b503320abc15b814102ee1bcc31a85ed07022d0c935924d03ee495c3a1894117ae30fc580890f12e24d243d390eb131e2b0453e8aa72482419a5a1c4bf0c3e18dc31a85010b2e163462d89b303ee4b943908b4304454b960fb8597097e14049a1871716872d0c3a18941187e2c044f587a715820cdc972535780fa369c1d9844d26ad4d763c38a4126b71b4c52152d9a5b24d6652f8a530a72293a9abc07b00c601f4379924d0b1a14840838ecb89fa16da19bcecb14ad07c63ae801b047e07c41d783370c4a4d4e8bd92ac9a1f4c944df4353928230fc7994337803608fc3ae81f1075e193c03e8da7076209cc03d86f10bda1e6c138934326a201f41eb807b1a1e0cdc0fa80d524da025a0f8c07d1b4e07c41a9863d26a50d4e0f8807d1b4e0d4c9a9c3b3089a4d4a9aac577137d4d4e3cd934326a336d49a7d23f269b25c43629348a68716349a1852086a707c43118352a64f32d43c3435387021e6c523932706a507c68bd807d1b4e01ec2f68381269a07c403a80d50a420abc2bb858d056e48943a1893b16d64ce44b88e4919ee296a9a6c79b0702188c993934b86a648929a4d27319f63254529534785da28629a2ccfb14654d0e08385baa6830d0499fc57f14a53d767ae8a6e8127024c72488cca67b0b34150533b992a28f21a9c73912762dac99c8353254a0b1c1a08a0086a71d0c49d8b6b254a4ce41a08a5f14a60d4c527533994c629cc8a58a66a30b29ac8c28a0ea66f0bd4178823103c94cd61e4860aa6670c5452552ad948e28dc5228a411bc6290a94bca3718e6290271fc3fb07f216da717ce8513c1006e3ac801a82af47940ab49a3805203b46ae408d811a38bc4d1401b8eba006a669c539154d32d652086c914891fb654a8c9d1461093e17281808493035403a41c58d0a2c6a02ad2370491006e02a823f0702006c0e2852308a20ed43188dab0fd907161278cd3038a18c465a41cb82d20a820e2c597097e0e0428083b5089a4ccc26b81c5148e10bc91b8739127625045f08b8d187e243c94481cb0ed21dac95680ef0046081c7f741c58c8e48dc1c08dd5038a0adc2bb92972452392471f53338c8e412c74b85770b1a162c97692cd031a347430e533196aa07ca669ccd30c6245ec997ca4126572924981ca3f25ab1664522522794d639ac539918f8b3229ba669ccd30aee48a43238f69a46e4b5472489bf1c7f37548f190b114e20adc7084cd38c8e412c12784ff19a5072e95482a303960a9a669c52109be4b4c04a807d00f64b3403a86f103121872127c3b70c620e041278cb5a6621c3e2bb8519a61a1e1a127d235244a45ec51c918f1479092691287ed0e7224ec5f08cb50bbe48b200dc055047e0e0400d931704920ad47b442498c9219441c093310b1a162c97681951ed1006e8d28651049e0eac1fc83fb0c92006c98b90af015602a403282490c1e0fc474b858b0de2) (ReplayFast.packedGroup 6 0x1d743b0838104461c869b887391d8e24ec5f0897124521e2c4dc922e8e2f0b34151422386f61d6400c875d0ec2148400b85ed0752187c31b822307f601ec0cc82b503e10fee4b6926284470e0482792d914b907d69be801706f62d0c84c871d07f62d0c9be801706f6426438e87590e2e148406080190eba1d8411f8501179601ec06681f50e4217f431584fd0e3a165c37a8019070212fc1d284d700ca088c17e833512ca0adc16b82b502ee26a45668ac5156e19ec83ac5c326e6333a4d4c73920ea24ec4a0894500462f845c6884d187e1efc48789a924521e2491885c30bbe333c32c82f314bd48a673589b91ad126a698e8a6d12321e2411683608447165c11189a9028a0ad41578177056e41d452e8acd158a2adc33d917515fa4ac283ac739127625044a28b8d187e1efc487800120ea48a4915923194aa2ae49368a68a45329fc3fc8a10a0eb39ac915931c8e431d641c087208e3b1c742db4bcb8a4203043ac8761070225b493480d700be1c84315817313520a9c91847218c9a495c7fa917b0e7224ec4a08be116024c6c9304717847e4df400b801906f62d0c3ae87610bda0e8c1d3861f0c6e1d6429080c121322f2c03d80cd03ea066403282b51492291c11182fd0e7224ec5c6884d0ed628cc6e882f31ba61964521422384461c5c3904bcb818225b493482a724ae493c721894125c22c04996931d0c22212c19b47218e4216ea5a1c7590ec24df411f83810eba2f2c5a19075245201561d08054a45315dc32386511ed33da4914507596861d742bb858b0b1a004c9359075137d49ae3ae864922f626fa5a1c75d07020ea492685770b161634009926b20ea2d0a935c75d0a312f2e3b0875d24d60e045e58e6b1ad24c742e1867b2622177a9cac4430ed549ae30f926aa7271ce492b5391895a33dc242538f9442054c503538d847a088a9c5c4b118e54e2623a84830e514e1e5c48aa4a6334c6455d538584da1ca298ccac317122aa298ad319142d015602a9314a7071b1456553818faa19929bfc3151bf54df63b08122900327b453f8abb1326284440089eaa6f729a433d8a6c9feb2b345608ac7150a3fd439c52258a722a3a02ad22500aa1ce42e1893b16d6386a9bcc6ef15aa333a98ad31515714dde562924394da39a45084f05983620aa0f5c6c31bb5066e0f5801082471d6423d801b047e048c0cd92430c4e18bc78293558eba4c5e8278485095a29545008a1b14961b147d04f058c5a0ed403186270c5e0e0498b84d70e960a940a28f0d1d2a1d7491b8f04a66300dc1f253178eba4b92976c6c514b14b963cf8bef137e48fc2bf8aa51416299c5b88aa8a487066c00d812308f608fc9768641248649263ae92e4a4874c2c32080632552490c26b874b0545490e3ae924317de4c8a921c75d0e8e0a847868e952645366e91e8d9b2486492297bc59914a94bb6800819b8036048c23d823f262e13cc0cd862d0c4e412c1da8061089a1d7474b85770b161634976851b8a3636d2953c2ed144d146e9bc83b7832a0ab20cdc01b024613cc23d931703364c2c3cc8061089a3cb20cdc01b024613cc23d93170702066c82583b5089a3a5c2bb875d0f1639ac6b483370b32366a0cdc01b024613cc857847b262e0fe43ae930d0a36379474b412388f6006c1db863f0c8a18b4091928f0246006c23d83b70c5a191431f83fb0772018495a84af047e1d749bd93768247006c23d83b70c5a18fc1dc823f02460e042178ba30eba48dc524930d03364afc3b4935901de0c344df8789147a25bc4e485811d41066e99889508247006c23d83b70c5a191431f83fb254e4ad411f83b925ee018c091875d0ade4d54257819b0b6d4bde03182cf1d2a485e78692a9054111ee3ac847a98b34c346e9447b803618843198c5908f6153c800c75d200111ee23d8c59003618ec31086330eba4bdc90b937794924d1c9bb52f78c424bda90bc01b18b211ec3ae823f242d4dde5008a5714b6286c5258a590d9247e290bc621252a137c1d886390c663db428d92af0a42163486385bf0e8e0aba28dcda70a36474603e8471242d11ee62c801b0bda08fc5d1847b0eba4ddc319863907624abc31091d120014abe139807d08ea4b4a8e8c4df01522d0c957447b803617b4319862118b21d746d3807d08f611c48e8937789ae1d2c15251d189be02ac09085b720034c349a44c59803618e42f6823f20023164030844d26ee18ec31992ef23a2188494a937b855e4de63a38f2ca6ef18e49758c590bda01849549189054e0a8404a82cf168614829bacab1141e29ac4a48a28a6e72b542ef4b6782a62d9c4a45275833a2a328e8c74b055d334e5658539155506766698ac080371d640ce801b23a2188c62c854f24ea4dc652e8a7106822f0c5565275803647440ce862318b2153c30f85231d8e1ce449d8b8d0eba4d9a8e8c19d0a46006c2f691d10c6a18dc62c84d90a9e49d452e8aad142a2b345388b9f20df41bc4ab52758a9e148c39c893b171a49d4763cec714bd47468e88abf15921b249b6ca5d19f629c28e8c19d0a46006c2f6838123a2316426c854f26d94dbe3648cfaa6db1ce449d8941171a30fc6b092759a8e0a9c9b551d18a460e041d791d11ad749d46b58b7314c54dae3b690b1143631ac5254d6195822b2c5578d6115094da6858933314354d9e3b687691b6e)))) (q (q (q (ReplayFast.packedGroup 6 0x278c86183c3220115c63b0875d14ae29645258a01149a0b1c5ad874286771d643b0875d067618dc31e89171bc615c4338930d18b233ec50e8b1b14e515c631e86371b5217e42b881bf05610cee3ac87610eba193c0fa8635067635a2844ca4f19f6298a842c27114353f9e47d87ad146d3da62a18541191d376e1828dda964305b459085f88a3b295c36489cd0a3a29640be85c90cea278c6a7866316a239bc1b88435112a10622f5c5eb0d4a43f2737d17108d2248447d89e29bc7293452b8a5b1bc6296248bca330e7224ec5c68a492626245a327d30d0c9e12b492c84851ed20bb48278a2920ee4b2c92c92e7096224ec3c48e6f171a0b746fd4f69890a12b433a930d12e6273452b8a0114361724160873b1f8e24ec4a08789171a2c046fd8d4f241610ec42c49a9815626a2765c7dd11523b2a79fc30b04ea0bba5e7c17d179d3b2e1f383e90872126a763c0ed01d2313a71fc117105538de71b8941160229049a58a429b5317a400d433b9b52271450d8a2b145241744fe87a312822c0419d4da998f6140449d894117ae2e345f2884d16024d8c6a28da91c7e270450886d3067733ec19d4e3f861604ec16090410f122f4470189ed1dad36a65078abb02764bc26cdc9411ace24ec5c6876b1582285c5398acb04be3cfa6c2d30d0f1135ae3ea866296b72d6c4254d399bee31aa632c3c915092dce990878a9353155c2714917948a37ec521485d801e3f9a3e8c551122d1c862a784da89a70c6c3b6447b96021e9a1fdc6d31b090eee8208a42876f051c13b817b0fa107d6721924f17ae07d219dc85d2081088e5e8878920821b7c4f68993158e29fc5088b2d07920b1c84287a5191e0c5c8558e1083eb4b6c3c4905d024641044f4898f20362b02091c9ed1326406c5634057843a0cea02ac38100aa114400d80570c42189c31783fb09a615642a787610eba4b9498b40578eb2006c02a84510a460e043ae87610246015c0fa854f0e41015e29183810c3e0ea45b9805683eb0e041dd86292609006e3ac801b00aa11440fa89a904460e043b0875d0a4648dc6d5930d0f1235a47359227263a4c041aa9378847f29c418a8a2e83eb1d64632863b00aa114400d82230ec211ec1d18019002e17b411f83810eba07d42aa8103076d07d62918d6b00ca07d48c482fd1d2a0b3c0bb82a50132496c9868d69066e4c749b38d39250907d619a92ef056a07d40cc4d6b94924d9c986895111f64d145a14c658eb226a63ae801b0ec201541c08523135131664a88bd727252dce6b59254935349546b59256934b28ac6358a6c8adf2b145b98a8e803701542a785590702006c2b7875d0ec2048c1d08d9a8037006c02a854f0ab213642288523070218cc320930b00321d743b089a512ca0b3c99149a5a692430c3c292528eff17043d6401b80aa153c2ac8523070215bc3ae876100360e846d48ff50e7224ec4a08b8d16021da4930868f0cf64bcc632456f87524df21fdc6210c5a0eea111c6330c7e0eea0fac2432719015611f937d002e00641bd837900aa1d743ac81f50a421d8411189a91c7e0fec4d286450c5a15bc9478c5901ae01ec3bf49a5934a01f403d86f11d9618bc6dec51918b34aec91743fb802e17b41d186210c760edc2b783fb00f62e8c91e877f18b248fc9208a59149a294c6de8a4e9c7f1d84290909921120fe42268273256a01f403f85ed0c4218ec1fd8199056a4bba4d4c22306f600643b0801721320de41c083a907420e9476389a91c7d035e06b926912da017c48a4e3f8c9638fc03e807b0de243b45d193549c7f1484934896d25a61d2c71f4ec789e64abc2db422386f600643b08521002e18cc31f86410c4e088c4d283bb256a01ec0668063033205cc15a8e1b255246249514e1b8f324d0a111c6270c820dec00c8761002e42641118e1b00f6066415a93229c37189c32086330a42035c934896d00be2454924422389e61c720fac76103ea4df43ae8055047e3b1c03f807b0446164a1dbc6210c764b72111c2231d8e15dc7b483b70c5a1c3a1dbd2b50776386c1db451b9b564b5a1dbc64b00c2146c4df874b076d3da62bb86210a31088e763807b00fe164c763807f07420e94139807b04461d1c2bb82af137d088e27982230b7d3b1e2bb8bcb1d8e3da43bf8e1b8c5e14623bfd137246a006400b877f1c3618b40cc8e952535386e1c09235246e0eec8d2806100c605cc8c482fd0ed625445aa888b1c3633dc4db8ab4a26f006431d862103321dfc74a92949ed32f2c2bb837900320e041d483a124963b1c765c64b21da2e8c98b4ec789061bc271fc2a3262d2f2e2c5858d00252d0e89b8a6c9373489455449a98c5e366a3bfc379003243b428c465194fe28445158a8f0962009a0fac75d00aa1d840fa4223a18e137a0fac5770c4e430a02ad37d047e0e045a1875d0eb207d4111865107460152328c75904461d743b0877f0c8e19449a78f688eff088c3ac875d0ec20e041d4924c8447005c1bd90991c7e1d7411183810eb219448bd8a470e7224ec5f081f32511088e1bd875d0ec2148400b909907520e9c111877f00fa09cc765477f8bda035c1fd80dd0eb2189492c8381251a4b9c8fa92cb127625042a08b6b171a359c61f8bb1272212b4242890f0f0a19d46fd87010dfe43d4101877e84474d4c32741f5a6fa2d0c11f81f50eb2) (ReplayFast.packedGroup 6 0x2141e483e8a3930c546358fef22f701b407491eea0d30a1c2664d9ba0b245ea28ec54320d106fe0df851c9b2f1bb456a8d8896b73d344a84b25818e4cda0dfc223020e190c3ae8dab037e2ac49288b2514f506fe3ae82231b56041c32181a10a0206fc4fc8ac1158e2a149618739127625043ea8b010f4e278c820823508d22d441e187d7112a0b946598131030106fe5ad875d0446041c0df873883970c940e541bf9b5606fa695ca2b061629620dfc93b171a14043b081bf1b2e19ec695893b17c219ec7188b8d199e1f543698d9b2082199416f89cc9b2f24ec5c68a5920b2365a0dfc93b171a2f840df867b22ea333c0a282fd267a490a0dfc9450f7e06fc1288a6d263a47146db8360a0b31a4482c41bf8c8647240df8b7d1485365e4a08b0112762e344f68993157629645158fed1836365c49d8b8d1a8a3fb44c989ed17ca12fc2cb8fef249b0b0c7015243a6be28cc8c592daa39329fc55d8941160200f41e48c0f02ee073c1668a429b2f49542c091c896b71d7411181070c86365c558925114f62acc5ad87389b2f1d741118dab020e190c39c893b1282365c5f08b01133e27e45608ac7150a2a5492187a713c641046188393199219fc9264d979b2e494a92acaa71552261c4f08d9a9b2f24ec5f08d970cf638c463e89d51b3629f26cbc93b17c2378c4a08b01171a2dac4f68993157629fc60d8c311b2e31f2929ca8d151e27644bf8d9aa49b08d40948e8b16a23df44d14d978412365a925c09f09a1492652b8b9f14d5490e5608a85152a0e4c6714107820e14728b6c9511c1630bc8b68786a46b254480d9231868615ba914c8432035489e36e83cd0c0521761a5834910b948963478de315aa33628fad00715aa0a7a8eacbe1200e20aa8e4ce0b1055469639c8cf512761e1c29f853d171a1b7436f829f1055461e49d8941171a3fb4580829f183643b28c0c08701120d928bdd06b1d4144de4508498a2031b744154f6f9ede1e241158235035d43b62c08ad915da14fc18c876ca1cf05f436f91809f13110c2ef4d979b2e3e2284cc9450f7e24ec5c683190ada1db27f6cb8d17c21a3c8738ce29b2f170449d8be11bc625045808c1b18462e345b587850c0611a477141078eba041a68dc259230d271e5c68b6b151627944c58ee30a824c1c42fc4410ed10b7618e89c6820f088c3268dab05ba2acc508810710be490c3ac8ac715761e1c36f8c2f132627b449d8bd717c22e34803801b0e422aa46e7882b18b314f434787688e4313c4390401b8702346c00d485f94222aec5598dab0eb2217a108c2111b2d217e39c8a8f158e24ec49c8bb7059627b44c98c2f0f161e1c36f8b8d17c2401c6f1856f235a12c4277806d202a217c13c83468adf2cb4415410785ba2aec1118ab3020e36ac3268759248624ec5638577142215bc97984f10a9e316438e456f97c22a3c6f189411602306c8038b8d16d6264c4f6856f1f132f44771cad91c6e2bb22b7ca8f17c2401c5c68b6b0ade38de2a190d10ed9378e1ca868f0bbd15be547899313da1e143018e8b072a15042b742dd84460b745078ab11bc63e247718e369f1324ec3d14ee3931e27a45f08b8d22ea1bbc6c98ccf02a210fc74fc0ef191e43ac3c34de3956214043d1893b1bc638de3ac8ac09bc7263c4f48be1171a1f548ba86ef1b26333c103843f01de014464788990f6a43ac58b47b588ca437216ec10704461b4c3da82dd0f0e1d644e08967142e1ce46cdc93b12822f845c68b0122ea1bbc6c98ccf13c6306c103843f01de3a2a16ecdab05960b7266fcbe1171a3e2216ec7590e7641044a08b0113c624ec369920f02f605f43c3827d19622e345a884e705b932c64e88cfb0ec2273216ec8bf10060b6c16e8ccf1ad11ed611187b51419316677184da8f6b0b2c4f2898b0da636ac39d894116021ed2083c759020d30863cb87828f6b278c905904d202908be43f839683eb054c8ba4107844636ac28081f5249e24ec4a08be10faa2c0408389f915822ae45638d6914e6285c93792c314621e9c4f1931505b60d0c3768b0508d22d442f1867d104622541b5822f08322c32083c223249e2504580893b17ca2e345f08e43020e27b44c98ab3157629b45158a11134a306c6c490e9062a054c14a80ed15da3e9c56c41078a02088c3da924f12822c0449d8b8d03ea0cf46108c5881e3041c0784c59945229ac6588ab08f6b493c4a08b0112761f545c68be103ea36ac51f935d1ba2290c5208a4924ba306c8ba87850cf61e9c4f18d93199e0dac21f820702522c5c33284690f6a078a48bc6d312a223ec74f92848447088c28ec75d0ec2495a19dc06323a9088e3ac87610eba36a419d82230a3a05b42fc8571261a4d822b8d1c925524cf228ec7610eb21d7498685710a0214745258a0314e629ac53686750b920b2c48b873a8a3b14745684917a61a24ec6cd87d50cca0b7c6c2451da61a15c449d8941171a1f545808fed1b0a33ec6b4851d140115c652d8cfb14dd088e19d875d1b5218dc31a8e370ae217e435686b91352088a2b8c16f02ce088c2ab84e30536450a111c75d0ae24b1c3ac87610eba1ce43278611127625044a28b6b171a30fc3df8cdf17a2088c5608abb23162cb434192868c9f295c3698a588ae31d843ae857119f6280c53589d112ee29b453085c90e722504580920b209a)) (q (ReplayFast.packedGroup 6 0x192c083857d16da0b443ae86b7246e015485693192522245c58d457d8afa165c08393070c8a07cc280875d19a63b246e4d237261a39945598ab51b9229ea732c59924d22a0491c8e648afb041c983864503e615f2983c1f316da499e256925924ce3b2297bc6c92699499e2cc92a6a4531b2456551638d922ad284eca5f152a2abc5398a31200335a47334cd3933e27e45658ab9152a2a1436486ee8afb334c55c857d15292db60838b6d03e642746d490ad200144061679142a15b153c27984daa13b041c5b6863b213a41bc524509d8eba041c5b6863b0c7207cc8378a3714664c345228b91148637262e48dc911f22e343ea8dfb215a1992837c2cf1ac322b48a14d19a13a2e8a638c21704320a9a5b6cb6d03e62b2c3ae8ac71ad2441a377c4b107261dfc68c88f90d121a1c3774b6d83e61d747648b6d24a233ec5344c5789ee2fba5b6c1f30eba4b5408381f320dd15f655784b10b822b2c4fc899f150a0e4c1e4849518ae35845b6857d1112221c5f08b2b1652177c3bf820918e13b2697b8a5a99a7334c53d8ab515162a94916922f1d91334e934859919a62a0491f8d02a0df0b3c8375073956a2acc6638aa4a0df16644f58ac283e71d740f94fdd907e252274fc97f13b2281c5108a6312920ae41a0922890f72dac43d48019ba217048b38889110e22444b78a3517c22dac59587bf135e47d441b90d310012e161c982a3054202640a28b849b3704f40184d219f4e0d042e088f917c22e3441b8b2d0f121b7c8ea48018b82439c1e48603139244020f9c1070c8218cc0f987991002295c5078ab1154e2aec5608a6b0cf641bc8c5480183e6041c3cc851a8e33046c05f451b9d3e25c20f9c1f31a4207cc08386330c8218fc28d8a5f133e27e45428ab9142e2abc961924514920f24839883f110e00dc3c883e71fee0cf4805839117463f74518451b820e18fc319864103e61c6428d916314b22aa42bf8c2f0afe0f2450889ed1326200482b83911296366c5e1516383e63a7e369934893d7337c47c87a7208205dc19e8e948e332acc9178de68a374c4c74f878683e7041c0f9854f09e616d426d871900a907ce08386330c7e07cc52b8ab115762a3453e8ac114d60e4c182937883e7041c31986410c7e14040f985971b564c8428d8ac7133e27e45428ab909620f249618393175e180c33e867f11f21bbe5b593068a37146c530931b1499146e28d92511cd61e2228dd3211b560e4c377899313da28445368db7263a47d43c48fa70a361a3c93382cf187a27ac0a291631111499e933905d057248d228dc51b1b151bbe1c986ef11d62cac92f532194c6293c9888cfa83e7041c319863f03e54c6e9898cfa83e736ac9ad8a3714921eb447c8be103e628e41c98a3ea60f132498384cc87770eec52053138da629fa988c6d3151d4c2e39f8cf0a60f03b4111530594b6280425b8a4aa603298c68a8a1ca5e311f421352ef82362aa2973ca5714b629346e48a588cd705b433552e5843a03d40324f89887e3e22970c169267926f62e489bca5bb29541828a68a5b709143b4876d19da1a141828a6ea5b3296c8c58a6ea5af2a546418a30a5a70b044d052c793d247bc4ea52bb89c6259415281630aad4ad6558938b15154ac653a8a1f09624972951ca57149a46ec639518d94d2462c52a47b18f6222fa4dcd30f26b248b44dc867b2316298c8c68a66a53742c43b549a980be26a2946c5a1250f299c5cf8a52a4df1a1c647805d052249b678585dd0999041e3ac8106a4d71ccc7a351c9993e258a8d2c5c1164e23a42ef518786863fea3e3c21d0432073a324c5991555088e02888d30a91041e0838223257219243e38ab5270e2ac2771d22f0f0d308e29e87688f8f1f1c55e8ac114d62a9c92087390d0a24ec5c6829f0ed21e1c5ae853d0a7e1b4457847c78f8e16645378aab0e7216644cb89f1230e46923e3cacb0d9249143c34649820e1e6c11192b90c8e19243e38ee30aee49ac61191c9166a2ad28e4c4bf0b2e068428091c9166a2b2a8e4c59913e2265c5378a2d057a1cec3c3893b128a1b7436f8b8d1fda1efc14f91c8a4d713c42a790af09b602ac1fcc3f91e593b8e2a7871f0e41308e55e8ab1158228a49038a6a8f8f165c08382232572191c1ed87c7157a2ac45608a8d14d6308c2a08685151a263c4f487391276250449c84b116d62e346b38b59053e3d3c37f86d11dc5308e1648d3a8f8f041c11192b90f8e1d840838223257249a439c893b12822f845b58b8d1602308c4e385991fda306c4f88a5b14de416467d86dd1dc5271e5658a7326de297a3e3cab5157229a43648a8b09621ce449d89411272359c5ac87c70f120d0c4e352699522166454a526382563ce292ec27510793c465f08be51e2222fa92dcb0124c1041e3ac8106a2830bfc15e83609feb294c13a8a249d3f15fc53c41bf8116021c2d34107837e1d748a0875d037e088c08386430dea3fd474f9253a4a21e1a74fcdab24b627a44c78a7d15761ce449d8be1171a20dc9298d931d3e333a92dcdab0342495461783c90e7224ec4a08939128a2f845c68fed187e2c0483987bf1846494c8f78c1b13c6303c3c58177067a290c159806d15b20adc1668a6d106a2bb482e89a5062a495e0748d3ea4ab379c53f52538d223114921c2070ed539d673a8a1aa0cf1e9483351ef8116) (ReplayFast.packedGroup 6 0x1b2499d4123a4ea3e8a079c57d0a3603cc52f8ac114e6048c19d922919f50cee3cc81fba2ca2922091c0f31582271c0798a7314be28c417f8275152a12c4560851b0f32048c8ae8a17206e1d7441f8ac70b9220f2091ca4901e7146c079857d024607ec2b782cf22ca1d4c7d784f70b5e1484975875d067637a42f8456f946628d4079851b02463a7c0fdc57d0f3207ec8b2875d1466459451a916513d228e4258856f148127a60b682d3224115be4d7856f22c6290c39886d31fcd15be1a0830510ce25441b0918b0f1209443388fd0824703cc2be812313d225cc4e68a57149e292c50d8a5b05760c546448951203631ac8318fa7068615042b74c89813e222c4218c9d1da20a524f4c57d0a36370c09189e914d629bc5318a1d096209d417682d10ea613dc53083c9191240d24f4ce9f0247146c2cb80f30afa1bd43cc81fb1b8645743a782b70eba048c52b898f13d22a345358d211451048e0918a4b14c6298450e8a6d096209d42e486d31cc9048e09189cd149a2964500864f079200dc7d389e311fe1e2459883431d95048e8588e67096242c4091905d19f5048e13a8af3107e210c41e85c9263a048a733c97f13b229d45108a070682406c1e480371086354c1f38ed11b4934861a08d209b8728d490c8a33216228e44b789c9260e286219fc2ff04ea12c408d809f0576399c5798f77067e20fc4238be5176e237c4328dc306ce2b6412e8f14a2cf207c494516390de1724521508b82ce2c7a7d4d03114792ece544908b149d2d6e5278a5326b2292c9418a1a915f22bc5ad8ff51b912d6e29c8bb316b61a6c39785f107021a826e4d0b1130e2784533930714492ece29c8b5b0b9225c2457d08b151120069578a1a8d4322bc9b540f381e62a545608a5f0a3615f44e38ab915821e640fd8a850d4209d4524916514611a8625885c11f5107ee3cc84f70d421d52079c1fb1562295453480f322c633ea0fdc0f3253220040798bb31b922af45358a7d0d0a0c141c98f792316150c2a0895112962d544ad8f5f0bbe1cc48678337214e0bbc0fd8af09b932ecc079875d1b914596167874e976703cc5d98a6b1d3f4a3c67d4d21860a09d49094bb38a3613dc079857d17661d4c16882cf24cd2ece07992d4900303cc3e8d26915191cae9918a2881e7146c9818e9f0f3215f407982cf05a21cac52a91bb1436280498d88e714991cae98180f3239a0b44167851b1d3e42c43958ab11452283c25882752636460c53e838109ee4592395d30301e60b3c8588e9f0e56262c4f28a69144e09d473592128e57146c3cc857d0e9a4c0c07982d10a3613dc1678e9f056e1e642be92b112d6271450e8a1f13fa3e9c8b38d212522222487385430a824752079ca33148228fc28d930310023a7c3cc857d01e61a863cc84a70b7a16d407e87d1024201f403d8bb30e5a1cac35086f29003146c9818e9f0afa1e6427b80f381e648641698a37100227fa74fca4f151628e416782d11d3d4c8e53e8a0f264312c498dc2bf004d4c662ee829281e7170425888bf11f203cc51b53078682484a7d4cfa901e54ac685885c104ea4ac2841c8fb0a16303c0a29082a607146c2be92f78f321d3a958c09f051e211441f8b0101e64ac297ac2d1147119265578aa50c922a9a680cd010e5e363a934d26915154b965cf89570f7e4012965c2cf1479484e15d809f207740ec80d451ba426146c5535291896217045cf8cfb12a21b7436f888b10de1f5c26482792205484e28d833717853ebe04a82a3054a4aa4972451b8eba146a079c4b10b8220ec57e83930efe484c2ef86c11f5d025604a80f3015d39ce3998aff95fe0a8a5adce7304ea2d6c94852afa6d6300c8b75295a00229ca948d24520f229ca5adcb5b26d54a0e2bf9078a1173a44531503994aa280450d8a4b1f4229626d4d283152115f63ac857c99a729a452a8a27151640e45524c4b9896132262bca550172289a5b6c79518ad15f666981070afa2db46d490ad2115334e0f9857d16da041c669908ba1162a9a947c75d2619334e2a784f3215a334c825805508a63a5e9578e96a11715f40f98abd0eba376e6638aba96db15f45468b6d145207cc2be8a57020e376c97a8ab09bb715f45608a5703e62af44f4898f020e1a1458d895116aa222c176864514fa0e4c7af85df02aa12c47bc88c70a86422a5b6c1f30afa2b0452b8abd020e1d7455d930d0cea376c31d8b6c9bb7041c2be8a5703e62af4560875d15764c3433a8a8d13d2263c5588dab1bb619141698a7d19be0e4c48f937915ae19dc37f80ef061a122c75087889bb715f452b81f3157a2b043ae8abb261a19d45b6ca0f1bb629aa2bec1070afa36a45b6928f215a4a52947c1070afa18e45b681f3251e297c5658a95150a28c413a83c909623224797528f83e62db4083857d1b5218e431d92cb095a12c4947929125ea25cc4e68a01149a292c36490cf05720c5473290e50ce21a3434585f9246a05144218f3aa5eb18ec17652918e6209d44b989cd1402293452586c9219e0ae487287ad0d1a1a2c47d9234a51f4bdc50d464b8d92192a91cd2f507d139967d487ac8c9730ec3c4457d820e07cc5b6857d0c9619149478cd38e42015460ac75d0d6d192e083857d03e6192c5658ab9150a17041e48c1511f22e245f08aaf003642b2325c64b03e64c0a325c1f31d92))) (q (q (ReplayFast.packedGroup 6 0x4eee5628ab70cf62b327f4c3151fd14ee61be8614a5cf063c13752b791f64b9a0f5d27b03d53ac624a88d9123e3f342d38eb119454a0e95b8c4925054ede27a8bd29a87350c2d253b5a6ea295a9d9c4f50c8a1d32441c63911054ec61eb9386a75f2c7c77a817100c60eca9d6c7950e994eae3628f7914fd47e65258a5b1402296452f91f914354ea623c837d270d26564ca8964a74f1d3c2d48752a74b19c42f89236903729cc50b8a8510362aba9d1c3d50c294e860ca8618a73f31740084c339866344a9cec6711e61120e23f84830c294e6e3b6868524f5091e120823d0c2d090e12182470c2d4abe9578ab8a7332ad4509931b15014e469c88a909c3b2a043628a7e961f018470e4071a70e01c45878616a72f00c4019861aa727186c30a824b0de14e463628a8ea71b0b446ea53878c36312430a447988fa11e430a44818c2e120430d5313a62629f263fc2d118fd4df62e486648ca31944559537991e62dec4765321952a2ae45428a312642285a9b8c0191de903ce3b080f2a6c7295452b8a5b0b32297a9adc33d0f214d563958ab088974d4c2f8844b00c936a66d48a6aa6a717dc10f85f083d748dc0f58ab49e8b28a45188f45144d4d3e9888a8ca69723e44f15345932627b4415534393162794415528d8a72046c946532395822ae42e08b28a60f1cb4391824104d94c0e33d8a2a95ab2b542f248cd8c760b4c46652d5967601c45d152b780de09ba958c2d12091377e1688ddea55f2b1c5188a7315963e8450b529994d6379c536529595522b0c53f881b142131fe1a48c7ea5232af4507928f8ce612da941c24103ad403e807876ca4eb17045c2526f813e287a923c16d248d07ae5588a69141a2ae40f58ab2a4d30d2c5d14bbb89622eea914c6ab1bb14886030805f0d7947c602f816f131927a631d89e8a31f17e402a85f29dcf0c54773502f85a229127e0c8df0d8d3c563198b869d6314fc29e82568ee72e343b94ba5867a2e92746c3cb072d024e39b8761012539c67ca87869c9713dc49f4dc98eba2aea6d4d18f14d103ce07985771a8f1d74861409381262ab455f8d991f81310e29c8b6b171a46648a54b5b8c7a4672466c16d0a36067a457c51b2285067e0ec81d5047a067a440cc370f150cfe5d18a48812703cc049833f143628cc438d2bd1b7e2e8a19fc093067d209e16986450e9d0dde5b58b8d117e351c739433f81e64af46df8eb1174615dc5854123a31648843b440938126209c52e85771c95024e41380930246295c2e486a0824715dc76685770b921d7498e878a8127024c5468a57096209d441e883f04ea2a3453582ff15e5024e41381230b1616342bb80932376233452785010eb208944e6897314be0cfc52683c92716474c7d388b904ee2dac4638de70fba2b6444c8c9f083a0e141bb433f867e2cd452d433f89ee292c52f8225139a25cc13e8799107618fc338875515ba25444a5886f04ee48641688a01202a415a049c759104e048c2c5858d0aee39c4258827504fa3a34438883d10e6252c9c5929b012619c419f935710771e6431f84a718850cfe7248a60833b2bcc5344123904e06743ac833f151a295c0918ac08d431d7452c433f84fa0cfc3ac8b5a867f20ec3ac8bb30b8215dc398827d067e1a846e4483b8b821d6413e8bb3209e190413e8cd3115e47c2350c72f04fa14e49b586a1205e2544012888b178e2204277419d904e15dc41d8aa7151a263c52b84b104ea39ec437887111b225445bd853b0eb206747ff8ac09807348c50949cb98061da241dc827139620ec91449cb939609f46d486c91e290cfe5578a73133e27e419f8acaa4cf19148a649cb904e20ec4e592298eb2297a4e5c827139620ec2bb827d23e2413c3c9915d1b6947c694a8aae9f1b0bfc77ec27515e533fe1288efc93973e3441dc5770eca20ec5278a5314964d6483c483b9076272a227c44f0955272e2bb8e70907709f48588275096220f467f883f15e6299a413c0f3157e48a43ac80f314ba09d454984b1159a20f44a588270eba09f48f8482781e62a4c52e8275096220f441f88ab0616209c55b857d10761a6c04f8c9d13960a4a41dc0f31526297413a84b1107a252c55f89f513362b14185876b05ba41047d386830d023a82413c0f314ba1d6413a8abf159a0c2c54984b1117e22e441d8b01107a20fc455809f193a320c14983950a86209a914c5c91f8114ee050853b099542062599080a4270c5490947c98db61f22871d06521c5482e2cb80b89fff3a147ff51d58d1249ba840c021210102065d880809daf11b476b51cd9d0a20aa244ce8509113a8e36c8ea287b338c41ec4c299c6230a27a7c08b1e9d3c760448f1c9baf38c46eb438384fa0e0a8cfc5c92415020e13a8082876f17341db516384ea4ada89ec4b31d55115622a919e9a67129c6994f0f85823c3a3dac4330f69437623f83d6a07f10cc86e497989b244f21bdc37b12f1014e110805299ff09d429c903f1a89209e41389f5133605340aa8aed191e2ba41e5860919fe180a7f3c08701120d9a7e8c6a30be53e8e366912d0c091b2e3658ad88f1f0d0c36f878e9e2b33ec9394e9f82da450a3c0c7811c260022733c5a1023628d26d4ca6f068236a26f4c16b0be526be4d78a349b871cb470c84a881e71d6407949c7a4ba20fa2b7c16d2679146e0b391208677) (ReplayFast.packedGroup 6 0x295452f8ccf14b102be71a8a48812b00ec31387990e9a13cc3e9874f002a040427b8763064a026404a80af064e0cf462487091fcb2a64551867b153931263848c489de3446c2668e0f950a0e4c55c4c499bba183654c8a87153a183453b4325854e4bfc19286be82030404153832f00121afe252930682030a6405781010f0516ce36086270f321d3427984f722ca00ec33885b30d5e00241538099147212c451f8a43146e18362e18cb88b67005435f918904420ce43b0856b8f0e040e2c28a3a8077189c01d801902ce3cc408190e30e161d342b584f709e62c7a2b5c10321c61b0464a8c4882070ef42b58799020515ae313803b02ce17dc4f48c5d00321d341f791d907ae109637291e8820700ec0b38f310d5219c4313851b059e0adc4c68c5d00321d2438590950282040c21280ab09bd109658f91b9147a10943b080cb1c7a2e841934425a4d228d48cb8a488077189c21280170b661e64778803b185a15ac70784f88ad716cc3cc84250e16183201dc42521760de445985b30c4e17c43859095032e01ec35c85f70f260ef47788799284241c415b8297053600ec2b5876128923f9452454498b661e6451e4fe5947214e4a26456b8ad604140608fe4a177189c8719449217550862d987990c4e10949fd8ef109f137762588ddca7f70e8c1e888b321753bc62d984250c4e47c44f783a900ca17c44d580ab0e92014e2718053054516ce212862722ca1f4c3a690bb06f20f441ea85f10d7216cc27989a91de231548f486c11c3738f43c34dc7897228ea2d9c4250c4e1f4c8b290bb0e9e0de42fb85f10d721aa414b8f1507aa0df41e8874d23e213e42d986170dce1c349fd8e1b1b8e28ea70dc5551c35371e36085010ec6032c6e3833d0e1316143c845b3884a189c3e9916521760f443a684f90e9e0de42fb85f10d721aa433882970536051478a83bd056e065c62a85ad0b66041406087090ec23f9651d8585097213bc45c889f0a1e28e42978a489ba329cc2978a628e131c244b789c9147228d452189ff149228cc2a083050ed650844ab825903ba0832384ca39146a2924519944f060a37444a8895711161efc38444258c4e27a421291650e9a42eca2584f509ee3f92a25d1d907ae31540cb84809fcb189c9cb89e9084a459485d874d23e213e4914806507a60fcc62a8fe5001d31561238c54a17742ec8715269949e22ec52f44258c4e4e5c2128fe5084a01ec03e87930c4e4e5c4f491f10d7201942f883ad08920f5c78c861b032e49a4a258762884b189c9cb89e923e25044a2884250d7201942f883ad258a372ca29c07f04d9514630b84810dce003aa08d0e30dca4e1a212c627272e0294030879313d2184ca0882cf032e01fc1218097019e034421287630d3619baa08c0a52821513e182876ea89b28f451a8a4925ca28ca193c32705f53f960648fe492c3258405f460d8dc6189c2f883f10dce3efc1bc861b032e18346164c49a1c61b94313861b18921b0451e9269269149de26b92768c1b18341d184f8a89703545d18097253e02942288064a89336cc3858fbea88f30b451e5445943e020c526533381064ccc8785443947a15ec51d54418f7e5102631ca43148a28d451986c518c5510651e8a19146a3aa45194d878d0e361aa1fc4f3275950f63c982411b861d3c10b81c704d950ee00c9439827a3b0a3a2c5f10e8a1e0aa1bc6a91a7950d60a28294a867054c3428f42878f314412c809b15d90f0e1e183c715b550c66508aa3155e149454a542f896650b62928c86a8570a545748313191d40ee18a903aa85318bc3a7542787de0f5aa12c37d284711e42135421860a0d04a10886506c20d8c78e811715d95086182894c9c7f0d841b182531c7d100e1e883a3080537660328b951bb1507e54a8aa30a4a3092a0ec5c11889506e2cc8a9ea83312c42658ca10a4a2a8a1cfc3d1073d505e5f09175029a1bb45c685c31b26333c7c48285063a22fc3e584bd1fdd505631185f0a8230a8c07a80968483504c2f8807f0482504439154138be23864396941187ee3bc2a07c21f00c9443e18a825f221e0d82a06c27d26d5502e29790f6a81328cc58d8a189f871e5c7e1540783c619a2a02d3ed1525500e0b785f2a80318947df490d8026003c008890ca7ff0b2c50150df8d16437a7a7cf4f19754ff60ac8294a7f7004c9d853f98c5e1f4a9fbc6ad0e4d438e30f8614a0cb296c52a8a5f26b2360a7b4d0651ed2438a07dc0fb02254fd601b87a88cf3097433c8700a7e742a45d887010dfe435412b53f1831e47f29f7c39300514fb65418393156d4fae53089db14d14fa64c6816b00c94f9e1808aeca7cb170c49e53878c424e1a86bc27521ad4f8e8c58a4ea7c314e49b553df9496497450e53dd857a35d463552cf95262a3c54592cf15294f6e17f84e4a7b333c454453d7842e1c9a9eac9c52146270257cca5315f2292a8d1c05323454f4e55c8c131581470631e91c0a7a30b0c50c53cf8c464d4a9e2d3c514ad10e621f84390b3d4f3656385c315714f2e1e8837ea79300bc2014719947a1c6451a423b847607b2836c7a520d9118e832846320a14f1e01e81d2a78b28a41858ac0a7872ae45188b05142d4f0623c8da70be2488422553bf9596285c25b8a72a77b17a402a518da46e2e343ea93bd257e36dc58b918ca77b2b2c56389fb1571)) (q (ReplayFast.packedGroup 6 0x51560558f2ca8a31aa44ef4c5598aa47a2a27cc9f1efa0dac266544d8f0e08e43c552ad8c4e18bc1764e658c7a307a6cdc4b91cc921d60a9855f1f02136c04c838110e90ed63ca8a411b361d6451f8a3b0eae170452192ad0c7e513451c84f30abe3e043a882990769513651b8d9b147e290436985c121914ab63a684f709e64a0495683fa9b371e546cd86330d5247c42f9874f0ac60a5c3c150c98b0a23c26cdca41148a1b243ad936087f716141fd4b41973a30fc6578b4107cd26562c29043132916c631c8947075e220c86484090b6224ca678c31504fa13cc51c8d9b19e228ec4458951223d512e508944985a2290aa10c6f906cd4f9e5798a34a42f09f417f828d242e3e349c7503d94ca40f4504530184fa29a4531815309622e6e5cd9300a42f067454547118f2a1c442d6874c9ecf0b3c151406f8972143a019c6851bd5004e73e8f671e65004608d85a6801f0044009800f00de485c019492b8d060c6c3b5490d8a8223963408768811b437c57640338026003c008890d11ca00cc046878890af0a4414680eb0416215a046c6c1011924360378013001e0044495845912194ef621c84c8a28f00dc765490d8026003c0089041121a2ee48a353a3985e1b74234860aa72f1cc413b87ab1d021f5c36f86049ff313c47fc53318c4a186a977c513086e1da295dc8cb0886323c2a2820919254a7e25c85851c8e13bc1b8841aa50f0af480d5269822e34fa90bc45912554766360866ea33737848c4c87312861ce2652cca50569402613a9008a2f313dc31f8ff8a2d312ec2e788bea23b44743a8515f85a600c288ec7530c821e7a840d0810f0d095601882cf04a934065438a97154650c468050dd9d7638e68bc861a8b7b0b0c1474121a2d201f471c80fd8b6a16f407e8120a1830b4471050719ac6290276cc5851669399e9de90ac9b173d0c6c54ded89e642ba6cdc9c912de28e43b08d21146533c64e4896f146a286451c8d21013e28cc88d87611475050601882cf007605042bf8a3f028200c41678211146a046c2d088d9171a364c4cac77d1b69050601882cf0281164e08d8a4a81af0c0c9f34031998602542c986270076084406b89950afe15dc5338aaf250e294c4a8888b1c7a4f6404c8cfb0d8228f41528faf054608748cd8d270a42259400a8030932b164c04a89858ec238f24aec57b154518369778a6c8b2700ec66180d70c4e084404a895d0c1a299c51e8e4914a625b42c9895111164f6404c8bfd12c9164e04a803b154a08446c985928c1b18345d58a348c1b00ec1088cc301ae2204940860c92db064c158495d955e29cc5248a950236168446d888b178e33c47f08099077a0a941518bfd1a16257206bc09501ae28f42bf80d71986292410880d71cce084401d88d9171a36d451f8d930efb1d7c52140d795d6035a2c9c75f1551035e31380950422035c2c98e3d1101164e51e8a3b1c7a12e451a8593178e3b622c9c8db1a2d035e8388627012a00ec3be80d70d821b9437385930032004c4b284d50ec244749b04593929e26149cb8ec30326312206bc985129e035c30b86151b3643741eb82a100fa0a943b0896d09aa148206bc0190c2a185c1bc83d5132a164c4c292bb09aa1d8406b8520932b01ec0cb911d09aa4aea3bec94f0c4e1df4438d3b908f237b23bec0950d821d849a44211812a00ec31385230efa0b3c4388995130a43041088761223a00c436093488063185c30a819306fa00c288ed29f174508463be82cf007621c44ca89852182189c6618ba305620d2c0c9803112ca02ac3b18f190dc626641be866f0422270c10982a0a1831df4167803b10e226544c2862725aa0ac43728193274600c24cacaeb0ef921c604a877d059e330ca18876110e2189c04a85230efa0b3c66194310ec23ebc693803b0a421d741588193132a005ca118063242d1df63be82d319860254860477d812a148c12a877d2183292451e8a350a5228ec2bf8e490ec228ca48ac0191d851df601d8627198644743c984f5076a0cbc14c877d00124c1c22684e2876b1e4c3c186b113221abc05584e3122a00641da5075872628da12ac2550ec200ec3ad80952862377471e8141146a183608d85a111ae23645c688db111628fc4b789c9147229245ac8e55204248c45e14255a062050604a8a3c820312c454440958076189c3cc91650fa61d343a784f709e6025400b801904aa05043ad87590eae4d7c6ee8101147219c4358877d122a026430690c1077a161485d87910d82185c0cb9075090e315285dc5851fc141d645e8c3f147e27fc51b839326610506313879922ca0504656c75d17531d7c2d9ca351476016451941418076189c3cc874d09e613dc8b281410ec216ca0a0c6270f32459401d8cad00761e6431391650e9a13dc2798ddd04aa28e451f8a37015e05041c98c7705fa2ea212ac0950c4e1e648b287d300321d3c3a684f309ee00ec0a28297053605cc638821f0e4a1cb437185ad0f0616cc3b08cad1492377451c8a3f146e095451d4cad947e170c52145b38282109651a915f1491025631387990e9a13dc3e98425012a32b4313879922ca1f4c3a684f7218210961eb91d900fe109204ac6270f321f4c8b280952181050651c8a3f148628dc52480af072641d204ac6271e321e648b286150c361b040a085b3012a31263b09360864b) (q (ReplayFast.packedGroup 6 0x1d6c3ac80070c4e21d45f7875709e638f486148758eb61d64003863f0c4e19040e3887509e612e425d8a9914ee28244c18a2313ba29445328a9b152e252401b8845173a30fc62b48758f261ccc3978759000e18fc3138641038e1d4415b84b909762a6453b8a091306288c4ee8a651536054c01b88751e022a5c40b888918af455c9084bed8eb2371a4e3c1c7147d1cae2e0917c8b6729ec50f8a4d140a29848048a7c800f1e4c3ac875b000e45742d940078f261d3400384f30e9e1d6c7c687930e9a001c27984f50e9e0adc39543c7878e2b62395c7570eb61d6471e872b209e12e4528472ba09e2804526803721861e1c36091e6804f25245f68ea8800f4c043ac87930eb6071c003915d199a2862003c1c70eb61e4c3a782b718ae1d646ee9301004e1d5c328800714f6287c53a8a610b86271a003c1c70eb61e4c3a782b718ae1d646ee9301004e1cac4c589e5144e2a2c7358a691aee09d404f82ff242e3ddc3dc883f070a256c5db800710791cae0e3875b0f261d3c15b8c570eb2377498080270e56280c4fe90e105fe41ea395c7930e9e0adc98081c70eae315c32885c30eb61d646ee80271f2e1cac5108fdda4ba3f72395c1c70eb61e4c3a782b718ae1d646ee9301004e3e5c1a080370eae19442e1931b208e1cac8f394138d821e428f3c6170c2a05dc1de84ef23ce22f2395c72b20ba23c2013ca1b149e2954500802714994c0662b87930e9a13e43a782cf243f02541da4c578f261d3c3ad802d18ae3e361678fa898af1e4c016874f0eae1d6c3ac81c718ae00b48ae945c98af0adc62b86e71f1a413c71e8a1b149e294ca178a509f1b28745018a4b04ea4c02373c6e70b8602e452c49c7938e3e32870ca0104ea27f283dca0721c227f27cbca1d2636298a70cca6506822942388ca1124be281204bc09700e91b9e7cb8a268b5b280c98d8a6087ef161454d41c78c661e4c3a685ad07ee18cc35485f30f261d3c0e382408b5b0fdc31986a90be6085c2f8879309e6521c3a781c702e24c1c00c921e87ef1aa431987930eae1cb439283f70dce093412587590be217cc1c081450eb6521c3a7874d056e504c27985ad1bba1e0c17e82b524322864146883f108e20f45bd907b24f90fde35487930c663864392872d0eae17c4a43874d0de60fdca0984f30b5a1c42120d413048217ca665cfa11436332c3b08a2299973e848838343138a19cc25b891f0faa2c744fd841515b2208c66581510292078a79bc4651e6e078a665c5c30ce612dc6658920a28b0c148a252298c6a48a2786cf0d056152765c6889f0eda143c17e80c105f5526e508867b141952662e688bf02661822a15c05d1f1650aaa4bca13140233f45085495950229fc99691069843157c6104e399c721852428c2f710a2144aa49cffb0b3d411e2c29046a91b0ef4a465491807a4286169816d2802076410d816d2141422e00c908aa91f0e9c032548d8d823aeaa45c7e9017d50f68b28a448e231e4c319874f0e9a1aa42f885f30eb61e0c6e0943d07661c441bc81bb266109061209489842e09b2a43d4510d521e4c319874d23e2500ca09824104d94be697c8742a90b1d5c98854038f2e158c9838783094a0022052c0a500e9487635a94029987317c9834bb587da4872388c6270d5217cc2f887930056025466182d523aa064c9d7817106f2087410b90e30f061c4439648af859e22ba255c2c504be0c141a08bb50df911de20183d1095611dc75d4eb58d363ad2a41c6391bb1214644d8850a903136c6d3852099ab335415a547f89e62ce2a3ec7a5106234fa696cd2d1abd4dc627a914886f71d4c3a8863f0f3d028e05180be84771c8c39284a106f608ec33751d58902186c76192c526e1269e7c5805d052a0c4c7cd45dd98f624ec5f28b6b013e0b0c34485dd0052269c39991d48bbb027c161805d0bba0a540778f9aa8f7042415a45d38ba61da2a3cc63105a21d3c3a9947789ee1e7a046c86712a24144596808c8717327c1c58aec99270c5464950c984be06ba009c25f197619c400946ef8c5e190431d86ef0eae13cc0798a371b5628e451d8a41261a4322377c62f0c7613cc07985970c821d945d1833d0eae4c343c88585261a260c4ee8a87153e29dc54d86ef153151d65408a8514f6166453e4d01953e340454c54738966321aa38ca2314ca321c54b546f892a0042a36c4f323ba137c7db80a7814e01d274fc2cf0a363a7aa35d19120c1449e259911b0992231c04e9126a8d31b7c1a28788a50714a42e98dea8b971d7489a866e83c3172c0f0426f84de01ec94151c1875e47021ffc3d107420ffa8eed17323b9519e2f985f102de0ec403254658156158426f54638c4a4672a30ce311315335e88d852f19ad1bae0c4814280f31ba4375800e80ef1b14564407580ea01e403b800ea8bf24ec5c6876923511a7e37180630d3e1c9c223875f0cde270c43e51d581de4752909c18f0c5621f273fca930a5e2a826d6c6e70dca003a41cc3d31c5504e621d8cba800f10fc17882ef01c604e473f80070f5631cc3e581dd107133366ee935f1b5a27244b78a3f147228d451992130576027c17f8a49051e1d5c41f8ccd1485517671e8db4a2b72a7c5168aab159615e408d852922b5516e26d84df075651660558064a8af13c47de51619276227c8b040ad802e02b2417c82f1e59) (ReplayFast.packedGroup 6 0x143c28680df06da2b9a42cc57f0a72452c5b5888b11b225443c5944d1df221643b64c27984e0a325e5d01b062a381a5d9c11100e126ae0a2884086f713d41bd49898bfa03cc4c484f503ad26260d089890da6512a4c4c0d50c821d4a3eccf85154d145e21184f3001a03521f8c76114ad0d3608c85a483af02b4989875924a24b0c6d586d30dba1b7c0eb83f120b9075e056931307921b7c36e86d30eb249449618dab0342075c536829f14860d345f58608869b15fc47d8dcf06990fc61e481a103ae382c6c4834d932627b42bf906716aa20dc9a241d792a223ec3048bc31486512c6b841c3992a2aa206ac42301aa13cc3ac86b7215a0154056875305a24cba06ac0ad0eb236f2056c4230eb218bc05684f301aa457c3cf87d2831b3f6c2f340d5884602b427a803d0c5e035448a818d0c2e1b04624418d8c5e0b445d940d5815a108c0bb818f09e613d43ac80d502eb049452480af12de27245218a3d143228fc51b8a35264a170c36d86d902362b7418a895112aa255c5e388df0f7e3eac77c85a106ce43ac3eb853f191e1eac0aa81f904ee1f62092ca19057628d2089c1d703aa2454135817481ab13cc99d40ad815a1b04211862f0e9a441416890f30eb20354524879f0dca379408985230ec204949b5411389be3db4a4040d5815a108c317874d220a0b448798ded215a153c3cc8f6d07e214843b0857718c502b6211910505a21d64879862f0e9a02b40c681c3001e185c30a818903820f4403a80d50226153c2c6948082271d343ac8a490f3e044c1f687270ce21d84a048125a882255a089c07501aa136c4d581250ec2145c1a6811283870f4c30c81c3080e127424f879e815b02b40c6c18d21fd02b6211862f0e9a4414168875921e62f2c524879f056e185c30a81c1131201f41eb92c50159262600783d51b961d8433889892432138404c933314312f2e6f690ad0a9e3db482585211796120c2c693b0976721046878c608847108c079862f0ec21d645d9803d18f20b440c7884118c22454687c21702e931e650c8a491472486451a82bb013e38d49994bb38eb2108c63c80f30ec22ecc669c4f722312ece669909d137225444a589710b862ecc44584b110de4f7c7fa916f0afe39d263cc42301e61d843ac8c7928f248dc5248ee1243234dc9b0809f1eae0aec9994c798eb248dc21180f30ec231e469b8da91a1e3b865318a4f272233ea6d4ca691eb233ec52a4d0f813e36a41c98d0e9b53298415d94449a6f28747c98cfb1435343e04f84b118ee170c5758a4298f348dc55c93cd152a0d445188e0f18f116a656e8315057634da211cf4b1a1e0b4c07990f30c5e1f4c8af87610eb216a427b85af007a3b8403a84231f5e1482211c4231b513d2e16980f321e618bc3e9915f0ec21d6400b8d0f0b5213dc2d78faf0a4211e41eb93929a1f03cc5fe80f322be343a780c4f700793aae310921c9d53441c4b84e6185a244126d4cda92772508a6d4c47d0de24bc403d93a8866703fc10e829d0665360697690389afb0ae456f83152866254267fc63b23fd33ae6509192999b293c5268a01263629523c9ca950f262a12640cda914e5315e515910714592bde7c8853115ee1f9a4ddc68d062e423a43ac875057e3d2a43aca1d058a27f23c9ca31142e4c6c55c47358e9a43e43a8469d99022a522d9ca63143a26ec53243b595362a9c7558a28838f29cc53193e114cd069620a91b6800f1d6c43a8759000e189c32081c70f2616cc39a8a4b14aa28045288a570b8206946778037079225cc4e6858507f63ae482b8a590d822054443869d1cfa33fc1f441a58f260ed40d28a4f000e189c52b81c714aa170443a875917de13cc3ab8e3d0c9e3ae239ac5b3034a21d43ac80070c4e071c39a8a8b150e2a342e0948523611cd62d988750eb2001c3138641038e315c39a8a9914122a6c532900914451cd62d98c5710ea001c3138641038e33344c78ab1141e29ac9ba8a29006e054c422884904ea2e7439a92111cfa171c793825319d533360e380070c82189c43a85b318ae0f243c98585209e13cc3ab87511b563ae41fd925120ba512c8048a6c98af1e4c1da88750eb2001c3138641038e0b3c5f784f30eae2cec71e8dab02ee450c09e8cc5054a0bf404c89c7141e29ac5538037058a35f408d948b10cd271e1e48d8118e516ce1da81a510ea1d64003863f0c4e19040e3879314fa29d42d98bef09e61d5c71e92548e57161450443b5800e189c520872b10ea1d64003863f0c4e071c3ab8dab146e0ed452194430da63ae2395c75b000e189c52089c70b82486443a8759000e18fc51b8a3b0792161449e41a5800e18fc0d2875914ee189c3ad932d0eae4c4c38441a5897e06943958c570eb2333451d4c57897e0694395875b10ea1d64003863f0c4e333451a921f1c7a315a666c4bf10ea001c3138641038e0b3c61e87571b562e1419790bc98af315c55385c107920fec7304c57897e149457d88ab176e33a4951472b838e1d64003863f0c4e35dc95a88bd0eae496a0d2c8750eb2001c32081c7034a2a64504931b144506963ad80070c4e21d431f8641038e16149aa84bf18e622e45f281a5144e295453482750576485a0d2cc73117a2c0461f88b917c20f241c985c10e56303c1f38b29034a438243ac75910ea37724a4ca9b09662a3243ac79317da))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x40e604f8cea9a8f0d5c88f4b4d94ae11cc079903888e707cc6a38df708e6164e31c8c1e88e707cc23984f31672296c5258a570b2628046a38df7149a0f248338b4d231e40e25a6c381028a00dc5a686fca0cf11cc0f98a5709e62ce452d90ad20733b645284d4794ae07cc23984f31672296c6a386c90f2a297c52585931402097c52c91f91a5216c495b89209a8f11cc0f984f30e9a399c5288a5716723b6452d4b398c662ce2239d29308e62934529800714be292c08d8a571ae215fc6a38a509fc73f346df44738b2607cc27a8883075e18e40178409080a11cc764871b183d3b262278c1e8b2728cc0f990c1239613cc529857f14ae29346f38a590eae297c3ae8a510b2635c26dfc2bb15ba47b424991529ae314a46a5c5791a96469a478c5c117c220dc2c88be117ca401c86c8ae683e707cc51946c391f63a0460741f38d86001c52f8a5711e229544b989cd149607cc27984f514a6293401e857f0792325461786df1a4a2f1c47d8fab181e05dc7408b3b1402286c32082d1210534964a8829f18c715fc83341f38d86001c52b90390f323b243618a5711e240e43cc8a530afe001c5258a5f14aa47d40f98a510972318c167837b149a2f0c6b891e683e71b0c52b88f120721e64529800714be34941678c2d03e64af46df82ae9a4b292c52a91f5034225cc4e68a1b19de4da46c682b90d1e44744218fe31a4a0a5288ec57f22d940e60038a4b14be29544b989cd17de45743a68a1b19de21d4500863f1b1a47d4526868f0cf6142c52c8951203631ac7d3834315b22bb429a875d14a13b265008d6385a24472631c1a114be294c2948a4b14aa273450d8cef26d24dac6c682b9184e25444a5868f0e6609dc4218fe310da318c14a46c394ae3b2452f939314ae3b2452f8d6314a623c43ca84f30ea21d5c52d8a5723e61b0a6b1ca571ac6296a478ca4f01e6294425988f114a614942bd8a4b0236321c2d08a1b11b6222c21c909c91e328cc0798a5714a2293c52a903911e2293281cc4f72072001c3cc8a5f17de41ee297936b20f6286a81cc4f714b63b243648a5f25622db43ab90388d8729643619039059e28ca478c5850b82340c478852f0d92495452f53938eb2294228fd1a7149911d631c896884e709cc03e84750a3d4a8e2bd909ca51b053478888f6a3e70b445194fdf9f120e546ae4df188da08b43d24c99a16e177a452c68902a23d7a21cc4bf096625cc4e6800714be050421c8a4d118e4a8c29284b311722f1c5c6889f1b9e1db43b4850f041647ca21cc5970966001c52f83db14a614a437a8973139a10e44558b6b111621b446c89511b9e14342cf876d0ed210dc22d820b193110e60038a5f0966294c29484c907b61bd44528fdf1296255443688df0a1a167c21c836d08b60e646f884989fbf297c2598a530a52132488d83db04fa25cc4e6876d0ed2082c075844100a246bc43f8399000a4a347ef8c62914b001c52f84b314a614a425f8973139a395452588a5165a408464787f126ea227c46c928ca6eb12cc699c0c50a1d2296527852f09661bd44a8894b12aa222c5e3886d11be446c264838107260e5452685850a1e143406f8d3314a6167c062845b093222943fb4d339a660ef427753558a864cce04e8c6c90bf1cf449d8b8d0a82217c69b5313965a2434647923121d61e228bdd17b1e0b3fb47825301a5e220aa79ec6890622055479e52f18da24bb61a18788a5d333b43b452b58066296a788c72f0e663c4292ac00714b5487e79385e10bbe05341c5521796ee519a2abc5f328ce05bc05584df0ad2155c3b150bf963642fc79f52158132446a8ffc0c9012d479e2e089c692c325842654f498dfa51bc5054c638042318a71fc2c51c7d3b5e7a48ed682471d940914af7813a2bda887c4bf283126e63b289b89e0f008478343fb8b920fea7e1c01927f507ae3b281ea99ff0ae48874c938e6e04ea06dc01919fd036615d8c928153157c7e14075815201d2067c0cf00e90326064807481a7034c03a4017802e036200ac01501b546465659191142d46de50b87f91509464e5658a1714e6464637e8a84a2fb374453250ffa322447a738c52d099517ae3ae86a30d3619c42f590ff1bee3a7c31d8e7115222a3476c8a869ce339c45118a65062a2b7415d8c8999122542738c58528d6027c738516f8ed215e46a64df7a1fe1d7434d8df709e643048ab4df7a1fe452c3ae86a30d3619c474f916f157a2a7c5408aab1bc237dc6f5516f9c7a45bc7cb85291bd6255446f859f092a2cd453e4d5f8af212546af85a50a523dda8b7ca9722b73b645534f979f2e2a7a8abc103264d452e31d9370a1ff1a6c3ae875f0bd642742c290f994460bb4528509d8f0e4d5c974508f8ebe294283dc951111644ca823c75d1c793e5e5c48a9a9f1b29942598a629eef2abc08d8a729e97456c5374e358c724dc22b0c56128d932d60b381428bd71d7c352869b1c6a17ac65a90fc9d3f2b2c5608ed9154532d674f8cb49df32a7c5048a5114ca12ac53b4e35859e32d69af8cb49c0f48545464cb5996a1e22091d3592316048c531426f890209ba068c0d100e9379605282a29b7b21d49b48e1097f712c45fd873c9b5312c45ac4d5b862a24ec5f287a5257534de2588d5b0e791ba600786e9011d1eee3dd87409a1f1cbc3b484c10bbd31e62598a9098c7) (ReplayFast.packedGroup 6 0x28040f986e70c42292c239859715ae29343bcd46f22da2372137c1f30dce18843bc80071466472c0c793f105a200f413747799496084c50d847314be1de4529811b281a255446f8b498afe16823bcc1f309e6398451946e78dce28cc16886e703e6349c51946e78ef2294437389570eb22e62373c77914a2084c6778a0114aa286c52582bb10922d2452f8b9926d2254414a80991bda30cc27a84e107021d743734c3392e627346984779842633bc5008a1b14aa292c15d81f312e627343bc81771866207c42487bf1692432452f8b9926d243644a8894b051a1ccc67c8e891a63142c5264cf990da296c1098a1b14960aec23981f30bfa25cc4e6879915f2294c12982590af614340d28d649867084c5008a1b186629523bcc21314361de4619c8f512ae2e640038a5b116e1d5c52c4b998426286c239940d14bd1de61098a1b14960aec23981f31692297c3bc936914b6189c43e8a590cf61dc47d8895096931efc40f82131436292c15d81f3000e296c12f86fd149a18b427a93ad15f20c4c67c4ad78c4213d41d7840508120f4c76447799afa297a3bbc5f328ce05bc0b385608edf097c3b78817173a2e34434876925e22f448558f5125f51dbe01b8caf02ee35cc6b74213842628ca350cfc112a9084e23981f3059e00c44a78a5b0d420e045a484d7015643cc5f78e8714aa412c3bb8cc505fa1de452f8ced15ae1dbc2e1895314b2359c9548339260a43f410991d88eef07cc16786a11692135c7438bef129e00c48798a01185a0e0452d8473028a1ddc10f805514a22e640f9894f149a296c23987951496297c37e8817171a4ba23bbc6a11692135c0f982cf0eed2e665268a53092a15ec6198f32969307cc167894f007a1a84018847305460a9410e8b4909e62e6431791e3227231825ccca4d14b6294c24a8145070228047998891187e207c46e8f4914952d2616782a5054608743bbd0f31d0e21ac0b946a18d4213cc5d58a528d4307cc1678e8717de136c3bb8a5f08e600c4676876912a220644a78a4d21e6280401b8a5b167605dc52582c5195d11ce3508473149e13cc5198b4917de1e5452f81f3185a188452a911914b61a147308a011496148c4b989cd09b60e045b88a590eba294429a8533219e419c5cc8afd05fa4b042f34b4983e611cc52786a109e628cc7308a011a6207cc2398a4f0d4213cc5198e612232296c3ca8b490eae3602698c473149e1a845198a5f03e613cc88c8a1b1496296c4b989cd034235f452a92f11a6229443ae8a590d8a47e2698c5230a6a14cc4be86c10d9e35bc56c819315da07dca364ad5a2da2932350ca3308e6293c3508a5b03e6292c529800714be14f429f82111436148c4b989cd15d6280456a84e309b6026427a8a4d023631443f387e9171a219c46d8fe295ab07cc3508a5b0c4e11cc52785230422294c0038a5f0a522944575875d07021b9c49991d503262b541d484d71a62034404b4d3187520ec4499862715d61ae44c680650482085c3a48dcb282249941574ad583e611cc52786a114b6189c525852314a6001c52f893304222bac8ea8193149a286c50082b926d2137c04c811b1f6e314405387e7131a2f94a1a46e794b2297c9b48a550dce0c94677867b15a91a863508a5f14a61d5c6638a588d43294c2948a51198e1a8267cca5302361bd427a81f30c5a1d343cf894f12e6068412f802f0afe28cc1678a1b1a62351c24385a50e0a1d6446d86c114a22f1c25c8cf89a8f07cc4a782cf09ea18b43a6879f08120ebc3ab93169a63097c08d89271252237c3df85a5126e24bc1889186968f04f40b84473897e11cc2cb852527264d6243dcd3111e911ce0f98a531a8e21ec31684f708e521ee0f98a531a8e025443d862f27f21e54a488a5f0a5e29443ae80d490f7293425f91bb149607cc5298d47012a296c500825f10f618848458037058a45b44588b47099a02648f986fd036a05140bb8b1f1c2e17da8f9c1f3012a296c500862122da254c43482c5006e097c4b989cd103a206459889211e660f9c2458491077a3aec86e86c1059e4594151879505fa12dc52f836123db1a349184b4783e6351c529809514b6292c5008621058a25cc4e683810bee17c40a286710dfa28cc40c9165174624843ca833d260a297c5a386d1011a2b628b6c2c5006e2e745a08ed10df921ee43d8a4aa0cf254c14f930090f729541c981f314a6351c04a8a5b1402097c25f91bb006e0b1451982cf167605dc0c981b512ca21ec40b4b9984be2e640c686d102a220aa6a3c4bf03e6286c6a386210c5e18b48dd8ccc9a8f294c5258d4720ce454e52f9083800e296c3ab875914b2410c528506794360aec01e8a4d096225cc4e6852f0a8615045288a3320ce254480d8add210648c43e78c8f0b122d6486789110f0e22ac8758c9d07261a52841c92b0d41419e50d81f310862d344d580d89a8f292c0f984f7275a297c2a08a1b12e6273451982bb00564ac43cc8a5b169a254480d9063219e48c25a6ca1b1116210c64e80d9070205142fb8cee88e730b451944398f3200b20f9c1f3169a296a0f9ca33149611cc0798a51149e07cc003863314be14bc21c8a530f3245948a78a1a887311cc0798a51149e001c52f852f1496419c2bd843916d6222c46c89510f16351c2d0506788e6293c2cb80f314a2001c52f8a4b1436)) (q (ReplayFast.packedGroup 6 0x31aa6f2c6831bce3a2c4f14ad7821633bc6068ccd17e22b5c8cf8ab29b03129c7e94d398a6a3822677c10b1c2d1cfe25c90da882720048b280ae82171d9408580ae8427296433d8a5482171d94085937b1da2526c3b8821327761d0c4a08b9d0826094c1a18789046e3d02209c743128230fc2098ccd0e7e2fc418c8d40999b1a3c3408ab28e7f1d0c4a18bdd128230fc22184131d8e2fc22b9c0ed189d104e1e28b930ae5084e3b28ed10ee2526c9bd873f021626b43388d730c4e200418a8ccd04260d0482782750f322b5439289ab04a212c488691cf0826219c0a9886f0caa2aca666c9ad0c4e1cfc30a83bd1ae620049bd87650ec23f942c284af15f22b544d5809f0a5e2eea41cc62b031e186239fc7650d823b2433d878912fa3f943b0931c882726aca4d83db2636104c66687611aee1e1a085c9ad11ba042c192c6e51071042e46e8ed1135a18a408583d10c2a1b04192873f1937325457c473f805e45e2192c765135a0f44314861527761b04768877112fa1cf47f287610649042e4d688dd0c52042c39f8dad2742003a39fced1005e1d943b889ad0c52326c4008d391b024eec67787c31ff20e044d584b1013e1cfc2664cef8eca3b443b8949b18f624ec5f28cef0cf6268452c4cef95f215fc6774d81935a45e46c082129a7326b431487650ec218547f28ca58d8225f264dc9ad0c52342c3b28ed10ee235cc9dd873d12762dac19280d30ec23f9404b8075242a26aa192c7651da21dc4a4d893b171a4c3c2218767128a1efc9bd8765064a39241a0858921320d841298bf0845f034c17d410b877a23743b28ed10ee2526c0858af9194a4eec39e893912862f5c5db88df00022d345fd8dcf09de326c717872f09761a4434787bd00a208bc5834ca595f226b43b28d7310023794008937b169a20ee25787611fc912be25c85291a7213ba085ced1005e26b43388765094e12bc65293bb107613dc3cc8ad5001e405c0859209077132962bb83bd0eca3b443b8873d12722edc3c584ef067a12e415a8fe5032a163400744af935a129c768802f077a1d943b886290ce212bc9dd8ca50e4e094439e937b128a1efc7a489ab09e23ec419e8d91055e0ad416c819500ea31c41364fb197720d947f281150a9e16da7a4c73d128a1efc2588bfb26aa162442f8bf106860d941b080b10ece31b2652c6c10c263292257c4a709ee1e6456a9017095e16d2768ced10d821e2419e8c909da32e9c4d64ec98f121e1c6bb87611cd53aae18590d69c2f2ac433d8aba9bcb165c6c0cb4d1c924dea6b9c2cf0061351e5b591269a63195c2864cf9a09e0042677c73d17ae2be464dcab30d021a0c4f2898b1b9e323c4f28ab321d63252209d49b0eca1dc42588ab30d021a0c4f2898b061609d481b90f7107e210c2a18aed16b2402c2094c339b5a1c9a57ccaf915492fc65cc8ab30d224d125ccc6830cf64d0a5a6c57f245e2be633d8aa895af19ec34889ed1e0a2aea4d5ca8f0cf62a2a46eca7f0cf629ea3b8c77129360b149bd4801a606289a3b8ca17058a29ca3b7c629093e1c8a38dc95117ae1cf43c58aa10af62ab2247c9411602306c4a287bf22f624ea23bc5330ed111ce1c9872f160e31f40aa814d1e16323c221924a878f1894083426f8e722e3c16e41f38dba2cf205ac5db21890046008908314be11cc137821319da1da44a881f31466123c3168a4f016a13dc9588c2d169a292a05ac0112106297c239826f042633b43b4895511be254452780b514a500ae3ca802a84df123c51982130022293c23981f304de11dc3ca8a53078e292c50d871b1936294238dc75904dd11de137848f03e618b4525875908ee2942373cc4311b109be52f848f03e618b40088a4f08e627343738a53188615fc13746e794be123c51981f30c5a0044527847309ee392c61682b714364da49b58a4b013e2544807888b10861ccc2678ed101b1123e526821314b60044527847303e6123c529857f1a26236c4458bc711da3f841c983bd14aa223475d448f8022293c52691bb1466084c52d847303e625cc4e6848f0f2a433c5258a5f1b1e29543108aeb140245b416288b112a61dbc46391ed0ed1123e8a98011149e29348dd8a330426296c23981f31b1e29543108ddf22ca292c5a6895126d511de5198011149e11cc0f991650056286c64d8a52878f188475582cf233a520c28d802f00c20cc423b8de484df23647b28bc3289a168408d8b808427292c13781f32232084a137c26f09ee084c525426f800e297c0088a4f08e607cc01e826f012a286c8dd8c83116a21241e38ccd149603644d58a32878f07cc1378095143611cc0088a4f1906222c4a888b51092001c52f8a4b26d203643b88145273909be00884f88427294c0038a5f0022293c23981f302822002008c47303e625cc4e682131436292c15d826f140223740038a5f26d22b54529811b281a25444aa89570fd2237c3df8af904a60f1c27a8010878f292c1378a010426286c15d81f311ba2b54529800714be4da4239940d12ae1efc57c825312aa237c4a887e9023600bc3738973139a1c6c008ca4d00223f3424783c68e372fc41d78d590e36405a56ac4f3223123760f986e711ba294c56a83af12664f3c8b94ad584de28045258a5b03e61b9c31088dd14a650fc1098a1b14be11cc6358ad512a5237652d826f005e) (ReplayFast.packedGroup 6 0x1da414f85350a664d121eecac312a2254c5aa8bc71ace32ec1ee85df13da264c72243dd94fe0f747004bc98c5a4c325bac4f300aa1d4a4f5c2cf13d52d9e53592b1141e4eb45b6863914522ac43ab8abd261a3e8455d4b4d8c4217c24fdc6c513f52b3e1a18f1a922f1e948758ace8e932b0c55a85c3122e1d24565491789e629bc2af87950ea21d6c16884db0022284c1c08b668e932b0c55a85c309e629bc15d80af199e25445aa88430bbe0e042708099052a054c50982d11cc2245c55e4745882e327a318c011205e0bb22f6c631177915a61218eeb0e4d0f9e77a85f70be204f43858d6e845308a414dc99d065e15a2114c229172a02ac1989002845308a41f384db0bf217c40a2816d05360a7450187450f0629c451a85ed14c2426c31a87a08bdb30043fc43e7845202ac3ad8a4b12ee27441c083b1075e0ea4004806514c201d43ac878302de4874150812714ca0adc3a38a71146a1d0c1668941140630fc01b8f3307ce2e4c1e08d7b177108a63ad897709be138c1c083b1075e002453082a30eae1e0c15382b70e9205140b685ed14e2280c3a18941173a30fc01b8f330ff238cc1f3817704520ef430d8a6b21863dc40bd91c88ad326740b78569054d2c261d485f88ad326740b78569172a13642fc4af98af23672269c52909a52b5e4ff8a37222e28d24d6ca9f227a28b20e9c16b03a526ae56590ef158d1b3629a87ca8d971b34365449b9146126a4c4c685231524065378a1320122af247fd2c50bed238e83a8a3e83234754471807f00f606449d8938706f23bd2471cecf23a923762978a3a911f17246cd4873a7f2422c71c483b872619ec4768b75136d20168b28a429003027c54346c3895a004492c92a70d0a1b0c94d477196aa3262361c011095a0bb44fe89570f7e07c49b4834104be21d41b0422b8c5e2ef20f8c2ed1439044e6b982d1031e044a0e1cd99142105d69288ee2806328fc52180af006205d416a81c3147a05046cc8a40838727fc0178a3515aa29042e189c90da647d467d81c311f22f843ea91750cc64df46f39041029208c479b41c38da6278c42583bd22f228da0bac031056e28d44b789c9148628fc37a80af034219041698a1902ea51fc51e4175862a170c08d8d9715ba25444a9895716aa210c7a189090f7e177c0a68e1f1a7e0d9c418883304562084574921f06da329ca034031947e02bc0e18641006207c4056c79909e61d52018c0af147e070c320876515aa00c44a780ad007a38f4089817702ea1e1a0e1ca3513fe36340e180311431070e0e18a351b1a28645208a3714860f2466f934a8827366452141c38c7e2f22085c761002102be9bd876504264eec4d6841313561b0c3cc8af90236070c46e8cef09ea18fc0858dab181a333470480af239630b4a4d8771100220142438de70b4a27b455988db11b2238c0a9884311f62e343df922721b236fa402c76504264eec4d681c311ba104c4d586c30f322be49bd80af239618fc27a8c2d209e0044400802f1c12101c1de883a8d871d9410993bb135a070c46e84f517b5104e9bd876504264eec08584bf01e63f94259852f1b5626b42c284130f322be481c811b1002168405788d9059e0dda209d37b0eca084c9dd810b097e03cc7f281c311ba26b431f8671039a40e420941cd8c7e129c27b872d0eaa0734090448f86ce09443944213891e2504580893b19de042c6d586c32936084c9138ad684271d94247893b171a4dec18c876d0a6a3f9440283410ec2084a361d37b05921b0a402c48f26f633bc82091c521311b0e0d08cef26f6123c57a89450f7e2504580810b1b5633344d686f5244e2fc4025803f0632045ca3e448f95a24dea20ec27702b1070e3b2848f07b6042c0e193bb19de36ac6068ccd0e720f2449d894112723e9c61f8b01176e47bca4c857324c2278c7008ad9112a327c20e8387100915ce30482370c05123e085876503864eec9bd8cef1b5630344d686f50e720f2425d893b12822e3461f8b0123de1eb4304925103e61a447408f0506321db4164848e895f045c2b94451a0261db20ebc061094a1144796405580aa42b20e1c765015e33bc9bd876503862be40eb8fe5023635c20ebc1c315f215fc67783c9181a379c4f68ab30d22325461786df1312318ca4d8d5327ea1b0a0e1c1c310020b3c67783c926f6042c6d58ccd135a1d943cc915d17de526c3b884f3006e26ac0798ddd187a3f940a28af703ae160c5f8817d1611075e297810b1b5633bc6068d032716271c55989e5117205ec3418d46838721cc67783c907b64dec3b2888f0cf623fc57c81c3169a075c2578fe491ff21cc4d688f18f324572447c873135a23c48ae487399de26b437a876529361dc4439817d02f6223c55989e512020f244f188ff16623e9c8a349018216494464a48f1821626b43cc92511935223e01b937b19de0f240858dab181a33344d686710cf61a440a989ed0a1623c440b888911f206dc1f487ad04a2121c36087290f32447457c487390e6042c3b28771293633bc1e48dab0c12240440f827d27aa23fc59888f9171a4dec66689ad0dea00dc4479211036a117c55982531732451c29f8c6a9c1326b43cc8b4c90e7042c3b28771293633bc1e48dab0c12240440f827d27aa23fc43988f917ca2e349bd8315181a33344e38fab0e660a341478fb901da))) (q (q (ReplayFast.packedGroup 6 0x16143af8db4994f0fdc31688e7189331242b543f782060fdc6408e490022326e3c38c898ebe004a1fbc0f307ee42ca477c68f11de378a1fbc10301e635dc1fb858512d3166455144759aee0fdc2c2941b15450ee671e85188207040c43a84750c7225a40098c9b0ec232241dc8a2d1446410c5154c8995462b2c8218ac687730ee46448a65208629b2644cc89151e410c5434c89862a322418a937f223e2a7264dc013269a00424b4c75d02061d7c00881f105da0164511410388ea18e447389690026040c3b08dd30021040e23a863911ce040c4b484750c72239c4df49698c7211d465688e7a2ca51dc61647759c7a392223ac75b0eea004423a904e8eeb18e43ad8757243a520c1988969198a17cc9af877511ce326a4b4c63912d20e8c2f886390eb61d5c00980110eea45946e949698eb618e490e875702ce520c19880a51ece25a49a84c9b9d52291264cce3d1a2d31e61de840498ef1ae4a334c018ad22f8e13680630b952f2677991d4973702647b3455d894a15725b3cbe316652d2e3af80108abb157479643f989ee157c3c18f8109b603fc1fc49a59152125a480c12111ce18e4316801112020adc9a384f7134a2d9a480ca9f156a28b463c8900934b4dbc7c68a69140628742e0815304ea2e6a1dcc97d153d075e03f807b0b29048625387990c7e13dc017917908120de40eb89a507722b5409049a589ee2ce2402c2d31c411d263cf88828c6307a4493457580fe4b121ccc87707310f767f085751171083627a91f683d30b1401b811b092a2f7459888df017e3ccca37810b81323342046c6150c2e0ef40bb808c81ab027c65c408d87d22d2c657401380262914009806f15961d643b883dd011a50fc7bf8f570eb633a4008408d87ba004c0378acb1eae1d643b8808d0eb6459400887951f5a3dfa046cf93002601bc56587590ee24e4425983dd0b0a0234a168f7e811b1e543a782d10eb612b2037c06f2722004c0468f93013e27c44cb8f571a420c5452d876121fe1dc2046c013148a0f7498686c10c2a004c986886b00de49fc0468765246e03545618f590b860f7461682cf27220ef445d8aab09ee387401e83d7072601fc9738965013231da06ac01315863d642e183dd059e4e4498686c1003218541e8822b24fe38744b28099197102361ee82cf00de1d9498686c11d7644840b783bd011a0de49d285f1244244c47b382fd06721dac3b089510ee22f1c700408d87ba1d9461691650f3e13dc98686c11d760f5c5d1833d24f21d845dc877080df3d5c009806f1f260f740468c2d148902360378f930eca004c1ee84f30f3e50f2037c76500260f7413e806f09e63d2c3cf87610c621d3a037c01307ba1d4c817801307ba4c343a986310ec21dc416d87650e9a1e7c18a827d15861b6436d89f10d820b543a48ebb077a12e42c28e0111722e3444f91b315b9004e3628c01158e4c341ee8013155201bc9c8810b011a284487984f729223d6406a93ab0a5e1dc2046c3dd261a1b140098aa902163d5c037939118022b1c4f689930d9e1b442fe82c503d230b427b8e1d006e30dc12f806d15b2204c04688191dd107a63628a42821701bc9c886c518022b1c36786d11f26042c2978a9d0ec200446958f5704ea027c15d8af301062f944328c9882173e4c03793910d8a3004563914f1ead01be362801315520f74279875328961b3c36886c513da300456383dd00262aa47ab84f30ea60adc0f48f93021626944ab87bf0f9a1fdc4a5886d04be33fc7498f51263a1e14062876100de1dc20f4c3dd0d8a004c55484f317921d4a085c3dd0d8a004c55484f30ea62f241ee86c500262aa42798753056e3d5c6008ac713da264c36786d11f260c54402895112ae210c3df8c9902161dc42998535268a095c0368ad920a220a41a0944b2342053c00281e90419042e6f680990106042a64cc6f90d161a347a89344900b1b146008ac7062a4c341ee86c115ba4afc33886f71d7635645a683bd1ade17cc70e83810376051450886fd006e42e2009c0131ead1b1e2bf86c70b421bdc66d895119b1004e2cb86c518020f743cf8013100a3e4a009c6c51932284460085970f3e2b1c6be8ee722a23d6443388692722220c40c8d531ace38747478012993330042cb879f0d8a0f740d0944b0e9d318e1de8e0098031b146008795181b1d6c4b84c018d8a0f743a79449090a2f261678a42890b1d6c24243dd9eae0f743ac87710b0a1d6c452ce4900211dc654f86c515390f763b886c507ba22943b08a5a914b1dc43628bc915024c343178a13006e0f743108f59270648dc35b88a500aa48fc84348a58d8a27c42e1939124fe0e4c63b89b71e4223cc57e827916f62cc44a988c70f521dac82c8f068ee34c3431083dd1eb248dc35b8bc90c5e2b0c56386d10d9e3004554805527221d840088a7f142227b44c983931ef215042a18c0d12a22d543b888a5191d30363d28f6898034c343108f590c5e2f242cb857f252a3d5a5f8c95312aa359c46f8ca304b64072350c6a10ed12f6e2948d2d0ed10f7698686210c5e2f241ee93831eae4c343108f59179218bc1ee923717b6265c4f88a8114262a7c36d86d917e225445aa9175136e05241c38ada97e327c44cb8769053e14d4299882a97b74c343108bc90c5e1b141eecf59246e2b0c5638a11153a29b436786d107ba) (ReplayFast.packedGroup 6 0x1e543a744018be217cc1d8816102d6158403243c78eba145a1a9c2550f3e4fe2149c3530f4504ee1c084dc825f0a4c2418b8d06161db45f2827d2416390c05c812f02750a4e2418b8d06161db45f281a1249a2e3458d830b0eda110c1498209004616f442682750f661fdc2009263078d120e1498b8d03822c6c185876d088621345388341041216f4011928b01c61ecc3fb8bb9018d0f1e1498b8d16360824185876d088616f401187cf10521f2c40587b30fee213413a8159199e2c9209dce0304ea16f41498023171a0c2c3b68b1b0886071c45f82090b2e2f9414784c308023fba097c293171a2c6c104830b0eda110c011812f0b7a21345f2827525a6324c160928b051e380c6e2813b09860f1a200c293171a2c6c104830b0eda110c01185bd09061b321e3c5071fdd04ee5c68b1b0382213413a88bf0276197479f429397ca09d41858292877f2f941858da5025e07041618ac8825f2f941858275025e0a4e1df8da4825f0a4c4268b8d06161bd46fd90630eda2c6c22185bd0a6a008c3e788290f82141c4068275117e0e0c0974293904212fc5c6830b0eda2c6c22190630b7a2f9413e82930802008c1e381a10582413c70185971fdd0f1e1498401171a2c6c342830b0eda418c6fd884d10490a4e16d827d171a070437a8b1b0ce21a14185876d0a46208425f844320c616f45f2827513362a8455b92b31cca0f1c2f98d71028a3f2c14980ed1fde165c27f4821971a16f40e08d4513362a4c7b488210fe20b745c8830b0eda2c6c4268be504ea323414984c3176622fc4e782f09a8b2e445c686f516361a14831830b1bf61db442684010706209664680e322c61f040959111104932360118b8d16360c2c3b6844320c637ec2de884d0f661f3c3fb8829018e1f025d9cb8d05ba031a200c30b17ca10024e7c345139e3ce25c8cb8d0616070437a876d1636110c83185bd17ca140488f85351cfe25fc3e583830802120e5c6830b0eda14d458d84430b7a213413a848317211f06185827505e2458c11887c09723071c45f4911951614bc54c47b193362b6a241c507097a04ac8b141c78412479409741c589062eca0e0c7b1038e071427981c117ca2e3413e8a6f16361a143388a6912220bb48608124922309f459781450be618ec0f847b1838e07140e087b10eea29a23d8c1c5038e2b540e08a6b17ca0c2c13a85c1117e1ec49688a028f631e64279827d22ba049414784b9013242bc532477589e62ce20e2c1c114ce07145c68b1b0ce21dd43198ef7061607045f28da50f6209f443a812515d6234e2bf8de714d51ec61858b8d16a6070481a8a648eeb2e341858b53038229945c68b1b081f1d7405741c5971a0c2c20785d5038a4afc5558b530eba2a7a207cb8d06161db458d84430ce2071c25f85bd17ca09d42078775154e261c5528aab20c602e431d85f3028a0a4c0768ed91fdd1dd6207830b171a2d4c3ba8a9f157a48fc3ae923a8eeb0c2c5c68b531bf62e246e48a9a881f2e34185877516a6103c54c875d257d103e16d827d081e12b45758a44881f071c1858be5171a1d9458d86710c4217cc0a28da50e922d4c6fd82bf081e2e445758a10881f18845a683a91d86103c3ae8a3a881f063c2074775971a2c6c3388be506162a9431085f3028a369415f8a0b15d628f234fc5d9057e281a0e3c69f03822e343b2827d05b6071c53180f317ca2e3418582750eea29bc6fd90348eeb1e646468e988d3f07045c6876522fa35122ecc30b04ea0a3c597827d013e4e3a1ebcb6b226507064268b8d04ea2b741a08c6b0ce23cfc94581db0bb21ec42ea80af11a607041eb8a8d01e617046bd8a8687af2e3456e87b10baa02bc3ae83d6888f1d4c26f82b71be50f5e5c68c6b15ba19c442683411e7e076c2ec87b10baa02bc0e0928b07ae17545f2827504fa0b6c81e93b50a0e39421ebc5d90c8251fc3ba41c18eca189c371887d1e3219bc3ae837d0b9611e4031869f088e08f4391826d0f320704a18894f07ad234e5f2830b1df91ec62ec86f5171a31ac42683412516038c56e84430ce209d480685bd17ca1d9415d8e6d165e1f3c0a289110d2a194c0578f310f6212fc07990411c0d1ec65c68add0bb21bd413a884d0682403463584430b7a4a2c0718be5057639b43e789110d2a2cbc79f865d101a04ac0ac81a100a2234c5c68c6b109a0d0494580e315ba110c13a80b9117e165c28385448bb32e3456e8c6b088621341a0928b01c609d480685bd06162f9479f8d9b00421f3c4068c8f05762cbc0958383025e1ec22dec9d10bb227642de89f517ca0c2c13a83411b2e02646cdc2bb051d365e5e18bb913c237b44ee4d77a2ba27222decbe5061609d46bb80990b7935ee28388be9aef17644ec8b8d06161db429184df09c60e04161873d1aee25044f08c3f09e2243a6bbc73d1286237c2bf8e849ae302641498145231d176672e8be50a5e277475589f5013e0c2c13a828f097e03cc15f89c115d62722097c5d9025d33fe67f8c6a9adf14d46a04d6d95d603ca6a3cbbd19ab2b4c0c78cd49a5b0c146a04d2b971a0b725abcb570e0d33fe29184dc99df1e0c80c80ab1729336e2e38cd984f220f2668c7b30f961fdc6b687aa81cf039c07580be999b1a046f24ca7843a03fc0324ba98eba004a1fbcca700261d74653801307ee18b44738ba8995b)) (q (ReplayFast.packedGroup 6 0x18e41df81450cde24a43df893f056e2744366c3151fcd19be4f880890116352438343bf837e27c42de89e50c720224045866f102e20641df8921139a3224382466f9ee60adc3a945bd80ce0104034803f008606b457880890116054c3428bc51f0e1c1a0dfc9d1058a06fc4e285bd23020cf45d189c88b7b06fc2de88668bf70b3c89045bd903227140448085036a05dc41241bf834209f415c83151fce219c40c93d5037e27b418a82b91fce219c40c8eb5028a3dca0dfc31505723f9c4328b8d10ce354c40c876500ce0104034803f008606b457881a1010a022c3f98671173231ac0df89d51ee605142fd838107920f920dfc523024224cc079943083630e8426d41ad835a1b9c4fa41ad837e0104021806700d200fc0d693430b7a0514414804100d2010c033803f268a02240458f73102e20645f0892122ea27e400389f1002619cc38141ad8b7a05140df8089010a022c33789d50dce27d431081ad13e2004c36681b102ee186c1de9239215106b637389f5000e00ec4fc89c5111a1de437389f5111a16f40a2866f104206b2446c03b139d06b601d86210342022404281ad02ee4752410c81d11be1412373c2cb114e16f2337c66f0b7a1b9c71586c10f0e161465889dc8f8333ec4e846e7828a27c43118089010a186c30a81770d8206c4366d167215119be2de8145034219bc373810313ea1ce44a08b9d0d991b9e373820d13e91b9e6ac86710cde27c42de81450112022c366881912421c1a366c6e71ee519be1e886230b7a068433789f519a600ec4f0820d111a185c779813d0bde2ed49eb8170814b029427180f7012d19be2de922907a2051404480850cde27140b7816700ca0294373873d12822e740d681770d991b9e16389d08d9b0f4484a91ff1b5919be2de8145011202141608c7b12822e740d68177212a1b043c4833d056a27222dec04100d2010c033803f037e4d1436689c50f8227d433789f90dce16f44f246e78582054c0fa8bff1ee516f602080690086019c01f81bf268a1f044fa86cd138a0b0433789f9104227c430f8f310bee0e0433887c113ea1b344e282c10cde27e448789d5075e276439d893b0b7a27341af852f0dcd243e045829290430224045867516ad19be36689c50f8227d4160804100d2010c033803f037e4d140448085011619bc4c089f11042188c4ea87431282359c5ce8c3f036a05dc1f4890f077a0e042fc86710e061b0430e466f8cde27c44c0c2c1008201a40218067007e3a949a18153102119be160804100d2010c033803f037e4d14337882180d2019c021803f00824d0c8518bff116d1f0602080690086019c01f81bf268a1f044fc800713e22084338867320a62792410c1bf0f8227e4003801313e21b344e28089010a021c045898117222784241943f056e276404f882093030104034804300ce00fc0df93450112022c310870313024d0a5c8c7c113f2001c4f881bf0eb227745d9892711be15e474247c18d9a1f024c0cf87116d1f064e2804100d2010c033803f037e4d143e087f313a11de6042808715aa276404f80bf0fce2dac2de911b0ef11fce18a82b90fe63f9a3e0c06900ce010c01f867120a62e62366c1bf0d9a27d45c882a5054e0adc17e89d11fce1f0443489f91ace05045d989f08f831b344fa81bf000e27c44e88bb3058a24a43df89810f812e4636689f5037e2e445d989f1000e05044fc4bb38dea004c8544b918132021404389210fd220a405f46cd8d9a026458dc2cb1822021404382cb017d260617e8fe713a11b36165880d054d14164f0857f1c5d06fe36689d1037e27d4163850513ca19bc4f8869b1e62229e0a288108cdf022404588110e8205144a085f31ace30aa282c1bf13ea27443ab89f90112022c73489411ace19bc28289f08cdf27440df88a713e906fe4e887570cde27e4044806900ce010c01f808b008226044f0814113e206fc9a186850e0e247c5c6898900661de64e686e78ec227720dfc9810eae27e433786cd028227c44f089d1037e27543bc8529163506fe4f0820d13b214e437381be93032744162866f012a27c44e8875713f226047f3830515c12d5e5ab87408cdf19bc4e281a10ebe0bb44e6466f8cde2e4479a89e4972327143ab89f9172205dc5d988170b7a2b825d9c1530112021415f81ac97231b3443e466f828a1d5c4fc89c50112021c4e88315057219bc1b389f510ca070457044498d3611245c34b258cda185a337c2c110211126371875d0cde112489a8f1890231d044088f7293031b34044808510ce21a440c8d67036a260485448a7858e1b3404480850e8225045ce88a703692c6e3ae89dc8d9b20a436649cf938a0ae44e84829858a27423e0ccc513911b363e089f50c4e27c4020804300ce01a401f86cd2686068441493d5103224844e7875713f12b863af89cc939f0224045850490531f044fa862713e20104021806700d200fc366934301120214045882902ee06d440c89210eae14144fc48298f8227d4412cb3b139120863818ae1017d1f0636681a10e7625045ce93d51ee6051440687c1054d203617e89d10e762f547f347c1813202140438c188d9b188431189d50c3e1b3431082cb13e91b364f889f50112021404587411282359c5ce8c3f1ee60fac0a28381185617e22b0d0f504c1141e96193d2898701948b98bd88907) (ReplayFast.packedGroup 6 0x1c3e83b821f1aca0ea411082a70eba018c26b870f1ab53596856810726a5356e2a78d5b23a2109a6adc54f1d2d354e3ae8077802601da11dc16d059a08ec89546ab8d5617d26a2c98f0da6264a692c43f19a134861038cd181de1f3a666c2c914d533060578768995732ac271407780ee2b12658cacd199e2ada649d35b055d323e34186810bd532369c0891e8a57145428884bd0a561b32633c779113130ae14f8b2d0bd5306678a8ac698232a6c6398a7697ff12e45114bf79bea2a325f8c7a50bd52f665118de1143d02b632082d301591ec65048a0f1db2284a00dc01b0f61071e00d81c697ab006c6e24bcb80363342239c01b08e52f1600d921a95b7006c56d4bb38036333248bc01b122d2e6e00d8bf08d97006c3654b998036356a5c8c01b20cd069600d81a49703006c90f4b5b803637c25abc01b1a492d4600d8b80963f006c7824b1b80362f2a42cc01b10b12bb600d931295cf006c79b40d78036035a2eec01b0bb92b8600d8d868717006c1c54ad9803641b24fcc01b285527d600d8fb88787006c1e149a78036269a4f8c01b210127b600d939693cb006c94349e180364a7a4eec01b1f35276600d903a93ab006c95d49d1803638fa4e7c01b282d215e00d8856939b006c8a341578036055a4e4c01b1ed1271600d8eb09383006c573469780361a5a12bc01b04ad260600d8d208447006c111495f8036469218fc01b063d24fe00d9234925b006c9184929803643b2491c01b1d95246600d89189223006c8fd490f8036406a485c01b21d523be00d8cc091d3006c8d748cd80363592453c01b2341224600d8e46911b006c73b482b8036415a040c01b01011ef600d87bc9053006c47443d980360f62285c01b0a15209600d8b509043006c5fb481180364052406c01b1d451fce00d8ed68fdf006c7b547dd8036402a3ebc01b1d411f3e00d8fee8f9b006c7e447cb8036319a3e4c01b1dc91f0600d8ad88f67006c3eb47a580361e923bcc01b0fb91d2600d87cc80db006c036470380361eca373c01b0f9d014600d80508d9b006c3e5466f80362bb22f5c01b191d16f600d8e808b47006c3e445938afe299a1eec01b1f4e1614297878b1bce51343ee88990b262eec7f083dd11720e348404593803617042c2852f079623bc20d85d30a1a1a4444d89552461141667d8a028247048c3b444eda2e651648bb43e5a2e613c4a2d43e394d245d453643bf94ba2fec52742e1953e14bc54841058966149463640c9814e0324082423b8d56384a0d6c7990bd63c5475a875f0475022e28782e10f150226a388a86810f2a7c0038aa0808714bc0218a48810b01a48be8adf122101a69cd876880cf17dc1bc8b1e808724b451f40418a82394a01fc01b003e20aa00dc041007e010c0338069035a27d41df8af10b2627e41f289dd01e6168c00d89d520ee1414276401b87ca27740d689f5077e03cc2d190ad070237b404c84f300ce0104034803f00862bc404489c1010a021c04583c907c622244488be10fde02fc15b89c921821d4c9a185c10035168e1df8067008201a401f804315e227842bf8de7178627b44e8834115c10f962c989f900ce0104034803f00860efc57881ad13ea02244e08087011614041f289e10afe14a42d189c911b623646a5888b171a27548e589d90eda44f488782fd173627121f2c59313f2019c0208069007e010c1df8af1035a27d404489c10b0a0f9427984f713b2275401e852f07923b646818bbb13e2279404f87991bbe23344e24505835a27d404485bd13810f9628283e48b7b1e646bb4505835a27d404489c10c8214121f2c1ad13ea164c4fc8067008201a401f8043077e2bc404489c113920b44860875526861e641f24593a13e06b44fa80070a0b27c4033804100d200fc02183bf1db22bc2276d34307cb16644f843bf811227041df8d2713910efe04489c1035a27d416889c885130a6c27183b100120a9a0d6c9c913a20a244e281ad0e7a25143df8fe705fe2734366875b13f10a2604489c1059a06b404280870e76250c5ee80bf01320a8c0d6880c837f0b345ad41b585fa2d820d6c2c913a102260df89f50596019c0208069007e010c0d68af1037e27d439d8939176e02240428941173a06d414486011c0227743698ffc8513019c0208069007e010c0d68af1037e27d41f283bf13f21cec4a08b0101661e1c0448085173a06d40bd88110dea257c58d84ed15d2180c4f188071216170434a815b051238421f2c067008201a401f8043035a2bc40df89f513e21b247e290a8877f019c0208069007e010c0d68af10eb61d5c4e693450da61f020dfc1bf13f206b43ac89dd00ce0104034803f00862bc40038ed913e106fe033804100d200fc02181ad15e206843b281bf13e20efc4e283e50a0a13dc1fb85990b622792282c9f10eca019c0208069007e010c57889e10a0a277407985990e922792282c089010e022c29485791246168c338868511b2279431c8593188627621f2c1bf13e2019c0208069007e010c0d68af113aa0f945c489e087cb019c0208069007e010c57883c9010a022c36490a912fa24844ee8d5301e642b41c083e4877f06fc4f88067008201a401f8043035a2bc4044808b077e248471343bf835a0efc6a992c6877f1d940d683bf09ea13dc28289d901e650c472688da877f06fc4f885bd13ca)))) (q (q (q (ReplayFast.packedGroup 6 0x10145c48a9e8d7b02b43a786a185a228ea202c0ad22ba28ea056c0ad1446101400387991546299454b8c6b12aa237c64c4405953e10145518795152e28ec5c48aeb153510161b78a870d422a6c2028a9709e617ee7308a3a880b29941b78a87080a255446f8a9f28de17ea350ca9f047a166454c45fb94ee472c51d43778e6e29dc6829048815b0dbc54393b714ee08f454c8377015a457c54b8a651c7a2a6c08d83c90b4228ec46d88fb17d6303a1bbc5fb05a60dbc543823d15322a7c35084f30f2a44141bb46a18d422a8c3ad8e5900211a8654f836f150e4edc53b8a97092a08f454c86850d4117ee1b78a8705a650a43a88db3153613cc54f8b89152d0dde4b48a9a86df17ec51182d306de2a8c1bb8a970f2a120c41386ef0ea10dde2fd8a2306ee2ff451d437786ee165c71e437786de2a8c3ad8011000e4d5a1b7c5fb14460dbc53b8bd309ee2a5c11e8a991c7a0ddc54d915f153e1a9634288610ed10dde2fd8a2306de29dc5e984f71c7a12fc6ee8a9705a608f454c85c106ee236468b8a6486df17ec511823d1532260c3528a9f1b66457c532879915362a5c2e08b4f244a1a441b788db11b223ec5c69227185624b43c486df0f490dbe5a786910b82489408d83931a2e3f341b784d1013a17ac57a87a486df222c4a88929125a0dba352c23d1ef22a622fdc09f047a2a6439b86a514ee3d544588afd0bf62a8c04389db1d391a963528aa304fa12fc6ee8a3b24ce1e5471e94708d4b320c2fdc88b12a231ac5324405847a2a648f58a9e87cf2364363423d847a2992120c2cf1475067e9a985f10812067c62f86bc833f17c420484050d4a3d8206dc0db007a067a11ec23d14123584551824113060b141f38799153e097c2fd8a9b0d924bc43c386fd173a206443489211ea212dc38290330d1619bc4b146fd847a282412083e70bf61c2c53b80370f322a7c54d86c91ac21e2419e82c514762a8c37e8caf028a05dc74a82ad14461d1c6a490e48e171e6471a81028bf709046b083e70f322a7c2fd8a871546188411e8a09020629dc8b6895321be00dc16287eb1f2222f44c1870b0ce21dac18b85eb1bba44244f4d2f10f491c2e1208d6107ce1e6454f85fb150e2a8c310823d1412040c53b916d12a6437c4c18b4d0be60e040a286fd103a2064598892120523ccc1de848b1d761b043c49033125917ee310824107ce1e6454f823d1ac22a8c2798e870e1617cc6ac8777028a0b5477c85fb0ebe19d454e470b8ce228ec2fdc3e709e63a1c11e8a0904821e6454f825f1ac22a8c1678a2315ba254c4ab8d670f7e3a4c0088a9f0ebe2a740098d2887cf08f46b082410f3e18cc2fd89e900760f9c51d83a9045e1a6c35c870b0ec6185c0c98cc5814e033a117c633041a00ec79889351be61d8c6fa803b1e6224d40b8821d042e33141a5822e998b18cc6e5941093d32a6c54b89e9047a413c008875f1b322a724f4c2411ac21e7c319823d115e28ea2fdc2411ac21e7c54b823d15462a1c8a88a2304aa17ec0b391011475192e8cf8bb28bf718cc2fd8a3a847b192c4f48a22833f05b431d82d303aa076411e90a112ea33140cf464b9baa2a1c70d863b1ac22a8c1208983007a454454b8a3b0f320b4454f8981002231fc973864b1535375651d82d1218213cc54b8e3d17860cf470c875f153a37546f38a9a9c3728ec70d8a231ac22a8c16891cb1c962a1c8a88a969c37358455182d3276e392c5b08a97286238f417e8e09823634ba6b0c0071ac21d5c0094e0395d628ea6b0c2410f2a386a120ca3b1bbe090455180071ac22a6c31091651c0535861208aa31ac238648208e9c9ac309044fac75b1545090651d8ddf048227d41678bef044e3e5c54b84f31ac127d651d8ddf0482382453b8a09153e299451190f913ea389e9bf8e1e93eb4bc44a888fb1032288c15c825f1306433c0368813006e32bc77485bd0d9202ca120ca651bbe28244c186330e9e459415b8a2304822a5c090877514ee2a1c6ee803713020044713895111161fa44218c9d118e3e4406c838513e9389e5438a2314ca260c56e8b2d1c3e2b3c6478e1d0b121e9270fc75f15393876647890b0f0d0906319874d1412299439b89830b2e45445438d051c7a385c56e86710481385e18a811b1a5e14fc29e895112aa210c5e388df1f5651347e688a70f81384e82688109c13220c0814e038eb643e2639c4951a8631ca127c24f0f6537d6a1c85f29be7187c2244df196b617aa1fdc3c907f5033e06780969bdb077c0ee81a49bcb3a0c8f44dc9a18e04241574dc58aee148471e4dc385d61eca6dfc4f30f322fba6cecc670835224e44985ea9b3701d426f41fb8f3e07ea6cbc07f00f64ec214ec29d09c512a69838dc328a612a2355c3b10d55361e36093f088b738a4218845b17e1086e7308a4883a7086c0e94915831224526bdc05f27ee085c4c64d7782da43cc16988b309ae0a926b8c12700e9359631b8c8d859a46723e3c1870f8d0cce19985f8988318d47e74bf397e6344a10fc21f003205ca0d3d2f91419000e00186c91cde1e1a001ccf7000631044834003991a1ecc172877911321f0436489bd26fa000c4a8895311f62f5c6b387a70e761c0409881a70301000e3b5876901de07f421a85030cde000c20c4c8d8b921b2488390f5046232346944d5b8d9225046b390f50e01) (ReplayFast.packedGroup 6 0x27ac7f0421191ba07ec31080cf012a084419e8d6914924e343b091d5010e064c77993af06f2329475d421183f6033c3cc8227056e02545188a950c4229cc46e82110ec2004417f82750f7229241c08ddf1791084606781fb012a1e6446e8621010e29246ef91d503263bcc9d783791d761b0438441fb819e08440fd87750eba3a7a0fdc1fb1ad222960798bb9010d084698f81fb8ec22f045608de716ad033e067924514e61d8445240cf9eee23745428aaf248a021c0678d4b0b422b6456040cf9492261429180cf191a07ec167851b0422450a067c0871266292446e8a85155e26145398ce914be2d3c5b48ad915d647546af81931de62b2c26b83a9045e033c35c4b69810e29cc5578ce914be2b046cc8b578ebe2b1a5a7c08714e62abc6748a5f097224cc52488dd150a26143a6879f169e2b043af83fb158d2d3e7db90c123aa08bc26f8193014e1ae2499ca49130a49145578a7311ba2a5427c8c2d12652b6646d8bc71c0227aea46897c930b18cc310923c91cf29cc4738a9491bb292446e820d130a0b3c51882d114e62a540818121155e491483c904f28621d8452f498591ba29cc31c894f0e9e392c54a879f155e491401d8933946241e4a1888e78ec2400400848dd949218e446e8e4b09ee0b44385874c91bb29cc5248ac10c722abc9228f77126613d40798a951bba507c46e8c8711b628c444588e711da36641c08c18926749145578a73149218e46168a31229203cc54a907911bb148c499943090c70b445244199827a066242cc013255d21063de85e08cef24844a88d290cee353c6fd820319a120a641187c0833f0ebc27a819e8227044c71e47158cea241c4a889bd0a061da21fec16d0c5e2da485085f71aee0ff406d46c781422702115c03d25cd044e99281130eba4bca089c5930ec200441a086c704561d8400881130eca1e7c6b980b91f1d08ae1158aeb012508ae08987650f3e164c3b0801106821d748e5803d25e608ac363d041248108ae168864118c21c541154113a64a1b1c8b281131c7a1d8467c41138226457499241139052194c0098593130a044a414d04725e51b1e2bf89850b2615dc00883051c7a15f41a086270c5e188491f8a0b0d8e2a92400c23516a11e369e88ce68277026409d46fd8e6209dc69a85e2893f0b040a98b7e880f0f4c24f8406866b0c5414a8f3b0132178c1c08cfe83eb0c5c2498e10815b1cf449c893b171a2cb42588b5917ae4f744f28add06862e62043c1f5002202b4504823d15321cdc4c186fd010e2a8c5328e19066a288c0a9827505722c6a19ac377152e1bf454f8335150e36fc51d43358dfa2a7c1bb8a97012a2a6c056812114ee0cd411e8a99097e28ec1678ddd24e91bf60fa8011015a282411e8a9914ca38641629107153a1d5c37e47478eae441c54e46fd95460c14120433594760bf419a81f51c3229940568a09047a2a6439b8087000e097c162836110d2359c3ab8a9d00264a3a19ac1f505fa02b411e83350dfa087485e46fd94ca2a8c0fa8e1906ee2a5c0568a09047a2a643508a9f0d8f0b1412046a1859e02546df8c3c84831a146fe41f58ebe29940fa8a23047a2a6454e875b1fca2a8c1bb8a97015a28243508a9b012a2a7c00984b7123e090466f41f58eb608f47f28a9d154602b45048a9903ea2bf44a98add14c90dde2cb80ad0d8e0044827823d15321cdc1bb808715462a7c0a08a9b0d8e00440568a091306299472491f515ea0b14377d2e50b0214f429f8bf08d8f1cdc1bb8087154608f454c80ad141229943638a230ebe3f946c646c78e6e0ddc0438aa3153e050454d8e1f0d4308f454c89eb14750dde0408a870b2e08f454c86f50d422a8c2cc8a9b0f3e3a241bb875f14ee02b411e8a990d422a8c34285971412260c0088e3d192a429c3678b9b15b11af636787c08d431d5c1bbccc71539020651d85970e6e38f40408a7706ee021c67b8e9c8bf732ec7c38f2886ef08f454c8393097e165c4c18aa32862340c42c8d0115360954511408181022a6c6cc8bc3153a0dbe3af8e1881130b3c64940818b2e38f425f8ddd047a2a640568a090e6e18b41bb82b7059e299451180891002054c29b9431010e0dbc19e82b502ee432440b8be116d62f94040436f815a2824497836f10c50dde31685971c7a12fc3a783770eb6229453243779c7a3774a18879f04aa0222056ca3b15d602b21b7cbb70f1a37bc7f040ad95361cdc05680870d9229943ad811399f60042056caa3047a2a640898a9f0d0a0ddc05694310bf62a6c54385430a82260c532836f144643cc27b8a77007a433c5c88afd1ebe051442088dc86df29940898a9f047a2a645518377015a2b7c4a8884311162a1c2a180d910523272089c5fb153618bc1bb80ad286208f41b784f7007a044c51d436f86de17ee1bb80ad28622a8c11e8a990b322a7c3cc86410bf629dc27b86a10ea917ee1bb8a87096202b4a188aa3047a2a642cc8a9f0f3219043e98a23013e17042a08983072632e464e8fa70d22299444582bb127d0dde1bb8e0315350dde1bb8a9f171210121bbc23d153210142cb8983000e2a8c5328e3d14762f0c168833d06860ddc15683c9185e05dc5ab88fb181d101611e8a99152e13cc35e87990f2a2a7c551859906df17ec54d40ad86de2a1c0568405152e1af627986a10ea1101635e862f1536)) (q (ReplayFast.packedGroup 6 0x170c0d28f8d14c64fac65c88eb013a2c444fd8ded16390cfe0ee89c0834b1e542798bef14690356043800714de29840088a1d04ea1d5c0098a6d067e069433985c301aa298c2af84f309b612e41c08f20834b29b400380130022287413a808712ee29a41fc8f8d14c6027c1db830706120fa424182b70b0a12142e785d1093621b43c88821068a069224dc8ab107e3b4a242c58504ea49748e9879111560f1473887d687d329b40098a1d04ea0fa21fcc795287e157c27987830bd2136a19fc011143a09d453082fd1b820cfc1db8a63287e0fa64478f08876f29a40088a1d04ea25dc3ca84b3076e20fc5db93df0b9e17442c29109193e1f743c843b7a7ce40dc6ef8a02867f28740038a6f14c2175433985c3067e035625980d4867f298c34984f309be03fc46a89588057009c27b93ad0c8a001c09d8b6d00560cfc4fe402b89ee009c09d8b6d275a191431c87950ea200ac3ac8007076e2ad455e8a6f145a1d6c008890113ee19c41fc43b7800e1d5c27b813b16da4eb4322848509ee2db49d68639000e0edc362865318ae289c50e834119950ede27b93ad0c8a001c19fc75b050b0bb400841e7800e1d643ab80130e12021a09dc007019f1d6c3ab80110026374a013c13b03ce033c6698aaf14e6079c01380cf04aa28c454a88e7010e50c44ae9472819f033c0f3813b0f3213dc31f875510c60482067caaf019e28c45e1833d067d033e0138a9501e62abc4ae9431010e12cc0678ab91582170413e8285142e4c546d1838d152a267c34e809f1cbe22ac5dd8b2b079a27b2142caaf17862e9452441e7804e079c09d80cf149208463b08d6d07ee1b0a0fdc8b916d623b4265838d13e1079e5e08a73010e39244be8c8914bd060ea2687c08277009c54a8183010e12cc52480cf1c1e2a1455c899f007a079c5188793013e133445588b1116a2cac57e87bf15d62b0409d93230b8209dc0a28285050207ec0bb8c0f0c0a1b7c1e141fb85a20ab40e7833d04a20d8453941e79492060c5d1833d2351060e0678027149235b4990802701e62924575802701e629246b98acb059e033c54a8e0f150a2ae41a8886b12ca026426688b115fa276c797413b804e2a540678ab9158203cc2e08087096642d2013ca49019e2ae40138ac10b8207ec37a899f02762abc3cc8dbf005a45745189315150a285c01b8c6516ce0e041c38391215a021c5e084b9105624f475c888704ee1b741f48c9f093504ee53980271582033c55c813b09ea2a142bf8c2f18ca267c0f38a17030605dc0138ac1019e2ae409d84f5150a15fc2e09271138e12e43ae8aa283cf046c2bf82c5006e20ac46b88150fca221c81380bf0f5238ec2de87bd036504ee2bf8597019e2ae40138ac10b8207ec37a899f14e63ddc6b18a1715ea0b14108813b11b6235c40c88fb1056489c6cc8bc30f0e319430087c10c7e3e644118c2d146235a416d81e7076e204209dca730b2e358c50b82c5004e2b047bb857f133e16842d28523090e1bb45428c65006e20ac3f28887017e04ec81446ed805e009c56081fb019e2ae431f9017185a0e0498a8b32842315fc47588f31056237c1e486ec804f08440138a168fcf242c2f5421195d62922013c1fb15aa2abc7bb86f5248a08441ed802711e6237ca2686ed8b4a409c10d4027933e033c55c81fb15aa2abc0d0802f149229cc7bb8d73146221d498a9245042213d425f86ed07b6009c52f86f50f0e1f9c027804d101a2d5a3f3c787289a086c2d288db108627cc14683130d9a203443c86971bad086e5c9821a8ddb0f6c37a87310e661bb42f185e10702110480b86fd090e350c5ef46ed91d623cc5ac88df289a1694813821b8f4a44da108c1fb15aa2abc9228a491ae628c40678ab914e6009c52f899f150a1f9c108873304ee086c4758bb716b251347d58ada843700dc0fd8a491ae628c40678ab915aa2abc539802714be068498a88751eee267c2c885e30f560e443af8ac70dda1b3404d8ff113f1084652481fb1ae628c40678ab915aa2abc5398f7703424c549228a85133e086c10847e7819e1d7c9e6421b806e23cc47a8bdd1662237c40f884918a23fdc8138e3b1cfa27cc33782530f8108460fd8ad5155e29245398f77019e35cc0d0887515724c54518802714be4914542899f0ebe2b1c376821118a2026c406878684231f9c3f58be5173a0a3473e8355178507ee56580cf0436285c1088ab9133e1cdc53982c5149207ec43582cf12ca253c04c8a85167600dc0bb8caf103a20648678bdd12424bc405f87a5022e2b8415793bf067a01dc3ae91a88437206c279821b0421206e108881b142e18bc3cf914d1491206e92282111596033c55c81a10f3e3a2440d4859892e014445442119d3e033c108947510b22374499c79f2765237646e876124b123763ae8ac1158e34645244859819e0844a3a8f2510b21d7435b8b7514920b3c9574859a3962922108c0cf15722b0479283db1ef619248568c6507022ebc3ae923683f7033c361875f10b1033e0fd80cf042213cc3ba8acb0c4229cc46e8a851266285c8b68869149230b45188e9314be2da63b08b4f8ebe27ae0438985802625f2499c1fb019e084427988631d0d08461088933130a1d740098788930b46a4499c211159623745428a9503f61884539833d1ad229249c68761142e021c5e0916d117a) (ReplayFast.packedGroup 6 0xb5417692ad25ed06ee3cc8734832306ec0c88489010d06ee0c8808704e2188431981bb145a3b6451441bb84e2188431d863303221ec415f81ba84e301140c880870a5e10e46ef8799090a13e41388aeb1db229aa27cc52f008a377c3cc84851db22bac51444398322021c29784b306ea21d40dd8a1f13fa287401b858515ee392421c88ab1296466447644398b0a21b45ac81830a1e2f3406241bb810e14bc25981bb04e2161464181b5115509c62979194837712fc3b282db216213e42d9419186ea12fc07987610c4200440dd9369032247540c98ef3275e0e041bc8ebb0d8214141388275230506461ba84bf01e606ec31081908377011425f80f306ea10e43cc915d1d3206ec3608c48837718848fe8ebb0376019a21cc4bf0ec21d74079801315d64d821bac4bf008a13dc21c8b3902064ac41ba8087093731243ae806e86eb1d9402284f708722ce425f837502064ac4244ca190a5e465451a4439808a10e43b284bf008a13dc1ba848900224da424d8f45144e28b450e862d06821d4c72482b70b0a090404389fd1ada286224dc765097e011427b837509124da40088285093609d404f84f90eca32045348e610d0a049487844f984ea260415d80250f71126e4cb898114dd1226022843916d11216516914f14dd0ff62c28c9a86eb2f4c1fb4357804a0084267425790da2fe2113c11904ad084645c8fe08117244413d40818a723822022c08b044e08440438081008903865c683fc810315ec4404045844e14e40408211010e15ec72484b3097e01141ab8c6b12961e1c436944d0a1a143c23387490fee038467543578af6392400882558f0e01a63af905c808b089c29c80810422021c2bd8e49002212cc03486f50bfa09545b7944d06ae31ac4a5875f10da2334057850d0a1e198420b84151a0e1f0413b8bcd193e0114062435784aa17f411385390422021c2bd84b300d21bd45138d1711b2235c5c68d931199095604582270422021c2bd8aeb1a3a01a4313808b044e12fc8719095077a064c7798379176a35ec0b88be71e610846034808b097e0952040c0690116089c25f821101020956079876104aa00446b6904e842325dc03486f5044e14e4259857b04220b6c1ab886d0f161e1ca26850d0a1e119c17487c1107a19841ba88cd076b173464f43578116089c29c88ab12961db49b582fd06ad0846113857b0966022c29c81b51156252c3b682fd042228741abc2cf15fd084611388ab227906d6436878b0f0e5134286846716a101a61138113036a01a425f80f31bba14e43c38f95042212fc0798951111626b436483b4842331ac7ae40698422089c310811301161d9429c81b506ae1b0c3b08068842312fc11385390116044c0da83570eca1e7c3a684f902060844034cf4b10c201a21abc76505a21e7ca1441b581162eac113408b844e022c0408761022636d2045c2270af612cc0da853901160d5c2648381264e3c549ae4357844e06d4045857b096614e43c386c11d760ef445d8671169a0e0426440e181be0312045c57b096614e4455888b10da25443b4876d0416143c070850d086e1e1ca26808b0cae119c008875f268906d60da822706ae0204226c7612061031e0638bcd0f810d5e29c857b147e28dc57d8b6b111623644a885a10ed21db4105878b289a0d5c4bb848887fb1d7c66041b5844e06d425f80f3010e15ec6da875f26b90f9e50c8c6b14690d4e3af8cf883f71d7c05741b58c5a089c0da81131b6a310c3b088b9010e1e1c6f790ba836b18b42fe81b507b6089c3b284bf022607ec6da83f70ec228fc7a580871bba00cc34289512506286445d946b1e2e00844f341fb8bfa12fc29c8255147e36d42588761010e07ec85d83bd00023c640578cc1250628644a88f1713cd06d61f381b5097e089c1a980f302260ff412a8a1887fb14e452286a5147d0d4e322876514321f4c3cf8087036a12fc12a8a35148212cc4b783dd147d06d611384bf0a720d4c1f38a3507fa021c2bd8a1902360b4c0da8d2e87fb03cc01d8a1887cf089c8a88a3486a719141138a450a72310c1f38c94844f28f41a9822707fa12fc08187650f3e377a1a9c3fd0eca19241fe8aab154a12fc2268ca106a62894641888b12a22b7c533435387fa2aac5528685097e11346508a3d0eca0b3c435876912a2222c9ec809906a62592226c3fd0eca12fc113821114790ff61fe8aa7090a3e140898a671c922d2a1feca6707fa021c25f825508990ff608987611cc60042113c98714ce089c5128b0307fa1d844c0801087fb12fc6758086844f299c53c84bf0eca126c2f4803b07fa18845558a0b044e021c3b0879f00220fa40338145095517a624d84bf01e6021c1138aab0c6612fc27c9446893729e425f8aa5093603cc5538ca10226340a24dc4bf14ce09545558227010e1d8400881131c91089e28084bf14ce11343b286f50f3e29e48ad84b30a5e363c55292cb044d12160898786889b40e45124273905e1134139448380b200421fcc3410e1108a602c808683cf3dd4502402b80560694008834103ce009a0d2c75b004d035676c8ab08057009c3ad802700561d6453080110f2a021c06a875714da069453482291f1a28d48b283fb1e110fa68b28872876f2c4441e86630cca09e419fc41708220cfa0d2c75714da001c009808712ee29bc53085d50ce6))) (q (q (ReplayFast.packedGroup 6 0xfc454d437786ea2a9c55e86a31bb50dd684d82c3158219c41af852328ad0b8633886ad286e2b0451482c304e208f47088a9b0ec24f12138c4f122e63ef211ecac1154e3abc6f541f398f60b0c49d89431c2232545c68e0d11be0c6c36d86d903e647320ddc4110a5a14320a5c78b0f0e184403787d9029614a40dd414b8f0e01bc3ec8e49047a052c043423d8f161e1c3b0861082971e1c18a8d45047a052c12ec1191a5d052e0c18bcd18d6255446f894b10da2544421944d062a08a413b80c5051a14440a5845a847b321436c8aba845331ac4a5886d289a060c3d98bcd097a34ca112c16b1f9d07ce29e88e483d736242f541ad803a09f408981ad0022413c6da8ba50f1506b600e8a67035a06ee3b08376835b00740898a6114d6299c8d38bc31f4e22e40e0819da89a2d4200ec765003a13cc0378a6b033a06b45378c8121820bb40088761047a1d7c53681bb1686073627990c10e16220a0ddc8fb0e2a14620d6c19d00de29ac4bb801d0eea1e648ae812114d2280c5308153006e06ec53683e30da606b20ddc4f30f321d4415b81530b821d743af80870022070413a89a1102e23e441f81b303e6439c41e817b0f9106b64758b2b0efd067651a806f80de06463ae8229169501be022801d09e61d940378133801a145c23a851880df01bc02280af15ba254447d8b5504fa04cc09081eb0b32300a099d2611a461c42037c045015e2b744a88ab100de3eec507406f808a0074279827d00de1e648ae81ba80df145c043806f12f9011600e84f3008a43040c881331481064631d8df7080104ce00e84f3008a43043ba8a45003a1dd402281a109e64304710944b0b9201bc2cb867526fe33ec4a9896f002224243b089bd26ba4bc42028417082a142428187c11a0e09dc64f4045803a1dd417680110ebe1dd403782ed00221d844be823c803b00fc0798a8d008a007401f8a63026600fc5038a8714c6165c76c8a910242241453a8fa71bc20f2401b88bd187e1e3c4914133807e2a1c0998ed905c104ce3cc8b3922ba33c200ec03f151a03cc3b28a8b0fa2064451c81a10f32170400e84f714ea37744828fa70792479c75c893d046e04cc1274191807e2a2c0798a87008a14cc29a8a8d14c625fc5038af523ea17ac042c40d0f49011601f8a8d01e62a1c531876518d625445e380450ce202142ea87d1033a1e640e64085807e2a2c0c8808514e9064601f8c6b12a22f1c54680f31bc22a1a022cc6b12a22f1c01f80f3150e2a340228a8b032206766f08a74832300fc042c4f71672040c8608a38808b25445aa803f151a25fc3b285d50b32348c3e88a070f3219040228a7509ee4bd43aa4045862a254415d8b551a4617044ab87bf0bbe142c41b838702aa0534574883124d217aa021c25d137500fe0428043059e30ec5dc80870eba00fc03787888087064402283750eca12fc0ce80871bba010a0cec03f0935064601f8a44808b00fc0228a45008a0dd404281910c4212fc01f80db211643740338145033a021c3b081ad002106760ce8045810a0b3c1128765097e00fc02282710c423a1c9d385af07c20f7404343e18c420b3c3b0875d1f5e4f0429043dd810a0f66167915484e3021416784bf115a0dd401f80db228508960428375097e00fc06d82250c4241bc0c84225810a0dd425f803f01b645940c883e900ce05140ce80870ec2004452281ad946e27fc2558a34833b00fc6248cad002506669af8bb8832300fc25f80f322ad00fe04284bf008a1e6404a80f3010e00fc319916518921b040d6858526b900fe01f8045010a1e646d9809503221a840cc8b3a832301140428095097e03cc043852f09660dd40c8875f0022016451a40fd80c61afa01fc085008a025425f80f3010e329403d807f010a09c496a8375008a02143cc84bf012a03cc0eb822500f6021c6d9819d007e108c24380fc807f0114042809506ea12fc07980870a5e0f644a8911f1892082c51f868f07ba0e4c47688b1187e28d41f083eb165a11ac01f4423808a021404a8375097e03cc043874b07b2254488f82fd147e12cc1ee8b850b8229021eec4b312f629f41ee8a6087b3021c29784b306ea222c47184c884e312fc0428045012a03cc043852f09661e646d983750e9e459415b8191033a19c439282510ebe00449af8a35228a2e7a0cec52f09664184a35895116aa222c2648a3f071a0e541c9809d140a0f6453e4191815e28dc51f8c6910762aea042c3750eca06440ce8087096614bc2118085013e3bc4445895118d629a2042c423033a021c297808504e201143cc915d1b2a021c29784b306ea31ac2d64423833a021c29784b3010a09c4022879922ba1bd40c883750b2e25ac5138a1f13fa0e4c01b84c91162222c61f89511e66418488f843d0d2244a4451866f063228720cec08504e201143cc915d03220dd425f80f30ec23a6400882b70eba4da40578651253625445aa8843033a289c50f82bf872626da0cec4bf04ea17640ce408583221d9415f80850ec21b0a042c19106ea021c0428a8124de29ec342946a810b021c29784b3057e06441ba80850a5e12cc5138d8f1459021625f8765273231bc04242bf86ea09c40c884bf0eca35b457580871e8a12cc297809f1de2222c4a88c6b190109c613884890eba021a138c191097e0114244808701e61d8421180111432) (ReplayFast.packedGroup 6 0x28f44b78a351c2e2b72006c00d070e28f499280cf148a001c8af8a49143228d418a811b079a34ba067c38914921bd406743898dea0e1c51e838b147e1a141f38a3717b60e221f3c03f14721d941c38932871700fc51c800d0c5e0e2c9b88a368717003437a8387147a4c941c58d1315b20e261c48086871714a40438ba926750e265d48c94870f0034015803f147228d456a8a4525e2433c3e0802b001a00fc51c8ad5148a433c015800d007e28e451a84f321e6286456a8a45071228fc56f8951108625bc793889510ee252c9789105056e0e1c1ed886d12a624245e38b550d0a0f9c2d490d90bca2cbc13b83810716274c390804f13f6278451d43e78056003401f8a39146a13cc8798a1915aa29141c48a3f15be25444b78f2710464bc44a9890902aa053464f84bb10de486413a81e321de1df21c3c02b148a28fc56f895116aa1a144b78a370a164bc40a690cf0f82327c79383870bbd0e26006862f005600fc51c84f321e6286451a9105056e10043388add12a2210c8fb831515aa29140d0891525e2433c3e088090712153c8b9856b0d4e004a1c4c5d509e6111ca3684df04ee07dc04c93fc801b08a41c48a3d005613cc0068765265e201400e8a188713165c9928389000e4c9a1c4c38914920f36294844d010d0e2651a811b079a0e24524859704524c942d088db11b22f1c5c69297276e0f9a1e6c3891492165c0898a3502360e245248dc71a5e1d84212438997da08a42cb9325000e29145208a350712046c9db8c73146d0e2650c82290b2e4c940038a45148225bc51a81250236168446d8843178e4a5c27784f5079a0f2c838878f010e452c56d8389147e026402e4229947200fc5248007148a00ac52080f328862cd2005cc6b182e0c54613800b052a1ccc13b850f0a1a1e1c06f8467045107a62ea87650dea4cbc51b86850dea165c51a803f14721d944b7879f023607a44ff93f914322b745c689c483d312540f4892719750fa646d89511b9e167c3b4876d1ffe10f447443e38d523a9430f816f280508de16493fe82bb23144a892ee815b02b4299852f12fe19ba056c983150e1504337401f810e2a8400f8a09150e150c2a089830eca19c43b3868d0d0a0574056866f1532381c407873b12762dac36583e3144605b42fc8381147619ac04c823687c71cec4a287bf12822c0449d8be5051a3cec13b8fa303021812056ca87010e2a8400f8a091bf202b21bacbe501b102b63428a990ce218947df8a23010e2a844c180ac82bb2a1c2a189830a821a34366880b0d0a021c550801f02ba071c0ac8277235908de6ee84cc827311243718568803f0b1c6fc874104be25044a28d67173a1efc00f813907ba0dd41b090510ece19bc25b8cbb1146118411b849686eb0b1c12f8741128a1efc1ee89411ace04e45ce801f1bf20dd48198edf0cde0f8c451896308be08d419a849687c70b1c12f8741128a1efc4a08d6707ba0dd425b876706ce04e45ce801f206617ac76f8939176e3774277845d016e1e9411a8cae87bb0c647204375858e1d044a08d670272097c5ce801f06e904e63458138803f007c01181b686eb08e41ba4377950e11b42358bfa86eb0b1c3a08939176e25046b3893b171a0dd465d868d0bd61e94236846b1bba13ba11bc2c70e8225045ce893b171a097c1ba823706690dd637b84610ed61e9418b85ea866b0b2c7a04107820e0ddc55f4107834209f4083831197ca24ec927410783420dd418886f5156209f49da833508860ae439d89450f7e24e45db893b17ca2f840a9898f062a1a441468f3b052a1ccc13b85e301da27741c586cd151a1eac1c3836b14fa041c553893709de094c3e64377862201bc0038aa7158214a40438377108625442078adc86ef0c440038ac100de2a9c2948087034209f43b093b486eb0c4455881530572068413e83751e8625441ee8be512761dac927837687bb054c15c8f3b160a36341bbcabf000e2b021bac31505fe0dd4560431195620ae40d0827d157a0ddc1888abf0e8235f449d8ac117ca1d6c9da4311957a01bc55383110d0a19cc75f8ac0862312542ce843b04be054c15c81a1131e0f74077831100a221fc1f1886712420d9425b82391ff50f8e0a982b916aa210c6eb8f29098e269a1eed1851e86219a1bbcabd15620ddc4228afd1ace22dc65d8abb0d0a1d5c5604377957a097c55881a102a60ae413e898f276a0ddc38385fb124210fc5aa8f430bc203bc18885c70b8a27021bbc685066b1d6c560406f80de00aa11ec1130b41041e27881071562054c1ed84bf0586263c3a0893b12822f845c68be5173a3624874833521b219bc02885eb216e203c419887f0bc60e5c0028f6f09d1041e1bb8ac1020e148c63d893b171a04bc52b823d0c6a2af46a781798ebe2aea083c3dd06ee2b041ed82c30e6e263c63d893b128224e44a18b8d113e2e745db88df1c1608f4083863d0c6a2a6c5078abd097215e429484d30c0e1684a49850d016e05e44f3423d847a307a1bbc23d06ee307a1f0c57b19e90dde1ed82c30e6e263c083863d1536283c1bb85230abe2a9c3a0893b1272250c5f2889f176e237c25c8af90af2181c78789e70a190dde31e827d06ee0f76a2b8aa686ef165c82783758eb6295a170c635075e13c42538271081205ac017423d84fa0b8433882c306ea0ddc560823d219a)) (q (ReplayFast.packedGroup 6 0x51347d582b314460c541e68a9b18220f24617872f0c1216f41f3d12f049d0f36532838b010e2a840f48a770e7a24ec5c682b314462b741c48a3b06760f34504921327e23b42159c577010e2a840f48a770e7a24e451d8bb712822c0495082b323c628241e6c087154215dc5328389071607a439e85fd0f0e51343c58941187e2e7449d8b8d0dea0cec2cb8037204a248c3d98779077a0b9448d90e31dd21b8454c8355199d0ace53b8fab13062a6c60883c9185e1cbc30481770b7a0acc1668a0887172a8c53285771c920d3a1c4ca65153e15dc7248cf706210d4e39285ab0e4d0d3e3ad8a50867715dc68e4327825e0a2a188ce1f14a10b5633286670b9e10d4232889308310aa63af8770823b00dc1e489cd0dbe2f3c3c440cf819e0472144c68f0cdd0936043873d1541090e0af8a08846703a43e7422992061daa106cb971b3507ce85387a5139107be2e09227163d07a60438aa1059229920dec08705922a820aec941014d04fe31e9148818f0bfc13a886710ca210c426828f05de4b7c11980df018d04f616d808715420af407b873c81f720c413140f7810e2a8415e8a5104ea0bfc49d8be5051e25143df884d1c320d841b192df01ca3e0c78e40cf8f5e1ff2065c541057a34dc39e84410ee624ea053c08715a22a82052c73d12722d6442f8bf081232a5454993dd14c501c69ee8a1880a7033c0528623183e014c0388b7724024704053809101961d7c9af40a580e2014c3118c1f0cda4fc2038c05323820ebc4598623229213d490085f7028a4f3c60f8671014a115404880991eda01c406780a7089637646e280f7192203ec17e813d159a1e34518413d8f0e01dc9e88e1081f7067c17d40f78c460ebc02988b3279e307c05284550122470406780a7089648047b68dc51741033e31183af00a602942fb83d103e606f4998407180a6188c60f83af279e029422a8091238201c40678623038a0ebc02988b3183e4f3c052845501223db42258dd90a421d8a067c0530c46307c1d793cf014a115404891c1019e01c60309221014e1d6403893ca819f188c8a483af00a622cc60f93cf014a11540488f6d09ea48042fb86710896376464881451b8a2c2c0ae40cb8ab639e2052c623183e014c35c91c113ae029406583d1014e47fa065c0530c460ebc2fb8c1f21c64cc43868e14814b36b48dc407188f210a2029c623229213d490083af0bee051460f8671014a1aa435c869b00a6033c0b3813f027a46ac07b876100e24e7c2c780cb01f60bea07bd04f267e0572067c053014a188c1d78ef5183e1ae405584e301ee3f0c04b40538c46307c052869b0d721aa41d793cf00a6033c77a80ab1352138c3b180f7033e0c9c154834b1b5a42520cfc24303dd033e311914909ea0ebc2fb816705b10296311914909ea0ebc9e78c1f014a2e544ce84e30156033c16c8052819f188c8a484f5183e02945ca83af279e267427180ab136a17dc0a28a190eb6486406740a58c4600bc0f983af0bee067c0b381e9014a485a0f9d201075e188c60f8403279611c422741e98c460ebc2fb8167279e307c22a922109c6112c9e58074833f188c1d793cf0bee307c5a38ef5033e11549108caa833f188c5928c1e82bb297450d8a5f14b2294c4b981f2819f02649598311052101c61a7862300e2043482f824d067a1b0430d8c1f0ce2480433686f10d5227bc35c9425019e37143c840cf8a46156ca2f80ce80a70ac41d793cf0c4617dc60f818f03262d1c0178053015601d41cf806482771b8c393410b8512135c2fc40bb8176248a067c00d253a291a01dc5c1181e15cc12740318a660572006c00d033e2922006c10b019e00ec5208765265600c43ae803b1482042c09d800d13fe28fc51a8af523ea25bc51d85330a6a3e9c5f8413b827600ec520810b0eca4cac3cc802d146e033c0188a3f001a27fc2e0896f146a47d43af8a3326be33ec2128b9f0dba25444ab8b550f7e20dc4e8413b8216033c01d8a410eca4cac0188a3f001a27fc4b78a3d146a26bc8fa8af516961bbc724410b819e00ec520800d13fe25bc71a8a370792042c51e932517122914415888720520e0478a84128217042c50c803b02760074524410b801a00ec0678e35146e29041e489ff006e25bc0f48a450eea28f49928a35135e046c41588d70fca221c2d08719021640a20f4c03b019e290437a8ed91712021c51e84f31cce1d84a3287770e1e47720cfc02b000e291401d833b1481033e01d8228811b45b4434403b807600ac01f8a3915aa067a01dc08d149200ec0f48a3c811b00ec37a808c80774c9452280cf1a3a00ea067ca45000e29240068141007e28e4067803083d31d5c6638a42833f067c51b802b007e28e43b28a4503d218841068c1500a907a60f4820d932a28ea0f4c00d005600fc51c89ff006e1d9451a825f135e42b41c08761168210949af886906c1067e015803f147213cc51a8a45001a27fc4a782d50b6228fc4ca8087215a0e045b88fd6811b28f400689af146a291401789ff0eca00fc51c81e90c42067c51b8037092a0234360863115ad07a601f8a390eca28f45228a3f03d21e7c74440cf95aa0d4a01dc007149200fc51c8ad50c4e003401d820d13de3aec84a8e831af62d1c7988671000e292401f8a3915aa4c941068a370076001c00689ff1432292401f8a3915aa) (ReplayFast.packedGroup 6 0x2e349788400803f07a400f811d1545007e054808715422994053873d12762e3425f8983015a0c5c182835514a203dc00f854103460ddc49641a39282359c38080a681ef021c55080a70e7a24ec5c68d4f1c3d02b60438aa10e7a24ec5c6876d014e02a453284bf003e1daa053c0ad153a03dc0548a651306029c49d8939171a05666d48aed062e4152056c087154229943db8087154207a439d875f128a1efc07b8a6501522cb40f484bf14a2386418280ac827b02bc8c540f7954607a407b811d8eb6386208ad103099903de3c480f70db63a7207bca650152021c5508a9f14761cf449d8b6b128a1efc8698be112821e243608bd113061e9407b875b0eae294454e86d315362e9c50483e315321ffc66485ea81ef29940438aa10e7a288c3ad80f6815b1dac1b0876d215602b478e40a983d209344a08b9d027a17f45328115023a097c0548a770dea4bc40d18e19055229940548a77022a047412f813d0bfa2e749788d671dbe122c0ac41a397a205663d982e526c904f608a8a9b0d9209344a0878716021e2408a8a9b0d9204748268a650686260c6b38edf12c602cc64f411d815229dc0438aa1022a047454c8a3b14ca282409e8a23191a189454d874316c625041a18b01034504f6532813d14a205644fa41a38d92433c1e487ad02bb182c2e6824e82b3021c55081150e7624ec5c68a65027a389c528411594ca2a7c08e8a99147605745048d651446021c550813d14a21d6c5518315015229dc2cb89830e7a4f74708893b1282251408a844317ca30fc3df834302b227543e785450f4a124c10488cf17260a5443c80bd0739056618a804b022e43647028d3f04ee20cc404815882bb2a7c08e8a9914ca021c55080a914ee06840ae8a230e8624ec4a18b8d17ba075c55181a3063212bc3b641d78eb60f8c3ab8e191536410454e41a3810e2a840548a770e76250461f893b171a047453285971306068c3b68769062e00dc0eb86cd00a221e44548eed0739075e21e84410525068e0438aa1015229dc39d893b171a29942cb898303461dac18b8cd1178a06f621f829283471cec4a08b9d08861f3c12c82091c6505760438aa1015229dc08e8a9914ca165c4c1813d0e82294449d894117ae1d6c5c68b9d154631ac56e890f0ce2110c1a1815d0f9e053c12c8e3282bb0c540438aa10e8225143df8941160224ec5f2898307ba03b47f482951e1e1cc40a281a31e622a6c1e18608823b047452881bd0baa1d7c0ae41bd823a27d4528411d815229dc0438aa114ca2a1c2cb8983027a06f43a0893b128225145f08d670f7e075c08e82fd060a0c045518213100e17ac1c88225153e2b8424885df0bce32ec8bf422598421d5c33889b71539084e5328cfb12163a7208ec3410e822f4467d89450f7e24ec4268be106c23c7411687a5112a2304418811d042617ac10090ab03f246f42f04213845a1d044a08c3f12762e34027839104c636bc4c486fb0df2407c2a384450782108208ec74117a2250461f8b9d12762f8412f811d04b2246433785c315c9075e53281bd06820c0c08b836283370a9c151816d05ad045649d8945022a2e343df90ab0ed5045649d9099171a4e543e740a9822a2a6c2cb80a9153e075c54c85c1044a084c0cd424384ee093a0cdc19b1545089654c8a9b153e1d5c4b442138eb638645b141d7822a2a6c0438aa101522a7c54381d70ce2084c35a86a71546000c54e421384e22a1a0ebc271075e29940438aa103ae282416385f909e229940438aa1028a05bc511909b1eb6311c551809912760c5457141d78c7a0892054ca8709e202a454c86351f7a45cc17086ad1f9d02a60eb8a8701522a8c0f480871542045454d8a650b2e260c2e0874112762e340cd82130ed63504348868f0f9e0dbc84c42138b2e075c54380a91546045454d85c103362994182908e8337021c55081e90e8224ec5c68be10baa260c54e8cc122ea333c7c48d20822b2a1c0eb8a65010e2a840298a3b022a02a455181e90336484c7f28d7515ba2ff4511415d83d2021c5508a9914ca165c3a0893b17c22e3414f815c833704540eb8a8701522a8c0f48629094e021c51d8053153229942cb8aa10e7624ec5f08b8d053e05743718f191cb6066c3388c010e4d066e0438aa103d21cec49d8b8d2316423a0aec08715422a644c18a9d042633046678d25136d045651d8a8700a62a6427881d714ca021c5508a9f02ba157c0cd8a09058e1cec12f89450f7e0acc121875b14a2386467d83650d82045430e83f50b6d0ace0438aa1058e014c54c873b12822e740bb8193219206c40a98a228487021c5508a65153e0b1c39d89411ace2cfc25b8cfb0ce60c420cdca65031e1d6c528813d16fa288a0aec0871542299454f80531532075c27883db0b2e260c551879b03d21a140ae873b240a34ec6b3893b1446148c5c681b10b7216d44c490cf032612745288f4f28f6090c0cd41d7810e2a840f4873d14ca15dc19d838907160acc1e68a9b07d62a6431484a7010e075c950893b171a0a7ca268a3b08022a1c27883ff1c5611fc0078d91055e32440878097080b01d416c440183d2021c550898309620fc659680a487d707a40438aa100a62a1c75b8bfa879b29942bb8e491bce0c420d8c1b11b350ace1c581e9010e2a845328577130629dc39e893b128224e45f28b01176e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c67c4083800e0504013406f803a002c0088a6706821e2c0899011004d015606b87c0805b1d6400f402b801600441a0892e803b00ac01f800b00221cdc00e8a63068200b451088a5028233ec3c580770eba2412016c02d005600fc00e8a6300de00ac005801103822194317830506820aec1b08251070e39847808c74805b00ac01f801d001600445318a07005a28840e0886506820c1415c836304ea25fc05889d8805b0074015803f140e298c162802b007e0074503800b0022298c18283410eca00b40a08a9107ee090412f8a7515160d84310808c805b0074043800c803b020c00e8dbf0019007627980830f3200b43a6802b15aa00740058011145228741a0805523161e2c4a88577178e15f45ec405580160044015808315aa007450e83410f3213cc3a6867100aa06d2041c08309e6048440283c700160044015876509e6020c090880521e6051c640412181060484099814b95d60032090c08309e6430400640838016004409082ed010612b467e81911455020e005801102420d0404184f3001a30b473381b4824329bc0a58121003d052e04184f30016004473382ed03f62872090c08309e61754005801103e23b6478481fa81070484005801103c6020c0f8814b04570f64006414b805629a43428a6112ee00fc2cb801f215a0e043ae8a6d002626dc5aa86768107002c0088083028f016400f408380160044015814b03c60c142798765215e02643ae80af0d6e020c02a814703f730b400641e380561d940058a6f001a12b416781e3003e30545ba41e38016120a0a5c00b0022052c0f889af186e1e2439b8077039b1d740dacbb9003d052e00580110e6e0d04162878b19f6354c3954121824213cc005801100561d940a5894f0ea632041a0878b0aee15f423a414b82960696167800c82970484015800b00224da42568133129e0adc142814793fa28745138341048104ce0158765003a3d12090c4f3005616c4029801d039a2862005c00b001902562c98a6d14d629bc53084b91d81022641481e2808b37d48ea8d97032d002e3b081a5008a025400582db0ebe022206dcb8d1bd50226089801f0f160cf408980af174603544a5895511be1e1c06d87d8808b1d7c04a800b077202540058045024202245548aa70226379a090c63326e1022600f857b0a52025400580891aca09540d683151a5e2dcc1ac814a811318cc00588af0016007c2bd887504aa052c0d6400b8eca011400580530c422bac3af89eb1ae647540c98ef3075208bc66286b880171d7c00f809503f6022406a895511be252c436895110862d54575887505b6044c4be80db144a261c5528a0b14ce2aa40a984b90db2170c36d800b0bca43640c188910a660db445340db8a52036c25c81b481b714a468b40d59bd61dac512831514cd022604a8d7302261d7c0098088812b007c0228737012a2b544be875f00ed015e49a805705f5025604a804509e62ce45a74095808a007404a801f144e36fc06a8ab4812b01142798765003e17543af8095026617543af8045003e02546d5801d07fa36fc0908a2920ba287c5ff91b0812b2b544c240458ebe1d84022875b01b6009c01f8905151e051c51080951db5051e3b0801f008a1d6c0138ddd007e241406d8147151e08ac8218a9084571d6c013803f0f3200b453a8761003e009c29a8533008a00fc503897f1ba2387456e89511296210c5e38b591f56229c0c14147807e2a3c503897f1dba08ac3cc802d14ea0b1404a8a21159e31ac4a8894b178e21b45ac8fab0016051c56d4095812a021e167808681b7009c01f89051bba2a3c503897f003e50c476e822b01b628840a08ebc845700fc53140db98d60ae44a5878710da1b64286800b0306105c60440458eb60b446938027007e036c4788a890ec250c40228a8b12fe298c00f8a8d1c9e353462c876d20420c64337840d0305036e0228027007e31fc16880db0fa239843178f0125cd036e013803f008a0b443cf94290fa1011663f8027007e01143b08e4f045501168608ddf004e00fc53184f70f32011406d8a208457009c01f8a6305661d84a188e091511011631d90c11bbe0b4427b879904560112159c03f05fa0c549238a208553008401182948527004452e4225882e10444e041f9857a432a053c153160a127c14680eb15c1021e1588d1f2285007e00f80a71539007e0fc8a23044a2a8c53280871542007c54b898301ef0c5415e93dd0e7a384429f853d17ae1a0c487866f068603da053c0a7211d09362208696842706040988005196507e6532801f152e046c0438aa10592260c0fc8343044a2a8c39e893b128625145eb8b8d11be1efc5f481f50f4a084c6e790270bd50896053834e83f3029c3c5878917a208940fc8aa2844b299400f8a970236021c55082c913061cf478f871b1286251418b88df0f7e0d9411682139252123461141f994ca007c54b811b010e2a84164827d0eca1cf44a1894517ba237c3df836506c608b45ad8203106221544508323009a03ac07785a70df61264627826283d30d0478e835d179a19bc0fc8fa4814f29941a080a683af0d042cd8e4883470e643e0411d8e5e176c01440f78f9a24ec5c680ad8b461e1a054c683061a3842053c01f17862a5a00fc0a91546007c3a380a68153029c00f81e914ca021c55080a90e7a25143df90511276) (ReplayFast.packedGroup 6 0x14e4293416186021ccc27481f106460b4418886710a2e12ec34186810c6e058411e91510a7208bca00816d045617d41c0852789922dac44588d912a23d94290c92d2081058627481f10a2e12ec33889df09d207c428b84bb0a4218dc1688671045e09dc293816102d614ac03283b10be114ae18880dd191e2ba41b48cc48a4f18dc2f945218526022c13a8d65045d145e14285210a2e08ba290c4e9050a0c040f88671280205b4003852119f60a4a290c329267a022a28cc16f095113f63ad84fd0525145e13a84f28a232d640d6450b80a2244c34c43e98af60fa2284c4e309be0ebc12a429d87620a744d940ad85a20a14341873306460c4413a8277052611d4294857b0a120894286889b12aa02b2284c2850e6634e44a58787069321b4698425784ae22aa156c7e70f0d06564eb8349032a0b64156450592161e22280c09f05763d1c68a805d24da17aa27fccfb060113f618083591c9113a62ea839909d200b227cc2d11b3208aa27bcd17064513d608c8bf089d317541cc84e909e71d6c14944e9864633a418044d38db21b6c32b851101862fc2008c29304f20042261c2c914cd11be3df89d0802712e439c893b1272227c5db8cdb08de3eac1128012897b30d468b44bb85a219d41674495850a2fec54a41a78d0a29a40f882c9034d0d361828767060229bc6c18a68844f1254113834d0f4a2b8465144b78b9244b436b42e18b921b5459e427185c209c43568c40895f0c5c3374227892a169477d8226895b1ce449d8b6b21a910f6380843d0e09099e2b0826689571ccc7ec41918a7e064209cc61f027102d639880b4800719d4001449d8a021652216c5010ec500562808014802f140400b442b8a0210aa214c50108510926280842c803f092400f40d181a2007a24dc55b003d0336066801e8933156400f448d8b1a007a245c58b003d12262aa801e890b154c00f44838aa2007a23fc54f003d11d63b0801e88e300845e5446d8a5e4dd20a5c53d0295118615489d482731a6c09c427392f209ca00cc0191be9117e2598af688bb38c45c0445b804a269a0dac1b505250fee25c83fa88ab01842ae444fa36e0a1215ec2bd1e7911361bc9426889741941494449a7860a12223c4f10985111631b93e8837712cc0dd443b8596313a21cc0210d8d08ee31a823a886b000456d4431804a27720abc02302ad108e39c8284880f18a420341c78046071a210c6e50edd100e311840288274714168441186f22ed2207c75721851016290801e88030b0c82d43fd94620a1415e8a7287ef046c16485a519ba0d9a003c0071fa90fae00384048337001c0cd4091800e02421f0c00724650f660038cb08037001c00d43bf800e0efa1e6c00720590f1e003936c8787001ca0243b9800e4fb21cec007259d0e6600393ba8717001c42e423f800e08fa1c4c007212d0e1e00392b886f7001c9bb4377800e46d21b7c007256501ce003807286cb001c83f4359800e313216bc00705ad0b6600382d8869f001c3cd433b800e2852191c00715590c46003899a8603001c53842d3800e1e82168c00715890b3e0038ac88567001c3ce4285800e2b3212ec0071505095600384fe8483001c712423d800e2a4a117c007145d08ae0038abe83f7001c32341f1800e2ada0f1c0070c9906d652b8dbb14a906960039233034906b6a2687a4834b39243af829283230c6412e414b8d1e036c94188d90862167a090c52907c1044e0038acd14be2ae49ed8a168207001c5568acd23be2972079c3931ab9025606185ea8127001c8e38a46811b001c27e408b800e291a043cdab0e8224ec3ea866514222acc5828a2a8107001c5668ac516262ada037c007124a2b1201fc381163100ae3bc891a804f001c5669245231213ba00ec4170822022a008c0071336297456280c30449003614d8cee80173a9c3d24007801a009c00e800b002200ac07980071c7a4d5a015caeb007d009e01f8aeb004e00b40058007254601ba009c9110119001e009801d00160044827814b000e00ac01f800d004f0074009800b004e472c0898e750016004472481ac807f007400980868057001c013801d01e60642009c0830242004c013801d0016044c861401382421d6400f802b0106001c009801d0016004467d80948057020c015803f001a0b3c4a380f3036a001c081403f805618e404182d3276e209c5b0816d01e61e040da402b801a020c090809315762ac44c78a6b1b5601bc00e800b002200ac9db80f3151a2524920801f036a149468b800711ae004c55e8673111900ae1678083156200740158027007e0dec546402b8106283c0908abb14d601bc0038013157a00ac94840938126007c0f1803f004e001c041801d001638f484e4093810600740498759034a0dea0f1c501001a078c0f884f5185a18fc041806f00164a8a0f8c12100de2a3c5318a8b140e06d40038013152219cc25b802b995200aa0f1c00d02424edc68c8a8e8383046c5344121810604840798757036b00740138191a862007401f800b0022298c5cf895511be01bc08d823c82430034090801d059e1d5c1bd41218eae04820a3c059026505065a981338eba007a090c027003a044c041800b002209f40378ecd0eba007c2948ce912ee29848d38bc707d1023629585270a21020e041808d0eba0074005801326910236115801e810f)) (q (ReplayFast.packedGroup 6 0x4e741cc429786960ad204ec019073219c479886710136022c00c83990022027207ac52f0911027647e821d0c3e023c03e8da7013a0e9c1bc806515a6186c07a8b47224a10b42468404813b087447e808f0212187c14b9229194e01948ff81671b62027214bc07d07664aa4587838b052e0aba047c61f1b5a2e9c8718e5b011e4b141ea91d68213187c13889ef055a3cc410e8ca700ca50ec7618d9723fe063c136800f1b5a128439340198116004404d86710f2e1e0c02a8109047a1d6c016801900120cbc1f284a508aa27bc13482a50532138c1d292c505de0b3415880fc85df003c6d69022856318ac03d91c304da1ca4307814324ee0ad2152c2a51b9216ec781849c84d30cbc14b82690c563c32134cd272805006604d8671021208f4016808b00221e5c3c180550eb612e4180829306820bf4134861f1d4a09c400c88fc84d308bc13a82d1062207c41e6867d0cfe21bc178410989620044338809b0f2e1e0c04585fd02120cac10e832f04320a4c752822f03e20f340ff833b00e6360431593c683ff3f7418041098ce2004404d87970f06022c17e8109094a0cb40048293045e09d41808341094a019406e84a704ba1d9437a831104d20ac415b809f15e62d9441f88470886256c5bd82ef099a07fc1c9850a84d308bc2fe8073031e2d1c752931b03e1044615a82af031e0b62084c6710022026c3cb808b02121ca43968dad0c1e51ec2dd811105690426338809b0f2e00443c1805501161084134800f0212044464841098b76042464844218ce2026c3cb80110f060154136807b197e47842dd405580fe128437287290e460864315826c8023022c04d86710a46015425084f90f2e157c2428563047a07dc25984e909e610841e683c30b0a312c47688ab10da2fe4286875b002113a604d84f9090a0c04003858509d113e604d80550942022c3388399078e13ce03f86e50c3e4fc43938d7b04d90f1e00383c709a725f423a44bd92a21482244c2d1047a0c0417b8284812b336457440558912015404a8285047a148c180809b05a20bdc23e84bd173e02b225ec30105a20a1417b84b1129611d414983c70caa001c92e861f23e208ba17bc4b10622161417b8319191e0d26a26891685ef16144be876d0692252a04ac5d5047a12c429183010dea026c16883110eca12142b185650eb607dc14985850682025411782ff04ea0bdc27981bb0cba232442982ee812b08f425882d128a205bc1f1898d000e12f202ac5230602026c1688311073207c4242867d0cfe16143ad829306821e4432c86db0db2134c464885300aa0bcc485809489e721bc462850d0cae13a629387908913026c338847f0abe0e64138897d0d82001c241c8fd258a438a23ec4830912019222bc71f08fa115a00cc019258a08745698170897b187c11586350b923ae412e44518b9e11421bec0cd08090c0e1be854a85ef12cc285853101860c0c42788c505ee197c28944518ba210e2181c4b31ea621bc2e8865d0cb6244442842f1909e0bc417780c30cb2077c2f587910b0e1e920dccd7b0e4e06e45a3409d85b225b204dc4e9013a0b4404d823d060611440f884f3059e0f841918671097a12c41ac838111ae5054689825c89e713a404e82d1013608f418184510ce207c430f85f107020f8425ec4b111da0d644554451864614e4292802d05090d6641e86550f0d0c0e27c832282ff17243d3922702fe084a044c23101110ab61d485f082c318946f4409b82c20a4c04d84bc82c30c04748832281370c0427481f1097e027419182d1062219c43b284bb0566026c29187670a5214fc08d8359045e0584156830304550d661ac80990a110d6618082bb06460a3c5f28865200a02b623a829281371d9415982d10d021a0c25d830109d207c425f809d06460c44338811b013609f40b0822b055a02b418c830386b20c0c4ef833a86b334f412e43038d061a0436687e1006e028c3f58b010c950ab61808093058a359419d416180a6500428b40ad86020c8c3b6895511be0c0a04dc30102360c44117823f057634bc228900f0b020d0c04d8bf0813b0b440b0833b013a0c041918311015a0d041a182930eb613cc1428683060623645c6876d12520c64156430382362d22056c301058a0c8c08d8311015a0a4c3ad84f3050a1a0c22883190a0a17aa056c2c506464b9414283590f150276056827d013a12fc180816106760b1427481f106460b44188844309fa0a4c1a083030a3200dc820825d00a608aa181c2c50236124c4978ed506c60c0c28545198236219c3f480bf0a0a03b43ef80a289fb13a40f88443015a02740b0832305a20c44338875b050a0acc25d86830a7e17ac27e822b00a6145e79889ef0c3e146227ec30120820d0c7d387a4815b08bc0b0904f05261d6c05644f38d0212f63ad8284813b058411e809d045e413c191830122a213cc142409d813a12ec27e8284813b13a40f8823d02c20c04191811b0e6619c4295816f013a187c2f88381097a0a141598539260e13242438bf4897b1ccc19183e1097a149401644bd897a132204ec2d10456410411584e903e208f40b0833b06020c8c39982d1062219c41a082930eb60a1428b809d070200dc716825c813b0d0c162811b0e6614e44b0809d191e1e942c08de68a5713a40f883230ce23cc427c4527868213ca28bc6830d02) (ReplayFast.packedGroup 6 0x3cb42df80f909bd02260448b1c80330d04529400d801a00242b3818b06520e2c00c8249005a049c4bb8a6914ce292c2c9873d17720d1425c893b1272336c5ac889f176e1f0430384351e4e0dc4106883c824f00b4124800d0012049c19482fd0716006439e8943128a2ee446f87bf0eae0702106c2e90a2907064be81c90682078c36087850c52294c35783f6824f09240ec800d0012159c21783290716006412a820d024e00b439e8939176e09a432981c114c2292c2c98bb9068a12e45ac8fab0869070649c8bb71276227c5dc897d038211ac700426997720cf46c881c884930034198832f088e07640068009065e0ca41c5801904921d5c3cb802d0d5e129439e8939176e09a214dc2e7161a105c20a8ada84d338042c2897d077a430c3608bfd20464e12124c00d0012159c0c5842f06520e2c00c832d0e8624e45db802d03c6194c1248a6914c229bc52590cf214e12e47008cdb078210d2124c0610e8624ec44f8939237e2edc0e041fb8b221eaa0e0c34306821f0444a89e080c30d0452d4015878a160c6ff400d8eae0032009cb450bcd0036006849900260054030838b00321cf449c8bb712fa1b04700875b03920ef471581e2801b004c00a800d00c200b43ad84df09c60fbc0e48ca51c550036030800d05a61e0c35d84e3054e0eaca0740618abe13c426f401580260e2c00c806103b2005424c899d09b21354970802f03821d6c39e8939176e07243148c791c0107063ad81e2801b0034a1b82d2802b01843ad81d900260e2c00c81c1005a1cf449c80150393430c5dc93410b2500565db80ab0c520c945fe802f03920bdc03a80151a1637141de8dfe839309241cf84288383078c016401d8e66144a009c75700260a6c24c855f0a460e2c00c87431286237c00e838109b20a9c0a28269184a09a4306922b03810076009855f003a0954270401d8026157c14d899d03924b840fb84990a46026400c838b0e86250c5ee800111be24e45db893b113e09f43ad81fb0af2168425c86070c1a0704286850f077a302c205801d06fe35c20fdca7914ce07ec5dc41c98026157c24c875b0391004e3ab801284d32aa49158aa48497294c7bf8cfa843f39247ab8786802700b43ad81d907160064030825509be02ac0f1899103c6095426f80ab01320e241c080131f6e0ec42ab80750856187c00a8dc52185004e4b88bb91cd64cb439e922b1276250c0a2802317c22f7499e89b70cfe19f40fd8a670b26004c52541fb8682294c500811b087501860ec802d0eb601840f1c1e314da410c53741e38b0a2ee4724931d2086296a0ecc75b26be0cb20eac585137d072651e935f1705062e00483290d660ec419984e28217083403240618f2e308400686b113221abc05584ed054e1c5c10f40558592298200cc2b701260e2c00c8c3b0592164c3c5401980320e2c11b8055028a05b416481c90eae104a02ac05500c2018c15b8093071608dc223803d03c6006489f818b0d66042c8ee418b807a07ec0ec81d5031625d20f1c01907160adc1508757028a104c11b816d059207265378c8b14d101561c582b700120a8c15080ab00ca05a411b40198abe0adc3cb801900120a8c3c180ab132100662af8757005a1e5c04982b700c2018c25286af088e1e0c14e81c9054a015400c41c98f2e1e0c134801903921bcc1258f2a83931c8c39481c903c50e2e3ad833e83b300f40fd81d8867f0cfc149436597860c8a19fc30106820cb65dc802c82c3194c00883110cc60cfc332405f8ca6148c2af805f045605841968629052d0cb63298161065a1d6c14985630d6212143cb87230d820fe4180432d8abe148c253829682c31d6c149805f045612142af823d0966158c358852306223a940b0814502de0cec117827506020d941a082ff0b0a0a3442187ca80bf0c043ad86d300be1212195cb8300590bde1d093ca85631c0c468429780220b4412e81f1047a0f0c9bc82be83a702aca00862511660ec41d4806500ea06240e942618cd2199436c841883a3073c0e886430079095e36886bc82d7382c29f904482cb177c2f385c7040e055a08fc6d104c10436345866e81eb12e44be944d21f635546e140d388fe515a066cd5b16a103262948474818701dc4be4011802201dc25d828512fa00b204ec29300b20c0204dc5310186095c264401180220f1a03fc00707f200b202fc3f90525015e6f0825c8033128403f87970f061d6c004832f24f22e2c07e826d03c64e2422b8728802300641cc82b1013a05940b5861f23e2017c338809b01160bbc03e8285002223f46d38057047a03d4338809b0116004400c83990c3e0ac4177809d00be47c40b5816506020a1403e88fd1b4e015c19d822f06ca05141688297052610b41a08b2f080a20fc060895b25bd015e03e82ad00ae007c04b840507d610b41c582ae803f007c069842c80af123408781c500ae10b204ec2b10ce2026c04580190732187c177809d00220bc447e80cd13de0194086811f1a160322066c6710136022c00c83990c3e0ac4177807d06020a1417888fd1b4e0044168810d1a160a5c216848d080a0334a47801e852f08f423a852f05ed043603e8da70c260a5c216848d080a043415a40f581ea1232064c2ad01910bc630f82ef00f601f45d3826d0e4e129c24142ef9b5a2e9c72d800f0942522439342b18032))) (q (q (ReplayFast.packedGroup 6 0x63e004800d1c921d6c52741018012017c724875b14a500262c2857f00be2aa402f8aa50b860034544875b001210047fa91ac8013017c3ad801914a62a943c4805f0b1200345448a670db6242c3d984c30482002449d894516d61efc86940099196017c2e1800d1512261c3b28241235a251413c87bf0f5604041c680091a6e10bc2a4410182022a2453389871196170c39c8eb312762f845b58cc90bd6152433f8e7304021782012d26b0a7500860128021004645ac4b541618faa2f8465b903f13f503f61258971198e48fc10f8a5a81f32f845f282bd16d64bc45ae928d0f821fbc7be853a817315fc33f809b8a2217aa03fcf5724e5017e3ab818f06021d6c149807f031e1d6c14982d1005a026c0c78301001a08f425983410316017c0ec87970b0a02e40f886a91d4a1e0c10e941305e102e613a8301068207fc9f2879101720cea04dc18f031607641178bfd076a07c41e6800d047a1d6c01684b305260b4402f801106221e5c2c281610f06002407e862904ba0ee459182bf013609e447588f3076e03e436c86db086905862c28bfd06760ed40f883cd001a08f4180834105a200443cb86f50b2e264406e8161111222e47008791077a242c36088a11c5609741dc82970a5a016a0b0c4b317c21f5445f82bf04f209740b084a70c521b0462a41ff8b8607fa124c09f08b5063e3ab818e840b0e3c1c280950bd506ee21890690bc5063e0c581d9031e06ec3ad826883771d6c354800d1d4a0ed40168401040a298c5368a4b143a23f41c081450b0a0a2c2598b6b17ca227c73d84cd1b4a06ec1838450840b187c3cb86a911fa00b4006875b076a3a940a28401040a12cc1c0873d12762dac26485230f06087465282f0840b293c510834104ea0bfc8e782510e4a1b04844418f8eb600b40c78248838349444be40d78e8224e466d8bd10f1225143df893b17c21b6c48587b30f821eac06b838d06c2268c4db82050bd5063e0c581d9005a1d6c006829b031e298c5368a69143a292c20084b30b8609d486d418f805a1d6c2fe86f5058e063c7218bb91cd60d040e08a1a831f063c22c8bb8858f003402c429b83160764016875b001a2ff4163897714c629b45348a4b140616141bd8237068a170c259873b181624ec13c82e9113e1f5428a8bf91d360a6c32b84170a621ef4622437b94d2062c0ec8bfd140600345318a4b046e16142e184b30e7624ec49c894317c22edc664879109de1b041de8e2b14c20e4c07c8b2901361ef2163c02d0eb60b1c7358bb8858f00b4006875b17fa016437a8597065a4c741a08a010b0a0b1c39d83bf0f0e24ec4a083bd0d82242c5f08c3f1c562284664932d0726016a02cc059149d07061a184b303820dec2c2893916b200ac3c341c18b8607040a9873b160a24ec33f867d17c22f9494685e3071a10e422d41c1868612cc4b385850e7a24ec49c8da90382060a1dad45107c50ec620b801a87430adc6938236873f435442c434992760d243c54329865208ba0dcc43d03710ae615c81531276250447b8b9d030a43221b8c441088623b21b2c73d12822c040598939096236a497887c10f660bac1da8eb2854b1cec49d8be517c21e94053824f19ca0a94897434997ca21343f98cfa867f39ac88343338d0e1a242ee85010e66388a111c5eb04460cc62c28348865f0e3417587b2822b1ce449d8be117ca0af45b584b10da21b3c94682570f660454050845c86572f845b588bf20d22ca2100c2b704010ca615d830085ef2edc2588fab05cf336c64f42d385d646b2151c3930962433c4d187a515c24fca0dcc8590e0900ae01586e0821314c499940f9870a105c1e0882c811333dc88386c522e2022205cc6c1077a20e2006c2a301f204240dc875b001a29840298593081d00360dc80f9001a28743ad8a4b0172299c20081090e7a24e45db802d0af636d43c386c127e2469c53541b982120b4c3548d3d0eb60b9c16981b9005a00342008897001a03e408482f7176e33a428f8a5685ef10047fa8a5305fe02e43a0863712762f9414681c9028a3f42175c2770f5506e600680f90802042402982d30d5227bc752814505ce1d6c01681b9166e325a0dcc61f14a615ec3c386c10c2e185474181b885cf003407c8a250eb6286c1a0832a85a703e43ab875b05a60d04195824a85a7294c52c8a5b0d8a2dbc01642a586262b82039c0730569042608482a386021d6c149834101f20d92084c00d01f210043ad810907b61cf449d893917ca2edc016820d177225f444e8e6b003208e41518a4b04ea181c25c8d55117e1ecc2e082eb1d890a8e11c8785113e392430384b91aaa23dc093881101e90a8644886d90cc50a761de883905b20aba0e0c89f11ee1d14448412786e22242084c757005a1d6c07c800d013a1004106873d127624e45db858512fa2ee44b886d9265a042473540198032299a084d44d09723eac09340f983161d6c3ab81d901f207043548c21021209a601682498b0a430a07cc7970abe13c407c41c18eb60cfc006840103820e04016800d03161d6c3ab81d9041a16143c587871cd64c7436085c32456054c1248ba7081d0926870873e841b161473a41c1801a1d6c2af84e3013200b4200873d12722edc49d8be509722ee42c28b59265a39ac7d5944d1cea017421a418b8eb600b43ab81e2824f23dc21a40f9894e) (ReplayFast.packedGroup 6 0x24ec4a08943015e1a443478d410e5e12d45b58b0111be30c42688f6501d62c7c3de8a2913fa484c50c40398802002401c8a9500362a245108125012214a409940398012006c37a8039023a262c55c922d0e7a24ec5c68d2b0eda33043b4831b0ca6217c5ea411d80361cf449d8be5171a2dac01c811d1b1206ec004873d12762dac5c682dd1b121ccc13b8431267213348898b02823b002400d803914e604740048aaf0e7a250c46f893b16d60f6c37a87331caa00245579245289a0762014c73d12764a3401441bba35a032e39785c701950476004873d127224ec9228351092a513447b88bf1b520dcc21a40cb8b8a010408e4039944a1cf40048d9f1461006e0658039045608f411781f1003606ec2588009050a08f42e0883d107e252c117809f216a08fc98c876a837708ac004827f05060a0413b87330b8208f41428b79037610c43488fdb12bd06ee004873305060a142a184cb1116254416e401b8072032c11e822f003607c201dc31b02aa362a00dc009096208ac2e0828506223e9c0dd88f918361e9400d8f4d107a25444758d8905ba378c2f5401b8b820c4413b8811003600ec1c681531b42327210dc9e30f4e410411a881083772f845b58b8d251a22fc6c482dd037500e601c8a2101962fdc10d8a8b04462a32128c811007509265c68d891a722c7a111c009152a25fc39c893b12822e345808d89244e088c39981fb163d088e0048a9512fe07aa0fdc31d1fd635020f5c73912822c0460d922712762e346c48be511ee204458f803b02a60b0486c403983f600e463d893b00122ae40978a55058612c404f8c6d016b14bc23a403983f6032c01c80b503d6170439c893b17c2107c01484b111ed07ae4c78a7d09620e4c39c826f01e624ec2a08b8d065642dc0f540b580120d445428e0f15821704195893b084500e61ed81fb0196165c01c873912762f8420f82c30e7224ec5c68d8916d609bc94680290e5e1cc402080b50bad00a639c893b171a36245f0826f1bc617ac7858eb3086200a458340398012267c1a88ac10586027c2e0873b21b64c2c49d8941128609dc5b58b0117ba1fb4913838d13da0bac64f87fb0f661f1457a8039212202fa0fdc0cb144e28a40048a3112d61ce47d3893b12822dac5c68b011c6e2c7c3489243283904960048286816b02d42f540cb8196022c0658a390446032c0fd80cf013e049439e893b16d6446c0994223819628620fdca191472033c05781251c2225bc39e831b063a24ec5c68cc10a8217ac51f80b58e7a24ec5f28b6b013e017478584cd016a0942067c0091491032e004859701960c44180828503e208bc11e89810526033c0f3c75f0021033e04f82bb062a2b74878895104ee222c4218c83193a3e2c2a1843081970024200873d12762f5c5f08b8d17ca0004111921305b209a40658a6315162a549c7869f062a0a7c56e829121b20a343478a7504ee07ec36640cb844609a4200873d12762e345b58be52426092416e812f05b2194c0008bd70dea0a440f380cf141a2b7406c80cb029e2f52148c6e30c52396c37482af067a0d2c4f28a4a849300241248ab884d30024200873d000224ec5c68939146228745138a21053e36a442f892d0399088e004840104d2088c143ca63152a0c541ce422388021cf449d8b8d04f22dac1118d89015e2b745368c9d0962170c12842238012100439e893b171a09e400089450f7e24e45f28b6b158e4f341a88a7325ae1fb46d488bf013e3e2c1ca832f04460d0c8694279801229a455c80af15b90926004931514e609243f642698012100439e8001127224ec5c68a31143a289c5158a2104970a7c6d48aec819f0024990873912862f74000893b17ca2dac13781e7141a29ec04f8c9d1e1e0e1406741e780124c841378e430e72000449c8941173a24ec5c68b6b0496079c6c4804102a617ac5ac8f6f0f49094686d935504ee10c2022c61f0089092e3ed81531e2109062bf8ead17f50876278840884370b0c510420194aa293c63e8a4c83ff08d419a40cf819e10ea0c7d30d12f9062e55a8ac30b862d142ef4029850e00a20a8c1e1227622fa08ec439023a0a42080c87b0bc1017e1669462805b14942bd84b3127624e44a18b6b113e233446f800d09921434a26840d06da3672004c75700120e2a006c537277900263ad802d03160024354805f001a04040a885250e7212cc49d8b6b099237340e4415180be1d6c00c832c82032a245318ce9149d02e64698a66801300241c540b18b8619fc0a84009801202c494c8ad101620024929805f12720024058800d03161bd46d58ebd0172040455d878f1286237c5db893b16d612c49c58e5503b104064a188df127224ec6f3898f289a34445b58be1096207fa05ccaa91bce2a9a058c739017229a453685c300be299c0068a6312ee00240c586f5127624e44a188df0f161e1c36c944d176e2dac2588fe1117e39543e08b5104f20bdca27821b0162169205cc009017239243ad8a5481732b440048101031e080400480b900be303205cc93b16d6250c46f8d11127239245f0818b001a1e2c3c3833d0d82242c05c8939176e0a747f040b98b862ec48f1875b140246ec72a80b90bd605460a885e08403062c37a800d15a2290c4a188df1a2224ec5b58bb112722f842e1944d250207fe72a80b918fa076608d821b0b49)) (q (ReplayFast.packedGroup 6 0x4bc8df810c801702f4004800b1572004c37a874112822e7498a9192821b161404cc19d1771002e2cb801301f2006c25f83db0016026493d898b002603e439e80a78b0a24ec5c68d3920c61dac867810d0305002e005800912fa1b04010c5ed1491002e1ed8597002603e400d84bf00420264506898b0e8224ec5c690631a7225046b391bf07b6165c005835f0a6619bc451849704ae3f1a005c98b0d1617ac33788a3092e002a04cc74112762e348318d391282359c5f091bf240e1a1469d8e310a661b9c33786cd106a228c43c84971bae3ed43838153023d008600480130e8224ec5f291bf01f217f44cf8ab9142e008497887b30f4a1f041728f27014e1ccc15c402180122ae4009874112762f8407c8a17262a227c5f286f505da006c27884bf022611247948d510e5e1cc42e385c50702127c04c80eb09ba148c8b981f70642008442a84330fe23f62089c009133e0f6c2cb86870d12215c0a887310e661bf42f1836d0439004e00981b9022506ee529889d14964cfc07b8db5242625c20dcc47526d204cc0578e10830b11fc2db80f1080a04cc23c8da709b5044e07c80130226068408cc475009f0024539899f14be35a413a82ff19f639245e880c722820d8c1168b5b1062098c025804f222a3fcc0f441138026044c06f84751b79044e00480f914e611d408940e596b24d0a06fc133015d004e07c801301be2ad439e893b171a09e49098a3e81bf1cf406f80f9127624e45c68d891a72046456e876912ee14cc07287e712f9046633d80e481eb00a451b40e58bfa00ae25c858512fa2d64a26802a81bf004c05ec00917720cf46488a48809b049c07a401d927212e42c291611199004e07c8013141a00740048ab914d2395c56e40358ebe295200ec009157202bc3298a0d13161d0449d8941128a2e345f28b9d0f7e34e4534927b18d614cc5ea8493029e09640db80bd0529004e07c801b003a004c2fe84bf0e8224ec5c68add14060d7c29a874112762f847188533171a362436688790dce20d44098add12822e740c240138012007407c8a17262a11243a080130e5e1cc42e185c70b8a24ec1c0849f113e354402680350041013621f8433043900d60048741127225045ce8a17003630741018177036e00d40268aaf17060cf415a8a48809b002456585fd037600a45424021801203ac4cf89c0803b03e400d84bf003a1a3c34885fd0e8224ec5eb8be1171a2f9444f812f1a72008433785eb0fe2013448783430f82161c3c38467018a12e428a404d8d221a3c3a0893b171a34e436688790dce20d44098941173a2f840c28a02803b002407c801b097e267c50b931514e61d04089893b12860b6c5f08be5113e237c02680df0446007408c81b9184901360268441088610dc2f1872f0b8e17143fa8fd881bf002433f8b56803b00243a089450f7e24ec44f8be517c2267c0a88223062636e4670828d0bc6037c072873304ee00741b1850f06da0d0c2c38ada844700244cf86970bd606be48592ed122d0546004899f037205420c2c1531ede09940d78185000a171c71983970bc508762c2850c837718a4253821c837303b4077829482a30ac42a640339a761a1439d893b171a1dac07791bf11de00cc2998151063e27a42f541518e7625045ce8d6712762f84103825b0bce1c1c0db83df185103e6004874112762e3449c8a27146203e41af876b26d211d400480ef1462287414f896b0a6619bc0a84181866200a20a8c4b90b0a2d640c140f9801228c405780f90265049625386290ad103e63af820c81c303bc2f08f89040e1f3a014cbb709722ee44be9109047200aa00dc01b00520ca200dc009005207c4142801b059e1a1411e822f0622038448f8301047e2b7c6c58951029a05545aa888b01f203ce97880f281f33df422e854301422bbc26740f38f82095c5c98fb481c3002401481f1050a006c1678685047a08bc5c6812f20c202b2065c4b302a100a6079801b019600a451382c300122ae49168aa50e7a3e7c49d80e1089500a600d80cb024a0b0c07c801b019600a409240f98036032c09282c30012006c065842312762abc565899f024a03e45394125801228c45128a2d0a72360a065c0cb01e72a2c00d8a9100122a54510920714c5032e00d80cb144e1004079411d8b9a3b7c0c041158a5e4f72079cc7b001229a455a8ab9131624ec5eb8b8d121e418c86f90cf1259032e06580f3080200a2079c0cb0012006c2008acb14e6165c07980090e8224e497889411ace24ec5b5899f022a36a41518fc70ef212b44d240f38012006c2008741127629cc5658be516d6267c19940cb88020024518801b145a1a1469d873b0a5e24ec5c6929b08ea286a035c06b21ea06e2040c73d1282359c49d8b6b127212c46d4839f1d4e0292012c75f1435006e00480250602006c1918285045e454411e403980120c8c14283e1010100962008009004a288454a8739127604bc527875f024900962008009003600e437a802513162ae49168a2714f61cf449d8b6b171a34ac660876d0ed2194c18d8bd5071e492a012c01b007203cc01480090e7a24ec5f28b6b17c2267c5428e0f155e29cc012928d08e64fbc72a832b0e6217140fc843880531cf449d8b6b17ca2e346c480cb17c2008401440cb8e62032a079c009146225ac5128a1f0a721cf427d839301e6) (ReplayFast.packedGroup 6 0x161425c897d289a1b641d882a08037002c18881eb03e208bc18086f501f60a4c3af800b045607ac11f830100e6165c11781f10622006c25f801105a2001c01d8d8b139e2c54041814d10ca23e425b81ac81f709d4097834110ca1e2c886878916362d6c116815302aa03ea0b5cbb91f4e306c5a84073801607c40b5830103d608bc1678d7d0b320f843c5808b067a01ca0b5c1f7001607ac11f8301064608bc0f8831107c205ac12842b38ebe0b42128c3e106020c8c0f58bc31c920cf4045829303ce3634039416b990a51340b58d8d15ba362c4a8814d11f609420d6cae71bcd05ae34786910ce232143c78787035a13d43e086c10bd60acc0b58957090e1efc24742b39b123164705866e803f1d7c0038b6f08e90026004801e8563002422742ab801210b2152c00909290a8e00483fc853b00249b141038012040a041c009010502460048090853700241ec42978012319214ac00927050a460048f24851300248c8428780123202142c0091ba10a0e004835085030024212427f80124f3213cc009278109be004839884d300248c6426780124e92132c0092441098e00487d0849b00242b8424980124912121c009258508e60048386846300248914227801235a2111c009255108760049258841b00244cf420380120d3a0fcc009158d07de00482b283d7002414241c1801229ca0dcc009146106760048a9482ff0024565417d80122b020b0c009155d05460048a848227002419c410780122ae2026c009142d009e0048a5e80271a44144400b8012004c55c8a2700162ac40138ab50e7624ec0978a5500061d7c55940278016004c534802724a233ec52a81c108e9009e14580090ca6004c53480270b2e2ae437a800b1562289c00d84bf0e7a012e5c68c6b15ba110c097889f12722edc7d38af50f82225446088c30d2a012c4f08544806b1cec3c3835f1276140c6b540278012004c5528ab90016289c39e8c951276494409780348027009c02680130e8224ec5f0800b02c1004e009804d00161d0449d8be1083e25045808bd7004e28942e08be1171a03ac7c78dcf03dd013608380278012004c0058a31158200243a089411602306c49d8aaf1b322b1c01384b90265009e47b8009133e204401340138012002c00d8013009a05447a281130e8224ec5f08161883e17040b081fb0e6607aa0b0c74112762e346c48941160207ba089c4bf0b2e1d0449d8be1083e2e346c489411ace068455e92070d0a34ec3b580ef022603845e2870704ce42dc418411382262af20a8c04d0026002c0a8874112762f8420f874112761bd40d0816102f228740bdc12f08ea292a0bcc74112822c0449d85c117c22e3407589450f7e17049138c1b03de01b418c883524ae35020b0c74112822c042e09227183624ec7f68be1171a03ac04282491439054602681078516002c5148a6b062a2e340978ccf02f2295a075c6910ed6081c2f040e58e762504580893b00ba0c3c6b7405d971a41640f7404d8012002c56085c11462267c00981a10e8225045808c1b244e0134539805d1596301412182a480bb002453986530e8224ec5f28be11462267c37a805d0b821d044a08b01244e306c072405d801217044cf8277029a01740fc828d164e178c075824c81cb1d044a08b0104a101360048ac10e822504580893b133e4b0c56385070f0e209444a92270f660b943ea897d02fe2042009c00b0026013407287411276041c004812f0ebe4d8a083c00b0e8224ec5c68be1083e25143df89411602041c2e0922718361bd45c68d8902a2054c70681ee82a32e346c48a0318d62c7c3d280fb07b9041e5358a0f020e31aa072c04d01ca0092042c0850bd6043618c8d6e81cb0b6c009800b145227f439d893b17c2401c4a287bf1fda2e344b58597003612fc50e936b26d208341a0856d0f9d021e1e489cc809b004c0058597003612fc02680af1b561d04582893b12ce273c508404d815e002c5148a2b13fa417439d920f0f0e021c49d817d02f62f845c687d512621dac58b878905be2b9a009c00900162b042e09315142e28c44cf8741089224ec4a08be117ca2c045998c1b244e01340098acb07063c946098b63180a0dac4f682a516a1004e0048a31142e2b0498a8b330882194c37a80130ebe297a009c009133e004c7898696809b00245608c1b133e4b0c7098506804309d4155401386121392005c01301f2006c005802101ca04cc37a84bf20e6002437a9237240e34ec39d804d0a7a24ec29f8be1171a51848318b5d00a222640b08a6c81cb002c099801b097e03e4009800b0042165c0268ab3220e11d4735404d80121bd491b92070e7624ec5f09461139e29b2010c01300161cec49d8be10faa04cc0048ab90dea2b1c94489ab13f633dc883823108ca319c3da400b802603e42fe800b004203944c58aa50a5215ec5f9897d0da21b3c39e893b127223bc44f8bb7009903969038d3b0a52299a010c0090016004c4cf8ab9155e1cec5b791bf0af624ec4a0893912861b043688d67176e237c0728021150a089c539402180120082072c009113e2abc2bd899f209e03945428227021903960048aaf0bfa0f6c026c57b09720134303400b8016004c07c80e50227481c08940e58026002c08f80f90e8224ec5c690631a7224e425c8585289a039208fc68b0a660d7a089c7411276)))) (q (q (q (ReplayFast.packedGroup 6 0x7400d85d50dea05544b58a29143a0d0439d8d2d1276251484c8533171a1efc050929a82ab0c9c027c01d001a031c00d8271009d054e06c8a1e829f3e9c1e581a2829b1cec1af8d4112820c3c5809469176505060be815101b31eec6f040c794ae466c526407d844e2ee2027c02720f6293a00ec475003a013c0f5822f0526031c00d80d900fa09d4188861f06020d0467d8b1b0d82051447f861481b30a4c02980db0479031e02781eb045e0a4c188801b003a0034063814108fe036411e4141803a36b4027801b0c3e00340458e5b001e006c30f84a10916022c30b93f110e218540c9840507aa03446bd81711319031e6d6861f23b6022a027c475001a165c00d85d50dea013c4b581b9143628749b48341018e12fc39e8e111276251484c8b8d0f7e4dac855811988861f3a063c341037225ac510885f0e7a384449d8939128a42645b58b8d0f7e031c8558bd4818f06e4054896b1442342442f8da91c6e02943eb8f1a809f00742fe86f5023208340e08027044e013c17f8cfb04ea2f44063914104a63c7448c873d12762f948b48c091b490466006801d0b2e006c9b481190e7a384449d893917ae19c45c68be5025e2edc9b5889d149629344f28f3106860514706828d08c21ccc88487a482334da400d80530e7a24ec097813312e6293c5258a5910be1cf4708893917ae1a0c082cda9127d025e0688096803b11d400e40fb862a24ec4a08b8d17ca2c0456e8c6b1256110c3e780ed051e09dc10d40f794c229b4170803a81ab012c49d401d803a0354117823d0526036e0f5831101b3260418040d5803a03540dc81c1033a009c113873d05fe0d2206ad36901aa25ac5108a29143a286c68483410e7a426470889450f7e51a485580a481ab0c9c9b48a4b14ae25cc52780c590be1cf47d38e1112762f5c49f820906e90286855904117a9021e5258e6914010076006801b04e200740f5822b04ba08fc041875f05a2004400385c90ed64bf44a8408386020a4c67d8133000d007623a801c80d305f40a88243109607e200ec00d003609c425f85970baa1bd439e893b128a2e3442687bf003a25ac0dc8a1d14364da49b5876b0682442c2219099007307a41b0401d928a1efc4a08c3f12762f94034801d0ca600e2034c17d038205440138227009e0a5ca3491411f4e325c0d58922807324ec0978a4b0096295a016cfa7010d007649d8941025e2c0452b8a4d0c9e212c52c400d803a07ac01c801d064600b42bd801b001a187c4f7805303ee1e1c36080db011500e6180823f007208f2016c01d06460c0474880ac803b00b400e8161144a299c18a8987001a006c034801f0e862aa46a0893b159e14d45c68917191e0352034c01b001a00b400e897d0d824fc451e402d803a0034034808302c1007600686f5005a03642bd801d037207040ce873d020a149449d89430142227c46f8bf919d23d940628bcd030500762fe801c81b3006c006805313de00b40fb861f0af603643c380cf0d82036e9f88e5b1bca438a06cc00d005a17f437a801d8a521cf449d801d01b500b606c802d0036003406c801f08ea413c7b18a4b12e603dc52c40d983421bd406c811903710366006808388ea1cf449d8be5171a020c09781ba817324ac05ac1810123323c23b85ea80e714bc2598d0c80d3413c23a8a52805b413c23a8026803f37cc49a8f34801b007c82780b9003e01a400d85d50dea00b40068aa7144a05844c38a6714160c547348d41127625042a08543171a2f94580922315ea2ecc5ea814f01b100b60398a88803f01a4016823d0646007c19181eb0a7208bc7ce8292805b01a437a802d001a05845448a2514ce02d49ee400d8dea006c03485d50e7a24ec49c8943176e237c039809102fa070457a8b6b04920a0c9c5800d03b102466cf873c80e71cf44a287bf12762e34510819d12fe298c04892231c1603dc29e8bd5023607d2016c073034200b439e893b171a020c0e480fb019100b60d086530e7a24ec5c68083019200b407dd3e1009d03260ce812f149d01ce5128161064e294a034c06900e502e6149801f064501ce115832306023a44149875f1b320b42034c069209e12fc00d85d50dea02e439e893b128224e45c68b0100e62a9c5128161130e299c5058af500961b4c70989e280e71d7c04480f301f6070c0648d9900e503261d78635019103ee4c78a2901ee2aea064cd99145630e456e40b9804e292c5008e6912762e3407d4073932629fc1e4857f105501a639e893b171a01cc512808300d23252039c73d12722edc0d086f5017201cc0b0817d052e03cc303875f009d01ce05c873d128a1efc4a08b0112762f945c6812f01f606843af808900e6032463540fba6d2294c0a08c5a81731cf449d801b0c6e0ebc5c380b901e705f41248de703f102e631b83af170e02245c68add0ce234f2044c0b914d9020e50e8a250372286c9b481d726d501ce55387d9155229e4533928505c20c5425b83e68077410440087a68037006c00581eb045e0c0416781f10d0a00ec11f8d8b029a2b7c4a98d6701e6208c0398293121202241594073a5e20d0485f910703c9006e005808b00160c440f581f1045e0c0437a80fb0526006c19d81e71b19006e005831103d607c41178301047e1bd407d82930036484c00882d1079a2b746c5895312960534484886d08ea) (ReplayFast.packedGroup 6 0x1d04696893b128a42642a08b8d0f7e41647248cfb1be20d82037c74112762f842e08b8d01d624e41af876b19c60c3c668838d0bd6343c04a405d800e05a40af91730215009629483e880370a7452b897314aa1bd40bc401994d625dc5348a4b14ce1ce449d8941171a2c0482c800e801709f4003c00b045e0c0415d80070016022a003c00b0036006401280070199006600580190c4a2ef4360805d19aa0a4a02ec00b09fd009600581eb000e01dc037400b8016416c012404ba5e20292012c00b0032001c07c8a2d037225ac01289fd0096014c05d8a1e8097002c0038a2d143a1d04978893b171a06e44b58a211a122cb46bf80a4804b002c07c8a19001600649f886c112fa11d4842400b804a033c20080250016001c0bf804b08ea410c3af81f88097070400c8007004e08746c38cfa804b001c02e804b014e01c401240a78802002c00c805300ba01c402e804b080200642fe8007132e2a0439e93dd127624e429a8b8d017200aa038c04b062a10043a08d41127614d45c68be520c60aa4035d2f1013d0176200847500960c54003874112762f5c5f2812f129a0aa452d8675121e04cc98e404b800e29bc200874112762e34831804b03f625dc02e811f0cde095c4be405d88021d040bd893a809710043988275149611d43af800714de3d5c53686750069009608a8a9080330064012822b045e08f406d8293000e03d41674019804a001c167822b0d92006426980e6804b001c012804b041a0a8c0dc81c102fa05fc14883650339012e20080250e7a017405380190b2e24ec49c8bd7171a418c025898f14d62a3486f8104809724ec5c69063128a1efc4a08b011ace2f945eb86c90f0e01ac18a8c6b15ba2bd4154844301ee2cb4038893f12c6012a035cb63127604bc5c68b6b12ee298c71b806a814f001c55e899714de2a4418a80c480bb001c4b58a29143a28b47ca8a210e82010c5b18343127625045c68d671602437c596892d0d9a2e4c91393a305ca0472025d2271dbe071c79d4025800e00940be817f05222d8c3c382270b0a11d2012c007009628b45148003145628745b183410049012e25f80190b2e1004025805d062a035439d893b128225145c68be516021efc8318c6b15ba0aa422180f7230a029c11940f7a5e21b24042813f0f9e097c1ee40d58802002c2ea8007157a265c3a080d50da61e1c2c280fa80bb001c02582ed0802002c00c8a6b14de03dc76c80d28097100400585d5097e00642cb8007034201743a0893b128225145eb8b8d17ca04bc58087bf01ee0c546358add0552110c48783430096418c088813f219e1f04578880903f61074706413f810a1f3c0fd873104ee1814913824e8223095ca1081170cdd012e49d894116022af4025925f150103de3a08941160229ac06c813301ed006600392a502222a9c00c80f5155504460038c950afe4c343af909c81eb3b6423a40e7800e0b3c11586c9047208bc0f5836f0526068402e812f04ba23e41e487ad214e433c0ae40cd8ebe0dba05dc73d12862f744a08b9d12762e3406480370176039c3b680e901da10ea05dd0cf017619bc4a08b9d04ae1f043c490f503fd0326346825b0ed6081c71940bb8d1612440de835e813f46fc08f8bf081332e340f9406b92762e3483189411602359c035866f0d163e9c066406b8d92216c1a38235266a01aa038d06321be0b74337405d89e204fa010ca55256a294a003c00708020ca200fc3c90175007602e830f22b1003e5c6906b03dd00362948a88800f007c045800705b6007c006801d019e28e42978071011612e439e858512722d6404c4007803e003400385fd003a1bd4010800f03d5008690c84b90e7a24ec49c858500562e34010835920c2033a00fc007003a006c00f809f05b2455204fc61f1a8d013e4be839b1c0101166d691da80430324510400f852608bc77f823c801b006c00385fd003a1bd4029800d0042003c06e80530c3e1ae415680448043003400d800700a627bc2fe801d0dea111406e800f811625bc94e893b12722e3450c80cf146e02e407a400d800e007c006834b0221003600d8007001a007c0ca861f13de36b4007861721c612840c983d51af63314032401f8036001c00e801f24260aaa00fc01f0555001e0278021003a050411e822f013e1d7c0034141803a013c010800d003609c412e822b07f60aca003c1eb223622ac58884b304560c441688011000e172466b883d0cc60c6c18e8277044901ce2e4893b171a1f543b486630a06379a027c01d001a165c00d85d50dea053c0a0815302e201cc39e93dd127614bc0aa804e82a7054c51441718dea036418a8171131e29f439e93dd1c2224e429a802b0302323a0b8c0d9097e05c206cca6b01b229820a7c01d001a006c2ea83db04e2068c0dc8a29143a2884297858510be2ee469b8bfb0686053a0d1c271034608340be81c1033a16145dc8fa7054a1e1c1a183cb0bfe0b4c3d941a384e201cc0d181151519068e1388073022a05c62cb85d50dea055639e897d0da60352039c07314c50286220831717a9015e50187a312822c0407b404f87ae2a32010c021052607ac117812f117208ac00e800d00ae0a4c0f5822f061609d400d8271281608f2010c01d009e028410681b902fa070411382750e8224ec5f2884d03c2325c0109469081a04ac56d40a1809e)) (q (ReplayFast.packedGroup 6 0x29c03d807101d20b5c39e893b018e00c447e83810972016407a4031971a02bc0428031261d031e003800f014e01ec07282d7005e01c407484a70c52031c91480f70806146c6da806508fa03442bb9423080903de8f88006818f02bc06340f58e7a24ec5b58b8d09921db44708a4e818f1cf4708893b1b6e2e34063876881d3129c31486e302763c64092824717c5039607280e78ce201ec1408e1081cb001c053800f28020364057873d1c2224ec6db8b8d261e0394142852f27c5039605380c681b3003c37a85fd0ca61cf449c802b0265029e007807100f6029c06c82ab01c7001c253862909e211fca32809509b6111c0b182d7030a0eac1bb90fd091a086461940d9800e129c31480d902760f9410c821706ed036600384f128ca2662053c007001e01c4253862909e20ffc02e897d0d82029c8b9816904d61c9c10a91a30dd601d2053c6291af2025202ec007094e18a4278847f030a519404a848d00ba111c0c48dad028609ac10a835280f7001c03884a7001e18a40378099005e1cf449d8b6b171a029c09c91f12452100c022832500ca109c03d826d019612e402c87690ce223f439383810d82132484440cb88fa12341be40a7801e01c404c873d12762e3405380af261e384402c8db7018f3844077873d12762dac60389390faa2e34063918b061a298c25880a5289a1b6c0ef82d4818f292c527824b14a9029e04c806f094e18a43718f191cb604cc02c87690ce204ec0928be280b30a142978058813301bc2788099005e101c15580a6817313c42538629012a064c9cf947b0b6e07146c840a789e2129c314847f030a0254246939e8133001c253862909e20ffc43e80450326025403a91ff22e62664638813a810b001c52c8cdf14a901c67d4800703ee003c31480710e7a24ec5c681230ce202144dc805f11fa47c498383ed2692021e36090e2810b18a437192131e32396c392872304da128c10785ca80e307dc00780530e7a24ec4a18b8d11be0004038930f015e1dac6db80ef010e462c1868a670b260212043ca4b14a64cfc52a829f010b4d2429e944d0db24732038c0070c521b8c909887d1e32396c0c983d123d201d41f983ed09c101be5fe800680931d045c792be8087296c6968a6e80434b6c01085291556299c4c48aa48073480c0034031a3160a12007c071006200e4007898f14ae012455e400f806200e400785d500de010c1a08b63132e03a2021c97314b62d8c08f804306860212037ca4b12ee29bc024c8ef0e75011e12c8209036d00c60188a4100624d7c0078047009217544b780b8809300c45194047946a00c601c8031066e2ee2018c039008e012404c8087000e003c01c80470092026452780310a5e01ba04cca4b12ee29b4142814c80df15bc17e8d408093001c0238039001e3594024806f010f1cec1a0893b128a029c5c687bf23162e7c206904128d242ac221934480df00e44b9864f14b2021c500894100e62c043418681233e0212024c00f008e00e453686d316de02641388a66808f001c37a8039001e17543298bad008e0124018873d06820c1449d8945014e2e343df911f23162e7c4bf806e806300e44b98a4f010e14bc2598bd71a820c5c18c840d15ea02143a4907d00610126525897714c60a142598d4106be1cec186830f12762f5c5ea8031081a51a417180cb0f65011e007869b0ca61bd401c85d51a7a1cec49d8b8d081a026457a87791226031c074918b008e012434a40c78d3634f4063409981b200e601c80e3131e295c5358337157a03940738a8d0e7a12c449d893916b20262073c59708c60c1425f873b1a5a384484c868b0f9d038e01c81331b0a4c74001806114dd00e607180e7131e295c5358337151a0c1439e885f221624ec4a280a7109a1efc01c40e781c61cec49d8b6b180e04cc39d8941160224ec3ea8b8d16d6038c00785d501ce3e9c36985c90f4e410484480b3046a1de44868e3711322ecc20c866281cf4c7452c8a6d132602e2071c00701c6003c06984bf0dea039c6b28bad26be0eea073c73d000225143df893b171a165c00785d501ce295c5358337141e49248c580a71a360462073c73d0002250461f859701ce51a40748a03005a2982074c3410171039e2cb8a4b1402293457a802c81c7038c072ca5714d60cdc55383051e3e3922071d3490da604cc4b840dba09a086a06acc77000d03364b788ef148900960058024818b002c0ad902a801f003c038c027038233ec03e81330485003e0078ab11cd62d8c39e8e6b13162954534893b128a029c5c687bf00e2091205ccb630e7634b449d8945014e2e343df8071a3164104037d0ab08862f52007c00f131e295c535833700370c1439d8d2d00e224ec05381d7171a41648c58bb90d1e1f3a007c5c10e7624ec4a08be1171a2c0420f80eb1836003c00d81ef0a3a029c531401b949646ec1f88a4e801f1cec49c85c112822c049138c1b12762f845c680eb083e3fb4426801b01ca003c037867b0f8207bc411830f1a82038c05c873309d64cdc17a8131181d02e65db884d0b8222fc66d813710220bcc301878509dd029e1a09098803712fc39d85c112822c049138c1b12762f845c680eb083e25143df894317ba3fb4525801b0f6607bc43c83191a8203b41ee80e9017e10ec0d581a90bc63a340da4095800e13c40d84071860a) (ReplayFast.packedGroup 6 0x29a200cc007001e00646668d65003e1ce449d894117c22e34580841f0592292c00e8a68803f003c15b847f004e015400782c90e72250461f85970dea003c52594691f4e007a013c00709e206c4a32818702be111c13581d08033006411b800e8033003c00c801b8592070200cc007001e35941648018801f003c00d807c801f006c007817f026607e41139106801f003c019804300520aac00d80cf000e003c01980430036187c013805f0382012c67d86c10c2e438c0bb8067028a0ac2025c0070052187c07b89ef00ca02ac24d84e30752025c0c9877b18ba470c65a40438036089c5dc801b038200cc0078027019e014c0ce861f01ee48a40328133008a09040b080cb19f60c0c04340338036009c0e08033008601f400d810702a204cc067801b0382009c3a0893919f607e436d8597044e2f447248941187e1bd4106800f0f8201bc0268037139a1ea427382e68067006c1138bb90036089c0138033033a0a0c0e0873d12762f84083820d026607e413f8fdf01ad010e1248e488067006c113800f0066026402e80e2806709243c540218bd61f5c282401b800e003c010804b00361cf449d8b8d00b200cc29787690ce25004021911f04162dac259835701090166025801b0e7a25046b3893b171a016496c87690ed603bc0998db71dc21b148838d291aae0d5487a897700f10166003800f0042012c00d873d128a1efc49d884d171a19c4a00813326ce016497187671dc214749848341292e0d841b18eef132e07a200dc00f0036008401482ab0042012c00780611c220204708873d12762e343b480ef12862f744a08c3f173a003c00d8021005236dc49c80710b2e1bd42ea8001012a462c0548a611406298c01b85410cde1b3441988a31016016c06284c10ba2081204ac0ef0c3e1bd45258a4d149e280418b854100a222a402d8381098e17dc21d814506ba39f2004c0070c3e422c47e92eb00110206003805f050101c66ba812280c3001c010801b0096003c30f908b005203dc338940111fa4bac030800926be001c47e94010c3e1e243608e39212a104484981968013187c07b847d1e6223f4177848d0196101403283a7001101860fb8cc30951012e030804b00e2078a03fc00700be5004459826508a600f403281d30442066a038c6530102012c007802100fe1d0449d8b8d25b20184000807080ff001c312816d242e02ac03f40858e8225143df88ef14962804978825f1ea2027a040c00700960084007867128021d04000893900c217f4015807191de01c2025c0610042006c025800e80f707dc25440619aea0184099807b097e006c9b392d90ed603bc6db86c50e7a25046b39495197a3f1c6ab800117890186003800f004201ec099801b0ce250043a0893b171a4d9c3b392e3043e52544a287bf00021624030867501762842030c059158629bc509868300c2274203fd329054d01ee003800f0042187c07b89ef00ca02ac24d84e307521cf449d8b8d012e059c3bd891d1e6101e625880a480e3006c0008a5b149a02ec50040598d161a04561404b855600a630f80f70dc637cc79a8b87138607b42ba861880430084057801b005201243a0835f01de24ec4a08be1171a359ca308db700964b64a4a86c519ee12fc1348d57197a1bfc2818bc48053008400d80290516012e0578be1171a1dac6db804b060a298453482bf14c5012e52a85c3040100a601486f5004202bc00d800f0bfa1d041af893b127214d45f08b8d28c21dac6db804b23160c3405a8a608097292c0d78317012100a601080af00361cf4708893b1b6e2f845c68cc128c24b7429184bf0b8626dc07083810b2e0e22010c01b01b204cc007874112762e3496d852f17c224e432985fd005200c4477804b00422802025c007001e03640998bfd010900a60148a80806725fc03d403196be5182010c00b12e600cc52a400d8a5e003200dc00f0036014c018804b0e7a24ec5c6936700b2003c00d805300621cf4025893b171a2dac60393671dc2150c010821f0aee148c311807100f209e42024071801e006c029803100e21cf449d8b6b180e012c5c693671dc2150c010807f0b2e0f6c3b580a725b101e6003867104ce17cc1d683a302de059c068806480e3001c025801b0062003c02f940126be19c439e8e11127636dc5c6910725b1012e007801b00a604cc25c873d12762e3402c87690ce250541c080f48043003c00d80530062012c52d401b8062006c010929d12762e3495f936125922912010c1330332006e010800f00de01c439e893b17c2518400d873d12762e341af876b01de048c2cb83db0096462c1868a030102298a025ca4b149e46ec6bf804a803700c400d8a5a80e300c4007806f004233b439e834d12762dac603801b0d0a39ac0d3401b80622ad453780610035008601880c703c6001c00780310e8224ec5c692db0a46031c0108095032613c449c89411ace080c2fe865300e200ac03c86170c3a0f4c96683f528aa137203cc6c100f21bfca3d908c80e3003c063865300621d0449c85fd000201c401540c780621d0449d8b8d25b6148c09980af009236dc03f84f109b60e040c58daf067d01fe07e807e80f701ec52740a7861a03bc39e893b0faa029c3628cf7220e0b7c16a40a7951e020450840858e820334519407b91de2a42038c8ef19d900c6073800f01ca))) (q (q (ReplayFast.packedGroup 6 0x186c240844d09c5007e01e811f0e8225046b3893b171a003c16d801f1bf6353c36280ef007500f60118a90803f1d0449d8b8d001e0b6c5618a8f023e447c00f90608017047c6fd8d4f0192002a01dcd570155007e00f8094805b0004086802c806b001c30f86e302722e1c2088614805b35fc03540278a5e447c83080a11f65005600a80fd001e4c34269400394d629b40018a6e802b005407e802d0e8224ec5b58bb1097e24e45c68a3500b21d0449d8b6b1762009c521402d81fa00543a0893b16d62ec425f8939171a003c16d802d006a0164013c741159e24ec5c68b2d12822c042e49227004d00d63a0893b171a2cb45b58bb1128a1efc4a08b9d15762bd425880a5062e07d411490ab067a00d450880b7008d00d602d82ae805b25045808a6b14da3e9c01d40278f4a1f04647835f1c22150425740158e8225045808005001e03f400a8a8d12fe4d3c5478a3900aa1e9c7d380b301c616f45034015801e001401880fd0dea1d0449c8bb7005200fc2cb8271006a00040868027141e2aec53e8acf002a00dc01e402792822c0457a8711005a1b4c013403f811225f409087d8807b1d044a18bdd000225045ce893b171a01b43a487a510261f8c774803d2132028c647835d1c2100f61aa835b0eda02fc07680a2805b250461f802d14fd00d600782db00ae29aa018c05d0c6e03e435586b900fa027a013c94116022bd45d9807280471d04000893b171a2dac00782db0a5e12cc88f835f1f664d542208094803f12cc084401d81fa03ca00cc11721a20d9a002c00503820b2401480190bfa03f40fc8107001e0b6c3a0893b1272227c5db80bd009a12e42c28bb91bfe302c5ac944d03060cf40678779024e0ad40408885079e05dc0a483db0561006607e8029000a090c4be4005804600a407e80af003e00142fe800f05b608dc3a0835f009224ec49c85350a662f840188019062e17ac035801c804700a407e801f000a01bc0ea401f81fa02bc37a80050bfa003c16d8023046e1d041af893b12722f845c694610ed603bc0148533003e00665018a69003229b2011c0fd015e1bd400285fd00521ce449d893904522f845c69461198201bc29a8533146a007e18b85eb003b06bc0154019816202aa002c02901fa36ac0578005046e007400c874106be3844622893b128214cc29a831700462c042f581ef035e2aea00cc005046e29a43a0893b17c2107c5c68dab015e003c16d835f045203ac7c4800b81de02aa002c00b034200140578dab00321bd407d801f006a0a1c3a0804906be33cc18c8317127624e42a080c717c22e340968d0f107900660028dab015e002c0d08739045224ec4a08bd717c22e343ea8b01083e330401f80ef003214bc2a0831700a2226401e80270bbe0e34622841304c204ac0634027800a02bc005822903421ce449d8be1083e00fc00c8b8d1982150449c894116022f5c01e817900b100160058005003e098c013852f0265009e131873912762e345b58e3709622f8420f893912822c0400782db0ed226c41b8809504162d644968079214a017a002c00b0e7224ec5f0841f0ca6068437a803f00521ce449d8be1083e2504580889f171a2dac49c800f05b6041425c852f2236447c0158b2d062e13243b4844108e22f540288703000a52642eb88990fee11b42348026807f298c545810b1519009e20d84aa803336ac057800f05b61ce4114893b17c22e343ea841f1982150c2a080ab01d607f45588ab324a24df2005c0ff034203f46d5800b00b6009c00c8034801736ac25f8093253a0d7c49d893917c22e3420f876b01de28fc7c480eb0bc2031c096883d0016165c25c80e080174a7449d8be1083e2e34049835f1b5628f429e8a3f06be1dac07784bf01d6002c2f0803f0d9a031c12a8879000a0f6c1cb402781fa36ac07f800f00b602a408880270e72006492d8940822336ac00c8174806b2ad45588003156500766d58ab324a2007401a403f86be1d04291893b007e136a085c2c902f1041639c894116020412013d173004d041600782db14d205ac53540ff815e03f63af800e81f72a340018a8e80bf2ad455e8691163d001e02f80068017002c0b240f993be001a07ac56f000d039e5d6800681cb518c00340e38476001a06cc1bf000d035e005827a80eb01d400340d1a8ca001a051c00b014503368458006818f002c0ab40c58cd6001a05dcc71000d02d68d180068157002c18f40a98396001a053cb21000d027e97f8006812b002c4744087a24a001a042c51b000d0206005880280fb02ac00340718532001a033c00b02b50186153800680bb05b4003405b859a001a02cca8d02b22aea02aca75262249f43d64043825a06ca01ecdab14d22ac45598317244e12f2019c67101d202ba018c031132d00a623a800e8033001c1148f231889003e0078237000e003c15b8093005200640b6866b0ade017c11180ff199a044c8988219006600f41d981cf0e722c840bb894108f6104a019c007001e024c0df80188053001c0078093056e00640b6866b037e15bc1268b09015600f403a87c702250066003800f012600645fe801f85920a1a00cc00f012600641d0800e80370b2c0264019801e024c0078237001e006c0078019199a003c15b873912762504580803916d6301c5c6800f0592292c5348a6320b238dc0f7401d8592) (ReplayFast.packedGroup 5 0x5dc0ed802b00520e044db8f2111ea035c40f80428057000c00583cd00220b440f885d30cd214d429989070f7a4aaa014c585081610541bf83bd1bfe2ee445e8343187e248a013c00300160f3400881f10a2a174c462853516aa2102012c07105f20aba011c075000607c427191770702018c4db817315fa01844a982fd0535007e00e801b001e18a403784a709e200bc20384090b0a02e48b984d90f0e02ec05a8c52803b11d4006401b8006002c0008323001a07c4180811b07c2064423a852909720054697814b11ae0c5c04d400d8006022c001829306020d0400d833b003a003c04c825d039a000c005800103e20d0418282d100220f3409e8cfb001a254c4ab86d907221ffc237401d8006002c149832300360cec1808341058a465c08180de8037000c045801980de003a00ac00307c213da007c003002a00642c2800e8033000c04e801588ea000c041400f84561d7c6f382d0801b002c9b9918a8017000c0f5400580fa0352001c003019e0034001800b033a08340028007009a006c0e087411276250449c894516d6359c5db87bf001e05fc978825f01fa07e414a8cf71dbe19e421e8963003219ba007c00f009e11d2006c00301fa090c4be800303822b440be80fd03f22bd44a08b010b92489c03688131bce278c41288950f4e090c49d87d5041a036c109400b8006033c00180050016014c0a885d5001e001c23a80fd009a006c0fc803703821d0c4a08d67173a2b3c48b8807001a05fc14a82890cf232bc0948066801b000c00580fd03f20014003801b0e86003c23a81c1159e245c3ef894317ba25045ce805302a2013401b84bf0c3e27bc07b808700ca037403e80a300c205140db835b1771002e005800302fe05f476c80fd0016000c0e082c9000a0034069920d04610036001801c8017003c002800303821d7c5688941160201a413880f28007001400582b7003e005400582b7046e024c01480230406000c00280f505fa031405380d9011a09cc00689b08047001415b8039046d000e1648002802b002c15b8005002a007e0728236802b00a400a80fd031d00560058005001e00c411b400b81fa00a40058015000200ac00f4015801600a407e8741000a000449d8b8d16d6175437a8015021a00ec0138a8e802b008c531400b805203f43a08005002a000449d8b8d17ae24e4029802500fe002c015c10d0e82000449d8b8d005a00ec561400b8e8225045ce893b171a003c16d8a6d140629840058a6e804b187c07b89ef00ca0374029800f00621bd42fe8025005600ee0d78091191e04d2012c00f010e019403e8061028a280c53080250ff2299c0bb917301a2)) (q (ReplayFast.packedGroup 4 0x2c0018301000a003c1379213034a0cec019825d0786000c005800103e2001413781a50b2e1a3c11e800d0a5e1bd416280371f66117c4588013187e1312006c0030116000c002830100320cec1628133015a000c005800105a208f425881f1027a0d0467d895112a6255c36c888b0ffe1efc869804100410016001808b002e0034007861f01ee006c8b989ef00ca001402984e307523b0c0c991ff011e1a6c2f7809f0555005e006800f0c3e03dc00d917313de01940028053002e138c1d48097010a245416b401b8006022c005800306460c04006800f0c3e03dc4f78053000e01ec33880170a5245ba00bc00f001a014c23a804a801b000c045801d001e00345df8d90801b000c00581f1001e0074037833b09721614006875f05a200441e680170a461e1c3b485d30db21b6c4a8841716aa17840a48434802f000c005800d001e1d7c1e6801105a207c400f825d003a01bc19d803706020b1400d8023002e138c1c083a5013e0514080818d06aa2ee200bc003001a007400f825d001e01bc19d875f05a2006c0088023177e0da401b8301058a12e42c285970dea01f4012802b018203c400b810f004e00a426b83790b6e1c742dc87130c29009e001800b0022174c29980268057000c0008369079a004416881f10972161416d82b505f6) (q (ReplayFast.packedGroup 3 0x6001808b0006002c0008005047a001c12e800d001e187c07b801308fa12c4180803508ea0024168801105261ae418283412316392467d80dd12a2252c2bb85890d82222c4ad8871118e008420281dd01820bca003c003000e022a00ac013001a003c34d80e701d1001e006800f0c3e03dc9148065002600140038035008a0c9406583031b4e00bc3e140138016000c1808005047a0c8c0d2853900221da44aa88df00290036001808b0016000c002823d001a14bc00980190786272c7d940198026003400bc00b0006003c03786290602001411e852f0ed225444aa888b178e237c4768381002a129c63193c88027) (ReplayFast.packedGroup 2 0xa000c00080c308ea00140018001052601dc27f40058ebe000c149814706010006001800b06020034007861f01ee001411e84b1000214bc2c28e490526001c066878b12fa022c19e86c1006a067c871949d077a0842003c0030002005400880170115))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472455 : (runProg 6 (evenMask 217) (s2472455,get4 s2472455 0) p2472455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2075 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h11 h12 h43 h44 h52 h58 h63 h64 h96 h125 h191
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u75 := (R u11 Z474 11)
  have u9 := (R u43 (R u12 (R u11 Z478 11) 12) 43)
  have u15 := (R u43 (R u12 (R u11 Z481 11) 12) 43)
  have u27 := (R u43 (R u12 (R u11 Z484 11) 12) 43)
  have u76 := (R u12 Z527 12)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have good : Claims4 f s2472455 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3479,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u6 Z1069 6),Z4034,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1847,Z2613⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3642,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1271,Z4109,Z1271,Z1271⟩,(R u71 Z2003 71),Z2761⟩,⟨⟨(R u70 Z677 70),Z3792,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1483,Z2276,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3918,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1693,(R u63 Z2390 63),Z3199⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3517,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u70 Z1103 70),Z4052,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1878 u5 5),Z2675⟩,⟨⟨Z440,Z3689,Z440,Z440⟩,⟨(R (R Z1317 u89 89) u122 122),Z4137,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z2045,Z2783⟩,⟨⟨(R (R Z786 u76 76) u96 96),Z3828,(R (R Z786 u76 76) u96 96),(R (R Z786 u76 76) u96 96)⟩,Z1505,(R Z2324 u105 105),Z2904⟩,⟨⟨Z951,Z3936,Z951,Z951⟩,Z1721,(R (R Z2458 u44 44) u64 64),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3564,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u71 Z1146 71),(R Z4071 u27 27),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1924 6),Z2691⟩,⟨⟨Z580,Z3733,Z580,Z580⟩,⟨Z1390,Z4156,Z1390,Z1390⟩,Z2122,Z2806⟩,⟨⟨(R u65 Z830 65),Z3862,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u63 Z1538 63),Z2346,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z982,Z3981,Z982,Z982⟩,(R u43 Z1748 43),(R u57 Z2490 57),Z3341⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3613,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1184,(R Z4090 u96 96),Z1184,Z1184⟩,(R u7 Z1968 7),Z2712⟩,⟨⟨(R u6 Z641 6),Z3763,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1431,(R (R Z2167 u105 105) u122 122),Z2829⟩,⟨⟨Z875,Z3900,Z875,Z875⟩,(R Z1609 u64 64),Z2368,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z1022,Z3999,Z1022,Z1022⟩,(R (R Z1820 u44 44) u52 52),(R (R Z2563 u52 52) u58 58),Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u6 Z1076 6),Z4039,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1851,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3653,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1286,Z4115,Z1286,Z1286⟩,Z2016,Z2766⟩,⟨⟨(R u71 Z720 71),Z3806,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1487,Z2287,Z2886⟩,⟨⟨Z928,Z3924,Z928,Z928⟩,Z1698,(R u63 (R u43 Z2399 43) 63),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3524,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u7 Z1116 7),Z4057,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1902 u69 69),Z2679⟩,⟨⟨Z457,Z3696,Z457,Z457⟩,⟨Z1353,Z4142,Z1353,Z1353⟩,Z2059,Z2790⟩,⟨⟨(R u1 Z795 1),Z3832,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1514,Z2332,Z2909⟩,⟨⟨Z957,(R Z3950 u27 27),Z957,Z957⟩,Z1727,Z2467,Z3320⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3570,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u71 Z1153 71),(R Z4075 u27 27),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1938 70),Z2695⟩,⟨⟨Z607,Z3741,Z607,Z607⟩,⟨(R u12 Z1394 12),Z4162,(R u12 Z1394 12),(R u12 Z1394 12)⟩,(R (R Z2138 u44 44) u58 58),(R u63 Z2811 63)⟩,⟨⟨Z849,Z3868,Z849,Z849⟩,Z1571,Z2353,Z3097⟩,⟨⟨Z990,(R Z3985 u27 27),Z990,Z990⟩,(R u43 Z1754 43),(R u57 Z2499 57),Z3373⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3617,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1196,(R Z4095 u96 96),Z1196,Z1196⟩,(R u7 Z1976 7),(R Z2725 u61 61)⟩,⟨⟨(R u6 Z648 6),Z3774,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1440,(R u43 (R u11 Z2183 11) 43),Z2844⟩,⟨⟨Z882,Z3906,Z882,Z882⟩,Z1640,Z2374,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z1030 u5 5),Z4003,(R Z1030 u5 5),(R Z1030 u5 5)⟩,(R (R Z1824 u44 44) u52 52),Z2579,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3501,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u70 Z1089 70),Z4043,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1860,Z2630⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3660,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1293 u58 58),Z4119,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z2023,Z2771⟩,⟨⟨(R u71 Z732 71),Z3816,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1492,(R Z2300 u61 61),Z2891⟩,⟨⟨Z937,Z3928,Z937,Z937⟩,Z1705,(R (R Z2431 u107 107) u127 127),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3545,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1124 7),Z4061,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u6 Z1909 6),Z2683⟩,⟨⟨(R u12 (R u11 Z528 11) 12),Z3712,(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,⟨(R (R (R Z1372 u75 75) u89 89) u123 123),Z4147,(R (R (R Z1372 u75 75) u89 89) u123 123),(R (R (R Z1372 u75 75) u89 89) u123 123)⟩,(R u57 (R u43 Z2067 43) 57),Z2794⟩,⟨⟨(R u1 Z804 1),Z3839,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1526,Z2336,(R u57 Z2927 57)⟩,⟨⟨(R Z974 u52 52),Z3958,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1736,Z2475,Z3324⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3595,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1163,Z4081,Z1163,Z1163⟩,(R u70 Z1949 70),Z2699⟩,⟨⟨Z613,Z3746,Z613,Z613⟩,Z1410,(R (R Z2143 u44 44) u58 58),(R u63 Z2815 63)⟩,⟨⟨Z858,Z3876,Z858,Z858⟩,(R (R Z1584 u96 96) u127 127),Z2357,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z999,(R Z3989 u96 96),Z999,Z999⟩,Z1775,(R u57 Z2506 57),Z3380⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3623,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1214 u96 96),(R Z4099 u96 96),(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u71 Z1988 71),Z2753⟩,⟨⟨(R u70 Z661 70),Z3780,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1451 u61 61),Z2260,(R Z2856 u127 127)⟩,⟨⟨Z892,(R Z3910 u27 27),Z892,Z892⟩,(R u1 Z1653 1),Z2379,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R Z1054 u69 69),Z4007,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1828,(R (R Z2588 u113 113) u122 122),Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3510,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u70 Z1097 70),(R Z4048 u27 27),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1874 u5 5),(R Z2643 u113 113)⟩,⟨⟨Z421,Z3670,Z421,Z421⟩,⟨Z1307,Z4133,Z1307,Z1307⟩,Z2034,Z2779⟩,⟨⟨Z755,Z3824,Z755,Z755⟩,Z1497,(R u125 Z2312 125),Z2897⟩,⟨⟨Z947,Z3932,Z947,Z947⟩,Z1716,Z2437,Z3307⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3555,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u7 Z1130 7),(R Z4066 u27 27),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1918 6),Z2687⟩,⟨⟨(R u12 (R u11 Z533 11) 12),Z3718,(R u12 (R u11 Z533 11) 12),(R u12 (R u11 Z533 11) 12)⟩,⟨Z1386,Z4151,Z1386,Z1386⟩,(R u57 (R u43 Z2076 43) 57),Z2801⟩,⟨⟨(R u1 Z811 1),Z3858,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1531 u96 96),Z2341,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z978,Z3970,Z978,Z978⟩,Z1744,Z2484,Z3333⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3606,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1174,Z4085,Z1174,Z1174⟩,Z1958,Z2704⟩,⟨⟨(R Z628 u69 69),Z3759,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1427 u76 76) u96 96),Z2161,(R u63 Z2820 63)⟩,⟨⟨Z868,Z3881,Z868,Z868⟩,Z1593,Z2361,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z1003,Z3993,Z1003,Z1003⟩,(R Z1798 u107 107),Z2548,Z3386⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3635,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u57 Z1234 57),Z4105,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z1997 71),Z2757⟩,⟨⟨(R u70 Z670 70),Z3786,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u125 Z1458 125),(R (R Z2271 u76 76) u107 107),Z2863⟩,⟨⟨Z899,(R Z3914 u96 96),Z899,Z899⟩,(R u65 Z1670 65),(R u43 Z2383 43),(R u125 Z3188 125)⟩,⟨⟨(R u6 Z1060 6),Z4011,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1837,(R (R Z2592 u113 113) u122 122),Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3481,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u6 Z1071 6),(R Z4035 u96 96),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1848,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z315,Z3645,Z315,Z315⟩,⟨Z1272,Z4110,Z1272,Z1272⟩,(R u71 Z2004 71),Z2762⟩,⟨⟨(R u70 Z679 70),Z3801,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1484,Z2278,(R Z2882 u52 52)⟩,⟨⟨(R (R Z922 u3 3) u27 27),Z3921,(R (R Z922 u3 3) u27 27),(R (R Z922 u3 3) u27 27)⟩,Z1694,(R u43 Z2393 43),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3519,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1105,Z4054,Z1105,Z1105⟩,Z1883,Z2676⟩,⟨⟨(R Z446 u9 9),Z3690,(R Z446 u9 9),(R Z446 u9 9)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4138,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z2049,Z2784⟩,⟨⟨(R (R Z790 u76 76) u96 96),Z3829,(R (R Z790 u76 76) u96 96),(R (R Z790 u76 76) u96 96)⟩,Z1506,Z2329,Z2906⟩,⟨⟨Z952,Z3942,Z952,Z952⟩,Z1722,(R Z2459 u64 64),Z3317⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3566,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u71 Z1148 71),(R Z4072 u27 27),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1925 6),Z2692⟩,⟨⟨Z590,Z3735,Z590,Z590⟩,⟨(R u12 Z1391 12),Z4158,(R u12 Z1391 12),(R u12 Z1391 12)⟩,Z2124,Z2807⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3863,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u63 Z1543 63),Z2348,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z985,Z3982,Z985,Z985⟩,Z1749,(R u57 Z2493 57),Z3351⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3614,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1186,(R Z4091 u96 96),Z1186,Z1186⟩,(R u7 Z1971 7),(R Z2721 u61 61)⟩,⟨⟨(R u6 Z642 6),Z3764,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1434,(R (R Z2168 u105 105) u122 122),Z2833⟩,⟨⟨Z876,Z3901,Z876,Z876⟩,(R Z1610 u64 64),Z2369,(R (R u125 Z3155 125) u127 127)⟩,⟨⟨(R Z1025 u5 5),Z4000,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1821 u44 44),(R (R Z2565 u52 52) u58 58),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u6 Z1077 6),Z4040,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1852,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3654,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1290,Z4116,Z1290,Z1290⟩,Z2017,Z2767⟩,⟨⟨(R u71 Z721 71),Z3810,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1488,Z2289,Z2887⟩,⟨⟨Z929,Z3925,Z929,Z929⟩,Z1699,Z2410,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3525,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u7 Z1118 7),Z4058,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1903 u69 69),Z2680⟩,⟨⟨Z466,Z3707,Z466,Z466⟩,⟨(R (R Z1369 u75 75) u89 89),Z4143,(R (R Z1369 u75 75) u89 89),(R (R Z1369 u75 75) u89 89)⟩,Z2060,Z2791⟩,⟨⟨(R u1 Z798 1),Z3833,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1516,Z2333,Z2910⟩,⟨⟨Z963,Z3952,Z963,Z963⟩,Z1730,Z2469,Z3321⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3589,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u71 Z1155 71),(R Z4077 u96 96),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1941 70),Z2696⟩,⟨⟨Z609,Z3742,Z609,Z609⟩,⟨(R u12 Z1395 12),Z4163,(R u12 Z1395 12),(R u12 Z1395 12)⟩,(R (R Z2140 u44 44) u58 58),Z2812⟩,⟨⟨Z850,Z3873,Z850,Z850⟩,Z1572,Z2354,Z3098⟩,⟨⟨Z992,(R Z3986 u27 27),Z992,Z992⟩,(R u43 Z1760 43),(R u57 Z2502 57),Z3375⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3619,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1202,(R Z4096 u96 96),Z1202,Z1202⟩,(R u7 Z1977 7),(R Z2726 u61 61)⟩,⟨⟨(R u6 Z650 6),Z3775,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1442,(R u43 (R u11 Z2185 11) 43),Z2845⟩,⟨⟨Z884,Z3907,Z884,Z884⟩,(R u1 Z1644 1),Z2376,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z1041,Z4004,Z1041,Z1041⟩,(R (R Z1825 u44 44) u52 52),Z2580,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3505,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u70 Z1091 70),Z4044,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1863,Z2639⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3661,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1294 u58 58),Z4120,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2025,Z2775⟩,⟨⟨(R Z735 u75 75),Z3817,(R Z735 u75 75),(R Z735 u75 75)⟩,Z1493,(R Z2301 u61 61),Z2893⟩,⟨⟨Z939,Z3929,Z939,Z939⟩,Z1707,(R (R Z2433 u107 107) u127 127),Z3301⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3546,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1126 7),(R Z4063 u27 27),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1912 6),Z2684⟩,⟨⟨(R u12 (R u11 Z529 11) 12),Z3713,(R u12 (R u11 Z529 11) 12),(R u12 (R u11 Z529 11) 12)⟩,⟨(R (R Z1373 u75 75) u123 123),Z4148,(R (R Z1373 u75 75) u123 123),(R (R Z1373 u75 75) u123 123)⟩,(R u57 Z2070 57),Z2796⟩,⟨⟨(R u1 Z806 1),Z3840,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1528 u96 96),Z2337,(R u57 Z2928 57)⟩,⟨⟨(R Z975 u52 52),Z3962,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1741,Z2479,Z3327⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3596,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1168,Z4082,Z1168,Z1168⟩,(R u70 Z1950 70),Z2700⟩,⟨⟨Z618,Z3749,Z618,Z618⟩,Z1416,Z2154,(R u63 Z2817 63)⟩,⟨⟨Z860,Z3877,Z860,Z860⟩,Z1588,Z2358,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z1000,(R Z3990 u96 96),Z1000,Z1000⟩,Z1778,Z2511,Z3382⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3629,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1215 u96 96),(R Z4100 u96 96),(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R u71 Z1991 71),Z2754⟩,⟨⟨(R u70 Z664 70),Z3782,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1452 u61 61),Z2261,(R Z2858 u127 127)⟩,⟨⟨Z894,Z3911,Z894,Z894⟩,(R u1 Z1656 1),Z2380,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z1055 u69 69),Z4008,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1830,(R (R Z2589 u113 113) u122 122),Z3443⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3512,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u70 Z1099 70),Z4049,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1875 u5 5),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u12 Z433 12),Z3675,(R u12 Z433 12),(R u12 Z433 12)⟩,⟨Z1309,Z4134,Z1309,Z1309⟩,Z2035,Z2780⟩,⟨⟨(R u12 Z758 12),Z3825,(R u12 Z758 12),(R u12 Z758 12)⟩,Z1499,(R u125 Z2316 125),Z2899⟩,⟨⟨Z948,Z3933,Z948,Z948⟩,Z1717,Z2439,(R (R Z3312 u96 96) u127 127)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3559,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u71 Z1139 71),(R Z4068 u27 27),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1920 6),Z2688⟩,⟨⟨(R u12 (R u11 Z535 11) 12),Z3719,(R u12 (R u11 Z535 11) 12),(R u12 (R u11 Z535 11) 12)⟩,⟨(R u12 Z1387 12),Z4153,(R u12 Z1387 12),(R u12 Z1387 12)⟩,(R u57 (R u43 Z2078 43) 57),Z2802⟩,⟨⟨Z814,Z3859,Z814,Z814⟩,(R Z1533 u96 96),Z2342,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z979,Z3972,Z979,Z979⟩,Z1745,Z2485,Z3335⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3608,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1176,Z4086,Z1176,Z1176⟩,(R u7 Z1962 7),Z2706⟩,⟨⟨(R Z631 u69 69),Z3760,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1428,(R (R Z2164 u105 105) u122 122),(R u63 Z2821 63)⟩,⟨⟨Z870,Z3896,Z870,Z870⟩,Z1595,Z2362,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z1004,Z3994,Z1004,Z1004⟩,Z1799,Z2551,Z3388⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3637,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R (R Z1237 u9 9) u27 27),Z4106,(R (R Z1237 u9 9) u27 27),(R (R Z1237 u9 9) u27 27)⟩,(R u71 Z1999 71),Z2758⟩,⟨⟨(R u70 Z673 70),Z3787,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1475 u89 89),(R (R Z2272 u76 76) u107 107),Z2869⟩,⟨⟨Z902,Z3915,Z902,Z902⟩,(R u65 Z1673 65),(R u63 Z2385 63),(R u125 Z3192 125)⟩,⟨⟨(R u6 Z1063 6),Z4012,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1839,(R Z2593 u122 122),Z3471⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3483,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u6 Z1073 6),Z4036,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1849,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3651,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1274,Z4111,Z1274,Z1274⟩,Z2005,Z2764⟩,⟨⟨Z682,Z3803,Z682,Z682⟩,Z1485,Z2280,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3922,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1695,(R u63 (R u43 Z2394 43) 63),(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3521,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1110,Z4055,Z1110,Z1110⟩,(R Z1900 u69 69),Z2677⟩,⟨⟨Z453,Z3692,Z453,Z453⟩,⟨(R (R Z1319 u89 89) u122 122),Z4140,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z2051,Z2785⟩,⟨⟨(R (R Z791 u76 76) u96 96),Z3830,(R (R Z791 u76 76) u96 96),(R (R Z791 u76 76) u96 96)⟩,Z1512,Z2330,Z2907⟩,⟨⟨Z954,Z3946,Z954,Z954⟩,Z1724,(R (R Z2460 u44 44) u64 64),Z3318⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3568,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u71 Z1150 71),(R Z4073 u27 27),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1926,Z2693⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z3737,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,⟨(R u12 Z1392 12),Z4159,(R u12 Z1392 12),(R u12 Z1392 12)⟩,Z2126,(R u63 Z2808 63)⟩,⟨⟨Z845,Z3864,Z845,Z845⟩,(R u63 Z1549 63),Z2351,Z3095⟩,⟨⟨Z986,Z3983,Z986,Z986⟩,(R u43 Z1751 43),(R u57 Z2496 57),Z3352⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3615,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1187,(R Z4093 u96 96),Z1187,Z1187⟩,(R u7 Z1973 7),(R Z2722 u61 61)⟩,⟨⟨(R u6 Z644 6),Z3767,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1436,(R Z2169 u122 122),Z2838⟩,⟨⟨Z878,Z3902,Z878,Z878⟩,(R Z1612 u64 64),Z2371,Z3158⟩,⟨⟨(R Z1027 u5 5),Z4001,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1822 u52 52),(R Z2566 u58 58),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1079,Z4041,Z1079,Z1079⟩,Z1857,Z2626⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3656,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1291 u58 58),Z4117,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z2019,Z2768⟩,⟨⟨(R u71 Z726 71),Z3811,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1490,(R Z2297 u61 61),Z2888⟩,⟨⟨Z931,Z3926,Z931,Z931⟩,Z1701,Z2412,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3531,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u7 Z1120 7),Z4059,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1904 u69 69),Z2681⟩,⟨⟨(R Z468 u76 76),Z3708,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4144,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z2061,Z2792⟩,⟨⟨(R u1 Z800 1),Z3835,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1517,Z2334,Z2911⟩,⟨⟨Z972,(R Z3954 u96 96),Z972,Z972⟩,Z1731,Z2472,Z3322⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3591,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u71 Z1156 71),Z4078,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1944 70),Z2697⟩,⟨⟨Z610,Z3743,Z610,Z610⟩,⟨Z1403,Z4165,Z1403,Z1403⟩,(R (R Z2141 u44 44) u58 58),Z2813⟩,⟨⟨Z854,Z3874,Z854,Z854⟩,(R (R Z1582 u96 96) u127 127),Z2355,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z994,Z3987,Z994,Z994⟩,(R u43 Z1763 43),(R u57 Z2503 57),Z3376⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),Z3620,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15)⟩,⟨(R Z1210 u96 96),(R Z4097 u96 96),(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u7 Z1978 7),(R u125 Z2728 125)⟩,⟨⟨(R u6 Z651 6),Z3776,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1445,(R u43 (R u11 Z2188 11) 43),(R Z2853 u127 127)⟩,⟨⟨Z886,Z3908,Z886,Z886⟩,(R u1 Z1647 1),Z2377,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z1051 u69 69),Z4005,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1826,Z2583,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3508,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u70 Z1093 70),Z4045,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1866,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u65 Z399 65),Z3663,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1295 u58 58),Z4121,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2028,Z2776⟩,⟨⟨Z739,Z3818,Z739,Z739⟩,Z1494,(R Z2302 u61 61),Z2894⟩,⟨⟨Z942,Z3930,Z942,Z942⟩,Z1710,(R (R Z2434 u107 107) u127 127),Z3302⟩⟩,⟨⟨⟨Z141,Z3550,Z141,Z141⟩,⟨(R u7 Z1127 7),(R (R Z4064 u27 27) u96 96),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1914 6),Z2685⟩,⟨⟨(R u12 (R u11 Z530 11) 12),Z3715,(R u12 (R u11 Z530 11) 12),(R u12 (R u11 Z530 11) 12)⟩,⟨(R (R (R Z1374 u75 75) u89 89) u123 123),Z4149,(R (R (R Z1374 u75 75) u89 89) u123 123),(R (R (R Z1374 u75 75) u89 89) u123 123)⟩,(R u57 Z2072 57),Z2797⟩,⟨⟨(R u1 Z808 1),Z3841,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1529 u96 96),Z2339,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z976 u52 52),Z3966,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1742,Z2482,Z3328⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3598,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1170,Z4083,Z1170,Z1170⟩,(R u70 Z1951 70),Z2701⟩,⟨⟨Z619,Z3756,Z619,Z619⟩,(R (R Z1422 u76 76) u96 96),Z2156,Z2818⟩,⟨⟨Z863,Z3878,Z863,Z863⟩,Z1589,Z2359,(R Z3103 u123 123)⟩,⟨⟨Z1001,Z3991,Z1001,Z1001⟩,Z1784,Z2541,Z3384⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3632,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u57 Z1223 57),Z4102,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u71 Z1993 71),Z2755⟩,⟨⟨(R u70 Z667 70),Z3783,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1453 u61 61),Z2263,Z2859⟩,⟨⟨Z896,Z3912,Z896,Z896⟩,(R u1 Z1659 1),Z2381,(R u125 Z3186 125)⟩,⟨⟨(R Z1056 u69 69),Z4009,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1831,(R Z2590 u113 113),Z3445⟩⟩⟩,⟨⟨⟨⟨Z35,Z3514,Z35,Z35⟩,⟨(R u70 Z1100 70),(R Z4050 u96 96),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1876 u5 5),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u12 Z434 12),Z3680,(R u12 Z434 12),(R u12 Z434 12)⟩,⟨Z1312,Z4135,Z1312,Z1312⟩,Z2042,Z2781⟩,⟨⟨(R Z763 u15 15),Z3826,(R Z763 u15 15),(R Z763 u15 15)⟩,Z1500,(R u125 Z2318 125),Z2902⟩,⟨⟨Z949,Z3934,Z949,Z949⟩,Z1718,Z2450,(R (R Z3313 u96 96) u127 127)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3560,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1142 71),(R Z4069 u27 27),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1921 6),Z2689⟩,⟨⟨(R u12 Z538 12),Z3721,(R u12 Z538 12),(R u12 Z538 12)⟩,⟨Z1388,Z4154,Z1388,Z1388⟩,(R u57 Z2081 57),Z2803⟩,⟨⟨(R u65 Z821 65),Z3860,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1534,Z2343,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z980,Z3974,Z980,Z980⟩,Z1746,Z2486,Z3337⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3610,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1178,Z4087,Z1178,Z1178⟩,(R u7 Z1965 7),Z2707⟩,⟨⟨Z633,Z3761,Z633,Z633⟩,Z1429,(R Z2165 u105 105),(R u63 Z2823 63)⟩,⟨⟨Z871,Z3898,Z871,Z871⟩,Z1601,Z2366,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z1013,Z3997,Z1013,Z1013⟩,Z1800,Z2560,Z3390⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3639,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1269,Z4107,Z1269,Z1269⟩,(R u71 Z2000 71),Z2759⟩,⟨⟨(R u70 Z674 70),Z3789,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1481,(R (R Z2273 u76 76) u107 107),Z2875⟩,⟨⟨Z905,Z3916,Z905,Z905⟩,(R u65 Z1679 65),(R u43 Z2387 43),(R u125 Z3193 125)⟩,⟨⟨(R u6 Z1065 6),Z4032,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1840,Z2594,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z3488,(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,⟨(R u6 Z1074 6),Z4037,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1850,(R Z2617 u52 52)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3652,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1277,Z4114,Z1277,Z1277⟩,Z2011,Z2765⟩,⟨⟨(R u71 Z714 71),Z3805,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1486,Z2283,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z926,Z3923,Z926,Z926⟩,Z1696,(R u63 Z2396 63),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3522,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u7 Z1113 7),Z4056,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1901 u69 69),Z2678⟩,⟨⟨Z454,Z3694,Z454,Z454⟩,⟨(R (R Z1320 u89 89) u122 122),Z4141,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z2054,Z2786⟩,⟨⟨Z792,Z3831,Z792,Z792⟩,Z1513,Z2331,Z2908⟩,⟨⟨Z956,Z3948,Z956,Z956⟩,Z1725,(R (R Z2461 u44 44) u64 64),Z3319⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3569,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u71 Z1152 71),(R Z4074 u27 27),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1935 70),Z2694⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z3739,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,⟨Z1393,Z4160,Z1393,Z1393⟩,Z2135,Z2809⟩,⟨⟨Z847,Z3866,Z847,Z847⟩,(R (R Z1555 u15 15) u27 27),Z2352,Z3096⟩,⟨⟨Z988,Z3984,Z988,Z988⟩,Z1752,(R u57 Z2497 57),Z3372⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3616,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1189,(R Z4094 u96 96),Z1189,Z1189⟩,(R u7 Z1974 7),(R Z2724 u61 61)⟩,⟨⟨(R u6 Z647 6),Z3773,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1439,(R u43 Z2181 43),Z2839⟩,⟨⟨Z880,Z3905,Z880,Z880⟩,(R Z1613 u64 64),Z2372,Z3178⟩,⟨⟨(R Z1028 u5 5),Z4002,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R (R Z1823 u44 44) u52 52),(R (R Z2567 u52 52) u58 58),Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u70 Z1086 70),Z4042,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1858,Z2627⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3658,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1292 u58 58),Z4118,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z2022,Z2770⟩,⟨⟨(R u71 Z727 71),Z3813,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1491,(R Z2299 u61 61),Z2890⟩,⟨⟨Z933,Z3927,Z933,Z933⟩,Z1704,(R (R Z2429 u107 107) u127 127),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3534,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1122 7),Z4060,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1905,Z2682⟩,⟨⟨(R Z469 u76 76),Z3710,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R (R (R Z1371 u75 75) u89 89) u123 123),Z4145,(R (R (R Z1371 u75 75) u89 89) u123 123),(R (R (R Z1371 u75 75) u89 89) u123 123)⟩,Z2063,Z2793⟩,⟨⟨(R u1 Z802 1),Z3837,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1525,Z2335,(R u57 Z2926 57)⟩,⟨⟨(R Z973 u52 52),Z3956,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1733,Z2473,Z3323⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3593,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1158,Z4079,Z1158,Z1158⟩,(R u70 Z1947 70),Z2698⟩,⟨⟨Z612,Z3745,Z612,Z612⟩,Z1405,(R Z2142 u58 58),(R u63 Z2814 63)⟩,⟨⟨Z856,Z3875,Z856,Z856⟩,(R (R Z1583 u96 96) u127 127),Z2356,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z998,Z3988,Z998,Z998⟩,(R Z1769 u3 3),(R u57 Z2505 57),Z3378⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3621,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1213 u96 96),(R Z4098 u96 96),(R Z1213 u96 96),(R Z1213 u96 96)⟩,Z1979,(R Z2749 u113 113)⟩,⟨⟨(R u6 Z653 6),Z3778,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1450 u61 61),(R (R (R u43 Z2191 43) u44 44) u59 59),(R Z2854 u127 127)⟩,⟨⟨Z889,(R Z3909 u27 27),Z889,Z889⟩,(R u1 Z1650 1),Z2378,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z1053 u69 69),Z4006,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1827,Z2586,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3509,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u70 Z1095 70),Z4046,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1869,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R (R (R Z417 u75 75) u89 89) u105 105),Z3666,(R (R (R Z417 u75 75) u89 89) u105 105),(R (R (R Z417 u75 75) u89 89) u105 105)⟩,⟨Z1306,Z4132,Z1306,Z1306⟩,Z2033,Z2777⟩,⟨⟨(R u12 Z751 12),Z3823,(R u12 Z751 12),(R u12 Z751 12)⟩,Z1496,(R u125 Z2305 125),Z2896⟩,⟨⟨Z945,Z3931,Z945,Z945⟩,Z1715,Z2435,Z3304⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3553,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u7 Z1129 7),(R Z4065 u27 27),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1915 6),Z2686⟩,⟨⟨(R u12 (R u11 Z532 11) 12),Z3716,(R u12 (R u11 Z532 11) 12),(R u12 (R u11 Z532 11) 12)⟩,⟨Z1375,Z4150,Z1375,Z1375⟩,(R u43 Z2075 43),Z2800⟩,⟨⟨(R u1 Z809 1),Z3854,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1530 u96 96),Z2340,Z3052⟩,⟨⟨(R Z977 u52 52),Z3968,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1743,Z2483,Z3331⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3602,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1172,Z4084,Z1172,Z1172⟩,Z1952,Z2703⟩,⟨⟨(R Z627 u69 69),Z3758,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1426 u76 76) u96 96),Z2158,Z2819⟩,⟨⟨Z866,Z3879,Z866,Z866⟩,Z1590,Z2360,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z1002,Z3992,Z1002,Z1002⟩,(R Z1794 u107 107),Z2547,Z3385⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3633,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u57 Z1225 57),Z4104,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u71 Z1994 71),Z2756⟩,⟨⟨(R u70 Z668 70),Z3784,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1454 u61 61),Z2266,Z2862⟩,⟨⟨Z898,(R Z3913 u96 96),Z898,Z898⟩,Z1661,Z2382,(R u125 Z3187 125)⟩,⟨⟨Z1057,Z4010,Z1057,Z1057⟩,Z1836,(R (R Z2591 u113 113) u122 122),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3515,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u70 Z1102 70),Z4051,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1877 u5 5),Z2674⟩,⟨⟨(R u12 Z437 12),Z3684,(R u12 Z437 12),(R u12 Z437 12)⟩,⟨(R Z1316 u89 89),Z4136,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z2043,Z2782⟩,⟨⟨Z769,Z3827,Z769,Z769⟩,Z1502,(R u125 Z2322 125),Z2903⟩,⟨⟨Z950,Z3935,Z950,Z950⟩,Z1720,(R (R Z2456 u44 44) u64 64),(R (R Z3314 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3563,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u71 Z1144 71),(R Z4070 u27 27),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1923 6),Z2690⟩,⟨⟨(R (R u12 Z553 12) u44 44),Z3722,(R (R u12 Z553 12) u44 44),(R (R u12 Z553 12) u44 44)⟩,⟨(R u12 Z1389 12),Z4155,(R u12 Z1389 12),(R u12 Z1389 12)⟩,Z2117,Z2804⟩,⟨⟨(R u65 Z824 65),Z3861,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1536,Z2345,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z981,Z3976,Z981,Z981⟩,Z1747,Z2487,Z3339⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3611,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1181,Z4088,Z1181,Z1181⟩,(R u7 Z1967 7),Z2710⟩,⟨⟨(R u6 Z638 6),Z3762,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1430,(R (R Z2166 u105 105) u122 122),(R u63 Z2824 63)⟩,⟨⟨Z873,Z3899,Z873,Z873⟩,Z1608,Z2367,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z1019,Z3998,Z1019,Z1019⟩,Z1812,(R (R Z2562 u52 52) u58 58),Z3412⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3641,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1270,Z4108,Z1270,Z1270⟩,(R u71 Z2002 71),Z2760⟩,⟨⟨(R u70 Z676 70),Z3791,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1482,(R (R Z2274 u76 76) u107 107),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z911,Z3917,Z911,Z911⟩,(R (R Z1687 u105 105) u113 113),(R u63 (R u43 Z2388 43) 63),Z3198⟩,⟨⟨(R u6 Z1067 6),(R Z4033 u27 27),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1846,Z2606,Z3477⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472455 ok2472455)
