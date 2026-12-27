import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (node (lf 17314627618) (lf 3178833) (lf 17314627618) (lf 17314627618)) (lf 11363464596172608782356) (lf 6376005711) (lf 6913040425)) (node (node (lf 2214830101) (lf 3383707) (lf 2214830101) (lf 2214830101)) (lf 846779546229620890) (lf 1777753) (lf 140203773485263)) (node (node (lf 99517413499043) (lf 139651399532616) (lf 99517413499043) (lf 99517413499043)) (lf 11806208975238511067168) (lf 68725987057693) (lf 1711436585126035516)) (node (lf 7315365933) (lf 127007486173379) (lf 141302345474265) (lf 3260685))) (node (node (node (lf 1433759) (lf 3490139) (lf 1433759) (lf 1433759)) (lf 12819308711) (lf 8781650092566125297862) (lf 61030076801099)) (node (node (lf 8117414157133615939732) (lf 1376296) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 95507501207548606221221916) (lf 8120901717) (lf 811059)) (node (node (lf 11745435815) (lf 138553095848026) (lf 11745435815) (lf 11745435815)) (lf 6644342851) (lf 123709890928797) (lf 14093884496544365527102)) (node (lf 7449485359) (lf 972891882211819716) (lf 7181492323) (lf 3211553))) (node (node (node (lf 117108525670547) (lf 3309929) (lf 117108525670547) (lf 117108525670547)) (lf 66524816023593) (lf 745555) (lf 1071985919098699946)) (node (node (lf 123708011454623) (lf 139650057355316) (lf 123708011454623) (lf 123708011454623)) (lf 139100905971869) (lf 104576584825608357357961290) (lf 16712130791)) (node (node (lf 828759099802173604) (lf 1884262) (lf 828759099802173604) (lf 828759099802173604)) (lf 46734412128323) (lf 8523604059) (lf 141304359002305)) (node (lf 26941189365801) (lf 129207314784459) (lf 1876069) (lf 3309873))) (node (node (node (lf 102815008792731) (lf 3408249) (lf 102815008792731) (lf 102815008792731)) (lf 33539064487963) (lf 119311307530437) (lf 1135037413930598604)) (node (node (lf 11476983971) (lf 123158187999296) (lf 11476983971) (lf 11476983971)) (lf 12953575599) (lf 990912328639266970) (lf 8523849851)) (node (lf 102816082649251) (lf 954875284611965122) (lf 1843297) (lf 3219847)) (node (lf 3959840803) (lf 7315497029) (lf 129757741613220) (lf 3506497)))) (node (node (node (node (lf 13020446866) (lf 3424597) (lf 13020446866) (lf 13020446866)) (lf 103915996995733) (lf 7449731143) (lf 8121000009)) (node (node (lf 6241361941) (lf 3506559) (lf 6241361941) (lf 6241361941)) (lf 68723839311931) (lf 729173) (lf 1144045712696983758)) (node (node (lf 125905692598437) (lf 126458065109076) (lf 125905692598437) (lf 125905692598437)) (lf 141300197744817) (lf 105181121517887267174711324) (lf 139104127525053)) (node (lf 12684992683) (lf 126457663250626) (lf 141302345441441) (lf 3211535))) (node (node (node (lf 10403094675) (lf 3162463) (lf 10403094675) (lf 10403094675)) (lf 135252682408114) (lf 1513254010252525640) (lf 131407546245323)) (node (node (lf 12819095707) (lf 102266661453876) (lf 12819095707) (lf 12819095707)) (lf 139101174472891) (lf 123709622493385) (lf 2023635)) (node (node (lf 127005338427555) (lf 128657893703776) (lf 127005338427555) (lf 127005338427555)) (lf 97322144410151951708749891) (lf 139103053717661) (lf 141304358953151)) (node (lf 91277957943850287122169894) (lf 972891882211819656) (lf 7181459491) (lf 3227941))) (node (node (node (lf 116558702747794) (lf 3309933) (lf 116558702747794) (lf 116558702747794)) (lf 12416622761) (lf 14295916739) (lf 68726792478797)) (node (node (lf 123158188531870) (lf 119859250413626) (lf 123158188531870) (lf 123158188531870)) (lf 9298023808194401632412) (lf 122610379350219) (lf 2023655)) (node (node (lf 828759099802157192) (lf 1917034) (lf 828759099802157192) (lf 828759099802157192)) (lf 55531042086981) (lf 123710025195727) (lf 141304224751841)) (node (lf 1369129474381430828) (lf 129207314768067) (lf 55531981545509) (lf 3473717))) (node (node (node (lf 120409073885339) (lf 3506553) (lf 120409073885339) (lf 120409073885339)) (lf 94905178124558541550665754) (lf 117112149942421) (lf 9298226494919463764140)) (node (node (lf 8338730055520019054755) (lf 1572928) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 140200686117023) (lf 53332555817037) (lf 8523833451)) (node (lf 837765199746654370) (lf 1026937276964864197) (lf 53332690018337) (lf 3350935)) (node (lf 12148170899) (lf 13758980293) (lf 108203214782563297027211302) (lf 3178821)))) (node (node (node (node (lf 1638537) (lf 3359063) (lf 1638537) (lf 1638537)) (lf 101716973625493) (lf 14966989007) (lf 1621361843396968520)) (node (node (lf 12684861595) (lf 105564391079976) (lf 12684861595) (lf 12684861595)) (lf 68723570860077) (lf 8120901705) (lf 1144045712428351662)) (node (node (lf 1026915284316102818) (lf 138552693194836) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 9445602264933595545776) (lf 123709890977949) (lf 1153060608667254972)) (node (lf 15906250925) (lf 5436416071) (lf 9445746397716005126304) (lf 3326223))) (node (node (node (lf 14161240211) (lf 3440993) (lf 14161240211) (lf 14161240211)) (lf 1515577) (lf 114912791199944) (lf 130307900137643)) (node (node (lf 1318945) (lf 119858847760436) (lf 1318945) (lf 1318945)) (lf 139100906021037) (lf 123159866671304) (lf 1728691)) (node (node (lf 1384489) (lf 139653010145376) (lf 1384489) (lf 1384489)) (lf 15235326147) (lf 9298167940976811278492) (lf 140204310388959)) (node (lf 16040468655) (lf 58829979623499) (lf 15369789635) (lf 3195179))) (node (node (node (lf 466965) (lf 3482023) (lf 466965) (lf 466965)) (lf 16711622825) (lf 981901281160872082) (lf 13429720636300764741676)) (node (node (lf 6644080675) (lf 128655343566906) (lf 6644080675) (lf 6644080675)) (lf 69823350956091) (lf 121510733373595) (lf 141303956299961)) (node (node (lf 58827831894059) (lf 2031736) (lf 58827831894059) (lf 58827831894059)) (lf 125907571876035) (lf 140202833862815) (lf 1157564759124410592)) (node (lf 106114751766697) (lf 1053962173263995074) (lf 13134568224772871192612) (lf 3391803))) (node (node (node (lf 120409073868947) (lf 3375485) (lf 120409073868947) (lf 120409073868947)) (lf 103916399648939) (lf 121510330671253) (lf 69826438324303)) (node (node (lf 55528894275619) (lf 116561655005256) (lf 55528894275619) (lf 55528894275619)) (lf 140200551866543) (lf 68725718605909) (lf 8255266875)) (node (lf 1417261) (lf 5302198343) (lf 12986944728738332016672) (lf 3514795)) (node (lf 12550824099) (lf 14832771277) (lf 1108016365720846534) (lf 3162439)))) (node (node (node (node (lf 1679533) (lf 3539287) (lf 1679533) (lf 1679533)) (lf 828761849185206420) (lf 16040714443) (lf 61030211084331)) (node (node (lf 14832378013) (lf 123156577386536) (lf 14832378013) (lf 14832378013)) (lf 68723839311925) (lf 66526963769429) (lf 1007715)) (node (node (lf 1368103) (lf 126458467762266) (lf 1368103) (lf 1368103)) (lf 1597507) (lf 139103053766861) (lf 69826438225983)) (node (lf 8707709976289488486564) (lf 119311039013063) (lf 6913040483) (lf 3195163))) (node (node (node (lf 5704491029) (lf 3342691) (lf 5704491029) (lf 5704491029)) (lf 3825639465) (lf 1728595) (lf 1071986469458690250)) (node (node (lf 6510092321) (lf 128654940913716) (lf 6510092321) (lf 6510092321)) (lf 139101174472885) (lf 1794139) (lf 8523800679)) (node (node (lf 97318121824421) (lf 136354743648356) (lf 97318121824421) (lf 97318121824421)) (lf 14161633475) (lf 69825498701915) (lf 1153061708313116862)) (node (lf 12819226791) (lf 120410416455883) (lf 15504007331) (lf 3457325))) (node (node (node (lf 1269787) (lf 3506547) (lf 1269787) (lf 1269787)) (lf 136902151184553) (lf 12544200349672429731860) (lf 139104127639757)) (node (node (lf 11208532131) (lf 139650460008506) (lf 11208532131) (lf 11208532131)) (lf 12953575611) (lf 120410684874907) (lf 140754200477880)) (node (node (lf 102816082665643) (lf 139654620758136) (lf 102816082665643) (lf 102816082665643)) (lf 117111747322053) (lf 1008928926708908190) (lf 1157563659344150720)) (node (lf 105564995944616) (lf 5167996997) (lf 129757741859012) (lf 3277119))) (node (node (node (lf 1286173) (lf 3473789) (lf 1286173) (lf 1286173)) (lf 105015911211163) (lf 972894631594852500) (lf 13503516619794991923246)) (node (node (lf 55528894341157) (lf 128656283091016) (lf 55528894341157) (lf 55528894341157)) (lf 9371810785588751483038) (lf 53332555767885) (lf 1711436586065690684)) (node (lf 4094042157) (lf 12027736546106405347394) (lf 123710025179345) (lf 3326217)) (node (lf 33538661834789) (lf 15906611405) (lf 1108016365720617126) (lf 3457353))))) (node (node (node (node (node (lf 1335443) (lf 3342673) (lf 1335443) (lf 1335443)) (lf 11363446580124630417428) (lf 7449747535) (lf 8121016393)) (node (node (lf 4093911069) (lf 3408255) (lf 4093911069) (lf 4093911069)) (lf 855786745484361882) (lf 6510288981) (lf 140203773485231)) (node (node (lf 125905692565667) (lf 119860995244116) (lf 125905692565667) (lf 125905692565667)) (lf 11806208974138999439392) (lf 68725718556749) (lf 141304224653533)) (node (lf 90673421238059478307651620) (lf 113263121064130) (lf 123709890961569) (lf 3293453))) (node (node (node (lf 1695903) (lf 3178845) (lf 1695903) (lf 1695903)) (lf 16577454265) (lf 1712209) (lf 109412288176133265261609034)) (node (node (lf 10805829787) (lf 136350717116456) (lf 10805829787) (lf 10805829787)) (lf 106115557187765) (lf 66526963769417) (lf 679987)) (node (node (lf 127005338443943) (lf 139652607492186) (lf 127005338443943) (lf 127005338443943)) (lf 5033746499) (lf 139103322218701) (lf 14093884494345342271550)) (node (lf 4228243499) (lf 7969930299079227113608) (lf 6913024067) (lf 3326241))) (node (node (node (lf 117110136283283) (lf 3391851) (lf 117110136283283) (lf 117110136283283)) (lf 8120705081) (lf 680003) (lf 1941613)) (node (node (lf 123708011454621) (lf 105565599039546) (lf 123708011454621) (lf 123708011454621)) (lf 7084401006900703232156) (lf 104576584825608357357961242) (lf 2040055)) (node (node (lf 792726454291169416) (lf 136354877866086) (lf 792726454291169416) (lf 792726454291169416)) (lf 55531042021443) (lf 69825364451407) (lf 141304358969569)) (node (lf 35737416622121) (lf 120410416439491) (lf 7315693667) (lf 3375413))) (node (node (node (lf 120407194837147) (lf 3424633) (lf 120407194837147) (lf 120407194837147)) (lf 34638576115739) (lf 119311307530389) (lf 1135037413930598572)) (node (node (lf 12013854883) (lf 125357211287616) (lf 12013854883) (lf 12013854883)) (lf 12953575583) (lf 999919527894007962) (lf 8389615723)) (node (lf 129204361715875) (lf 1026932878649893058) (lf 53332690051161) (lf 3227907)) (node (lf 1482931) (lf 7315628109) (lf 1892455) (lf 3522881)))) (node (node (node (node (lf 4899282953) (lf 3473749) (lf 4899282953) (lf 4899282953)) (lf 99517816152213) (lf 7449862223) (lf 8120999977)) (node (node (lf 6241624093) (lf 3539327) (lf 6241624093) (lf 6241624093)) (lf 33539064504365) (lf 6510288969) (lf 1144045712696983726)) (node (node (lf 125906229469349) (lf 128657088397396) (lf 125906229469349) (lf 125906229469349)) (lf 141300197728441) (lf 123709890978005) (lf 140754468831452)) (node (lf 15906218155) (lf 1646665) (lf 9445746397716005191888) (lf 3244303))) (node (node (node (lf 12013707411) (lf 3318163) (lf 12013707411) (lf 12013707411)) (lf 135252279705766) (lf 123709085573325) (lf 131407546245291)) (node (node (lf 14966579355) (lf 105565196386356) (lf 14966579355) (lf 14966579355)) (lf 103916399665325) (lf 136904298930389) (lf 2023603)) (node (node (lf 15503515811) (lf 1835104) (lf 15503515811) (lf 15503515811)) (lf 13356277955) (lf 9298167940976811344076) (lf 141304358887647)) (node (lf 11879702699) (lf 972891882211803272) (lf 106993846205060452603936802) (lf 3309861))) (node (node (node (lf 116560313360530) (lf 3342701) (lf 116560313360530) (lf 116560313360530)) (lf 16711622837) (lf 14295916691) (lf 68726792478765)) (node (node (lf 123158188531868) (lf 123157785346106) (lf 123158188531868) (lf 123158188531868)) (lf 9298023808193998979228) (lf 122610379350171) (lf 2039929)) (node (node (lf 1400875) (lf 136355146301546) (lf 1400875) (lf 1400875)) (lf 11953940561512800755778) (lf 140202833862875) (lf 141304224751809)) (node (lf 97318524526761) (lf 981897982156300482) (lf 7315693637) (lf 3506485))) (node (node (node (lf 102815008776339) (lf 3539321) (lf 102815008776339) (lf 102815008776339)) (lf 94905178115550791936065562) (lf 121510599237829) (lf 1135037413527748780)) (node (node (lf 1351717) (lf 136352327729216) (lf 1351717) (lf 1351717)) (lf 12819325103) (lf 68725987057755) (lf 8523833435)) (node (lf 1053937981860438178) (lf 1630279) (lf 53332689952801) (lf 3416479)) (node (lf 1532083) (lf 14832738507) (lf 131407143526567) (lf 3227973)))) (node (node (node (node (lf 147339658756124) (lf 3408215) (lf 147339658756124) (lf 147339658756124)) (lf 103915996881045) (lf 16040730831) (lf 1621361843262521384)) (node (node (lf 14832345243) (lf 109962437656616) (lf 14832345243) (lf 14832345243)) (lf 68723570860061) (lf 729161) (lf 1007735)) (node (node (lf 1026919682362613922) (lf 139652204838996) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 9445602264933595545760) (lf 121510733455565) (lf 139104060407996)) (node (lf 12684992677) (lf 99135164195684672269221896) (lf 9445746397715736690848) (lf 3424537))) (node (node (node (lf 945853788618653843) (lf 3490145) (lf 945853788618653843) (lf 945853788618653843)) (lf 35737953542185) (lf 123159329751244) (lf 131407411962059)) (node (node (lf 4362346525) (lf 123157382692916) (lf 4362346525) (lf 4362346525)) (lf 139100906021021) (lf 136354476007636) (lf 135255098540210)) (node (node (lf 3288670245) (lf 126459138850916) (lf 3288670245) (lf 3288670245)) (lf 13624729795) (lf 9298167940976408625308) (lf 1153061708850118878)) (node (lf 11745452199) (lf 58829979639883) (lf 15369789603) (lf 3244331))) (node (node (node (lf 270345) (lf 3359091) (lf 270345) (lf 270345)) (lf 106115288703145) (lf 1744981) (lf 139104127639781)) (node (node (lf 2886000675) (lf 1523770) (lf 2886000675) (lf 2886000675)) (lf 69823350956079) (lf 122610245066955) (lf 136905775325369)) (node (node (lf 58827831861283) (lf 2064508) (lf 58827831861283) (lf 58827831861283)) (lf 117111747289283) (lf 140202699612367) (lf 1157564759124410560)) (node (lf 97318457409704) (lf 1053962173398212802) (lf 130307497681093) (lf 3440955))) (node (node (node (lf 837756402579759250) (lf 3391869) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399648923) (lf 990910679573217476) (lf 69826438324271)) (node (node (lf 29140078370853) (lf 123158724870216) (lf 29140078370853) (lf 29140078370853)) (lf 140200551866527) (lf 51133398294557) (lf 8255135803)) (node (lf 3020251173) (lf 6912811079) (lf 12986944727638820388896) (lf 3547567)) (node (lf 12550824083) (lf 15906513101) (lf 1108016365720846502) (lf 3227975)))) (node (node (node (node (lf 13691617436) (lf 3359067) (lf 13691617436) (lf 13691617436)) (lf 846776247694688404) (lf 14966972615) (lf 59930565173323)) (node (node (lf 12684861589) (lf 125355600674856) (lf 12684861589) (lf 12684861589)) (lf 68723839311901) (lf 6510288981) (lf 1007699)) (node (node (lf 96218610196643) (lf 128657491050586) (lf 96218610196643) (lf 96218610196643)) (lf 4765294659) (lf 139103053766813) (lf 14093884496544902529118)) (node (lf 1433647) (lf 119310502125705) (lf 7181475939) (lf 3244315))) (node (node (node (lf 5704687637) (lf 3424613) (lf 5704687637) (lf 5704687637)) (lf 66524279119913) (lf 696403) (lf 1071986469458690218)) (node (node (lf 1297089473536073756) (lf 1474612) (lf 1297089473536073756) (lf 1297089473536073756)) (lf 139101174472877) (lf 52233044189211) (lf 1040503)) (node (node (lf 92919941079177) (lf 138553766936676) (lf 92919941079177) (lf 92919941079177)) (lf 15235375299) (lf 6510338127) (lf 1148553160883421374)) (node (lf 16040452263) (lf 129206509478091) (lf 15772442819) (lf 3506479))) (node (node (node (lf 50031738724379) (lf 3539315) (lf 50031738724379) (lf 50031738724379)) (lf 1116998273120764072) (lf 12544182333624451366932) (lf 139104127639725)) (node (node (lf 11476967587) (lf 109964048269376) (lf 11476967587) (lf 11476967587)) (lf 106115691405487) (lf 999920078253867210) (lf 1153058410315055288)) (node (node (lf 129204361732267) (lf 139654889193596) (lf 129204361732267) (lf 129204361732267)) (lf 125907840344261) (lf 1144037465621479582) (lf 3162371)) (node (lf 1466419) (lf 5436448837) (lf 129757741858980) (lf 3350935))) (node (node (node (lf 2214830107) (lf 3506557) (lf 2214830107) (lf 2214830107)) (lf 855787295844221098) (lf 990909030104334484) (lf 140203773485287)) (node (node (lf 10773348923201055662114) (lf 1638472) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 1581121) (lf 68725987057749) (lf 1711436586065559612)) (node (lf 7315267629) (lf 113812943986883) (lf 141302345490649) (lf 3178765)) (node (lf 33538661834773) (lf 8707854109071898132676) (lf 9076870067985174806694) (lf 3195211))))) (node (node (node (node (node (lf 1597587) (lf 3375445) (lf 1597587) (lf 1597587)) (lf 11363464594523139899412) (lf 5302214727) (lf 8121016361)) (node (node (lf 6241394717) (lf 3441023) (lf 6241394717) (lf 6241394717)) (lf 1548349) (lf 5973385289) (lf 140203773452495)) (node (node (lf 125906229436579) (lf 123159530176596) (lf 125906229436579) (lf 125906229436579)) (lf 106115691421857) (lf 68725718556701) (lf 141304224653501)) (node (lf 11879686315) (lf 126457260597442) (lf 123709890896033) (lf 3326221))) (node (node (node (lf 1695919) (lf 3277149) (lf 1695919) (lf 1695919)) (lf 104465954128038) (lf 53331750412361) (lf 109412288176133265261609002)) (node (node (lf 12819112095) (lf 138549740404776) (lf 12819112095) (lf 12819112095)) (lf 106115557187757) (lf 6510288969) (lf 13651140118577370775602)) (node (node (lf 15503532199) (lf 125359358771296) (lf 15503532199) (lf 15503532199)) (lf 6644359235) (lf 139103322218653) (lf 141304358953199)) (node (lf 7449468971) (lf 936859236700815496) (lf 6913024035) (lf 3457315))) (node (node (node (lf 117110136348821) (lf 3441003) (lf 117110136348821) (lf 117110136348821)) (lf 8120639529) (lf 6107586627) (lf 68726792478821)) (node (node (lf 105563922088092) (lf 109963645616186) (lf 105563922088092) (lf 105563922088092)) (lf 9298023808194401697964) (lf 104576584816600607743361050) (lf 17114783975)) (node (node (lf 828755251310133384) (lf 138553901154406) (lf 828755251310133384) (lf 828755251310133384)) (lf 46734412161093) (lf 8523604047) (lf 141304358969537)) (node (lf 35737416605737) (lf 129206509461699) (lf 59930162520133) (lf 3391797))) (node (node (node (lf 102814874558611) (lf 3449251) (lf 102814874558611) (lf 102814874558611)) (lf 32439015923739) (lf 121510330785989) (lf 1067481769849749676)) (node (node (lf 15235080355) (lf 126456722931776) (lf 15235080355) (lf 15235080355)) (lf 17114341567) (lf 1810525) (lf 8389615707)) (node (lf 129205167055019) (lf 1026937276696404162) (lf 53332690051153) (lf 3260675)) (node (lf 12550840499) (lf 100344827939109294114947140) (lf 7449927751) (lf 3547567)))) (node (node (node (node (lf 145140367032329) (lf 3490133) (lf 145140367032329) (lf 145140367032329)) (lf 103916265447589) (lf 14027448523) (lf 6778593321)) (node (node (lf 10805813403) (lf 98967321215016) (lf 10805813403) (lf 10805813403)) (lf 33539064504349) (lf 8120967257) (lf 1076488969238724782)) (node (node (lf 125906229502117) (lf 1736788) (lf 125906229502117) (lf 125906229502117)) (lf 141300197728433) (lf 123709890977997) (lf 140754468831420)) (node (lf 11879686309) (lf 44535120453701) (lf 8302034753247350751392) (lf 3260687))) (node (node (node (lf 14161191059) (lf 3375457) (lf 14161191059) (lf 14161191059)) (lf 135252682408102) (lf 123709085573321) (lf 130307900334283)) (node (node (lf 14966841503) (lf 109963242962996) (lf 14966841503) (lf 14966841503)) (lf 103916399665309) (lf 136903762026697) (lf 1859795)) (node (node (lf 15503581351) (lf 136354475212896) (lf 15503581351) (lf 15503581351)) (lf 13624713411) (lf 8265136760400524181660) (lf 141304358887615)) (node (lf 11879702695) (lf 1663051) (lf 15504023779) (lf 3457321))) (node (node (node (lf 116560313417877) (lf 3285391) (lf 116560313417877) (lf 116560313417877)) (lf 12953526441) (lf 14698569923) (lf 68726792429645)) (node (node (lf 1335331) (lf 125356808634426) (lf 1335331) (lf 1335331)) (lf 1564735) (lf 121510733439179) (lf 1693419988264353848)) (node (node (lf 58826892337187) (lf 138554169589866) (lf 58826892337187) (lf 58826892337187)) (lf 11953940565911115702338) (lf 123710025195679) (lf 141304224555201)) (node (lf 106114751783085) (lf 1053955576194228418) (lf 7315693605) (lf 3522869))) (node (node (node (lf 120407194820755) (lf 3187075) (lf 120407194820755) (lf 120407194820755)) (lf 94905178124557991190806554) (lf 121510599237781) (lf 1957999)) (node (node (lf 24741763391523) (lf 138551351017536) (lf 24741763391523) (lf 24741763391523)) (lf 12819325087) (lf 53332555816989) (lf 8523833403)) (node (lf 1053944579064430763) (lf 43435608825923) (lf 12986944728738600517712) (lf 3449251)) (node (lf 1466531) (lf 15906480331) (lf 127008828350631) (lf 3293509)))) (node (node (node (node (lf 1417373) (lf 3424599) (lf 1417373) (lf 1417373)) (lf 846777897163571364) (lf 13893198023) (lf 1925227)) (node (node (lf 10805813397) (lf 116559507521576) (lf 10805813397) (lf 10805813397)) (lf 35738221977645) (lf 991321) (lf 974947)) (node (node (lf 1026919682631049378) (lf 123159932829786) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 9445602264933595480224) (lf 139103053766869) (lf 2089087)) (node (lf 15906218149) (lf 114912455614661) (lf 9445746396616225063072) (lf 3490073))) (node (node (node (lf 1220629) (lf 3514795) (lf 1220629) (lf 1220629)) (lf 4362543157) (lf 123159329751240) (lf 131407411962027)) (node (node (lf 6509830173) (lf 125356405981236) (lf 6509830173) (lf 6509830173)) (lf 106115557138605) (lf 136354006204616) (lf 8523817079)) (node (node (lf 2751766537) (lf 128658162139236) (lf 2751766537) (lf 2751766537)) (lf 14161600707) (lf 1826911) (lf 1153061708850118846)) (node (lf 12819226795) (lf 58829979607107) (lf 15772475619) (lf 3260715))) (node (node (node (lf 466977) (lf 3391859) (lf 466977) (lf 466977)) (lf 136902151184565) (lf 51132995624981) (lf 130307900350669)) (node (node (lf 6644129827) (lf 136351925076026) (lf 6644129827) (lf 6644129827)) (lf 69823216705583) (lf 122610245066907) (lf 141303956054201)) (node (node (lf 10994520702001000833058) (lf 2080894) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125907840311491) (lf 140202699612319) (lf 1157564759124213952)) (node (lf 105564995961004) (lf 1679437) (lf 125909316706469) (lf 3522875))) (node (node (node (lf 981871590655615122) (lf 3416479) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399583387) (lf 8117540287063797563540) (lf 69826438291535)) (node (node (lf 55528357437477) (lf 125357748158536) (lf 55528357437477) (lf 55528357437477)) (lf 17114325167) (lf 68725718605901) (lf 2072701)) (node (lf 7315234859) (lf 6912794691) (lf 123710025212121) (lf 3383707)) (node (lf 1482805) (lf 14832738501) (lf 1071983720075411622) (lf 3342663)))) (node (node (node (node (lf 647215) (lf 3391835) (lf 647215) (lf 647215)) (lf 846777897163456660) (lf 16040714439) (lf 59930565173291)) (node (node (lf 14832345237) (lf 126455112319016) (lf 14832345237) (lf 14832345237)) (lf 68723570810925) (lf 66526426865737) (lf 1007667)) (node (node (lf 11342766243) (lf 1785946) (lf 11342766243) (lf 11342766243)) (lf 5033730115) (lf 123709890928845) (lf 14093884496544902529086)) (node (lf 3288719403) (lf 114912455598217) (lf 6778806339) (lf 3277083))) (node (node (node (lf 46732801187861) (lf 3424615) (lf 46732801187861) (lf 46732801187861)) (lf 8120639541) (lf 6107603027) (lf 1071986469458493610)) (node (node (lf 106113677910173) (lf 136351522422836) (lf 106113677910173) (lf 106113677910173)) (lf 139101174472861) (lf 51133398278171) (lf 974951)) (node (node (lf 101716168319113) (lf 139653278580836) (lf 101716168319113) (lf 101716168319113)) (lf 8338874188302428700867) (lf 8523620447) (lf 141304359002361)) (node (lf 16040583343) (lf 120410282221763) (lf 15772442787) (lf 3244337))) (node (node (node (lf 155035032059931) (lf 3252619) (lf 155035032059931) (lf 155035032059931)) (lf 1531963) (lf 12544200348022960848916) (lf 139104127590605)) (node (node (lf 12013838499) (lf 116561118134336) (lf 12013838499) (lf 12013838499)) (lf 106115691405471) (lf 999920078253867162) (lf 136905708208312)) (node (lf 102815948431523) (lf 125908377215173) (lf 1144037465621381278) (lf 3187075)) (node (lf 3959857203) (lf 6241787981) (lf 125909249589412) (lf 3408193))) (node (node (node (lf 1946378261) (lf 3539325) (lf 1946378261) (lf 1946378261)) (lf 855787295844221082) (lf 990910679573102740) (lf 131407411994831)) (node (node (lf 99517145063587) (lf 136352864600136) (lf 99517145063587) (lf 99517145063587)) (lf 11806208975238779568176) (lf 53332555767837) (lf 14020088513050138345532)) (node (lf 4094009381) (lf 127007083520195) (lf 141302345490641) (lf 3195149)) (node (lf 33538661720085) (lf 1695823) (lf 8121016421) (lf 3244363))))) (node (node (node (node (node (lf 1597603) (lf 3391829) (lf 1597603) (lf 1597603)) (lf 11363464596172608667668) (lf 7449731147) (lf 6912811049)) (node (node (lf 4093878293) (lf 3473791) (lf 4093878293) (lf 4093878293)) (lf 35738222026805) (lf 8120901717) (lf 140203773452463)) (node (node (lf 99517413531813) (lf 125358553464916) (lf 99517413531813) (lf 99517413531813)) (lf 141300197744829) (lf 105180088500219139439820828) (lf 141304224522429)) (node (lf 11611234469) (lf 126457663258823) (lf 141302345441489) (lf 3162383))) (node (node (node (lf 13825851550) (lf 3342685) (lf 13825851550) (lf 13825851550)) (lf 1107989974287270054) (lf 53331750395977) (lf 109412288176132714901618730)) (node (node (lf 14966595743) (lf 139649252048936) (lf 14966595743) (lf 14966595743)) (lf 106115557187741) (lf 8120967257) (lf 2023651)) (node (node (lf 11745419427) (lf 126458870415456) (lf 11745419427) (lf 11745419427)) (lf 6644392003) (lf 139103053717709) (lf 141304358953183)) (node (lf 7449600047) (lf 972888033719779464) (lf 7181459523) (lf 3522851))) (node (node (node (lf 98966516703378) (lf 3457387) (lf 98966516703378) (lf 98966516703378)) (lf 12953526453) (lf 14698586323) (lf 59930565189677)) (node (node (lf 123156108132508) (lf 116560715481146) (lf 123156108132508) (lf 123156108132508)) (lf 9298023808194401697948) (lf 104576584825607806998102042) (lf 2089207)) (node (node (lf 828759099802173576) (lf 139653412798566) (lf 828759099802173576) (lf 828759099802173576)) (lf 55531042054213) (lf 12913288357932669026382) (lf 141304358772929)) (node (lf 1369121227842879528) (lf 129207314800843) (lf 59930162520101) (lf 3424565))) (node (node (node (lf 120407060603027) (lf 3473785) (lf 120407060603027) (lf 120407060603027)) (lf 94905178124558541550665770) (lf 121510330785941) (lf 1135037413930401964)) (node (node (lf 12013887651) (lf 128655746220096) (lf 12013887651) (lf 12013887651)) (lf 140200686117039) (lf 53332555817045) (lf 8389615675)) (node (lf 129205167022243) (lf 1026937276964839618) (lf 53332690051105) (lf 3326211)) (node (lf 12148170915) (lf 14027432139) (lf 61029808365639) (lf 3490115)))) (node (node (node (node (lf 1376393) (lf 3539285) (lf 1376393) (lf 1376393)) (lf 103916265447573) (lf 14027448519) (lf 8120770601)) (node (node (lf 10537361557) (lf 102265856147496) (lf 10537361557) (lf 10537361557)) (lf 68723570860085) (lf 794713) (lf 1144045712696787118)) (node (node (lf 810742502202319010) (lf 136353669906516) (lf 810742502202319010) (lf 810742502202319010)) (lf 7121298999747529801888) (lf 139103322218715) (lf 140754468700348)) (node (lf 12685025453) (lf 4899528773) (lf 9445746397716005191840) (lf 3293455))) (node (node (node (lf 12013756563) (lf 3408225) (lf 12013756563) (lf 12013756563)) (lf 135252682358950) (lf 123709085556937) (lf 130307900334251)) (node (node (lf 999903581619609754) (lf 116560312827956) (lf 999903581619609754) (lf 999903581619609754)) (lf 139100906021045) (lf 136904298930377) (lf 1859763)) (node (node (lf 1035923583082487970) (lf 138553498501216) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 14161584323) (lf 9298167940976811344028) (lf 141304358756543)) (node (lf 12819243183) (lf 58829040083011) (lf 15772459235) (lf 3162411))) (node (node (node (lf 270357) (lf 3309935) (lf 270357) (lf 270357)) (lf 16711688377) (lf 14698569875) (lf 68726792429613)) (node (node (lf 2885984291) (lf 126456320278586) (lf 2885984291) (lf 2885984291)) (lf 35738356244527) (lf 121510733439131) (lf 141303956299993)) (node (node (lf 58827831877675) (lf 139653681234026) (lf 58827831877675) (lf 58827831877675)) (lf 117111478853827) (lf 140202833862863) (lf 141303956119745)) (node (lf 106114751783081) (lf 1053962173398221003) (lf 6778560549) (lf 3359035))) (node (node (node (lf 120409073901723) (lf 3219847) (lf 120409073901723) (lf 120409073901723)) (lf 105016045559963) (lf 119311307415701) (lf 69826438324327)) (node (node (lf 29139809902627) (lf 139650862661696) (lf 29139809902627) (lf 29139809902627)) (lf 17114325179) (lf 51133398294605) (lf 8255266907)) (node (lf 1053944579064422562) (lf 4899528771) (lf 12986944728738600517664) (lf 3482023)) (node (lf 1466515) (lf 14027432133) (lf 131407143297191) (lf 3342661)))) (node (node (node (node (lf 1679517) (lf 3490135) (lf 1679517) (lf 1679517)) (lf 846777897163571348) (lf 14966972619) (lf 61030211084363)) (node (node (lf 12684894365) (lf 119858042454056) (lf 12684894365) (lf 12684894365)) (lf 35738221977629) (lf 53332287332425) (lf 974899)) (node (node (lf 1026919682631073957) (lf 125358956118106) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 9445602263833815416992) (lf 121510733455517) (lf 69827243532351)) (node (lf 15906349229) (lf 119310502125765) (lf 1859683) (lf 3162395))) (node (node (node (lf 3557007381) (lf 3309923) (lf 3557007381) (lf 3557007381)) (lf 66524816023605) (lf 123159329734856) (lf 129207851638955)) (node (node (lf 53330676293661) (lf 126455917625396) (lf 53330676293661) (lf 53330676293661)) (lf 106115557138589) (lf 136354476007624) (lf 991351)) (node (node (lf 89462576903014139050622984) (lf 1867876) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 15235342531) (lf 6510338139) (lf 1153061708849987774)) (node (lf 16040452267) (lf 12175328513094859710530) (lf 15504007363) (lf 3309867))) (node (node (node (lf 10330573028833030733832) (lf 3424627) (lf 10330573028833030733832) (lf 10330573028833030733832)) (lf 136901614280873) (lf 12544200349672429731908) (lf 130307900350637)) (node (node (lf 87650737709102135901454371) (lf 138550948364346) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1432179870104240174) (lf 122610245001371) (lf 140754200477912)) (node (node (lf 10994736874783114616866) (lf 138555109113976) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125908377182403) (lf 1144037465621479630) (lf 1157564758855778496)) (node (lf 105564995961000) (lf 5436448843) (lf 130307497435301) (lf 3277117))) (node (node (node (lf 981886983818403986) (lf 3441021) (lf 981886983818403986) (lf 981886983818403986)) (lf 105015911276699) (lf 990910679573217428) (lf 69826438291503)) (node (node (lf 55528894308389) (lf 126457259802696) (lf 55528894308389) (lf 55528894308389)) (lf 17114325151) (lf 68725718605853) (lf 1711436586065690716)) (node (lf 3288703013) (lf 6912860231) (lf 141302345490653) (lf 3211529)) (node (lf 31339638579221) (lf 15906480325) (lf 1108012517094375590) (lf 3424585)))) (node (node (node (node (lf 18120032302) (lf 3440987) (lf 18120032302) (lf 18120032302)) (lf 12416606375) (lf 16040845519) (lf 59930564976683)) (node (node (lf 14832607389) (lf 128654135607336) (lf 14832607389) (lf 14832607389)) (lf 68723570810909) (lf 5973385289) (lf 811091)) (node (node (lf 127004935774371) (lf 136354072559706) (lf 127004935774371) (lf 127004935774371)) (lf 5570601027) (lf 139103322218709) (lf 14093884496544902398014)) (node (lf 4228259887) (lf 119310502109321) (lf 6778806307) (lf 3178785))) (node (node (node (lf 99516339626131) (lf 3457383) (lf 99516339626131) (lf 99516339626131)) (lf 4362543145) (lf 5704933443) (lf 1062978719843958954)) (node (node (lf 123705863954589) (lf 138550545711156) (lf 123705863954589) (lf 123705863954589)) (lf 139100905971885) (lf 52232909905947) (lf 17114800375)) (node (node (lf 6789194545579406164104) (lf 128658296356966) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1613893) (lf 69825498701903) (lf 141304359002337)) (node (lf 8781505959783715651750) (lf 129206375243971) (lf 8634112179769926238370) (lf 3260721))) (node (node (node (lf 155037179543579) (lf 3375481) (lf 155037179543579) (lf 155037179543579)) (lf 34638710399003) (lf 12544200349672429617172) (lf 139104127590573)) (node (node (lf 15235063971) (lf 119859653066816) (lf 15235063971) (lf 15235063971)) (lf 140200686117051) (lf 999920078253801626) (lf 140754200232120)) (node (lf 129205167038635) (lf 125908377247941) (lf 1144036915530023070) (lf 3195139)) (node (lf 3557187619) (lf 7315529805) (lf 1062975421309026468) (lf 3440961))) (node (node (node (lf 6241361947) (lf 3359103) (lf 6241361947) (lf 6241361947)) (lf 855787295844155546) (lf 12618104422856315781190) (lf 131407411994799)) (node (node (lf 125905424130211) (lf 138551887888456) (lf 125905424130211) (lf 125905424130211)) (lf 11806208975238779568160) (lf 68725987057741) (lf 14020088513050138345532)) (node (lf 7315234853) (lf 127007486189767) (lf 141302345490593) (lf 3244301)) (node (lf 11363464596172608782372) (lf 5436465223) (lf 6913040457) (lf 3490125))))))
set_option maxRecDepth 524288 in
private def p2458785 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20bc2b749c18d7a10ec1b9834708fe270422b486383c616b4359476d848602e4366856f0eda218a59fc6c30db52cf605c856e94ff1b0c53f4b3b8fb2217a59cc03100e92cde1a38456966b10ec22b4b338a6e15b2598c229059a1c7a597c25104551e1e12b86d88ebb1d743c3801e965b04ac4fa4b2b825617ea594c12b0bed2c9e287870e964b19943894b23879a138a590c43b08b1295e52b82068fc716fc35947738ee61f8a37fca910dfd2c7e39e86d8963b092c0f182149637110c3ad4b198dc6191437c4b17887e26324c9c993003d05f60be81770605290e01b82008ec300ec521475f8ec21d7a58ac2ef045d2c4e11b81dd050e07fa588c53d0e352c3e01d8206961b0494117477b8ef6004a585c23d14992c2621d8b0780761162582c23d0d992c0e1b9847e9603191437b4aff80762bf6434877108b1213e14c86fa8cf3007c33c878f1056213a0a7c14f02a6130c260805b15f70ed41d8898c95f31a5c01d80f70472080a163c32d07d20d9a162c2c7002a0b1257bc44709b92bd61268af3824a051a50fc2bd143d2bc61f983ef0bb12bbe09485f295d72bac576c5230cba1c2a575ca3b0e161c342928a1e95d30fd41b04ae787ea0d9a572c8a111f6181c566894095b32b6449b4ae195ba197432f8ae095c716b42ee4ae1934a006c56fc2bd0e1d2b76385870d0576269256dc2390016015a56cc8fb0c1a228256bcad711ee183444e4ad78bfe180444949a58a36269256ac2e50e6d2b4e15c821695a30dfc2f84acf8d5a11e2566c685004d2b2e0f18228959308dc5264ac7832a006a562c1d102911fe642887f89587190c2ec4ac18a3e0d7423e4abf9426218255ec1930035204608c822a8eeb1dd4408847e95771bdc55cca0b10e12ade3ba887f15112ad629e8a89156727e423f481590ca205253cc9c108fd1f66440881085af007c16b878d109a1f62414c5af0d6510062008a788f2321b44144769803e1da43c84ab184621b62557c28f04d12ab636186dc9557093c5474aa98d862a82553c2cd14812a964038875105d2a8e35c86750e352a8612586dc953f01c41414a9d85721c3a54dc1b905f12a664b986fa952f0d742ec4a9585b209f2549c6c705ca28b24b9c9730f8d2a464b98808951f1b0c36c4a8d85b2293a545c1250be5270e0f589c2951314f4543c6bb0e3d2a1636186d695071a143994a818372009a3b6c76d106126c64d8887e94ff092c36d4a7d8f8a1f7253dc53f0ae229e6201871a94ef095436d47c590ea1f123cac8350f2929d633785e894e71474538c35908e529be3b688628f2f21b43cb4a6d90c621943ef4a6b8e3e102c38e4a6983ca09f2533c01f00be1e243ccc86f0f3129760f58a5c94cb12b436e4a5994b21f0a531c6c3140d298643f877510be293252fc1eb0d8e08a4185827c94bb0aa413e4a5b88fe102438d4a598eea21fc38f4a578f8a1dac52ac8611499294e157827c94a30944527c1eb0451293635b86cc9497084c2ef4a4989561b72523c6c304961b62522c10b0bb5290e21d845a94831b0c0f1824b04511eb614486fa8edf1dbc3d64a3f8d4a1f0c4408852947b0d4c2394a3b8cbe006a51cc2590db128de4308a3590ea21ca519c74f0dad28c612a86d8945f14e438f4a2d83c6091c1144a2b82160852510c447144128a60ff8a278f8a1dac43086cc944b0f242714a238e961b62510c50b09b91f363b987cc943f0aec00d4a1d83c609241154a1b88b61dc63b8880c9433080c50bc80d142b20d43e54a1390ea201a508c2570db9283e0858140941b217c505c88110fd282627586fa940f1d2c502c24f0db1280e13387cf8eea1f3a500c1e3048e08aa4ffc7410e1527f6329870c93f712b436b49f9902a219444249f78f161fce42e87f2939f273c3e249f583c61b0c125822a8f6b21343da49f383ba0a3c0ff49f187ea006a4f7c09f0a620fac1fc863e93db0d7c237821b056b0adc15a801a93b70fac4ed49eb8bba176c1fb836093c310744f049e98d0e107401349e782ce19024f2c6c10d65278e35a871c93c306f401349df9352058414149dd87da13824edc3ed0e152766358827309b9275e037802693ab056413f49d385e60bc401349d18b661aca4e7c87510c1273601d88b2907f214441f497792ee00024e5c03508b127260ff80eb0bbd032e06580ae938f027c13e49c580e213724e1c2ef04f927064d88810931703c44c549bf8d8e1aca4dec2ef0e7526ee0f5827c937309f43558734936f15544dac553004d26ce36285b50d651d7e3af800093631dd440249af8bb224924d6c03b0401262e00080f9131526ae27089a9889e269e2268008934b146400d49a38566260a4d0c2b30562006a4cfc1f1133b07cc004499b8c7619040cb899987da006a4cbc3c1003526563418681004d264e3c4899180261d843be475b8eba1d6c000498f8b760f2431f498d8002262e009875b10da1dea4c4c1eb04f5261e35f873d0e692616177827a9307196c32c801a93030f1c2a984da92ff1abc355896e92fb0a6437c497b86f625e61e1833c92ef007c3af886f0f1125d63c4801e92e71db443b4971823e17da4b7c1250bed25b61ae88f292d703f410c496992ba1b324b3c2430d99259608585dc92c7123424888f292c3254449b85fd1281257e246892492bb2574243848d1209257648784831259) (ReplayFast.packedGroup 6 0x31560db81bb01d1314e09485fa98a3009420b8c4f8c8221440b44c4d8dce1b8c4684c4b882210d2624c41b0711311e44f892911ce02e411f82fe988b02ac0394c439292191449b4c41883e1a44010855c987f16f42adc1e70d65155e2ad80230aad30f637386e111b130ce22485bb0d65258e4b1892d094a23f2436c49510d930be2db85f0972b079c35980df04292bae10b821d03ce044253aca6515b129764658b67118521d6247856e906f21bc41b88750ded270623c809d08e522060f4844b0d65216e289885a90eb1be414788b309d622c2437c6e50dce23221a9c32d06a6219242cc00303d22162436c48f1259219631c88510cd520e606d883890bb03dc4f9485b8992145c428801a90b3010c42bc219042e064c0884837906e232437286f690ab077411980f703fd214e1e4833c90a318e40c58640909b02e411f83029073061c0874837919613ac46448358e9a2baa415c4851381208635c8a74903b1b245ca481b85b2297240bc6c118651f6e0d58c2e80271f6c00940018fb600023d1c7db0f451de63ed8778803f20ac00f4781909a1e023b3c84d0ecd1d9642687648f7f21343df476390ba1d8a3d4c85d0f511fee43787fa8f6321bc3d847af90da1eba3d2c8650f491ffe43a88548fcf21d440e47d190ea1f423c7c8810f1d1f96440881a8f0b1f943c247d58fca1f521f2c83507c90ca641a83288f7720d441047b9906a205a0c1c8510305035e42880d68d4b216c35247a790b21a923d2c8570d491e3e42986a48b5720e42d5478d906e16aa1f2c7ff07c90ca63f3832883531eec0d441838f72060a06bc7a501ad1e163d380d6803f1e3c00f47818f1a007a009c78500251dfe3bf80128ecf1e0400940018ece00023b2c76500011d8e3b1800098771814450810b0c0623ec1ae85dd0d5a16c42d98009008611ec357821b013e17840cb83f90035279e2de89e6829f1bc40a74a7b8d6a29ea61cc96912592d3e0178b4e9647113c5914c158b5e3052588c6bb1621297e1778a5e94eb168453a4b9583da2e52616c6c918592f5e3648bd694a7079452948638d92218a61bc48d159130d63608a38986716e44b84c318dc225f25fbc18717ed2fe63a58bf896d71b1c5b54bab87d22eaa617c18503a930b60f58bd6985716bc32a85da985302e411a82fe984f027c2998c2580320b2a611c3c70c7130861e385b50cfa18e260fc3c70841211e428884690e721cc3664c1d813214b260dc62b0bb5302631884e08f8f21943e3484390ea210a3c4c6c50e691df63708c0d0ce2007c3c4886f0efa30243258649002530661a8833c982f0d6c2f04c158caa18e41f485d890e721cc4304c13815609f2608c15f04f5303e0c5816a981b1404605c29f0df5302637c86f7053e0a7427f8012980f00dc14f8200980b02241004c0381b609ea3c1c01310561e0a600c541088211fa5ffc4eb12052ff651a881297f71b8437c47ed90561fb23f5c85d0fd52fe6154870c97ef036c08a4bf581c6038413d4bf382d609ea5f8c36b0be12fbe37284eb0ded21ce43a88730df12fb633d873a97d710bc2c64be987da199a5f3c66f0e352f960b3827a97c714d438d4be1814602340634bdf849a2a325eec441120528ae12681eb054628aa5edc35b0bb12f66141827b0122266a331c6530c75198633080190cc52d3e0188b4e8fe321b43f84bd7824a089a5eac6bb128d2f4e00b80150cc92f4622385150e1e2bdc5e7c4db032e2f3604889db00352f2e29b88b0845b16b41bf85f6844b08b4355822495171b245454bc990ee20c428086fb010615ba594c5b90d922ca259cc1eb0d6609ec14082ed167128a6349869d14512f1e294852700352f16291852500352f0e29d857107fe11fa185c30b060e089a5e0c01700320b0a5dfc0ad05f12ef62418b349777086410a8bb9813601225dbc8d10512239a42ac8550d492ed607f85da918b231c46288cb11922cde24b843d166d2ece17b87369763137426f833907992ebe2cc859b127d2eb604884e097570cb41e64b418d4a2d0423f4ba98e761ccc16f875890ff07740ff480790ea201c5834809910a21fc4328881101220b45d3c459174b013c2b74ba3910a21fc4328881101220b45d0c56f173f013c5904b998e7a2e625bacb7510fd2c063718b0096231b845884b9d8dc21bda5cdc87310ea20bc59e4b998d7e1cca5cbc1eb045d2e56095822e972721944044b9183d61aca41dc86510751e4e43287928fef21943fb4b8f8086085a5c6c6e90e392e2e31b8282971307bc0394b8783c61aca5c2c0b905fd2e0e36086d69703123c23f4b7f8d821b725bec5ad16f71b242f84b798d8a1cf436b4abf957e115a5bbc1e90d652dd64408b73905a2cf250ac5ad12c920364068a1504012dc6168871c96df000c00384508f171e2c00f4b6d8d8a1cca5b5c74115a920ce41a8832964700140388b2296d3129c3664b67891e2cf25b2c6430bb52d8e14286fa96c31b9c14786fa8edb1adc3b647ad8dce1eb25afc24314992d7655c86fa96b72ae438d4b598ade1bec5abca35105d2d5636e824f0ea92d4e166873496a3010c10d476d894e1db25a7cb430d6527de4fb801e969b126c59e4b4b8076080a41ec86510792d26444877108ad2d1e2da863892cf12844b34b4586d61dd25a1c003000a16fa5a0c81310ea21523b5c8070ed6)) (q (ReplayFast.packedGroup 6 0x24da1ffc34b00021fba1edc5a918f10e3619283ff08ae0e341ed87f081eb03d444a8903115e244422081dd173209943c787c310aa0b9446e42658b32166c484867b121503d621d80f5112e22c449081dd03072e640c1878f0f8621540e0c2e511bd060e2cc859b123219ec48d40f5887618842738769111a22fc5cc8b8101ea284c3f3845709820d1c1a18c8b16d611fc45587d916e503d6273843b102620bc23f856d0ade0ffc462880510161dc43f284c30982016c19183d70f4e078413082650ebe1d8c4ba87fd0efe0edc0e080f503052e062cc859b116e19ec45c48c5809e11623b4c4e70876077463e88a5173231fc323c5990b36227433d889e8c4310ec497889911662e640ee840587b21a943e6885505ca23821ecc5990b36188218ecc6107b2307418e895d18de1c7c44288831726205453784050ed22e04220847f118a2254323890e918b1f9c27384c108ae0c8c1a388c4970324e4323889a918b322c644888d0feb07743ff4769912e247c323cc6912bd101644c892d18d230e21eccc611196231c46c88cd11522324273848318c61c7c323843d110a284c3f38815118a2ef459084c309820e2c1a1803d0ed10c766308c1d063a244c4838895120a240c45789110e3e296422081dd110a220c46e88150f4a1f9c2cc859d0b3e166c4858c7b09ca13046418b80863b318460e843b063a248c48a8917112e22c438f848301ee220c11c8c70863b10ec18e8925116a24f4273848303ba1c7c442888311122e4c40a87a50fce20cc22b847f064a13042b683d9071a320218ec48908760c74460888d11661c7c273888511062e4c40a87e708ae11fc26083470686322a18ec31d0e3e24c463e88a6863b077421d888511062e4c40a87a50fce11fc18e84e7098210143fa431d925e226407b8c6484c70c741318af98d7e1cda131cc6104c6232c46388d9119a22a446484e718c610f435d84830c8e284c3f388c508ae2c8426184c107160d0c01e87690f72222438f871b080e069c407cc6b00b91da623f8c890ffe01740ef87630f35191e46388cb09061aec464843d18c6139c409882f110611fc2b6856f0e3e1c6c1ff81a70ed21e04401879d0b92130c40f8b93118a115c1c583490851172603d805c84c7098c323880f15f2172435d88c095f31aec48945c98b921aec2418930901f1aec49146478d7624f22e4c6bb1262229c2738b09101e1f3457c41838c8e060a131cc1d18c2172446088af111a22cc45a88b109ce10f42418c8714261f9c22b84c309820d1c1a18c8b08fe1ee4444871f0e360b54131840712ea1ffc2cf875e991732243ff81e10c0231e2644c5990b3e31e2643c883190b1c7c1688aab1155307637686f3124517260ee8c610b92244c4838895120a244452c88dd091e240c2208c1d0fce1ffc2cc859d0b3e166c4858c7b09ca13043af8c8308fe1ee4444871f0e360b5420389749907183463c4c7b8e161c3c63bc2bd1305307648184411839172663085c9124a24f448b84e7090631ec63b4c81880a1fc61a587e90fe21d6c2d2837898ef220c558c71f05a22aac47145c983ba318463b843d1902226445384e70906320c50987ff08ae16642e4889d18e21b045584c8391061c7c1688aab1121320624480f7087a318463e8931125e29644708c65183b204c23f836b0d86093c11486af0d6207b40f780091902287c3878c1d062532064ed833d07ee0fd43854c6583ba284c3e287ff0b3216742cf89270d822ac40ee820310fe00f4142828b0ec61c3c3bf84e518c931f621e84e718fa204c417847f0ada08e41ff80f7087a32042ce859f0fea201440787e50f9a130c260887f00b60f5c63647f58b3e16742cc8457068e1fd2640c43d03ba31fe3d38771161131f62738c7b94262c2263cc4050feb0de400087f498ef3184491889718eb2964639caab11bd31c60ee8a130f8a1ffc101887f0b3a167c01e828b0eb61dec27c8c658692115a18ec31d0d8e1cda50bcbcb1165223e482853712051886493867b12510c764ae8c6118de318c18e890f125a228c49c891f12ae22f42738621110a2e4c584462191aa1aec52c88eb03ba139c07b8c65046200ec1018a1716410c764478c6f0d6a318c630895d0c4208c418e4c6f98b22562636c28b131918864ae8c630c42243c49688a31272247c46a8957117a139c21e86bb14b223ac632888517262c1a632c6bb087a139c07b82390e3e31b4418882f0f8e1f9c632887e98db1c7c16a81dd0ada15bc20080b112ea0c4c3fd8285143e21fc1ea87c30fca1e3c260859d0b360eda52cc2d114b22152310cc630c42223e447860b119931ae3cc89748c4318844508c698476182c45a46218d6a0c76366886110be21a450987e70fb2282c419871f0e360b5463481dd0c42226444d8895112e110423f84e709821ffc2048457063a167c4bb4c69915e22cc45884e7087a2e9a310c6b50d9a217c505871f05aa1c6c43488330fb221843f381dd0c16241c4928917088211fc27387ff098210242b683270c420f5c4ba87fb076d319e6338241046e2232633c891047622aa632c25f09852156143885498c71bb437588c898c3318429e85411229318649885371245317e208841b07512f660b38bd892bf1b344af860b091a226262ec045056e085a62dc93109d6248a62cc93d0c16229a62bc35f0bbd) (ReplayFast.packedGroup 6 0x1b642568231115a02e41b8856f06020bfc27684e902f2070c4c94a059256123c5024c6586ba1b5c35386a90bba17644e0865d158d28166308c1d140a2aac5c088de96e7093c36f4a178b4219bc3ff88830e3528165c08a17140a1b045b986d897e310741c14b73849e23a2502ca050b422502558c46b0e15281622081dd16821ffc1b588830e3619b44af8a05142f25240e088e8940b19bc4a0495f8b5a1b042f840d78162318460e80d7124224bc45f8957114a256c22081dd04761234366886110be1f143f387ff1416097a06bc8bb01ae25523d9c35d1201035e06b88a08bcb29bc58240d798c2035c2f2892b110a29bc4a8823b16d1179660e87b30fce1f1434f85970e3e1c6c168866d12a208ec2f2891511be12340e08a4d1236217c2d087d9123211fc3648bf08bcb1c7c16882d50e36097c47081c11252169c2d4867112ed097e11d871f05aa1c6c34f848d149a217c3ec847f064a102412f40d783ba307406b88991146225c246844116821ffc1b588830e3617943368b7d1139035e0ee8c1d0f661ffc2208443122a247c246823b0d9a219c42f8a0b0e3e1c6c16a82d10cda237c0e0891b0cde19c448c878b0b5a1b243b185f301de054c08c80d68f6721844a8823b0d9a0c76246892a81eb16b42ec40b198c2155c60e825d01ea02c449d8925116a24f448b81dd08820c7449c8ab1110a222c3d287730f66238c447c2d10ffb0a1c61447b3838224d42d089330d82281218ec44103ba249444d848d142e218442f87c50fce1ffc3ec8a0b08fe1c7c38d8409064a0b5412fc78b04be03bc3b140b18aae097407a8c61183a02c418e8921125e22fc4ab88a512b611042468a1701ee223a18ec7fd18c2307418e87b312be225c305891e94530b544c9495f83ba11043c7885f12be256450b88a692bf077422087ff11061e3c42f871f0e360b343368a29114612342fe895f16822274118836b0d9217c452cc6af045128a607b886d03ba11043ff88830e3e1e9c3dd878f0f86097c5a04a178476257a3d9c31d18c230742cd8a170f66225c48d81c114b2237a50bc959114e285c42a89cf186d1ece2cd87b31146227c0e08c671122257c1688ab710bd1ece34f80f714b21ecc475823b091a257c447c86110be1f143f387d9141611fc12f871e8f67166c447823b091a257c50687b2911f07044a547b381ee166c34f81c10e3e252c11d895f10c2217c3e287e70fb2097c23f431d83ba318460e8931113224544968a59088208ec470895f03822184494859b0ffd02c66308c1d0162248c44b8c75116102c6058831d091e24ba18ec31d091e22ca18ec4810882307424781dd1262226452c88e1038224a42cd87ff11061c6c3378b83124d02c62208c1d063a02c416687b3117e22944ad81dd01ee2a2444287c70f4a16742cf8a2916e51ece45d82cd088207743d9878f0ffe1f0c441871f111e229a631c601128d1ece3d98c63114d1ece2cd859f0b3a07741668c65142e215411982870f861f143e787dd04ce0bf40e181c50ec61ecc0ab4c6581ee167c2ce82cd151222145b987c7145313b42748a28816322ec05888a098c7166c44f81c111222e061688a5d850e201e54484059116053e3b98c28816307742208c1d080a2974058895b151222145b987a48163077422088070f1e1e9c3ff87a5105a1f0c3dd88830fa615bc42a871f016223bc50b814f04ce0a141278312900f11042cb859b100e14a45b9871f142e253c5e3885513061f0c38687e5031213041d6863e96e7167c2ce85990882221444188150fce11fc64184c094bb07742208a5d0f1e1ffc3e188830e3e223a52ec4e909da139407b859d0b3e201c4ad8a89110a1f1c514c23918da21fa403c95501ee2a2444287c7100d101607b81dd08823074202878f0f4e1ffc5a087c30f76220c12f888f90aa1fc655588ee84bf0b5438d84090eba097c27684e90ef60a2c3f84405983a1664202895b128a29643608a0511d9101607b8441183a10143e287e7111e097e12f84c2942f253c0e088ee911f139407b88078e1e0a143f8425f84be1fc611c887e880b1104409847f183a220c2ce85990d8618341ec89fb12010f6616a871b081227dc1bc431d926222644598a5904c72aac47041c198f614a429381839306287c38640f584c60b3418e80f51152235c46588c70906232421e84e7100e23244658537118e139c4178b6b14b903d607a888f142e10140c1895d07b21bcc44b891f01ee07021ecca1707b2245421d87f087b310f429b83d88307060c37986f112422dcc48d4405924a14dc48b4183942e077421d84050a6e225c0c18920880b07744978899080a2e6207ac0f50de61bc44818915122e225c4588921123603dc2418b73123e070611d8a29050e07025b9cb99037a2db6340826585ee009a07ac0f512ba099448389391136249445a8917118b08ec0ee843b09ce1b34430885f10d2284c3ff87d9101720cc23f8647871a15b2132c95d0c8e225448188af121e11040ee823b0d9a21843ff859904ca2db4484464788760f6432387fd911a182c45e46478876191c3f8c897123e03dc11d86cd18e22182323c1dd087631f445186470f1e217c582464798fa16643238b6d12861da6305889c87b3226449688b30476077436688610ffe16641ec8b6d124d03d607a86218912123c48240f581ea))) (q (q (ReplayFast.packedGroup 6 0x1e2c02f826c99372b8449c426d834a09b264cc4990d9a21843e28c6d10be282c509871b0e3a14fc16a879b8eba1e2c4ba877b188e0d043b1401d98fe007429e879a868310fc1a08456992729bc3e9479b89721e6c6494c97880215b23cdc88514de1e6c47587b589321b323cdc8850f8e035c63681dd11161dcc44187d105a20a1c17e826904ce21fc0e180cf00be1e6c3ce87630f6a32566478156803b077425c88a3112212641688287003a1b3438e871f10c214fc3e287d118da32461348c7504cd31fe4508239155614f44508c7f192222146494c918f8e21fc14388e898ff03dc63f8c910a7a324e38f82d111d1324607b8c7f111f222c3b9888f11d12b7e28d8ade991f10fc53ec5a70f4905ce01d8c2914fa080200ec8830fa222143e38287097221fc0b9801c97a300ec10241738516077407c81731136099c57082d11121007644287c718da222c3b988830fa20774168828717a20bf4134801d0f7f017c3ce87bf038d323621d87a4991708d44484c6d83ba0a3401e820097a3222c3b988830fa20774168828704d2099c17e805f033a31aa180c03704ba0c0437686f1114e256c489894f0a2a2eb438589590ca6182c49e4301806e0c045e8895b0a7a31b2644c20100fa09a2636c911114a255c11d8b6910be282c38d866d18da24ec302860f128a23fc2d686c906ba17cc1edc5dd0bb203641ed47b18f321ec4643c157190b017c1354c838b5e195c2ef4c6d8c16255a5e8c25d17a2229c4898959088e1454387870b179e065c305893d15c2194c63682c297a32f444864c7d823208ba5e8c8a117a208ec4a84bd1914214543858c7d190614d45e84c8391421c7c16888e912a232063058c7f95c224da63ec5150e1e0a1422381dd110a31e43e38c6f11d621fc57080f71271319e15e8a1f13b60fdc2708c6708f531be3e38a6f04021b3401a848108ed0c0601b8c6f060131e64458773111d31be637890c98eb06945334bcf8e1e1c2c5e784dc880b0a1c202871e830731ec28c851b030531c64c1870c98df09745d6c5150e1e1c2c0cb844717a22eb4329865d003631b6048809b09c211ec634c41717552eb628a870f0e16065c2238bd1175a026c00d89db09c2319e0148c44975b065c223851508ee11ec25683f706c6006c1968bac95fb2bf43664c4789fa13e44c84c1d8476035e0ee80d6962f03bc0798b16943300ec50c8b0789362c1a5d3cb450ec52dee30788f4968b169c22287fe95ff13a4213856c918b2c4c405c13305f920264a1889d0f7308ec3664647867e0f962ee85d907b7065408740d7851603cc0ff40b1978e1c2a01bcc1d18c202c42e0803701ae2444490892f117e22944ad843b09ce120c0ee82630e3e0b444768aab12ae08ec57f86cc84c7120c21d888511122e4c40a880b0f49035e2e08c61183a035c4ae826312b224c445389131246231446042639176307463080d712ba0f940ee86470882098c44c892d125208ec50b8c3907b6249a323c1dd1206225c48f891b087608ec50b86cd12320f6e42f85ad0fb2282c23f871b06d619b45bd426383ba170460e844104c6191c50b889f0c0a252a131c441110a22245c9881514de1e94419847f07b6293411d82631129191e2208c1d128216b44a8871b0cda2284364823b0c8d1dd63ba885e8c8f1b342f88b4510bd0f6e487826389ce191a06bcc61183a035c49889131246230424184e7087607741f2894f04c616843ff878f105e20145d3426383ba244c21d893109ce120c4a386c10dae12c401d838b164220143ec87e50f1e11fc26085a707b5035e6308c1d01ae22bc45988b10876120c27388091909035e1f28c61183a077406b84811706098c21d84831252285c4934263920624244858441142d035e0ee83e518c230743dc844101ae24144948a17124e1b0436c823104c622145c987c70f4a169c2d4803b164208043ad84f309de0a2c3bd42638e3e0b4413147b983ba240c48d843b142e246436086d9046200ec3dc888517261f1c22d8203067e03ac57147b98e3e2aac16888de81af07741f28c61183a110406b8a171556239c1688287151205e462343e58b5e194c385870d0bb20fd404f852c81af11046308c1d01ae204c3dc8a1311121c7c1688aab07c9035e2e080d7088211fc1b5895f0cda1c6c442888b17261dcc555888f07cb0f9446e40d788822ac406b8ab298cb1b0425886d681af077448484e701ae2ac638f82d115562392502ca05120a12144794a058906122c47843e58076139c22c40d7910a22245c987a51066191a01bc0b1183a035c01b892f117e0c064ad8aab170223b20bcc773111500de6308c1d02f224c44538923118200dc240848b18ca240201bc1dd08822aac4778287046600dc4a381a9129e16845a0878f06e61f0c4808201095a0d7401a86d70d5211e20d4c5af0ca6176c385870d03262f1a01bc44103ba2aac4778233050e16b436086d7095a240405c8301129e28143c987c7102a1e9456d887f08fe169c2d4803701d603cc1b583710ebe1d6c2ee85db0ef6257c2fb8975067e190c27483b1084e19b408c82cf038605441f281a8940b02e414387df106230a4426856f0ae20b3c0e284ed09d210944c943018ca62ac42ec417998c23074502888d116622c42478441155622ac1688a89110a2224445881510661dcc23f86c30dae) (ReplayFast.packedGroup 6 0x1f3443586cd0902183c65488f2904f0f8c0ee828f0a0e208c41387971272004a029c4b903ba0074147825d187a014c29e871f110628d43e88b61181a1be41348267135f13fc0ba89ae8f631ec443cc1dd051e21e2501c4a716091ec60ee828f16c213fc29e87b10e3d21e6606887710e21f1c3e78c888fab30344b98c068f8314fc0ee828f0c2221c43e78a0b04d2099c63a871c8c2314fc0ee828f16c21be427f836d13221e0c4ba88490c221c743d8c88511061f1c3e8876f944e09a2308c1dd051e19cc0d282670ca21f4c3e3885c86db0774501405384ba007461e82d100a622441b68aab1145100643d88330add0db625c823d05aa077414784a70d9a218442f8a350f8a1f445058b61181a1be443f84ff02fe14f43b3877b0f061c6c3ce87af10921df402f865104d603c40ab40538b8a097400e8c3d04720db424784b900a60ebe14781dd0f8e301c43f80ef10ba035c36582d5080221e4438887b108e1f3c5058833075e1c6c3088a270ef609ac3d78cad0eb9184638d82d503ba0a3c27f8c970ada007c4ba8427108218443d843af85aa0774147853f0e321e2c4ba876313221ec41d786490b4e188a200c28f03ba1f1c603885d01ae21fc16a8b610df213fc513877b0f0632943ae88490a7e100413587d511161c6c3be865088031f1c60384ff0ef61ebc07780d3026f110c3d240d38c3a055a029c4b90fa620c443b888510121f243e1876f0a7a1c6c3ec828f0df22d8427f8c0d05aa12e43be878108022a8c20485710e3619b416882d5059a0a3c36180d301e605ec0298137023208bc55881c98d5e17ca069c1dd0ef61e0c3bf87970f8221240e4865101ee11fc029844300be04dc3b180d304d51e0616a878112ea1e745b084ff051e1be460681dd132224e60ba8c84901321dc655436d851e077440488770f8e080401a885d10f620cc4388a0b0f9e29bc3fb836d091a24e2657c35d0bc124e6240890f1272111c23c835d12c532b6338815686db077460386cd051e21fc077885d01ae12e465684e509fe0db2656c2d503ba0a3c64b801f12ea21044c887b10a7a15b438d84270c2319bc308480983ba0a3c5b08c0d09ca13fc40487c70fee29bc100803506da1204253890f088e11da1b6c1dd01ae0a3c10080351322217416a86cd121e24e4223897508f60cfc1ae88fd084a002c652836d07252026442828f0df2190c5b084ff181a0b5425c8cab0f9a21ac43686cd0a7a2c44336877d1296202432789390b5e18ec41c85da9013221438d866d0fa6190c16a84b903ba26443b389750f3a2a8c40485b50c76052c6424cab910a1f4c5b084ff181a0b540ee828f10fe035c51380ef13221e0c13589750f6e14fc0ab877d0e3532a61ae8472994b21fc06b8ca181de263260ec35708e5289e06b89af8ece1e7402f45e5944e30722e2c01d0b8a24c465088a68b8b007412e8c3d0b8a26bc44c84b9194a08e40ee828f194e179438e4ca783ba0a3c3398677034a24a449382670b6a1f4c3ea87c710fa21fc42e86f901d62d944924ca5913212e411c81dd051e2adc53585e5910a220c3e38a350fa231b406b8b6104d2140c2f28ca38f2e1dea55bc1dd051e1e043ae879d156e2d8437c85030a0a1dec501c0d702ea280c3e14ab783ba21dc43887c70f9e179413449af89f62d8455b88708bcb31b402f434189f62d8443b8b9310f620cc4388a0b0f8e0a3c43f8c6d01ae03bc1a045c584ba007461e82d10bca321c44c823911c2093c36185c509021b6a2e2c1dd051e00ec10087c30f961f343b8887d0df2190c21d878f08b6165c19f85c5135d296e2a28a5a956715145598aa2990f13ec5b088771726120c58445e5990e226445184fb09322d842f28876990f0b5422984b9194224b411d8c3908ab08ec0ee828f10c2217c51a87c50fa22d8437c8c1d10fe31b410083e301de11543bd877f0ec61e3c3cb87af0b4e321a650c239193f13ec5b088770f8e077414789ac86830d0464bc53f192d0d063ae834112e9007600e88ba98cf1454385870f088e319c5e74c9d8ef60d0c3ad4c9b8d8217ea623c70f0e1a197c4d2443f89321d744ba8c47193610fc57e4c9b80720d063bd83410ebd3266204847e803b00744954c7f8cde24a23cdc233050e0b4437681dd0f861f143e78a0b0fba09a4133871d0e3e0bfc0d2840b00f6299a00ec01d12a51e366238b07087f10fc3af43018b5e176a01bc0e102d100761808037003a1bb44aa401d803a229c11c88a703ba1e6c01d878d11de05ce14381728f1b10ec3c64bc38d82251a3cdc483114e077421d803b0f1a23bc14382cf017208043e187cb0f8a1f643b888330fba2c845e1884d09fa13e43ae81c50ef51e365708adf15ba24f44c180f7129e080c2cd8a3e83fb2034590401d98fe00740fe823d114507f611c801d98fe077400e88a103fa254424c86cd10c21f145a5426d80b213720fec1dd097203dc07780f319361264366886110be21a450987c5141620cc6368c9903fa1c6416a803b04da100455186710ada13e458b87830ecb1ffc22d83210f1909b624c86cd10c2284c3cd41fd89321b3442f8a0b0e3e14fc38e88610f8a31b43e88a1301de077413687d1142603cc07780f703ba13e46238b170f0625d43ff86730cee06943c6832104ce07f422d426d84da10fc22b83210ffd09b63b287630f3a)) (q (ReplayFast.packedGroup 6 0x184412f43dd8ae20f742b746118c22155a3d9c12d0bf5184628a84a7160a21a441988610f8a08ec376871f0e360774308867114f6013c1008203050a03dc4a485cb126d184625386110edf183c47d4611875e1454223823b160a21843e2885f0fb21bb40ee876f06ba11ec01a820301de1d7c22187ff064a11fa12fc53d087e184412f891c8bcf049c113425f894e2c1443087e70f8a1bb40ee844104be1ffa1ecc5e707b1184611d81dd04ba111c28a8af7094e2c1443087c50c221d9423d84b706ba1dbe30589368ecb023c01480468c3f07741438c2904d21f443ee4611888e1454239847715ee136c01a808f005201cc19683e90402008c14283cd0bcb260c389428d83ba0a3221fc43f125515ce0ee8c90887f15cc29e88a1087e24322e5c6530e2510fe27e84f912a200ec24d82390dda1c7c16a871b03ba2c1425d886114261f1410180f701de10fc3c18aa30ce22c5c3b2428d851a30122e2c3e3132115ce29e88a1121a1bb438f82d512a2126c3768b05087e21a44198c968acb07741468a4282e707740b9443f8076126c11c81dd160a12ec4308a130f8a080c077843e897708ec2f2442585221be40ba8266875f0b544ba405385a2014a00ec01d117504de38f82d50df61bdc2b68c9705220f7c4c9405385122e1200ec01d00a604dc453823918b62d8443d883310ee29bc4988b6912b231843618aab11de02e42b784810dad04de029801d026e08c41d78899112e13ac29c8b6110f620cc11e88a30d861b6c24080550add0ebe11c8136864f13ec5ff413780a6077400e828f04ba30f409b8899112e13ac29c831f16c20b4443b887b11221f1c537883304020c9c45186c3049e1b6c2408ba4864f2da444c413780a6077400e828f04ba30f409b8915064e0ebc3e187cd0f9e282c43e82690e3e12ec5b043af864e0a3c12e8c3d10fe21740758925075e24540ee825d187a20dc3218c610e3e110444287a50b2e176a1d7c8711416318438f432785a22384555891504ba24b43058925064e0ebc3e6887d106e190c302860f124e23cc2d68a96875f0a3c496860b124a2454193887f01d61814307892711e60d061ae8ae2864f24142788b6110ee29bc61c413780a6097400e8c3d026e21e418f83270f861f34505887d0c221c7a193c31f10f20774147825d0f821c7c4418a350fa220dc5b0826907c6289a09bc2d1026e0c9c3e6887d16c213ac6394327826e0b540ee828f10fe035c077832709d62d84438887b0fca282c41987d5091e0ca2193c2d111be2024361824f0db612041d7413785aa04dc0ee828f064e13ac5b0887710e221ec3e387e5141620cc43f80d701de1f5443683298a72325c2b6897513221d7c1eb844509810c9e48f832710ee29bc5b443278c16245c12e88370c860c9c3e6886b16d10c9e5b084e503ba0a3c43f8cab01d631bc35685da826f07741478137063e240c27d8b6110e21f3c50582670e3a29ac0d28ab6863f13ac29c8b6115721c7a09bc2d1026e327c55588dc826f04dc481890f09d62d8443b8a6f12d104de16a81dd051e13ec1a08b61093221dc438891f0f8e1f945058539087a21fc38d84c10f4a03bc203832712ed014e02988a7047217140298913088e229c49884b903ba0074147825d187a04dc43c831f0f861f343e7887d04d2099c5b089af0df10c7e489831f12b2097461e887903ba0a3c100885d127a1094438887b0f9e20cc1348329144d109614781dd040200d412e8c3d10f22d8427284ff08ee11ec24084ad067e24040058ca508860dbc2b281dd0edd0c7e489860b127a0c7c3e6887d10d62d8436684e514cd0c7e489828f0c1624f40ee8201006a0c7c5b0887714de1ecc366431f851e0774489825d187a21e427284ff18de1f4c3b741378b8a014c4898447114e24c425c81dd003a0a3c12e8c3d1272256418f887710e221ec3e387cf1066080442e893d06521f5409b432989fe0ca209bc1dd0f8e229c43f80ef01ae289c3c18ca504d61edc0d181570b4e04da194c03512260ca424084ad1202109c0278572865311e41ae8ab0863f244c45384471272256425c828f04ba30f45b08c0d0df213fc32183290f921f0c3fc87d9063e05c4325864f129e24f42d785db021e03741a6c6c30d650c7e48989910efe1fac30f8481095a2404005831f059e1fc218fc53b12ea0dc41c9847f0b960c7c1a64393884a0dc41c9453b8a7625d230fc4e50c3e2ac6480860717861b5a30fcca91706318c49e432989ca077443f80d7040203bc3c180350f6e11dc23d8481095a0cfc480800b194a110c1b78329144e09ac2b2c7d30fee20541c9856508fd0ca60d1815701a6187c19487a69273244c0ee828f0c1624f449c88770f8e29bc10086cd006a1ece24084a30f6611e249cc60b127a244c5b084e512721f3443586cd14cf12042518ca9120124e614789130c1624f40ee8201006a11ec1ae860f1201014e2e284b904ba007461e805311322414223893904720774147896d10ee21c43e387cf14160804134871d14d601f46538a6692db07741478b610df20f8c1b6850700fe022413482010f8e1f4a49cc23905a2238449c8aab1259141e28388258ece209249cc90503ba0a3c3058925127221dc3e38a6f04021b3401a84810c1e25b423c4939920a0a3c305892503ba2d8437c84e518de1f4c41380890402) (q (ReplayFast.packedGroup 6 0x1f3c50589f301ae099c38e8a6b01de06943c5801f0ec61edc64a436d851e1bb40ee8b610df2140c282836d0f06264442484bb0ca221743e187cf1416099c38e8a6b034a25d225dc6ed03ba12ec3e38c8f194912ee37687d3110a186222ac239121a0a3c37681dd0ac2115443b88710f8e1f3c50589f30402035c13382690e3a29ac0778035034a1e2c00f87630aca1edc48e8157097e29f222ac6ed0a8225b2190c38f051e1bb40ee856105aa0b4422a8481095612bc48688fb0f0200ec2a283210f961d7443b87950f3e2d8456d850501750e3e25d8481095612bc14781dd121a23ec3c0803b08761f0c3e587d90ee211fc1c7845a89770a3c37681dd0ac2115438f8885110628d43e88b610df21094134823900fe0f8c3c188490efe1f1c0ee885d13e619440778763174e323c283445585a2303447443d9868a12941ec828f0dda07742b089510476182c3cd84810f7212ec430885f146a1f143e88a0b16c21be414683e30f06212432884550c33099c30c871c88ab218451a8b610dda0a3c37c83e30f8a08ec14687d105aa28a42a18455104d1e6e4a8860b126e1e6c3e6886b0f72183c5cf88fa8f370a3c0ee879b0f0224323cdc23b03ba0a3c10080350aca31ca1ecc34507b2120414786ed12a208ec30587b90976218442f8a350f8a282c5b086f90e3e1c6c14683e314521e0c33888490ca10f661a28951051e07741ec890d090e1ee443087c50f010f66305893707b21bb43e187cd141621f438d8b610cda1394307860511f62f0c4a043d984760a3c305893703ba27cc10080eb006a183c3ea88fa868b1bb40ee84a504ba0f641a288a50e922cfc29a879b090212ac2578895112600ec21d8541112e143c63a8ae118f6226c44f83470b36116c3b887a68f3714d43a4825d0f36318c2a08896967f1bb40ee8c8111220b44143871f110a1f1c59f84ab112a26b611a89ac967f1d246448231167d32266408891050e0b4437681dd0e3e22143e38201006a322401d889499131d2428f84770d521b5a640c74915551e6e3a48b72868b0f642528345170a1e6c4a94c758a1e1c2c3878bc1032e0b0c048809709be164420684308f370774474828718ea12ac48687810a821e6a63ac7490a6a09746318c738a822472631c50f0b1e1c2c38780971017065c1614565888e142c23b434598c6202a190c43b007608e40ee8b930f8e1e9422d82030aca035c1a28321194131be292870e90171bb447482d1050e08cc38f888511161f1c3b9880b10fd318e1ec8b85094930363a78b7297ff1d3c2578b72970b1d3c55543d987b2228251dcc7b0a4a318a1ecc3d917fd202632e8a3a87b320245c28c0d07b1318e63d8c7105762f12606c951181a254a61cc5a10ffd30362a08c8112390f665c283d89007004c4014c0598da26322d5c2850625000600085aa97870d7465485ad15c60f9435480d90be50f66376895112a60f6438f888514de2f0a1ecc3d910c22f0a1ecc38b0dda077412e84950f72217c3ec8a0b0e36301423f87ff064a0f62602c43b08822434633891c97ff1dbc4a84b85894a2e14404c8e905a220225cfc541090e24745cf890c958312a4560480992a220245e1c4950f7120264a8823b10c221ac3e2877310112e9601d845a974312a45cfc50b088e32a2404c951101223a25c2c74d12a52da6445877300a708fc02945e783da179a5abc56f159f2e4c5cf4a759726289e4198ba0894b129445d488f865a0fa41b147f98eca11ea3fbc40116c11f561ae8acf0bb90dbe1b7825e8f9302dc044856e894b002c4aa40d5888e145423b400b801624aa069c0d501a510163e3820080172284202800b09491ec64b98b608f0308e44d6461f92e60802252c28f03ba08e425288770f8e080401d890c894b2d8400ec4fb1219002e20286f5003a002c3aa43af888e318218fc35d08f1097e221847e801714f4202825f00160c7a1c9cb6116ae15b2194c4eb16c10c7e37681dd04721f5448e84eb063e2d8416a887710e221ec3e387e5141620cc361824f13e6035c53280ef11f61294194400b8972101414786ed03ba08e43ea800b110a220c3e38a350fa227cc06b8b610f621be407784ff05aa289c3bd826b0f5e034c3ff84431949002e25c825f080a1b0c12782390dda1c7c38d8a65091e19b447d800b0c3e1f1c3fb88150c0e27cc42e894101d603bc49b895f15c60dac19f847f0726110c1d7461f85aa0a3c37687d310ee32ac37c877d0f9229d432189490ff21e042d785d9067e0e4a0b9c23502e5101629e861f003a097c452874b11220b4437684048c3f097c00e861f111e254a58bc43b08fd223e3a5888e956f0c941bc488f8472223a558c1ef03da0022447c90d11d20b440b9461f8c3e223c4a94a7b8d822992416c7e5105926be168871e911f007412f874b111e26ba533c3ab0bb20e9c1f98a43881e10ca4d7c9af0dda1c7c29c891c8c3f254c521801d04be1d2c47485150dda31e430f871f00b214d457b4a43803a097c4a989af85a225a63a588e8927312b465446118c22136a1d7c75f075d097e12f892a918b177c43cc8390c7d20de22781ef0d651f0627687c090130a1c462425f84be25444428a6f1405097e12f892a8fe307b43f5c5bd0d651f0602d84c284bf254412f87510039097e12f88a08c2302ac270443f825a17ca12fc43f0a7a) (ReplayFast.packedGroup 6 0x9a6f0c2f7045d377e3478d409bbb0aa43874ca58b4e32926edc35d08f537661668a2c9baf04bc4fa4dd5806a085a5dec4fb1779374e00181051775374601a845e9b9f00d46e6c24b042d372e0f886b286730ce41e54dc98d8e07ac17782269b8f000c0234dc583c62eec00181b89b8700140394dc194de29323dac4fb173a1ad43da4a7590ee29d443d4dbf89362c82665c33f01d61772551c6e7051e332a29fc53f154525c61c189709b7b0a3c37c4dbb84a608526dcc6c50d6536de0f588289b6b036c0884303855e1c4a0e3c11d044d067e17f8303033e071a6d8c0031b6136ce3a08a9c9b6303645dd4daf850a270a6d6c47d08ee11241b14dab800a011a6d4cb5d0e39369e27d8b9c9b4b1b541144da38d7614f421d84fb08fe2ff45ce4da181720f726cfc17b03020c0a6cec11701d1340e11a8d028f73078c3dc4d9b81b204426ccc149028e036408a4d9784a21b726cac4410a822c0a1a9c35706a50a6e14d8d938a0a1bea56ac6c715a936461778a409b1f11343594d8d849a2f5a64cc40b1931296e3ec8a0b14b5271622789c49b17041410d4d89910a220c5c98a3508ae361e37b8ac3867e2b0a548ca9119b935ae6b584569b0b1b9c14486f89b07012410d4d818792136a6bfc32f0d6535f611c880c9af70cdc1c44d798e7e1c3a6bbc071050135d635786a7049a08a26b9c4b708e5200e40184289ae301c42704d6f86620d8a699c3311a6535b62248c1c9ad70cfc2ec45f98d4e17e26b4c6c90d65359e1d4896d0755359612382169ac71b0c6b0c2510db1357e15781e504f5342e3628d0a837308ac0dc8228971b1ae45c64d5d800a01226adc1670c7d354e10c82150136354a6acc1e5042a355e15582ad003535560f385b3043208542ed85dd01360fdc6a9c1970035354635b853d0e3611fc20483789a9f1aac13e8283013e062400d4d4d84ae003a6a5c4b11a93003c1d24b0989122c226a3c5b30bbd35161fc809f00351116222876294db0ac4386480f898e130403f880e94d7260c160870e8d9b11ec2eb821a8ad3048c2f9456785d21cda2b1c5690df6159c2b182ff14da1b322b4c87710fa29bc3b986cd0ad20bfa0d0c71d14d606844ba4d4383d216d435581e7001207943cd83330be1350636485f30be20df409580089a7f004c42586508fab171c3ea4d3d8086011403a4c81888e320457b4d3b890600f469d8aa5954a2c8269dc0b709fa15ba69cc6b10d5208aa631c3ab18c60e9a025c02d00951e3604d8046863708640168bba84bf0c6c12f4777807602e468980f900ae1e343bb800c9a6f027c049827e9a6b011c23d4d3387ee0d8a698c6eb0a821c6a697c3e9079509c60c482709a5b063c0ea4d2b812201ca694c18702d1349e04c80c69a4b024c03a4d23813a0122690c5b50d8a17ea68fc2170436095c0884d1d8a7a15b268dc73f0e15346614c870093170d241a1898a94771d3451d4d17849a0b646164d158d8e2c52689c0f103be080a688c2e51a1f09341124d0d895e2e0a25fc74f097d1ec63d889f2996316d433f8cb09a1719ec39a40f9852a03e41034d0989ca213a683cc4f08fd334e09781bb19a534163a486d89a0713ec3b886a3160d29263618a489a030b341144cff85a6264a67ec6eb0a821c7a67dc4fb166933e626d8cf7883e18e267ac6810aa61cea679c03b19b933c643b8cef94de33b62438a4c837306e40974ceb837604ba674c12d045d339e37386f899cb1b8c37d4ce3855e086a670c6e31871337e27886e50df5337621e84f108b1336e178827a82ef0a540ff817705f9336627d8b6099af05941414cd5893a1b32669c1b30c7533460b282f10505333e14c82fc994305ac14047cb81e632822a2c54506e211fa1b6c29906d91dc614c803b09f6126c10087cb0f8e1dc443b84590d36213a666c1b7050507f601d848903f9332e30f86f88f9b139437d46a58ce21d722e7c7a70d4a1dc43e6845b0b9e080a664c515198f111c23d4cc58a721bac38f84c3059a016413e47b5946e1ed23ebc6a90e650a863b387d70541330e3c7885e99830aa413d4cbf847a0db265ec73f0e6509c613881689977073c0df4cb98a961cda65bc74d0e1d32d609082e1044932ce07c829503fd32c60b2863a96e31bb45b84cad8dc2213a655c0ad015609fa653c74f14ed087e10f85f2993f0e9c52183aa993b120c05c876b1611325610f85f699230b7c3a28736991f0d2464e4c898f1e21c2640c41709c12c0e35e8b0298eb195c32a801a8cd3005c00a866898c70cd42078388989f0dd41bb897697870afc160801a93e31c3438582bf058227c25d3c70d174b1c2c2ed809f15792e7e15882b3178e006c1fb870a967f2eb428a870f0e160ac415983f7003529f621d84891749203621d84890076203422d496d86560e2244fc18b0501225e355827d05060624165485d84fa0624141484994d20a040da8c0e904f0a6c05983028fab1a840ff47d3814e03122cfc59f03be1e923e7c59f03be1ffa3dcc24b044d1e7e092825102891e6e3578c4e8c33150c55144bf89562dca25dc5430e3511562a28aa287b310f4261438f803e22821b6c4a100760d1658289cf0401014602882048643034407d401f868a129400f83d8834b01fc283401f871e0c840d284ab003e24320d2c455003f08e414786ed03ba0db443b88710f8e))))) (q (q (q (ReplayFast.packedGroup 6 0x2aba78ac6c50bf6038c3594f13924e233c47287fd116d3c4646988e9117605cc4954f0f88762432786c90b0b422422785c90d0ec222ea784c6c71d230b947484f07943e1c4a782c2b51e07091c10a4f018876231a771c6b70d7a250a483cee3120d3bfe2a984de9dfb1b84374894c9df724d433789329df3217c4358a0b0ee61c7c374892b11ce30a445c4e7384ae39ca77bc25704293bd64ad853d125d3bce29e89269de3255429e892a9ddf16e44f24eed92820dcc47d4bd58d722f525d7cbaf126a16844994eeb8dc21b8c4a74ee98d7a2f52773c53d12593b96389870b05521d5a771c4fb12493b8627d88e095071b145414edf8566006a76ec1e50ec938466ab8e109db7251427889189b0311346c04c6f8216094c10e48358e9a31bc41a4ce383ca338a76cc44719022eac27043458d6e11ec239803509020d1276bc515088e311c38586531012024404d8c8109c22eac23d4ed5888214dc246847e9da712a47604ed19d1e1aca767c6af04313b362d68ecb81fe27aa764c10704393b1e2d685f280b7016c4c64ec5858e0e92761c5ad15a13b062d68e1c9d7f02ac0f58283182606240b54ebd8f2e01724ffc9ff0e1e0af44044ebb89ce2c1a75cc121045d3ade23c89c1008d3ad609082249d6315ec7584eb386fa25fa758c57708e532f62a78cbc9cbb1a1472e4eaf85320bfa756c0b912613aae2d6896e9d5304941268e3694030b8c5408a009d4f1ea43bf4ea5879238a2751c1e304922f5a750c09701893a7e0f18249132d09b6272826c83ab051c0a2818d03a93a760f182491bd53a6e00d835f08e53a6600a81109d2f06340e94e95820a086251bca370f593a4e09682f5044d3a463ac87329c37153470d4e8f83d23a360f38008960b0fe43a58b05062a026400d818b04fe09ec5f080a303e6143c03a4b0587f2064400d8d370356074a352c6730d49265e0928e368b8b1284582417b82f613720d0c44715ee05ee26d8069132d021614c86e10fbe21dc4428ccf05fe30c4427817b034202142e24e8b8d5a190442880369d13113c0044e8784a2003a608c2b1182135e628f8d789d0b12b46cb4e838492078c6a947d38b2a1f4c2c54e818de21bbc4644e7f9a7204740044e7d8e1a1c2c2938bc29cf71b2417a8e149cf30ae435582150e1a2a740ca83f90cc939de07f85dc9ceb1d2c0e04e7381fa08525f8c5f317e217da738c163004d39be3588101057e086a736c6870e69399673682bf05823992736c6b1043639b423388090e2539b6358804504350a9e15382a50035119635685df06be1194735c9a10e2539a6387870b1ccf0acc40446638d5a198a1d8c3b113253996356801b18af202462b4e638c2e203a730c075003602a4158815d04f5397e39a8737036e107c0134a09897221bc50447698ed2226c30289328ed317f43b442a183020a82692c28104f602a46924cc38876330c6764e5d86fe17d272dc5170a26006a72cc4410a6e2c0a72bcbc30e1a39560ca821a9ca715540134e518e6a393e35a822e9c9b1ab4725c3f707f211ea724c10b148a1774723c3f71aa5391635386a91c39390e67e849514c1390604f82c89c7f065c0ca821c9c7b13ec5804e3b930618ea71cc44d003626941de84da9c6f1b241154c13815a304a71ac47708f612a41b145218a3a148400d4e3389162c0a718c9a91c5f38bc4ad86e5124538be37086eb124138b64a986e112a938ae375891c9c5318fc31c81b702d1389e5b78c3e9c4b234c379891c9c47146428d8bc318e129ae535870a9c43027410b4e1f8e96060a70ec35d195217642ee89c107f22b1a1e2c007078a05aa70dc3c10036144403184dc9c331b042f94e1781fe315270ac6870e75384e2788b9c9c2301a41404e0f815a02a426e4e0d8512337a68ec2f705ea009a311c5a10c45200e17482e7004d193e056859086930274019408789f614f4415848308761ae43708885110622245c98815146a20cc59a8b2108fe2e7437d8d1d0692021c1bb864f1005382e1c185f0950f21c45058a869c1301b4703c81d0011381605682289c072dc455c8d849c03106c2ae4da38906368a65dc0d91976045a6ffc19304f537f66c28dfb957226ba6fcca0b0fca1c7c38d84c1034e101c33c4df787d60f32599c483166537d627184db012601ca6f9c0150a6537c62ff88fa9bdf18044504327864e24142788914881b0f9c27184db01260fc429943e7881a0f9c2194ded858e138c26d809307ea14ca3b5c49b01721dac5834deb8242089a6f4c09b0595379e128828301c204ba6f2c2f519a936f6340873299ab1a0c39a4a3f837a1a3250bca3f10a90d9e1d383a907de0d9a35ac1bb004d0e3634f838c803f04c400f438f8e2a0e3a005c1f500151a2e35c8a168d131ad466a45f9811e006a2fac5f90be914be34480250d1514ae29580170a5d007e38a801e959f1224567438f83ea0e3a212c6e70849002e38a800a942f1ba450b4a5b8d76296a1b6c24306d90d4e1988352935f1bb44d74771846a1dc22a2c6bb0a891f0637987c0968b1bbc5a24c51883e31426adc6e71b792e363378b8c9a67121c5904cfd8d7633f230cc6eb0c31314e2dc8c529a4316f46ad4cb58cf634824c2c24d196905d60f5898481a705d40694037836600da138c5d31a65039e07382709a53036c6944de3874e103c1d54ad195a2) (ReplayFast.packedGroup 6 0x9f413d80692101214e2dd8852a103057c00d4d93934a05ea14fc29f1b25416622384a920b136d60c38db49e5b0a6c4c940a381463cb283fca01145941f650082289d073a0c7938fcc939f273c589507b8086331a83cd079021a26942e550798326194c2d7810517860f047145077934a1c4a83ac4470ff141c6011854d17613e56337853d1f293df6271809318e93dee7bd863a99a7334c83881271ef941ce8348e5b0ff12dde2278b76a0cb111c0229064a0e30384669506f851e0774133506d8166264a835c2a7152b07ac54a50699cb62bda828c3cd1ae13d467a889c49f0b4144799427784ee0f0c271499d8b5e064c7bf899d0b952e3617682eb004d1a6e505869b1de62e347c249d783e20a0c0df89d69aef07cc6bb5067860604344d250659cb611ea831c44d09ba136c03483bd0035418603889c510ba09f42718e5b1eee027c1f585329a6b111c72d8d3492f725ec004505f9eee05ea82ec6b10505416e69b85329eef14347bb4dff9bfe043a82cc50b08e5415e14e86fa931b192c4c6477d8ce61df282ac10d1ead414e42e8e5aa0a30f0c004504f8786009a6f9c0191be5360e7b88d82a09b29a414081b502d5412e2d885b3001141260c982caa08f095442b5045889a410e013806f09c5410635884cf10b940fe0248f56a06f041c10c50299eae07940c39028933b3e1c2689037133a217281ec8a112a624dc46988bb01ee08e43d8503b854e09fa56ec74b15b9275615889d4a073078c6c1503783e205741415035a02e3faa3dcc6c30f7136ee0838dbaa0671aec2525031883e1a3a817c5490a9a009a816c1e50d6540468088928a0573ba48114fa19a563e82736c6c51cd91ece36487b28cdf19bc38d50299aae09ea813c43b160533e6226861119f23ed40134b8b8d5e135c5c54be583e22f92812c2750c7d404e0f89012a0473e4438d502189b613741f480690035407e0378282a03b07cc3594efd83e216e477e8129004d406e0ae80e8a0333e445ad50179fea243208dc6b10d5a046a80ac15d0035404e0b382828237009c08d8efca02313ec485500f80de153426f4efd9dfa009a806cd210011402e31c8fb50d2140260b4863ca00f111c7d18476a00b04b41135003911e3e8a800c6af03713ffe30088a69ffb111c7d18ed917563fee0118f189ff3078c1258f3f0d66037c42b4ff79f7224227fac95309f624aa7dccfb912893fce35884e10c222e2265cc6bf0e8632e27f4c2bf1fd137ee6fd87ac9fe330f437d4fef8f5a2ae45b84fed8df63d94454884f11853f067b28fc111513fae46987ad11d13fa636381e3170e113c6c14fe78d922ac43594fe5935e23a27cac92711963e544704fe389be3f8c039466f8e3e19bc7c94fe3889e136a337c66f1fb136ee15a8dba9fc3113c7e24fdf91a60e3c45d4fdd8d5218427edc8d7119613ec46344b5896a16327ecc8cf05a22392773cee712b13f5e21d89129fab153426f80a30b2133e61e38cf899ef0f1c67b4fd385a23f4629e88ca9f9f230411b88ee9f9b078c12482149f9702445c44fc9878e152426d4cfb91ba23b467d88e09f8f1374270855317553f160138f610011068e24a8489121d055e13582690346055a7d3c6e71f4d3f0e01380671f62006a7e0c29911853efe2c687471e593ef63588c5513513eee0138c5300113ebe2a68fae9f7313ec4934fb784a608627dac639036e18fa7d9c0210d213ec6341815b0c752fb63628bec9f5f137c2c680a300e53eb639d8fa909b53eae08382149f5310645d54fa7851e09aa7d2c5bd1ce218ea7d1c4db1f3a13827d0cf1904353e7e4948f9315113e760558f189f37233416888e29f33223c1b183f509b53e5e46b82d111d93e563378b709f27234416888e69ec31ac43548127045d2ede0118baa96033d8437d8b01176d3e464a0866f12913e3e12a82169f1b15242104f8b836a06bc0cc4ca185d607ac6504f8983d635a27c3c15f0c7d3e1629e89289f072e347794f818d5e16f47b14c1f8aa61a0460f4f5783ca3d5a7bfcf1f02be3df631d863f1ef70f1c3484f59889a3d627bcc6c7170d3d6600283c91eb12b863a58ae09eef144400d4f7594262cd27b9c8d316c222ea7b8c09d013e086a7b7c2491e7d3db615a8c6e9e0b078c7824f6b918e244c1c788ae9ed31d045704f678512237279dc1e31e753d96147828911553d8e01980089ec323343d688e29ebf0ad410b4f5d824a17ea7adcee91e353d662718093015201ca7abcd5704353d560548009089e13727a9c9c51e82136a7a8c027082e35c62278d709e9f2404301894696a307a45a84f4d803a1bea7a5c3e9065a0d827a4c8d712b6255c45288bf0d6e007a7a3c04300820b140cc801a9e8b235c4ad838f117d3d0e0ee828704d13d0619680089e7f078c10c4f3d83de06e279dc24710ad3ce64698aa311752da65b489ae927f0cac1c148f98226066234dca0b0fb21c7c34d892b0dd223e4719893e9e6f1b0c5c84f3583c62b4a799c5531e6326a426d4f2f9e5e1bb437488d09e5f2364378894e9e3300a478c4f2d811a0312626cc4d11ae1bc44a64f2b98861be2794c021004a1572793c01700320b22792c0ad01522bda791cc4312a53bf60b080e89dd73bac77e4f219de21c7a78fc1bd036a18ea77ecefd12b53c7605680a909bd3c6e25288d29e33023c0394f1783ba)) (q (ReplayFast.packedGroup 6 0x55c68086bf03c6467c76790fb1c43138c6f983eb1c8238842994f5b9726340a0abc1570d2e1af4484892711ca1dc445b41579256055c34e86e7118e230c3b888a882af24340ab86a1225e1dc44744157921a055c46981dd1175055e27d81569a0334047ad8ff722ff092c128917e9a0334044954f5b84aa09647ad4d0192823ba44a98d0112aa243427d88d30c4214f445d8f730fee2b3c43b4d0192a630f44aa890d126e1b0c0f18d00a32f2e8c5884d01810e34047904ff79dd23fda202c235007610140424ff79fee465a8d0c43b135e44c63fa8882a1f7023c10b82191e4e44c2767c1e309ba1acc0478ecf042e3fe408390faa33f078c227844d1a72456c5dd408f8052023c0244427884e264a4e5c1db0d46272c10b5199917e4664455519d993a23b20abc1571fd9466e29e8c9ca33314f46fd5197919e25144a38ef31bf623928cac4b10dbd464e15b809d21c94646303889aa31f1cf48658c4715f22e645e7870b089a194c4049143147e024477f518d8ee61ff28bcc8a111a622ec4748aaf046607748bc4f119e2224328c5cae7089a0f0a36dc4b10db54626002844f2286138a8c1c73d15f21c2c5e99182a30f14644d28bc3032a1c328c2cc4721962f0a306c9010c1a229a7eac7490a1e2c9c3858bc307da0fcc7ea9106a3073c747f1516595ba1d2c12a8adf05722a744d28de5832a38fc6f28214a2bf078c8ae86ad089e11348b280090cb2457c6a94de5805601225b6c6bf15f21ccc6f28b6c942f16644698f0f114222ec47486e70d7a077450b518185c208a28bfd17d0d723ffe7ff893ca2fb3f7c4aa4fb39be224da7cbc0231f6505ce46b891112b624bc47688bf1f2e05ca8bdc3f90cd545e60fe890ca2ef16cc2ad5175821a3b3c71f85dea06f41ec0f48043206e396a8b9c85307860e1a8b8c1e322df092c8b6c6c3037145ae1e18d1d148145a6223850b095611ca8b3c1e71ba5459666989f4a2c71d1456a51618d864574125844f089a00246e2915f81b234e28aec6c322b1456e06c8008956b1ae41b98ab4a0fb078c83e5159849630fc8abc1e303714556243890ca2a7111c28a8bcea1971974865515183c608ba8a7c877229b2e4c584514b85d2009a8a4c65f0206177a8a3c9a50e0604342ef514592823c3c4a491211175450e20c83cca283331c83288091497292c389513f90121c4c2ef8193058544f600b83cca27702e44944f6f82163dba89cc51521d144de39f850f0fae449c89c86a9089e2c9c39b8d2b226e28fa89cc50f0e7e2f3a89bc41909bd44d65e98712a2671b1c17a873a8787008c00283c300e6138a898c1930122006a3ebc50f0e7e1f5c5e741838e82060a897c8b50b3222da896c9a50e0e44ae0838fcc955f23a414388ba84db077451a87d11ee609b45575129883a106419e8008a24f008c010868ca24b1d1c56a45678e8e159a891cc750c5214448914c238d02308a891c06309bd44862d086f0a23f03641174f7d8b5e1acc5588d811be63df24c7c187131d3df61e48d811efa3a9288ec10919053f0e7d28fc30011446e0828008a233145c72d8c751906061c31d5117878e214288ac6c71e121cea889c08d1fc544461e388649337266c0c482c8a21f1bec469828911d1443612980fd04393d7e1298f5ea21709345588226a213234c6c288e8a20f005c1fc8fe2a20b1abc117510385e644060049061889e418287fc9091f72424a57bd07515ed43f60868e5b1ae543ee04882c8a1f30fac271506f8dce41ba87bcaf7198e02a478c50b583e6414a0d0c3c703411bc637890b4a1eb1b1c72850538996414a879c3750ec543c600283cca02340444a649bd8d8e26f2580c2f50e69241e58d87fe8c8b31345808fdb120e40443228d8511ba38f447050ef850e08dc0ee8344a1db0bc45ec8008a1d71b1c6f24ce79eca339a874c44709ba3c6423d4475896e11d267cc5bb079233e2873c63b0d5e0a0a832c01520c900ce0218032a1cb1aac10b4853889a214a871c8e10f5a232a870c515088e1c3c38582af17860fdc1f690df9f46331a86ec9830a36436e4d1870ea1af11dc86b90a08ef31de43f750d98eca11da86bc7651db143563ab870aa1a70f9c21984130c7143460af8d76a19f14644d0870ca19b01c400447f58dda1fd2865c5190e15432614388d2a18f239411b88b6981301a46048e10a18b0ee41de83889c47388c53541a190a20682861c24311dd426e84d8e5a9cff11342278e7ea18308f445d50bf82ce03a204ac095012e085a02fc0f100bd42f612682d9044942ee51a8ff0a03707c480d50b9819e321285bc1f1050106d60da827ca16b07743c750b3806a2c82858c15904f542be76c8cc6a15b000c02450ab968640725f3c6e917cd42a602c8f42a14f232c0ee88b2838f07b40e350a5915226bc45550a383d60b64840c2a7210142862238472a04f221440a8c8d890a409a0abcc8d10ed017e02f8156a13f124c47e509d80d2011a84dc2ab020e079410a50998dee356c7ed4ea5800e16ec7525097888e35ca84ac5bb07922142849c8cf0f5a2392848c3c11a41423e0f98032a11b38441e0863e9c230794708801aa1171ab42668f86a11301bc843c85d20d12f662de81f117b141860f990609e5b1b8443b808505a63cb20d0ce5b034142160f28d5721013b7e8408c111dbd420e5e18712a103) (q (ReplayFast.packedGroup 6 0x4521bbc6bd06ed2fe68509140960b02b458247098e122fe2595c5bb1f0128be35b8a2e95db07bc6f048358d922caa3bbc74d106a2bb450f4573846a1dda205c40b0ae537e63758df89aa312346a84be98b622fa27f4c0151fd1173e35b85ce9813302400d5075888e43f2826c071211d1a6e5ea869a9f5f403c7d74f219dd23c82815c6c7045d398612391aa956b122c55a4cbb8e2a40aa03bce6100ed2ace5fb8cba86ef0ddc5594f158a2a41d275fc1e52099395e2dc8f14960b008475f47098e122c1269dc0191cad330e35b8cc289fb13f469d48738d6e21ca424c1e51091007e0fa801e95fb1adc57e4f018d723c0251fc6bb147d434e2a69122a18b16bc88c50a1a28e461283cc2e3221525ee4d4897aa05300648144ffd88e23ff27aac0ad1ea93e063568f809fc311347f04ecd800e3b32517c6eb145d2cce2738b3295470774551436d8d6e0db265fc6b7197d2f9e35c8be6a00b1a0c87645678aa2159a7eac6c920093e9e0ee8fa69eb33d646c04f178dce3c5a739c1e71ce53b5635b8ed49bc31b1c6f045c58d6e17127e5c43d1d752cae2dc8b2a9d271b1c7494e178b66385a72cc48b1cb138563628e1494071adc50149678d6e259a7dec5b322911f5e2a587d69f2b14548504f938d5a3ef279ac2471e693aae20d83829d2b1b247554e8583ce3a52697c6c31d090f1601283c484e709cc7e54bd58e2a2f52196c32d1a5d35160cb8d449913077427d86e719122d82180c65306013c4e06f89508ad715ac6834f1183be313a780c2d30cee1c8a51fc53d17cd055e6448fec81bf055c06f8a3f1c3e1d242878fd5164e1c2c5e78bc113061aa404880970dae137c2c884af078e10c2710c5af0ca617646a5ce210bb534e61288ad8947f352c0ab80df1c4628fc12581e3233e457c89684dd09b6023c1e08bc3042d198e2d786530bb20d6c86986530b5e17641ad8ba70bb60d44361883722b62ac43598d391d0e094436a88390752198c20e896c9a973c040ab80df1c3e2e0678888d296db16bc32990790bb51fd60a884db1e9617742f086af0cba354a0a8c6ad089a27aa06fc0df16da055c8be87490fea054446947f58d86092c0f1919f0dba137426d8b87011e0f9c79f8217021617545e190c51a9505468be81570e961d247808a3f1e5e2e0436186211dd2037c5b681510b2e20dc25282511cfe1b7426e84db0d6612c40f68f410bb244fc4bd865d00c60f348278121044a0b34790888b0ee63c4c2d088e711721ff449441519dd23e4421d8f2f0fea3c84441888b0ee622140a88f128feb3e4c1688f95226222aa0a8c15104a212920a8c843102a10ec79784a50f4a1fd473f90a703c222e426d853d075a11fc0a886269e0328fc4aa4c178e0a305c5e14ccb811e137206fcccb16da1b0c12581e3233e137426d86b3011e0cec2df80df0431332e51f815722fa1d243a58b6d1dd23c6c4aa86c304a239fc26e84db169e463c00a8073015208a40ed9183119e232c7808ccaa31f462c38980910585462e1f6866496db2db48be81570e061c1c4d285190e92462c08685db0bc21ab435785b11dee085410d8361001e1b5404784e307ce2eac20a83a8a3172db48be81570e0e146c361824b03c6467c3598217168601225b6ca3f02ae45f43a4874b09ca2db48c1c9551e2323a41688f10a2fb28fc3618a470db20944774917c82a30544627460d8c1a24f25b6c8c711963c0446188d9115214f43b54a3f82ae1afc39e86d90496055c39e8b6d02ae1cf457c8b9905ee278435f86d91d0e09445b586d7226e28fc2588413074a460c8c784e522f1460e5cc84192306146c8c551ad8de21f0a5f4c5d917d20cf28d5c10b1f9a0c340a451a991f63df630388a094ff0fb42ec415782ae3df453f82551aaa46a28cbc2550d861b74240890d1d9e467c8d28f911256405c7789196a3531b0c55581e3145a06e418391a782163f328d2c5af170d35560828d54a3370fd42ec4f7d92a622ec4698a7f02ae2aac3a28c3d1dd21d3c12786c30b82129473f890d23363df40ee8ee91f2224ac80b8ef104c62c428cdc9311226321c46050fba29e2d82665c8d10a7a1a2a53fc95314fe332c361824b03c6291c8cf86dd21f6160426e4ccba336234a3b0c03b09122e4c3e387611996081a8cdc8e91eca466c774815714fe469445d86c30b5e20dc406838f04a239fc36e86d90d6616040f68d81001120360ee880d122546967b28ee9121a22ec0ee89551f222dc48d1c8850f8e26b28cdca7f0d7e45fe65c87430e661b6436b81bd095e0bdc1288ae490f33d2c43c440585a2101253fca7f12a5458e3aa8a46a06b3d2c2ec4ac389621b72406c03b046a20345618aa29fef04144f54e219e96374e7da8d019a5218fa53fca7f0496078c8cf90fb1c42137253fca7f1dd2340425287551ac5340646388cb1fb6230c46c919b11512e0648288dd12262e044574a7f82ae29fc486903510ee2e4c80b8b09117529fe12581e31ba643ec8cf8a7f0b5e3de253fc4dd09c637cc1f585331c82199c04e82170d5e07a47a085d8942f16c42ec45ff813202ba0abc15712a509a62ff88fe82af055c5c28937128237c41348940880b0a240ee840484d3055c25786c304d21d0c8bf86dc84d31b7c53f8251142d069621281a504d1055e680916302ad3b3e35f87450db1055e4a981570496) (ReplayFast.packedGroup 6 0x2682043c8bb126e021c4744dc5816a15ba043c0870ceb228430089408ae70b3436181eb18223b7c5d789a50cb20f0484884fd9ae20022043c087121a24ac77884fd090625042b987df106222140438ef112822554780892b1dd21b2c0ab8dc50e4619d405c8c2907ba0a544c945738262120c21d88151c6615ca597c6c303d62cba6e2c2cd14a31b0c5284087926e37140434d1583d634526f7cb43106d15ce5c987930f8e15ca6e2c73d1282358c6f74d07a19e1c2a043c8bb0d96055c12e8d07010e254a683cd0712a5363e1798d8e9a0f371449b4cd19a0e07cc0388cd09b8b24343658dc502ad379e01085551b0e440a6e2c6bf125623a47fa82991eb621dc71e87011292190c13c89d31b1e009c34181651a0e01c48734d8f804215540379061202600246c3c3c92089341e3418165200a16ec1e4864084f3154c67a83c70d02279c4d48f3309c637cc8bd82790c79021e774892b12aa243449b84fb010e3bcc64e88e499cf37cc8bd4c8d84a208a22b5c6c303d608a46f3822e810f10ec37084830ad60ddc0438a891622069c16b4bbd8e3e1c6c166866d17b115ae29e848309f610ec370884f10ee21c443d88150b3e282c4198f010ada15ac2b74baf8b76363a5cdd14f19592d8e361824b095e1b7256fcadf11752b8637386ed12b52b7e06f85490a9a1a7e12586c30d3d203627d8a13146a361c5de415782ae254234cc9a509b9055e2428157128222ec46991650b2e254c34c895522ca465a34cc90d125625543738937010e198e5538f808b2f0954767415781be12140ab8597121222dc3c088b70a6a2b7c493848311ca3ee44a28b9b2125165e0ab8597090a198c45486958d86092c8cf8b868cc7055c2d080df090a1a643c08695115e203489788b90cc6388234cc0df0a6a154c2aa8ae10d312b7e39e8e23230a2eba34fc1e304522a044fa46998d7e16842cb88af116622ac89788b9004e066c34c88bf0e7a3c7a34cc4830b4a1a7c34a8699051213ec37d8adf10ed055e4a080df090a055c454878115c3037c2a9855515c1055e242890d01be055c7948bbf148222ea0abcb6302ad2ee617a8e9c96c71afc39e88bb16c6461471181e3049637148cf91870d6637843878b4317712d8e39e86bf1ac1055e06f85550aa6055c57088be82af037c2aa85530a6a055c570c02705ea29024e5ca13146a1ffc5b189ca82af10ec35e86e71166009c7b284fb0906066c37d815710ee078456fc8151a0d26b63978eb5004d203646088b3117e13ec8cc478f8dce361477086f68f033ca45df8a40890b2544069cf130f02121406988d28dbf143c3a486530e15034e5c280d2834b096436f40d38d42152c774853501a6143c3a48b270e160a140d28909128e23948d18fe4834b168456f86531291034e35086990a963ba42a4854d0ac214d425c81a50f1e009c4a388e5128a066c7ec8dfb1bfa1c7c2818505110628d43e8842520de1e0c3db80d28f1f12e429a85610a963ba40d285970d3215242cc85a10f1e25547f2880d110a20544d68c8d11fd26b67748fe5110628d40fa8ce70c8617647a5900b129120367cd88f5204e1c7a3c7c599097214d42b0854b1dd206940fa82c50d42165c4068fe5071e221444187c7146a26b42bf857715be2b843c788ec95c307d41478ce70c8617642ed835b06a203ac08480ff040a006c004803500ce028256fc599126d26b625782510dbd2036477895b127a0a1c4064485890a25023c7c287135912164698f130f02152c2a4854d0a6a1e3c28787490e161c3c0cb848515c2387c56f918b1fe6009c361824f230112163a4850f0e1e0a140ee890d168212143768901224639fa5a0c749095e2a123c7cf130f02152c29a878e890b3ba45a0848511f52d060ee843b1dda2d023c7cb851dd2158425c81a5087607747749141051e1b9c3c787c3226239fe4d688ee834b077446e891312220a1c3768dfb05a237f44d783e3110628d43e881a48f033c4c3c089412216460c469869521da442c2d0890d18823ca42cb81f5094a09648be89290d8620dc73f86b303da1e6c1e48008a2fb321c4a9510ba1da07d45c0cb8112a943b62d086bf0aa615548768745221645f48c1cae11c3e2eba885d10b11a145f635f874522fa168401382e70e6a1a0c4a6901121f545f6786910b99aa009a876c5550aa61afc2d085990b2e2434885873d21da23344688f1f004d43b639e86bf0d2a43b278fc6530d063c7c39a510b921a442c4a98c8712551e063c08940a293009c173917c8f031e04469890d22be3ba45318953229224aa66ac2e719a945f639a86b5049e08928afc7451555452621d8c888f031af43c088d2a1db07d44748aaf1ac2457c8a347818f0243b2898d1311fc943b60fa91828f033c4c87685550aa624344a9873d2292311c142873d0d7e077421d917d004e3584875889111ce46b43c0517da2921cf435f8d6122bf07740fa9179135a13943e1870b0ca645128a4c73d0d7e35848a3cdef126d450647691a112b5448e3e187d9191943b629a86f521da231c46588c31fb63272876d0ed121944661f98432a217231c4618fdb119643f629a8c9ca1db07d47b286e703ba10ec3c78c890f8626b447050a183261782847c88316e13fe67b489608ad71af42b54f818e2a3c822b1c6b70ac537863618ff880ef000c03b4ab39566)))) (q (q (ReplayFast.packedGroup 6 0x181a134c0870d9609a4069c0d315bd35862d7815f18ea18fa597c1eb0d8609445978a81045109a6361808704d235848134da7879a217485f4d6184a235842bd86dc933b1d246fe870e84d309a40434999a1ce26642ec4269970a09a2215cd81138a40346d384de84d31b0c043900f133a432c77491011dd614bc79190dd04d21134227800908560b3484590fe88573e3426c84cf08553e360f590ed050510ae2268385089e1ab40f584df00d23f147c6842b0036057413d8193203604748134269a202021c807899d21ba3e447918eeb04d2432c7748f3722460b3417590ff0e3a092c4418a351e561bdc14284e5172a136c82785bea24707ac6469026a20307ac043900f133a09a47748baf207e1ab4227800902ce44041668b8d078e403432086430cda4374845910b8dc21c744418a35117625f44745101889e00248098be500d213648068f132117092c8cf503f83d62ebc3f5800900e241842718f7f878e2e324cec087207e3ddc0f5899d0d5a133c4d4815d02060a046a285da933b422c1668087207e1434272900f1efe3bac7748dcb133a44044aa91039f221c72880c883146a23a44a990fd909e22ea4cec24b1339422e043903f1eee403c83090410c0d40fe7bf908b21fa021c4d4844d070a1ac4356852f171a40fc03484d91f1a10ac1b090e7003543fe7c8871d110628d44748953186222ea81fc9c5201e137c7a583b921fe00540ae81030502176c81f8f12a1ff199c2ec50fda1163dfc29790cb089a0e1435889c5010e43f403484d913523f147c6842b00360d840ae810304f6065c6a350fd8d620a0c4d490ed82c215aa845c9c50c0f372c3038f369eff021c80785af21da14447bb8c7521163e1c7bf8dcb07924402876c9c51b0243b487e806909b231d480650fda1da36044e290cb09be0f1c5c68fc4a1db36044e28dcb0011439e2ee81950bb143764a38df1127909a61348944a1a3433c037906120260022867c0210046361a865c06f00420bb42b550bf802e0b2a807c7490a1e2c9c6838ddd056626841f989db0b22403c0625093802e005433550918376190280cd019173941de1fc8666a0cf008c010806f001241140b583eb20751c263a587091bb940d687f89449b9716cc6e541b5836a0a023f5c1f10fd50fbe1d483a707de10ca813d1a9128140160b5827e9bef138c6fb84dc9fff136c2108519086d3ee6072822e86cf0e9c19883669bd707ac1758dea9ecb1c4c1fd89a09eb704242f043558bb21c4c1aa89a099a7146c4d288090212176a348c193022d13e60b38cd31a4218ec27c83c7037a1a4278fc195022d3c4e0cb82ca9e174374683461f8c3e1bea780cdb5011e0a02134c26912753bce37084fb0a7a1c7c4d88b2093570f1c4d54da780d231d2043c6cb02ae021c6c7c6c3154f093c546494f82163bda35ecaa7151109e617781c6810f021c13c86cb1b22055a13cc2790d7a3ba44a7892b121a3bac4aa8f231f2214f438d8883146a369c4a9494f929e021c3658157055e092c361919f1729253e04386cb02ae253c6c787551dc31b0c3c34e7f849606e24a7c6cb02ae021c13c894f1b1d388e7ff89469b1f07948b7494f8d96055c15781e504ae3bdc10b8107129d2eee1768a4084f31af43658157010e2eec35f8e2304f2363a6f3cde7004d363e6688d8f004d388e39e8e2297771b2c0ab808717761a9c35685bb0b7a38cc3aa878722c138ce1578e3321a20022719c9a5060619646044bbb810e38cc0018e7f22c21b2c0ab81e504ae2eea73fc0871c6603f48b04e338d96055c04381e51c652776335917b13b938ce3618837175e0022718c5552205346600b8d189c23176c2ee83f7207e346600a86668d7b1b2c0ab80871b221af2681c5af03ca041485f4b4b9aae006c0348ebe933b07946ab8d59042e04344a7c08f1d7d1af63658157010e1af48b1484184ae39223c9c6551c211af630982af03ca092c6aa821520ce202403488488c2716bc32990670bb50ffe268827e810f021c4a0413584be0ffa043c92b11d21b2c0ab8087026a1af4336890d0c26254c45d84fb21fa26f2309c90d0d96055c04381350d7a1e4c30987e911751fb636188288fd314f427d8c9c8f271b2c0ab8087026a1af44a9461391823d6c43b86128d7b19b473f89551f2216bc32986bd0ef340d431c4135826a23a235ec6530b5e39fc18085d906a20d6c4ce89a120ed04d609a892a8ae721740b5413591761b2c0ab80870ae639fc09a8877121a1de44a94573826a221435e80870d96055c2b988c10a7a2c4451f8723117e22e416685af0ca61b0c0f588371dbe2ebc84880088c27256c14c84fb1a321b0c0f58ce50df6190c4a788291c6234841e384d9171a404a2b9c90d026a15cc44288770c26256c3bcc29909f61dc434e86fa8c272c444a94573826a221436581570d7a25547788a3f0e4615cc4a446078b62002227cc6c303d6089a09ac13511d10ffe0ef83fe801b00343bc834a826b22ec681892b010e243430986070d7a20542418b9304661f1c3c985c11e163bc401d80b91612097c27c834b00ae1fa409a875b03be2d2a309c92b090620545c986bd087617043658f0b1de22c24719825f09f2184c1a587ed1081340e48680870d96055c73f895312562e4c68188ba9d6b155417987369d3b28d468c4e7f8e7a38f66238dfda196) (ReplayFast.packedGroup 6 0x17ca0dec1bd0d1d0a965c680de82f7113c80e411789b6137403788a50666002206fc0a301be0a94830817b0d82045c1b4870912f2184c0038ae717ea047c15383f115b225ee1bf8d4892f305ec05189a9001237b43dcc38112f11c260128df30d82184c38490770bb6176406c83f502d6416a384c67d17b2257c1c0800886d3045c1b4870903e2028c3608e670d1e06dc14184cf1ddd1c261b480a301be0a9483081171be641dc384800920ce113401388170d823b341be87b8902f07944f247b9822a2b6412c8123039e0502384c6c10bb61764766832b07ea267c00482a718050da608b80a301be0a941b48ce719610da61528cb10caa31d484080691a6e1ac431884e2854b1c243a58c34822f028c4e289d90f72045a0bdcd670145045e0518117089a27147034117938a028c26d811702f6267c777800882f71b041998ecc822f037c4e28d8102f60a945f2800881bf028c06f86af0b6e16e4004807120c2271442e89a481bf045c012802301be028c360836906fe2b442098abd133a41844bd8007102e2b9c6a4497b935237b44bd499d957a26740514abd822e028c4e287b99936381a1b4c11701be028c55e836920c233341c08009133e3bbc267827d0506309c07087b8999b037c1b480a320c200940118ccd089a413c6f6833c999b333400443698146009401186c10a3226941b490410d6607c40f9899f22520e048278ffe957b045c64d8abc999b205c56c4c9b804a008c226904f09b52af60518117138a037c00486c10c26047c56c41178146045c8308d67022e418406f80a30d822af46738c9b19623b341be899f00121acc73384cf199a1a3a64dc0df022e2af467380a31c223c0464d83829e03028c3608ecc9c23028c658d0d11962009a55ec11720c21d5405186c11c222af436c8ecd06fa267c00486b31cce1a3c7c98fc51bfa01a413d820d20913b362fb85f103761a3a55ecabd07060ccc22684da957b10d408b80df1c22198483080a3157a326e2268f88957b028c360899f00120d943598c9b0d1e3f146fe8f9300d2136413d83fb1579384683080a321a236040048adf97b219fc01341178146045c2da89d90a322c8c6b349d9814627146b341178146267470880df01461b044e289d915be1ac422680091cce1a3c6fe8f9304f60ac46af81169ccf17cc09480e1203e009a64dc6c119363eec070901e9c4727140044e11985a028a56fc6b309b6137456f899e93b327643588edf0cb20f04389902509bd27663598d9313b2196c3894c2d84a230b26b3c5b918cb16dc0044adf866601bc452c5f70d6a17c206fc0a30b5a1b0406f875520c22b7c30988a50256406a56fc0a301be1d5456f88a496c716b488d8e1095bf41842d68adf1a820084868868e950b0df41a88852914b319405141518b5a0e0c45289ea81bf028c2d686c101be008c0128613126605441bf8ec308262a144ce8d49138a0d6c80d89a117e92a162d68cd3023e3cc20a8c5ad133a0542499c419082a17c20a8c9c509b611348ad81508c2717cc20e85f687ff24cc73385d881bf028c2d686c101be2a145b1861307fd2d8e2d686c114fe2694873904106a2267c3594a7f90f201a440485d906aa1c4a1ffcf0b0ca60c0453f870710720ffc31f4a858b5a334c53f887900de01a40138809023617646e58f5294ff194c312c5cb0bb20d561ad89a081bf028c2d686c101be29fc1aa86130c4929fe05185ad133b26948208f8886ab16b44e2887900d220242ed85d906aa24fc452d15b0bed21e626f8bb107d229fa312c653060221e42ec40df814616b47668cd3138a0024831865f06a9028e05180870a96037c1778cb88c0310646e584e300e2412c89444f984a237aa069c0190a1a05ea051c0870d96028c06942699e02085a051c08701462ffc134442b801e0eaa1b3c9411292168431240a38146021c5b182688237008401289a901fe046a051c0a3059a021c13484af1dd20bb41758ad7150a10ac013854909f20d9c4aa44f985da0bac01381eb0d860b345d7903f078e13e4356844f1352088480681671e3e03a2215c08704d22a142578ad701460bac17686c3059a3ba42158eeb12aa003c8818885172622ec013842d07560cfc53e890c885707ac2d78baf106e180432b8f77004e15241e3842a8c0316bc2ed900d10723dea1b3cf231f22442c1b344f98d8640fc1e386ad1352279c27c866d0c860d9c8858e2286cf251449d86011149028e4ce808704d212bc56b80a3001e00840128087095e3f8479b8d7b06cd2a1625787490a1e1c3c15989a1085e1f4a051c4af15ae07ac3618a852196009c2a4842d0ad608bc03480a3025e2fd4165858d01ca410479b4a85a05e403a4cec08704d212bc4ce908b001e2a1486e80250042359c2be8adea1bb021c134899d219643748308549004d437686586c3095e181c2b58fe10146133c26a90bf885a1632845c08704d212bc56b4bb5976a406a82ecd191e25406e4bd835100112b5e3618d96953f07cc54f499d8a1e2672499c5dd07ca20e480d48f595ae24cc47a501b83e209ea499d19112652ae6370871f15722fea6d4c6e11b513f166fe905d09b9353e3548d4f09b9050e0108025036e1ad4141827b028601a48244f8d800e0f926fec9c502c2056483180089b4f07ac3618f370c0e16c40388da71ae12b7e36190611fc2)) (q (ReplayFast.packedGroup 6 0xe1e0f5905284db353439e895319ce0e1c00886bf04da16bc41b8447234a1fc48138d4d135a3dec78f438799ce0e1a0e5c1cb15ca111c35f8d4d0e7a369c16284791d6e1d9441b84e30c6618b431b873b03320bd40eb438784da111c35f87f11a9a1cf460f85530e5626b41c3885306a63cc2429c8531e61307e35f8d4d088e1cf41368da70dba1fc47498c1f22b23c0400a91731e633cf40044c1f8d7e111c36e8e930fe2307c0f1903718660022749c4471f3211ac6c04c1f8d7e3534223873d1b4e1d0c7808019002a10dc8b98385183e34746f3cab10451369e1778cd10fd633d46f3426d9a9a1cf457286bf088e397c6d38e6704da078c1258f790b6200240218f3f042e04342ea9065059109b622386bf1cbe399c6a6826d1d261b544d68f311f2720dc1f28f7b86ae0022798cd4d0d7e397c1368e930daa26b42238e6720011ff641b800884db353422386bf1cbe399c0088e930daa09b47808f1f2002439a136c6bf15ca35343a18e5f1b4e1cf46268e93117623a4223846b1f5a0b3449588d304da1f743fe4f1f9e0204240a481910bc13c0622390729d27339c36e4e6783da27426d3cd4d0e7a2b9422382ef03d6399c03890611386154c8298da71db241ea733c6bf0c0d293e1778a4e9cbf3ecc4a049ad8aa615544d64b438d7e111c0f1824b0d662d0c4fa80e500120cec0dc8121066241944db916b2136136a70cc32b1f31068622385530d020f1c0d084e30b764332708c5af1c39072e22390691cb643620adc15b039606fa700c447095a24e41ae8e1d0a2635ec21983a09bbf12b45084d77911e09c43204d4d8d7e1b5c36c84ad19cd34de223847b1f46011c19d913c99cf09448134ccd8f1a09fa59fc4470a2a43843878b3f0f1a11ea65cc553150532c61738e6c95cb326c3a286bf196200942a987331d9e1b5c12c84ad15c932c664d87450d7e452264dc7450aaa0ba457c4c9183d227922b4c67f0ad1319633e911098a70e0c4524bb193d60f94087801906c12af609282511c6d26d63a486d68aeb24cc19988a4855b1b0409282511c3217dc4f08224854b190c2ec8f22822f19fc32040cb81461b04026811700461554179806f1d6a32445f68cb90e7a0a940f8827d17620ab406542a580de0bcc2aa8021004638c42b9844d03ca13745d88df32009045e02680a30d8226d408b81eb05de30d455e800500e20a9454f827d0aa6397c013873d1d2633441258574986b0bbc40e4abd809a028c3608abd0aa6009c3438009025a16dc2f949b5809a028c360874505be324473689b4984f001c01383830d0e314a612c5b903e2009c4e986871ccd2d8e343800906fa30ba152c0a3009a2d74001844f00e2271401384e30d0a0f1c1dc8b9905492d761788e14957b013405186c118ca00240de83691c2a009a0dec685070217c208bc04d1972028c2a587431506274a026c0a3009a045c2db85b90b6a06f403780ad164515e609685f48aeb300c6139050837b028c08b85b50b7216dc35781bd05b2093c7ea800900e215ca208c9db1ae106f602685751c02028c08b85ad0b6a16e42db804d037a0094208841f00122af47a845758146045c2da85b90b6e01342a48575070606f62bc8a81037a17d22bcc579004e17d400481b3153d15e681881b7153e00222bac0a30d82013408b85790aea15242da85b90b6e1abc25786d70dba1d24004802700e235c40da8c69079a0eac6a68c029647008400481f30ae51a463708b5d0e35135e26b83bd207515f6787847e822f1a4402680a30d823cdc35884d5022e15f401080ad0506404c070868f0be515f6360802702c20da414145738ae60a0a2bcc5790afa1b5a56fc1b3036e17ca2bac5750aee1b5a348c04d01461b0406fc41b083e17c2026c0a3009a16d42dc85b70d5a037c384800881bf037c80780a3009a16e42db86ad001201c483089c509c6106420a86c10bea088436c85810db909ce8208f76809b09cc051804d0d822762139c9a91e6d050e5848912827b0e0c594411781461b044d48b90809b037c051804d022e001c09e874f0d823b3436b84af070504f608b81f1009a028c360813d02863bf4010806f0d1e0a0407085f2828707c406c80db0be606f413d413d81461b0406f8117000e01347668383095e1b74001900f04e604f46ab82ad041a3534286842f1dfa3ebc5d583aa827b001c3608ecd0706000c09e86911dfa00846ef413d83e2047c70c868f036231540de813d028509ce06f84af000e000c80780a316c641742ed85d9020641241ca8f77012e163208bc04d01461b044d48ecd0e12002408b8333208a138c010836901be3ddc0ac89a91312028c360802104e61aca069c1f11ddd013605180df201e013459180d2902f0e542c640d3a1a22b7a026c0df201e028c36089a901a6417c40b8015184a433c004804d209930961b490611962002432b83c9004e19fc432470980e21c244e24bb1984e2ec4601c01718492c8e36082ed06d10a966f9853302d6027c6bb40df854a037c35680a30b7216dc004807109c6105420c83e70b5a271455ecae70bea04946a48ad881bf037c05186c1054a2766095861292f325e426f499d8832105441a497983e214644d289a102f7057414040df81be0a9405186c102f509de1c0833c82f726a40bd86b304ee0022384d0f916450da64528a8113c2) (q (ReplayFast.packedGroup 6 0x28d47958d07851e234a5a5c3a115672f04389478989ae07240b784470f120d3c7fe800908ee0e5c4e9ce5712c11e262a981c90f12135c0b78447198e3e8c69b83cd06661ecc4b04789802e0d6470c44d78aaa154c01385550aa60bc426b81e50f12355c4e9827b02b22d2a3c4c16f088e07240f2835920f625846b38db889af05bc4b08d0705e215542a981c902de1b143c4875909ae2acc1e682a71e112ace3ac801915663bf400481f300e22a7c0da81b30615135e223834f06fa16dc2fd833d0366135a683ceb505e2072468383030e261c9c4d082b105660d6469a81f31d6f2a7c0d9822e9d6b0bc40b784470cc22f4c75a81e51abe294c870816100e21c9c00486b30b6e258275ac2f10aaa154c0e48eb51d6e0f344d08f099ae2274c0044eb7888e0d641f68f1509c13ad6002834f1a6a3c544ea4e93821a320a729c5af21cd38660238cc6839305bc0e489509c2b1d040e041c99a9a07244a04dc199a2009a6b7ccd1136d353630188fa992b2d440044c93925e23b464a8c93186d34ae2d981030bb5339e404801b0e26064c2ed4c678e82454a622c6c71ccd274e0f8802702c2274c13d4a819b8221da4b8c16f12c1202e5e9880a88eb2d3c695913518890e863a08c6685d32e7c38741c9888e0ba40e4850b0a9628844c08d8117da02a41c18a81196907261748475074223e417481c907422fb47ac867b0b6a1b1422389811c1511d617481c9088e11d45f68f591f322fb487b88f98cf61b143998bed0b6a05bc72d8515222e361c8a5875888eb0ba433d85b503921b140b7855510b611d447c42e98d8a111c67382e912e2142c6a68ce909b525c64b886c505d216b422386b319ce33a426d8e5b21ce0d5c5584ce98b5a24cc5d585d91a3226624b8c2e90b5a339c362816f088e145426d909712662eaa174cce703921b1422382e90a16288426d888f21ee1cec34290e900da2b646b38e9312e10ba667386c5088e33a428982e91c3235bc2fb8def824a2b62174cce90a2a144c67386c5088e37bc3428687004e38541748ad91ca6450c2db8e93866625ba729c4e300da359c4b8833d0bde343a70ac16f0eb22eca6f7cce90a2a339c6f74e018d8a1cec17a8125004e10542fa4def8d8a1cec0b78f0892e3359c4b880089b4f16e40044d878d8a1a1c70a873305ce1d626a6c73f22a533a62238ce709b6223c0b78d7288eb111c2db8575185e3e8c195847499cf154c1d08ad9136e0d4e3628687024617cc1a985f487431b142a98555184e16b41d0835711f1325646b8f4311d91ee62db87b9004d307e17890b5001126b684e8cc6839307244d641bd8d8a16dc0de49ad96ba26f417781eb0d0a4224013496d8c12182c44943a18a9615542a986c502de16b487385dd114a41d408789b713d2048c76341c98aaa154c36280270d0e04b40e485f2843f25440e5c9370343182c450416f8d7e05bc0e5844714f606842da867b043e26ca0d0c1cb02de29ec35f81a107421a1472e82210e750e860d0816f0396111c25686bf0dae1d0c53d896d069e37dc1d0806d1cf6009a1d0c4ad088e18dc1d041a182de072c25686bf0dae1cf40d087430aa626b25a1c0e30be526b6256844714f63b044b68ffd08ee13946978aa1207925b6256844708e6144c2198e870755068635f816f095a072c36b8743088e034c0d0896d135a2b9634289bc935b111c38483a187420d3c00443a1888e11cc289800908660df41d0496d8342111c0e580d30d7e05bc25686d70aa61554397802716c607cc03890531db211ca0d0c1cb088e26cc35f87eb19a207cc0d08009136e361a47cc5530aaa314a42cc0b705fd1e6e39d80a91bee138c27ec333185d0d4e2db838284db16dc35941c98bea16dc755416f83961afc223863702de16d433d89b3106e3cdc00483c90f3621448758e5b0e7a0d4c86f416f888e072c31b86bf03920944125816f0b5a3e4a0b7c1c90396111c0b7888f04da13f42a98555127e23e42899007004e1b5442c48f99ade26dc34387b289fb1afc70c8f990b6e3254359426d911e111c0e586371e6e16dc6b7851309f905be1258251039609b40b786d51972216472981cb10b232e435f885384ca1cda0b7c447039618dc08986bf1f2a11cc23c8eb70a261d940f7816f0aa61554013872b85ea33a20b7c00515ca111c6fb802502de075c3308f4684db092c0e586bf05de07ac13686d519723ad442c802684db111c7ca84731d6e414c83041c9888e072c31b86bf002207242d68863106e002436c835707ca26b478f41c9888e072c31b86bf0392223c36e846b09b61844799893f0db222943978a588393072c13680110d7e214c2a985550db21cbc3958027025a07247ea485985ea39b2429c447039618dc57286bf1cf61b6439e866103aa075c429906510b245ac0044853858a0fbc780463783da3bba1f7c16f11f1075609281d484db1afc52741cb9a9a1cf43a186bf088e09b42568d2f168618dc6d3915910a63a1c0e583ef183e26021f7c96d07dd072e4298e871a9a1afc3a1826d168634bc223863722b21fc408984ad1d6e072c1d3800518912d0e25686dd06ba3a1c6f18e008c6f09b469784ad1a9a1cf42238853049618dc1a78b431ffa11dc60fc4e520792d0e35f82ef1e6e07ac7dc85be90a709b425686bf0db918de35f8def04da12b42238b431d6d) (ReplayFast.packedGroup 6 0x1b1c41b40738066037472d8e5301ba00cc039816f11f225820adc023078e37d206ec0730066111c6c080dd20f600243638c3e81bb2bdc039c5530aaa056c03980270066132406e868310b616d44b840dd9cb6145c2d790c518ea320c3418d0080e7056c019844705be01cc8328cc71f460f0400d8e9312e101ce4db86c70066056c2238cc71f460f2403985af0d6600ac00480dd0bb901ce019868305be056c2238cc71f460ccc1f383c9039201cc2aa85531a9210b40158b4a885b111c66387651c3210b400442df82b60b7a216c01513ba3e9216fc0330cf616d43628447198e26cc7d1802b07922d0c004415b8aaa154c6e0803280e715542a980330392111c28a8cc91ade3e8c1e483c100e6056c83289832105056e19983e71a921b1c70a87f1018e1acc319862d0e261c2c04d82c30e5e009c090815a818f00ac0044073936619ec015800915de009a019c1c9088e00cc285854b0952288426d80731756008c2168fbf0b1501ce0199059039100ce0b781c905be0d7401980c700e625840e4835d06b2266422386c503c617ac35949999ffa111c28a84dd09b62edc5c442df80e6031c019844705be266436381e30d6625c42f5c16f222a1b1c2238d870d0a16dc2f58df7045e02a40134999a0ca072422389d314be1a9c4cc90e71cb6136a52fc44722ee297c72d810d21ce17842d88d451929297e22384dd035643a24e9c6c51d6a16b48bb84d71102002216fc073018e00cc0b784470a2a137489c82df03561a9c5fc896085bf111c28a907b0d8a359c5c3407382de254416f81c902de01cc1ae80c710da34d2039c1c905be0d740638033088e145426e8c6709b62eac8c78023002a01cc4e986c7169d274e16f84470066145426d8fa90392031c7fe80d5072e0d740b785f5024a087a16fc16f12a200cc16f8af70a26396c063889721ce16cc22385b100121abc353816f0a2a139488a912723123c6402c847914be08bc4e98cea94bf120462682cd05ca297c7b9887717d329bc5d4ca4d16bb22ec11b88e894bf324c45f49d38d4e1cdc6ba8758935b04240a048978b5a439a16fc16f12a225c40198447112e138c0b782df0a2a144c4e989ad231244524e9c007079a450c20a8e56935b00cc223889709c60f9c36281c9001216dc1be86b31d66352244bc2df0a2a031c6268f2309ca111c44b802908f2120475c489785be13440e486c5088e359c35984d715610b7e0198af68357449c054873a82c30ef400440c78066031c0b081c906ba41940d582de862b04146a341ab8a2a202418140c7806605bc18a81ab03920c541ac834f006605bc223851509b63d4c1e68419018d0e8617890b0870f37f466d431582de00cc0b0896103ca05bc22386c516ba36e42dc85b7062a2ea47188acc862b145483d800882c300cc0e4816106ba0c5428a82df888e1b1c0f582ef0d664184825416182c20b7a18ac44709ba27144d642df82de25420d5c96102de111c3628b5d17523ea4342904282c3058428a8f2309ca05bc43681ab117608f45268861146a1bdc0e6c6e3129106ae0b0851512a50586223803309ba01a426d89c502de38647a98bab1f52031e20a89d2806705bc4a881c907420d7422380c71cb6132c0b090e70d5e00cc8254161818e396c28a84e503920e841ae85550aa605bc0b081ab10da349c01382e7039a0b7c5268231061e351485042df90c228d47b98952835705bc06385151cb607241d085550aa606ac01387590d8e0bd40f78e5082c3058406341ab86ba412c873416185de0e1a063c1c907420d742238cc702c2419483d80c71f46412c4cc40c78742111c0b0855503920d7483280c720f6154c0f2889705be0a8c13d8027209606ac35987270629225e1d08161112e15542a9816f0eb2009c0f282f121e926e62d68db8912f07241ae907b20962fe20b0c3a103920d7466384470eca13841f38ccd1d6a0ccc4db81611d1a26146a4455b92a6341c45d41618742111c0e4835d198e1d9427089b7199a3ad419985550aa60bc444b816103e6297c87a416186ba156c0b08159088e2fa4004489782de1d640e4835d198e1d94178855b036e1cd44dc809b112d3ad63628ce8999b111c1d081c906ba3da46668e8d917623a487788d2999b15542a9802703920e8476b872f06ba156c0d98727199a07cc1174ccd874207241ae8cc70eca1e344e1455b953e156a5c4d08317a619945c48d36874305bc1d08950989317cc3578c1f85ea08ba1d0c5550aa6009c0b783a10d0e25822adccc70eca33321d0c5550aa6009c60f83a10996111c2ad81e90065156e0b781c91d6a0e8460f816f0992072422389610d8a359c2ad8e8d0d65307e1d085150aa613942aa816f1892000c0028027183e21b46268f231d73254c45d86f710ee29bc5854c498aaa154c013816f18913ad61a7800912c22bbe3628d6715dd31264b086c51ace10fa2adcd6709ad0e862aa8553004e15542a981c902de0e842ad81e920f6010c1ac8ed900ce006c6248d37a1062f0c72a4c4985ea2a4c3ac90f48ab705bc1d089610392111c3628b631ace156a199c33318912d2e17a8eb88f13253446b86f1117d135e1be833c8743135c0b7878910da2d2c76c802f1a6a05bc1d086c705ea08a475c825a969705bc43680050aa6111c6638fa3079a0fb45a58d35989a254c45d823d14aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcc02a892b0336234c398860512c21c2445047319176451442f8c3683371b1c21f892b128200cc08d890d12ba0bbc39888bb186e218450986051a9a066c4504709a30a44b48c282490e111ce635781ed03de406a384c10b0e121fd2300c6b30c02138a398c2af1abe294c034807122a240e40708725830e05aa300c0712095179e34685e7004d066e4b0811b00aa180434689610c021cec353819a8c031cc439d84190e4a13944d28b3520820cfc3004725938a137c82587248e631aa43538cd3138a1374392cbb500d220222f3c06f05e61cec3548d4f0a32137221fc05516d600cc2f3890d12a2234c21f87251d3e072a392c5ad01ba179c08d8863089a00240f185ad006604ac08280e91fd205b234cc1251d8d179e02a811b137a0bbc0f58685004e01bc40e8572870f16e408f8612836325440c1c9370c1223ea08dc0330236060c051411b92a201540fd803300aa0e1c0c1811b0bce2574771890d128210ec010802522661ad40d889531256234c4a485530b4229346448605046222ec50788a083f71a0c89941b79e32137208dc94d070e33440c18ee3006625744b089410c0a254c7fa89491142046c47481fb10c21a6208dc03300aa0e1c0c18cd105e241844a6896112ba412c4a086051142046c4a489530dc63fd417d885b0eb222ec39c81e5148a042c0db8e1704f635147a985dc8d33293411886c71bd50e1e1c385e71ed223a21c3c94d03063b8c0198055070e055c2f3869911a6259c2a9c021004a00cc2a9885e8d33008401286830b5e194c60a8fa51f623a947e189a90d311c260858c171f99154e8a286c722660bd42a9438785f6060c010802500aa258471e83870e4a1ad41788b96833725046a68605033622821c3ce3d05e23344012873b0d4e1aa43558709070e1c1c1598705056237f48108e390bbe002406c89d701fe07622f3c18312c1154e0f18e4e871b0f9c7624387870e0e844d2419b99a629fa0c1c0551cf501ce2d688a480ab26dc02a81830066028c35f80728307154c02a86c7129a3344019819b02ae3b8c173895d0a6a10ec495818309f615e45268961046217042f389a9234a22ec4698b6119120e4c43b8b93102a0e3458b418380aa154c0c189528aa701542a987308af313ec2bc47318eb243aa2a9c0550336154c2d789608aa70154668819b0d0615542a989610ca63e947d88ea501ba002221fc8bb155e077465f40738b6a01ca0e4c5b50ad1066e02a85b50d8a01ce341843e80ab00cc0cd805501461d14658405592a201cc771803312ba066c29a894d039224ac4a4901712a625044b08605114207ec41788610ade015467641fb8876284c51a8ce11642339401a828503f631bc45d457990c221a45098a268393066c7fc807392a22534019819b0d0e1b144ae82e70af233b411881c90e62087c0e7812300e515e635b86870a6a217c3ec8b1706d615e24a6c0331219226e4b388e490172384465892f21c61e3c0f0829b0a0626320a9c28910c2217c5378a350fa21f645e48d850c9619243bd81530ffe11fc3cbc1e11015054e3cb86a31636054c642478990c2217c51a90350f1224a446888b919b225323c4cc4d0b421e2444d84fb1fd923e63638b0091e7230c37888aa913722cc37888ca90b708dc540884e90170dd43ad472b924e180c479435396f6226a0cdc19b00660d4c05147278e7a1e1a1a9c6870d7e04b4624419b92a20d4c0cd89410c0a22843638bb889ab1b1c0f18c1e86a713540cd41c98d0e1b142aa85530e4e24dc0e488fb06a6183c45047278c16228417a8ea289ab1b140f1872a839316b47638129114a26a41be8ed0833725440e48ee30066257429a8961121a24ac787894911d222ec4a08c370b42218442f87d90de22c5c46984d503363c4226ac2f109aa00cc7878ce112a638f439381eb0d663adc825472f8d8e2e5a0e4c95103921a1c36280330e5e1cc60968ec68e5f1adc45d892b1e1e2524474893711a630dc2cd86f110bd0ffe2cd86f08393254435b82f10d0e1b140e4803312ba15542a98535117630945b18a9f036617d41b5892b11d215f459d8c36839300cc0e483ff0c66055a265c70f10161c2a1ffc6870aa61b142aa8c2706a60ffc2d685f1127e0f921ffc55306a62b620e4c5550aa60bc40e487310d6a2e5a0e4c6c705e213542a987350eb2132c0e483ff000a01c40f98a9f1ae20f347e383ed215617845a588388c6735344a043ff85e213541ff8b908997269426589d489ab1ac426a89de87ff0724825896083930bc42a981c9000a2a7c1c181b30be907262a98555184e0d4c17887350eb200246b381c9127e0ffc56c45eb85ee1cea29dc991059e14ea2c5c11d045d132652690c7161617f445a442d824a3972199c16b02e907263628c2e82df1b1c17a812703da08ba039c14117ee06fa019c033088e01cc2a5850b09b60f040b781c9174228846c083331c6a10b47928bed12c110b678c82ef21090cce039854b088e00cc28581c914422e8426d83c11b021d9471a407382de01cc0e4835d085a00cc19981c900e60d740b789610aa6155401386830392111c36285b51366216c0158477072e17c2199c16f039201cc1ae8333085b258401984470d8a23e45f685b513023c941b4433382de07240198073069e0ccc1ae8960866719ec4db8aef00110b7e6a28e5481bb) (ReplayFast.packedGroup 6 0x29344308a350dc6216c57e8ce5117600d41428d8a827b0154039854b027a1a3401382f300de054c39d413d892a01cc08d80270dea01542a582f320c2359c03781eb13863e241418573050a09cc07088791b923c8c11881cd10e5046e09e811b12a5054e6a786a90a1a137208dc0550a96058489b815300e6009c02a854b02361cdc28787d708323bfc1378b2682c3054c0398cb9004d054e02a854b02361cdc28780a91e3a276c838413d80aa1cfc4a9407380aa152c03986c705ea1cda08dc6a900aa152c2878bce80e700cc02a874700e63b8c08d813d02a6121445e415380aa152c019890d11a623a445d84870aa62b2209ec0550a9644cc0dd84d4823701542a5913303760bd4397407380aa152c73d406d8d8e15545d940558066015408d8153014601b433d807312be0dd401980a306fe06f2039c03302a6032c08d8055014601b40b485b517da0dd417b83c71842441c632406d8066054c051806d0b5a046c0cd80dd1a821a14039813d05ee0582039c5ad0d7e2b444f48072833701b40a9819b037b00cc05185ad0d7e06f430989eb01ba456a0cdc03302a6028c03686bf0236009c09e844d089e054209ec03302a6028c35f816900da33a42d6805509b6138c6f9907700c6466c00d406d82a6066c02a806d05ee2be2036c1530066028c09e872d00da058640e89a880db04f4396806d02d2054c0cd8033014601546f6840d004605841c38e091bed0e1e1be8abd1a9105865588eb306fa352209ec15303361afc02a85ea80db054c0cd80230066028c036844d089e04f4004406d870e1cb4019816900aa37b40a9819b1936008c06580a3023613fc0368df709c613741de85ff0a6501b6330806d00c6290440e8d67058a002419e816100360fbc4bf8abc89ff054c01980a30bde34e4112438782a6066c01186bf0066028c02a83870d5a113470543878d7e008c019879b0145066e0cd81530066028c08d805506932a0c013419b833605a40a986bf0066028c08d80550e5a0d2456880270d5a10b46f6840d12f50d26019815302361afc05183490d5a1134227802713b200221a4c03302a6028c08d816900aa37b43dc840d03361d1439684ff106a0e1c0138ab1084200241dc84d1069214ca1c3c6610066032c26e84db1e32009c00483b900ce006c1c38de1058a0fba1c3c033070e028a1f7c1d707dd13fe0198153019605a4051811b00aa37b43dc8383082a2ac46fa8d3902a61afc01980a3045617b406e419b82a61afc01980a302360154566873a82d301540a9873d15f20bdc01981530146015439e8a830236009a0abc06f1bed054e0198153033605a40ab86c50cf616d427f83c70bcd13fe0a9819b00aa00cc0b4815702360dd20b4c19b02a6046c02a853b09fe1a040ad8e9119e9056e1e386a70d52445c320815b000605a227fc0330a76066c0a984ff0d8e191448689531256234c38484fb21f622ea384d1a5048e467a322c05502361b1c29d82650e1114ee0a9853b0c8a16bc3298c228c8b19144b047299f423bfa322c1530a761a040cd83c70d8e16d42f3d1170c8200dc2f9453b82a601540cd803312ba046c5b5837509fe16bc3298b6d0602388406e85d901d60d4429d8605001203fc450453b91ca233c86388b7139e293227fc15300aa046c4b0837584ca2fb20cdc153023601540cd81b78d8e0bbc67a90d1004d066e0a9811b00aa066c17781eb19ea304476f8027134a0f0403784de83371aa43558f0b1b261ca4608415392a2054c019819b12ba046c02a81b70d8e0b9439d868d06ea25044b084ff149a08c46a68739045113fe01988d3189a243421d86b710c2217c5098a3512a613fc49490111e9a3dcc6998285048e078c6ea44ff989a16847fa9145048e272a1bac153036e015417286c70e76066c830837502361a344b0904b12823534302901b023a22821bac1eb05ca40aa0dbc1530336046c02a86c5129a14ec1728ad5222a1a140db8ff511a643ec51688ba8617049468841b7804e0b9436281eb00de179c2b9812b0615054e0cd80550066054c27f81570d8e1cc20a9c53b0fea015427f81530066066c4ae811b08760dd432280230f12226c2fe860512ce238c4488033036e042c6f98e411f991e26526843b0d6e431c4b388e111ce230c45585a1191119164ae8a4d04623134363864503c609941144645949a431c32284fb11c208dc45946458d6e3fb4438896711ce1684479437582a610ec29d87f500aa13fc0cd86b7006621844338789146a20fc0f190350c8a0dd4011856309ca13ec0db85e98c0a22622b1ca351fd50dd651a843b189a1b1c08d80550066158c80884fb19c2168401382f710161cec1ba866d18fa17a22b1c033146a1914626811b00aa438c40686ad0b6216cc6fb800900da009a29dc19b12a506de0f182491c923dbc35681b689ff066c42943878d8e1cec17b83871c023cca0a9c19b0fea3134019895d09722414488890b11ba231c42989091e1a229427f850104860a2435b8a4d10e6054c325853b0ac522963d6887714de2d7a429c11b00aa1d643638a8310a51fd6363819b00aa1cc617787098eb21cda300c10b0bc1179e03782f304f910fe08289a8833701545b5819b0066046c363843f02ae01544de82ef0bce10640f589610c021ab44d4897900d2202488f85da833723a421f8ee31282)) (q (ReplayFast.packedGroup 6 0x24342738b3c828f1c8439e874903ca0abc3918303028e032c215824b042a085c01a8049011e005c5e9828114d218bc31581670c6236d4166800905da2cbc79b83350c4227d42ab8421024a108c21b8451122624c4491827309ce2a92228c91d1256243467e888910662cca215c42b0e460c0c32f8653055e07940a380cb0e42023c75f800722ce1b4422889d088570abc0f28dcc828f1c8c1818721055e051c404865d008a090467186d50bae11f20a3c8ff0e460c0c0f282af129a051c3ed842b0036199402281671a3d10ae1fb83f31f2a242c21547db86061f6c33283f71f2a242c56c47db930619640228dac828f1c843a587db03ca0abc36a84ad042a090400880db1b6a19640b581b3028d2536390872306061cf43a481e5055e357c14080a90496085c1208d3d0cb20fb41fb844709b63e54794855d0d9e12b4818841b172a00246178e5e91ff1c8c18182af003223fa391c7210e7a0794157870312e234943918bc7030e092c10a47239b06036c0c38009129a027439182170b621b446bf85d8929b0024024801b1a3e0fd450b4721855e1c3c4a68721006625c628a804c929b0abc386870f07f2233c0f280030e4631c400d8849005234ea391c015013a347a390c2af0e1a1c3c1fc88cf03ca34940c58bc70036360c04e80db1a3d1a4e39186930e4124ee6df89029217079415782571ce63eac10b82410086011432c884900ea0084054816b1abd23fe125824091e720c45c98dcf08b1233e0f282af0e1a1c3c4fe88090cbe024c7b881051d7d23165f883350bed229629c89ae9137192c14e8bfa90cf1bbc61c48538ca616bc46240f181e211143ff43b79012197c32982b317e5067e2208541101e11fc19183b6816702cc0cf483f89ce10f450c41798e3a05e4667483597263f2a406c36d14c9202e6bc851f032e346a3fac51f08ed1f5e254851f19511ee65068a3e8f37123452645a7802a057c71d44438886169c3ff451d8a3a2faa3cbc91309f6256a3c8c1e31c911b3635586a9008a1b323c4c3f504363dc4238852c834b1d3c25781a48acb12ac2b2473b802a14c239cd13b11cd1cc601a8e9f10ad1cbe0958e368e5b13f46d389331c151ca662d895a8e131ab4226844f0012047c5f846e39fae1a3601985fe8c8b337422d88ff068e24ea2ffc43b17b917ae47684f111b9179e05c88dc8b4b0a2437e45a390ba37a413e41f19342267c13e417b83e205ea2c8cfab003515f625589b48ac7043400d455981d6081a2aac4ed1b890c9e1938921125e139c488455389ce1daa2a5c70d0e160ac45e245479a8a39f229dc6c10db114ce49983cc8a470bf417f81c320d913fe01b909089ab16b45458e9505c62782242c37d06a20e92206c01b10122f6a1fec559006615720e7c123039e051a1f7c2b51d92006a1c3c449089600221bac25518b90db62568e4485370ae43a5870c84f31d24386870b0a462f0a139cad71a5e12bc051891312622ccc491424183ca085c6ac8045158d07363608ec6837b1aac3578f5c8337038c35586b10d5e184c2f9867f0c52184401341618b5e31d42ef810d020a38a41f5801a80e7263c752406d890e237202accef110900ce01986bf00aa152c8bf403392a201cc02a854b006601b4012868102c2056c399406d80e600cc875806c823704342ed403380e6015401987470e7e046c0b088d312a62434474819b10ee06de5378966833736143d6864309ca308c356898082c30f1c34080550a96279c4d4905f09c64254866411b8066015439f874700e6152c363811b02c2234c4a9890d128223a424386e70512090c43981b70c86077445d819b12c106de14486e7090e33b44398cc310c2190c2cc85a30b4a28d43e289370f5a066c28188bb03fe05fc602419b8b5e4694226844f2236176a0b0cbed05ea0dd208dc0550a9633440db407392a201cc4a440dd8ac62182039c0550a9644940b080550a9603740398cb902361bd462680330d6e1b1c39989410b42066c2728f771fd621dc5c98a6f037608c4486843b090e115c22c87a512c20cfc01a81f722ea22ea0ddcced1219066e2098419004601542a58eff22261642039c0dd00e601b6036802682c303740b041698c92192c3bf416180aa152c0a9c6c705de1cda06ec94900aa1d1c06e88e8827b091444840dd823604f4039824300aa00cc486848711a60a2478786f5189a1adc2b08715097233b4439886110be3c8c324864b146a1f143ec87ad053613943bd879101ba0ff40dd815312821e5c67041538d8e234c34281530d3222ec0b488a081bb1b1c14480331e1e243435b80550a96099439d868d0b5a058445081691176218c06e844d1c0d05a665286f082c33a8c45d81dd06d9054e01185ad1ef2078c06e89a9020a2674394413d929204f40199154827b01543a388e902d2015408d86f50a9604f41188237048222ec45086c705de09e483089a9001225842d8902c827b05a402a89410b4200cc2b0811b0e8e04f41fe890d08761b8c01180730a961c5425c8a4d1986218442f81db146a210c3ec829b02c23d447c280cd02a6140c4de866d0336192c3bf877b0f2243cc0ddc6b70a8e15f20cdc87306ce0a140a5817482c3139428681611eed054e0a9896082d304f402a854b15c9058637186f5149a2bf44308035146a1bdc67288e91e460a6482a88ba82a7) (ReplayFast.packedGroup 6 0x7cc4e28c811e5215747078572882300cc4b880cb0e1e26842088b3e96031cf45774a6d9cd22f1c32f8a6c95df07ac17781530e6a107c89390f495d71d2422847218e42130a574c6b115792b96572823919152b96455823f11192b5648e86ef129121be4378fec959b237458388e0916f16cc76543b39232249c75d88b687630ecc1d84ac98d7623ba3d3c1dd0f4d2b1e48c843d1211224e4498b031139246e39a80ad0e65234674088d10de6246a113c6c91faa089c095816a954b08f444645678d8e2b542b38aa4958b16d46b44a0f8bb617842d88ae90e2528060f38a0e8e230ae43a6871085371d2c15c8c7b053631c432d8a00954b153c01349e9979614f401988c090a7214c4f44a9f800e16cc7fb4a9d96de45da548c0ad07f909e63a48279144e0b044044a83950614dc48e4a8380663bc253fc8e916ea26ba534c5b3021d297e53482bf0582202452f4a698e7e289a52fcbc51a351e263c4871294a70d441be84b3074d27f60478ce282c3233c3298a6b13fa27c404f8160944f1c34387865f1789289601f80088237197c08d45518a9e1542511d1271433107c1fe4a178e9628e250ac6bf0e861b5a242c74f1461104e242837d0866104c4af4a0f83ca07a47a08e2883a70c4c18b81af03a5280604e825523261e1c57549e98b5e194c5d289fc90a7196438589db07ea214a2a8c551004d278600385b917e117562ea847a93bf12b470849dd865a106431d49d78b5e1fac41483e503e63dea2fbc6130bee2fc449f8f8c93ab03e46898207052e323a4e9c0031652350420e868e93a31d2438549cf8d82094436c86dd139712bc3aa49b78d5a18ec20c863e936b0a64587499f85d6335a4ccc24b233e218c0a38de10f02332a4c7c023004a0be24c6c8fb166e24da4c0d14d1109145e28b80a292ff12ac19a8477183a25e6020800892df360471149699dd6408a4a7c24b1aaa042c47ec6c322ad1bfe5488e128cd735540f181b90cd316b45718e470bb519862268a248c9f059c85b45ef8cee0b544f14305860a3a82225c44b08920024356859186ba39da1f7c5b9025231542f94341892a427a19ec1a3092a0cf422584490012124c082834111f90cf624a81a309023b0484f43358a423a6a18dc5db0bb204341af801a8223065408842dd8d620c6a13bc5b50cf61c8c65a425392a624744868e2519ba13c437f424185ba009a0e8c5f122523b32091c5f30c261a3a060c6c91e6a078c0608983007e16d415c8253042a1acc07e8009066a25ba060c1230572030412981d103c6082e2d68e4883a32f4c6f2866482470fdc1f6820b1d521abc35882771d1d0306129812302720fdc1f683f307f209040e882b9042a03f400485b70892135c19e80110702073c01380c11ae61b041e7c74b146103063a680c10c9e0c4a0e8c12302720fdc1fc8241142a074408f80fd0b7203a4330862b1ad21aa42f942418086112c23d420b8d92280475141d18012048c22485b71ad104e61298c5d056a1642091c25303ce07a40048139024607441ab83f70cd20fbc10585ee83a3048c09c8a150cc1048e09c86ab03d2079c35780090d62094c511866b142a074433281950245074635886af07da0fe426b8240824719940e8814902820044091837d09ae17c4499868f00660f3a335c25306ae0fdc5e98665032a17ba120c6b1153a1d346b941398272082c0f386ab0d62011402185b504a600242f78241003607440a4801106fa135c31485f08bdf0fdc1a7801b00222b12120c6ab0b6a15a435883ed1a860cf426b85ef0022051209cc5b50cd6253c35585690272392c120494f84a6085c7af8d4507ee11ea335c6b1089611247db80fd001109061298e3f1eda19aa09cc2531c7e16d4329898318ee19645e38ad3043a439488682410d6207a40048d2908f60d3c1958d770bee19f409c86b5017a0284054830e929b018c2704401923a22ec4958953091e14dc05c84eb0dca1004427493b9b4a1b747438c5e92173e8c76e84e091ff12a465447ed8dda1bcc3edc8ef0066237a216c2f505ee10b40134723806e1902390c7e510e1186e30d84c08d3f396c86f46358e36069c38f454b891a15ba292c0270a9e36f2228c54b10121494159870e8857125452643f18b5e194c38585d907ea2e9a134cbc708ce39ba0a3c2af03ca051c21587ed0e4209a4317814700061cf43a481e5055e114401a808f005a00fc14087db0e46006c4c1830309ca0fac1f886c30d6618d434f48f38d7238ac38f469f83ca178c63085571dd218842ff8bbb0d3e10841b5847f1026205450987e7110a24ac49d8cc512a91fb613485e3028e079415787ed036a000c4a78dd68fdb0abc0f28147005237323edc1e5055e0a0475f80150e4700640c5852d06051146317814700061c843a481e5055e347c00c80150a5a34da134c26908a2051c39081e5055e112c0218b51042e043436a8bc708ed114615781e5028e09a4001824b042a085c086808f005a1fb475f42698e421d2439e862f18c2051c0f282af12d2114416682691262248c22080b9091e10ac48984e711e615ba317c147000a000c390873d009a111c4b889c51ae241ec7198c6888a3051c00181e5055e294c01490291a3d09a6630826903ca10ae0218dcc84e7110426142698c4224ac0f282731232092c74f8269042909ce67e88891066))) (q (q (ReplayFast.packedGroup 6 0x2b4c04e84e5006a0ae44a886a3125612640fb8afd100a282c1b3895500661d0422d852c86cf061445d81db057208544a88435044e042c187c2451141089e4a8893712c2182c5eb88a083ef1a8c24c8458830b25440ed81dd11a60aa416c881b1982016427e874d0e8224ac4aa822703ee06145f0830e83ef1394351869d134a2f1c48e890d0a7212641ec881f172629bc22c81f71499089e0ed81dd11a613f43a089550e9a24ac16c8cc10552254438982270ca624dc30588a11a2e2582113c18b0c86052c0ed869d044e3e441b388450a6729bc50144fd85b20aa46ee80990e19132e15c8215178a041c188c10d039502661fc8313062202640c8801a88eb158454142778b6a214413b445b9b660fe4386443f8406116c12f87ca886b0b3416c843195120f9e37688d287871a9c357822b01ca06e20d7c1af1d2d022e24685788107020c045854a86d3163c2ca854f08610d964a986e51c5a0b1e019891c85370a6c73c42c3859a282c47940b1855a0ac44d180b0855b1c3c2948c7083ff2a640ff426d815a0da210ec6bb12a908262238e5b08e611dc76c83590bf107a663f8930816f02dc2b8407184a2011c03886c30dba12b472f419389562b5a0c6c2590ea901c6023802f00661b0410984ad09560044038878704ae04543aa41518d5e2e3c6b3411595e60c247514071808e013610984ad00221b04026404984a21e7c0248af2809b0944092879f15e62784024c18d0229011e02380a303de2af2023c0a31ace00cc1568a8b00460084347402f808e01244d28193057e00bc08382571dee08740f48d22805f003c0238049134a00bc0c982bf00e2054428780a30d8200cc02681e30d663784550878113ea023c25885ed071a138a017c0490a32146c4d2804701461b04019804d0b5a197c2ec8d2b13521acc10489a9006600bc19583c31d9900be4d48533001200bc271420981be3b341958ab083270544024850f0066011c0268b8082a3012428c850f134a2b743a58a1f0322093c080c3170622029469340718d6211342278d8302020022024c0470092298c0388005000600cc02680d5806629044fa8f55153501c60a880710e92298c024844f000a011c0518033009a064c270861109b600bc033820906ca0b0c1fe84b101aa084e1288b7e84131b04019820907fa2efc49d419394c601c43a48033008e01340a88049000a028c16383e70326450c1e6841501aa04942fa40d59e3625ec06a419387da2aca0a8c049008e028c360815080e3012402380a30d8201c40a8c5ad106d01c6385870f032e01242278bcf14c6011c05186c100660134265918b0cca1e1c30883f707e601c402380a30d8200cc531804d09961e1c56c407192f634342ae404994c6011c0518d6700e21b04019804d009205444048ff319ce1c4c2ed86b3087e2f020a8c047014601246b380710d82064c4ec804700e2012405181930d82359c0a8887900c60da440e415180e2011c0518d670092064c00382130d8205440198f2913a5084e05186c10e9234340a841939ace1b044d484e10c22136c04880df188e1d241fe4049808e028c0388033009a0124265874903262f4c389809109be13842268f2900122efc40e41938066011c026804909961d240518d6700e21b047f986b304121134004881d1e3a0be2024c071008e028c3608033009a10d40248ff30326084c1364435802e2f4c841419380e2011c05186c1006601347f9819304db0024226826c832701c40198047009a3fcc024800f01461b047778e6f0036064c3878713042e086c1fb83f30daa03641d589e0858710d462580231fc5082601980211e523f8a0c9c1930e0a291a0c9c047014600cc4e8899880e3011c05186c1006601340c9871315ba01c400b83bd178201240048e8f0412084e12b896a841300cc02380a30d8201c40c989d10e26013456e89991781064e02380a30d8200cc1f6807081ab1aec306407180e213f46d3853280e3106434791430042359c2ba404780662b54223851500e22eb43a480d51f2a332425686cf1f460eb410487130c86011c404865f008a010478085351e5240c439689551f2232ec44188431292188c4a040478a2a111c03880d519923e8c104871307da084c3b28193008d084e06a80710a2a0824389844719923e8c1f68665032a2c72104c0d51f2a1454223807119923e8c5d686cf0e961c1407185e1042641ec8418209077a1acc00480e513e9084e28a84471f461d940238bc10327320487840e38136064c10982c281ab01c45d6874b0a2a3ff476c80d50daa12b4367801108ea0d7c07186070e0a2f0c04882c319ce064c0c78d2b0d5e05240dc46078a2a3b641ab84470e2620240338e67001111d60388bad1ffa035436784ad0a2a3b64223888f0c22136c23a8515088e01c47fe80d5095a223c26d8bad0e9218441fe874b0066263c36786d514b2037a071c515088e0d5c1af85ad17e2339c35980e30823019c004407188221d243178515088e00cc3038937138a12b43678071008e332476c888f00de136c79483fd2062106c5818b0f9be22502303c62f08221d2422389c500e2181a4e2c5151389181e367860680e314540018070808f011c3c691349607034c617800895ab2b5401989490dd225524e2c44721ad25c647386e911dd07ce45c86e9118101c6223803300e2) (ReplayFast.packedGroup 6 0x14920d7c7430d7e1b5c257902682c70414074415b83c61954125894f1aa501e676d890880830c5c0d783128057195c63a80410056019c03c815b010e145c2239065008a058c2eb84770d561b4c10c415b80f2019c01580410cae16bc360816316ee056c12a8b7f1aaa002454284b082b7019c03c80330ca600ac8b1407980ce16bc0f1807910c61b24227844d0012041409580e90c563b1a03cc65312a600ac03385af10da00cc3298041011a195c63a864312a2056c4308a350df21bdc14284e500f207dc366816283ef07dc7ed407998ea010401580670b5e254432180330ca602340f1886d02b6218451a86f9050a1bdc42f8a0b0ea2091c03c80951f020b3418941f79b0a1e3c46e415b82b629320b1c5af088e0c44440816280f300ac019893100ce010432b8c750ca613943cb8447062241940228e8f0bae27b423b40678b5e019c03c84470cae0104188818d8d9220dc3f8800880f3194c015804100f206344ab88d5125a22f4643890e831b00cc3298041031a05cc2d786430ca600cc020802b00ce088c0c6808d03ee3f6c46388a90dee126c01d887717262c1c22f8439072907de3218033008200ac0c6903303ed0e5631b864683ef236448988a7118208e401d8aa2831b194c015803300ce063425886530066019c2d7865700821b040fb81c9004e2a141ca418d96fe06345c143958d82049483c89ce8447232c459892f214e24146ad828f007621dc55187c7046208e45e88b7f113203ac74a879f073612c20fbc3c70cfa1c8c309417392b61aec7a240bd8ad204e203cc8bb006600ac32986cb0ea2019c0208c750b5e01e446b89111e9207743648e95151615a420e802702e6135405e824d0b5632fa03cc6430ca60104019808d0056426443b8a6f0d96257458540678ca600ac020864300ce254c49588d31176356c299887680cf00ac02086570b5e2544043844706221b0c0fb87fc805700ac03380791742066e319895082c745dc0044079805616bc03c89512182056e11882450f22228203cc02b0066019c3298041011a31d403c864312a6255448689511282234c0ad86f9173a0a44281877b0376217c50585ef03a21d720adccf1121904a66aa8117944a085a046cae1187a235a033c067011a0f1c3148117004e04a43648ec6822f0234314819b00ce001c32b8f7718ea16bc05f854d1c361aa476380d913d62b8c2f88395072e1632046c19b00ce00ac32b8f77008231d42d7811702c6190401b82230046152426f815b011a17ec761840f0969088e0138fdd1d8d058e33e90d3004d045e0b181168337019c32b8f7718ea16bc2238fc903362534111419b8cae3ddc2238fc918ea2e8403380071c3618c431480270252066c8328af71d5617d20cdc5af0bae066c0744311888e0f241ab869e80cf195c7bb80410b5e019c0048d81079240bc27f867f044f1b242f940678b5e1b2441b40638876121c3ba8cec8057195c7bb804118ea194c2d7806300060014227806709ba3f244bf854d01461b046488c530d663434015874f0afe073616280a080c7195c7bb85af00c600242268d81079240bc4bf80a30d822b7c08b4063839a195c7bb804118ea19542d785f900c6159405186c103361acc26c82230cfa3a2c30941cd8cae3ddc63a85af03ee1aa422380a3044e137c1e386290e5a17cc4af81cd095e03640138ae3017e205a113c54d0a92134c111c0271ce2045a0e6c129039907de3618e668083195c63a806903ee088c06584471cb60c442b2897f00821e343274223844631d403482270a9a1524013836783d6267a113c03303ee31d4034865506ce0c44113892d117a2564487906b0fd223aa113c31106ce00cc0fb82230a6a31d432a86430d6e10d41138ab912a9089e03482850c9e129c35b853500d200cc321906b044e3f3c4d586e10e3e139455d44a780d20a1432780330c8641ac11389ab12ba13945268861146a2e74460829911dd10d663a8069059a10d414289ba886b07dc329803306ce0c4432184a710ee29bc21a88ba894f2fec3808797125510d618885c512190c461118c7500d2195c18843678ca6254a188c4471cb61384640863103d62a44141422780d207ac4cf802718260bb404f82830c6225346b889a6844731d403482232026193c04f8f7f09bd088e63a80690cc225bc004809d089e41320fbcc7500d2195c32a8d570446193c31881f709c6198474441f78cae31d403486551aae193c0f281b5182607dc01342238b5e1e4c84641f78b5e07944d48cf71052195463a8d57210a302404e822321c9074621d848714b50616243843b157e33b20a8c7130bc20a142ac4139804e19f4568403f830a22ec15c81f7196e061445d81f703b60ae410a8ad3027200fc38940c18a6a32ea01fc951007e24dc4b0860b0182228201fc951020a042c40488a1007e1814307800f0012250452988fa827324ac0c288bb03ee36cc0ed82b9042a2b4c4a88045008617942538227149a091445080fd021604e400481b112c20d64224837d02a21b240e84227925625440c288bb0572076c0fb8ad3008a17946d98955042a1a5c34e885f14160c4448e8539145e408c1668151044e202418d422783b6089a188c5e5088e1c4c0ca88092316089c16c8fa283ef076c0c288bb057208544a884cb03ee2f1c7d5831083ef24340ed81851176)) (q (ReplayFast.packedGroup 6 0x11a64748235006a0a6417a8955043a1bd40fa876503d6168c16680850f8e081c25584691e6e1dc42d6893915ae409a3b8c6c3126e1d8607b8d9711411d0e17a89550b5e16d449b894101ee2284697854791f614062498d94829f23a414c80cb0a021f1c0a784ab0a8e2b5c450414f8196111c79b892b0dea00cc3aa80cb06ca23a435787610e86053a3b0c92b0172032c223803303ea1bd41b287650ec21394427887b10661dd43b884788eeb24ac2408ef10add1dc6353846b0dad1d860fa87650d4e032c223847708f612b419890cd0db216cc69c414f8d5e032c223814f1902138423d8b2b1755053e14c84e51cb6213c42e887d059a053a3a1c29903ea1bd43b285a3059a0bb41758c29004e1f746408a350f99151e0658447046a07d48b4850b0aca00d43b282071db23cdc07b85af126d1406065803312aa087422388e9046a07d437a87df10ee221404282cd1e6e07ac28085650a7f1d942d1450183d623a414c86f506ca1bec4be83e312aa24ac05c85010a8e14fc4a085ad158a310a391c72300661cb639182f503ea1bd4188472391a608744aa8251071d1c0e29b853d0fb515d61ae84ad0ae91c060f589b88bf7078c6e642658d8a17ec117868504c91b36366854b978e0afc2a546cd8a0a1b344048045058211ec2eb85248d9b1c043668a4b0ab316cc2ac47018a0a11ec366c35f2105152e5e3810d0a9614922eac3570bbd152e5e3810d0a522024238854a860729b40f28303178e1454381810d0f12086c2a5c5df1f7a1562181c1e50a0a0c0c404865d008a1b347ab85d50d65013e29b804f0a951b7e27590568da724747e588ba8d571504348469f89ee1dfa1a4c0310fc50bc639a873305e2154217bccbd123623e401342f585ea2852016c9e510ae0b740168e991ab90bd6355869f0e860bd417b855106911b3e2cc834714361e9a0b0c16110a51a7e34f86ab8e8612bc355469f8e861a7a355cd63204d1a7e736855115f11a3e38a821d1fbd098638a88ab15920e3a0c0c5b51e6e0e1c690899d171a2072041c53709d621844348a3510661bec0c087e70d6e110404187ff09861dec1308ebc8cc313dc60544158836105426d46578d763002323c6c9025a44143d94631891a2984588462f85321a42311c42b0c1f28341d942e380ea265a170c2e105c6009a306c6a714b1182e5068cfc8c0f1d2468645ef8d822d545c145ed8056063403985da822f046c0f1824b0f2210346aa800f002e0b0420981168b8b2af42c681ed03c6004402445ab889638720c6c5b5031916962558a328b2b078c36086370d6616dc004458f895a2e0a295c18d1b020f2406f852a821f0364087458d80ea2af22bfcab1157915e63a78d0c8aeb0eac1d3840f08670d7488c8433152e178400c8a6886db0db44fd456997ce221441e8811104115763c88f6f1aaa15662d880088a8f08d46188eaf1b3e33fa156c2ad0a8e29aa27ec4fd11a107de36381f68a9f145478390d48a6704943648075045d14ae30883fc8a4b078c10d452380ba130a282ce65020a0e1a01cc50500722bf228bcced10c228d4281818507c22e7227fc4d51b1913f60198f2e89a700ec57e41f78e7e07dc87584cb8aa21cda25ac3870d65067e35d819e826f1b8409b44a7847e148a205cc6d0815117e38a8968835702ac0d540638d6e018a13bc67b04ed117600388b6889f1ac4485444d846a26d221ac6e70b4910060358b2282c7079c0b143b38d7634c21cdc447233d0e5633d8b4684471b7c01740759d662ac2021ce1f005d0026021800880cb0194004406b80d60022018c031001100b60168008805300a40044005800a01d2001c00300e9050607f814083f7181445041ef804a00841fe81fa835f1d1c0add0eb0acd050e01586530c8616bc0ad8079039a06bc0f789531c5e358c56b874f090224341ca84f104461bdc46088771726050a1cac8b111be0a644be82350ec221da111c6ff007622ea0f7c6430ca600ac0ad8079039a06bc3a18d62835f0c9c0d782230d3a0e6c1ca88b1124207bc48a439592561b9445f88ed072a32721cdc9110dca240a111c1af064e088c488890311ba241437b853710f620cc3108b3c84470c9c11183950dee21dc5c985ff0c4211644e68b0713d10e564908537125d088e0d7832704461bdc45f919d125d088e43b8b93064e17fc3108459139a188453a41af84b23b3c36186dd090238bc19389530dee24346308877159e06ba0f7c77111bd073603c819300f2073401586530c862b5c24081ef22be254c4aa8941123a23ec4958d9517fa2fba0f7c15b0056194c18841cd8896277a03cc22300f103267f288d280f3194c4a9815b11760324361815b0056194c32185af121a01e435c838f114224740e6803b047213c470986ff10ee12045c987c70dba1174127833f11d207bc2ee4079958e246444e80791c2600ec11c88770dfe2e4c3e3848108ba0ecc19f8c0d0bba23940f7c0eb1369073621c843d1e6e2322064c0c912a906be43d88330ade24aa064c653005606bc111852b0d7e056c63a85af073610048af839507ca0d4400481ef0d66012c01881b90daa43ac097822f15da0bbc06481cc88030e6c11181af09610e6e0d78653062e00ac0ad8310872b2dbc62242238446409a18bc74516e50c4620088e8844712b41ae800f18c6277a0fbd0eb05ee) (q (ReplayFast.packedGroup 6 0x45e2076c0d512a600bc48e8715043a3e443608ad5140e23a408a857d125602e429c814d01da0b3438f8889106621d2076c14d01aa254c38a821d005e24747c886c1140e23a408a857d125603b445d811911a614e405c866d15aa123c2b78831105e20543f381eb0882195c261836b103a01643238572829b1c5410e80d512a600bc48e8f910d82281c47481150afa24ac07688bb0232234c29c80b9129219c43398ad509da13a40a684bb0e3e20043bd82cd052a30b445081c5109a1f7c3f088151066123c32b8571072210a20a6cf910d8203544a981150afa24ac2478f91029a084c4448833110a205436080d512a604542be892b005e247429c8a0711d202e42b88423001e03544a9802f123a3e44336865706d6257c1d48ad8829b22244198885102a03544a9802f123a3e4436081150afa24ac29c8a0711d202e424084ad0ae223ec1c88656823331e445240ed81aa254c017891d0e2a3e4436081150afa24ac29c8a0711d225243388673043a051c55488d3090212b44528a7f11f6221444584ed09d220541b7875d12ea3a7c4fa875f0ef6228408c85a9029a07840768784822b3e4436080d512a6281c474802f123a1c5410e890d022a051c5238aa911a61d24240892b09ce14e453f4115917603544a9802f123a243421e8f910a8204542a9892a822b1c5410e86c10c0e1d2436c82511fbe114456c40d5822a243438a80d5117600ec37a821d1f221b04336814f1fbe156c109869909023c8c0388252829f053c1278f910d822a320a7c115121a1c5406a88bb00762524339821d1f222b544748405053208d446980cb123a10f42788cdf0c3e21dc3508b930f8e1164226848102aa084c45040d5822a053c37a8f2306362aa42408a47121a1c5410e8f910d8219b459681d50be217d435681251bc200d452086ff059a247477980cb12561d3c2c080d483ab3e4408a814f0dea3c8c18d8aa90496291c486836b1b4624ac3a784af00220e0c01281d515b10c6e7c886c10cda16dc617837d15162b620a7caa90902092c08a86f51f221b04336895f0b5a1a64335810d06d6053c18d832b054a176468c8d5d0bf60a141648bfb019621dc48e88150cad0c6e08a87150dea053c7878aa9148e1d542578f910cda257c240838314823e442d68115121a1c5456a82cd131e032c48e84f11b1233f20a7cf910d822aa424081e3148e045448684851256053c7c783071459053e38a821d006a28b41668ef2822b1bd47c886c10cda053c474846904aa28c453d801103c604545968375070e132c4af85ad0cd60c6c08685d720ee11ec004838120f9132e2348f910d82053c4748255165a0e1c53d80111462045415544699f221b040a788e90b4a24ac4a488bb08d221dc3be44699f221c5410e86c1029e23a42d2892b049e29ec247866d102a11a41b58657123a2a347ef869900e111a67c8866d0bea257c6f7414f829e22ec5548715029e22ec17d86f50956458a0a7c2fb0dea3e44360871503ea11a425583110eaa053c39186d888d30bec7c886c10dba1c8c0a7891d04ba1c5437a86d70eaa0a644a486710ce619b456a846912be16b42f9836b02560e1c76988fb088215042498657102628d43f38e63186113162db85b90011113e273898c884f39648c68818880712ac65343938e5a092c45d43638d7e0b943a28734855716546f040b5888e1b0c3f880b503d60ec45d785151cb6144c866895302be428c140814f055622ea05ac033043a255422386c311a60d8c272850b0a2a396c289892b02e2113c0c68ab112823bc42478a7f016a36ec8ac40b592a6234c10e8955117640f42ad83930fee34bc3488403016a23ec33b8426889f254c019821d12aa1b0c619909503c619b42ad8ef10d210d8e22386c30fe20d8c61985bb1b020f246288611089e15941fe4363888e1b0c55886b3098a18b48038fa3095a331c7268362898b1314223818d00662554361852b099634bc8ac868e8a572ac422386c30fe200cc4aa847b1f4600241e3868f15ee0ff41288e048997111c0c686c30fe200cc44783631f3200646208f2920110ec636181eb175e0ec2262d1690aca12ac22386c30fe200cc4aa90070792223c0048d2f0d1d0ec622386c31e6e1fc44b790cd06ce138464080271eaa2e2a0e7c035050a17ea024c25115d218dc29d81250eaa073c08a80490b5a14ac09142338d6211ca0e1c6c50e8e32c426541798466070c169867302f1055607780f304ba1c5410e86f506ca0ec427a84f70f961dec1da87af02aa12ec44188430d4a189a25dc75d0d4a12ea1d8c0f30466097437a8365109e21c443e87e50ee60ec4099882687630ec426284c100ba150c6354469895630340fa82f512aa08742cf895308d224740a780711fbd167e361857c88d312e44a489370b362b542558c0d11d208d417a8c43163221dc438883b0ba20cfc2cf8479006a2a8c23488d28b3f1f94505859b043a10e4378859e8ba31b0c3b085d08b3f255410e84390b3e15041d986350ce225d440783b50ebd11a60f588e9046a0a640fa82f512aa0874255891d0dea00d43b285a3059a02143e38815040e11a427284671b523cdc3a18f910b5a1dc2234c8e9046a00d414c82f512aa087437a81f50eca07ac2d182cd010a1f1c10380eb095624742348473070e371c2a0809b1572193c3218d471885) (ReplayFast.packedGroup 6 0x19ec1734239831a1d1c2b38239129200940c6823d0e8e1a0c66a86a90f8a0a3c0ee8201007600cc3e88a350dce0a3c0ee8d5b0df6190c272826b065a0d144864239847a00cc48e86b70f8a27cc0b4ca350dce0a3c6ad86fb09ee05a41f187d10dce0a3c0ee8239019e1ffa11cc6e70b52192c11c426d9dc6250c136891e85cf1cd439982e70aa109b62208ce084731f445a2861d0471033e25e8445019e3e9a0c6c033031909ae31e863902961a9c5a982668473016c13540f18d6e1f14373828f03ba08dc58987d501e108160bf8ea70641050e20b863c80ff01fc024c0330092255203fc07f009228d414786f5040a248c0a18cdf0956244a08dc35708c2046a102c2f5031b28d44958329123901fe0248955062e1b0c12e87230db901261b68049097e0d32024c36d146a1b9c147825d00921704795892b141202d448e404980fe23a44958049126e0db438a86f504da0a3c12e8a3514121b9c37d84e51ab6190c3e281dd0d86093c48e8941088e0814778847b1dda0d5c558818d0ad225220c6c5af0235012651a86e7051e1bec2728d5b0c860db412e82391412012448b8f2b088e33e40c64049851e1bd438a825d146a282436086e70df613941b681f504da004448e80490d1d08e651a8d5b0c861f1414789250b5a176c07a80eb06ae21fc11c857f11310db61b68a350dea405c5b0436d970a0d36474807f946a30c465683e30fa20b4478b807f03ba109437387c520de1e0c3d5877b0e2a07d412e823513e6033c1a6813100cd0d36190821d120d081601a820501d6176c2f085af1ff90c862e3832083831d340e0431b869e36ac23c42c580ea13fa14dc5d921ce199a13cc5af0056176a129c0451011088e01a8afc842b1abc0ed89c883ab436c38541439c5e1ca437d895a827326a404f809b129a0f247b14135800e16f41c0407380e6046e558834c8207088c076cbff085a03b405f8426811b38bc065808c81db255405f811b04aa040c36081e31462003c09a80ed0a6a2cb45168f3b05c20c1c04789f506fe08546cd838d1be6137a076c955020603b409c888312a628d47918ad5202e1bda09cc6c112aa3764349413592aa02fc08186211e4617fc1938953121a2e7443b8b9308b200d4596904682072b540518102823709541e7874b0535040e6308bd51e460c9c80c8952817f012c08182551aaa23f40258103023602fc0f182550cd2043409a831b01e9040e0258955020602fc0258955027215e448686bb01da2b5463081d50e3504e608d804b02721d3c19380bf028625520eac885172605ce369892a82872b546308cbb110a2e4c45d8b09121904e6555804a817f012c09c8955017e040e05180cb11a61aec08140bf809602fc09cc5af04aa355409c80790bb61764086835b06a2280415a83f3003504e60f182550cd20434360848516fe04d407a82530732446433e895e826b09546aa835b06a20ad425d801a817f012c4aa80bf0d822aac127874f151a09e2081c4a50706343205fc0790269012e1d2811b12aa012c076806701961aec4a9836d117502862a0862e80cf1a3c4aa404b8d860e9408d85af0286028c06580670bda0b142ed80f5009626a441c81031ba60d6c594863b0036136426683970cfe02842f780bf0271050e1d2811b12aa050c469817304c21aec7b5838f116213c42a08dfa8287046c2d786c3074a255479b81eb16de04d41f2814318ea0cfc1a8806506ce04e4176828304fa18ac04b895f015e0dac29a86bb121a104c45f88b1091213c40ea44138bfe122453c8a7c826b16bc2ed81350bb10e9608d8223948e272c554413590720d6c1a883808237255408d8223082603b456a8b4114c617041c585ff18c2188457283a50846245444c8905116627341d984ef09e61aec4428b930f8e205421f813514f9108e48684e71239104e2d783010ca620e42ec89dd0c7d0e9663085ff001e0e9448a8905116626041d943a58d761c6c4d886210e3622144448815106615bc2b6847f08460dac1d2833f08ae179a111c11b12aa088c0658279a066234a08dc14702362db4017411b82361a9c35785ad0b6639fa08dc11b081a0b0413c85dd06a2078c10a821b144a3dc438786d1153909e608d840d002e003c08284cb04f2104c8b844cb8236041420682c1097728942fd44698b5e0c043298dd30bb20cb41ad8351004a34a41c0443586d60e9a216ca4103c61b0c12a822b037236c406c84ad163a0c1c53b44278b6a00b220dc0cb0056352c07a43f3944a3e3a0e7ccdf039e33721d4c0350bf50dd63618f3703d630cc1c38167070226dc1ba402d8496078c596802c872316d47c443838e9e12921c0c63b0c7e10641e5437598060d8a1b6c8e9121a247414c84f10d550d8e5c6827a8637199c1f9825284db0db4406875504aa0964007857484a7093c3608d4912f60df41708de683c310b475141d5962e3dd440941c58d822e64136898682ab16b4522414f88362e620a6c0ed12aa053c336814d00660bd41b18310829f03b44aa8033123a0bd44958ad50cda25240a6895309d6165c47480b91552120429b84410ade20bc51a87e70982130c30b8059086a1bf46d788d2829b1cf452386bf0e7a1b5c4c382cd17321b6448d82f5125600cc48e88bb07fa106c17282ef0442094447488d30bea250408a84ad084e23ea08ac90d09ce))))) (q (q (q (ReplayFast.packedGroup 6 0x10140ee8d7c880b22b445c88ab05a22dc47f78e030876124c442888b0a06192c40a87730a8a129a1d4c0bf05ea087218bc4530146069420d80bf0d861bd43848ce91ac6084c2c0857b09b5069637a8453017e0bd4257831711760ea40d288d3017e0bd44aa821d080a23a20d2c6f508a602fc17a84af062e0ea40d280668753363c05f82f50dea114c2578317019603b648e84f1117603b447443178d86284408140ed817e0bd45cd8954817f24ac27d854f062e120453a831701da1b5405f915f00662474372892b09f61b0c8878d910066293c43740ed951e092c05f915f01d90c5e2e28285017e0c5c2a78033123a1b9421e892b09f61b0c2f6882f075220143f2849a8bdb0a14019891d0dca1b0c3f3849b898601644e18aa11f810ea6142854f017e00cc48e843d125613ec7e5849b169a11641d488aa8b8b02fc18b854f0066247449584fb19be21ec4198483969a23a2076c8e9017e00cc48e892b09f603b437290fc817f24ac24180bf0b8903b607688768b8b114c051891d0dea023445d85c5106a21da2e2c4fb0d86336442788d3154e23a2076cb930da502fe229892b09f625542a784830bda1bd436180ed0eaa1b5c25880bf0b8a0c42076c4531256120c27d854f0bda093c0768453049e1b0c56145ed92aa1bd412881250a761d541128d17024a1b0c16682e10c263dcc2da8871029a282c349448389063a7c49586f508a6023427d8103140a17b44428883172628d437d8285216617ea2f6c4530dea24ac4aa808d0d79120e2a7892b09f6120c5d186f508a6255404686628bcf0cfc6e8441b814616b420d444f910a2e4c22745d1829a2d6c09c4293852628a22e3c5c712a61d2452388ba8b8f171c4a982f512aa234c3a486bb1ac60e3a2e3c95315d6171c3618ad904a234122e3cb4112a51716065859702061a3a2d4c63512e9165e2e280a28aff1b0c532404b9d0e012a283c4ad0a0d0bce2568d2f001e103a10cc4ad1541062635681e300662c7410c809b1e4e266c1648d530d02062419c863e84f30bbc5ec41c180420bcc2b940738d5e15fa015c02b04f216bc0e080728b2b028c223915c8aff16c486690868a9f11d44954381858e25520e0c6c30196111c6db417b9cea05ec0d84187849a0b8a0bdce15038239d42d78653060217641af8357143e153c1c085cb030e2f1a03bc527178e14544d0807702f515f635684768af307ac0a386c30b6a060425a865b0256059c6ce40ed92aa1b0c54680ed0d1d0e9e87385d907560e9c5788666874f17641d583a70caa290a025c04b0aeb12b420741ad907237fa03cc5af00f20dd20a2c0110216095c0a28149035a34b458e457181722d622b4c02500420ff22aac7c1105a15522b3c3070451158e4a28927113a2da4472455f8a6a137c630455b83da08aa2a1c3c30d65103e1ae83a70756103c6bd8c631c3914ae3618ddf1dd914967cb82f88a0f0d7449c8c630896003a1c6c52910120e32134c269070d13fe00c873a83cf079c2dc86b289e7002423b42ab85562cb41c343b7865a3f9a032c1eb1012197c38283b700ca3282277cf8b216111ae5e3846b1eb513b623e8479178e3ef41c344d78b6e135a196c6c9070e04ac19642598d86096453280111cc228e208fc11f13c113662b18f0489a7042c65740e381c6177a266d0a51181132e0a68950897b19b47c884bb8d921a6224cc44b1bb5055e0f58157004d0f3612188e4815b0f340568447219e0f242dd86111cb6057c7c3819719550f36056800700de00840f5815785da15ca09ccc430ded02b603780ad20d207ac176885c815b055c0f58447015a414c09c861082af111c0f5802302ae02b48298611079a005c03782830802038476c8c1308f6371c1078224827301bc13e885d0782404c09c801a887f111c6db8ed8885b192c324877a884f24b477385370066247a212c29710b1104e2938bc7143e197c38643f38e06238203fc88d112201fc84743e3883e157a1a9c96d06a502f62da80bc879f24741dfc4f112190e9621e84e709322bf2094c1e302510e664e08334872f042c4f885e0871b32bc0848bc686db092c35886a90d5a00b40dc41c593d222ca035c5d912c101860b3815f00d601841df801a829f1b042f8814f03890d360f58abc865b1ab446243298a9611ec1af8bc30a490c862ac847a85cf019400d428f84921572146c6e90e3d09b6085823884672ac41a782328473078c15c8f02840b00ec24f8ada831b0d3c23941698cae247207dc1e31ac903c625486a914e5033e00d852114e1017e25084d280a31b043aa8786803f03c44aa805101e201fc3e887c5146a1b9c14781dd043a254400f8d5b0df6033c11e8c0702fe0f8c3b3877f00be1e743d48b19217203ea02fca351ab61b9c14786fb07c601440bf87d10f8a077411e8c070ece1e0c69f879d0f6e017a067c051146a356c0bf86e7051e1bec1f180cf0d3d01463e281dd051e014443f40cf946a1b9c14786fb09ee356c1f187d103ba033c10240f1946a0a3c01980f102b7247466f890c81e31f1451a818d02b608e411e86e7051e1bec1468d5b07c627cc0bf801310961dfc35b856108a6141c474816901e2194211cc07f12a1081610287fe82b7077403f8239006606340ad826d03871b143a381c305ce1a14401415b847206343a3807f02b6252a135c7470d8a) (ReplayFast.packedGroup 6 0x1bd448e89550dd607ac36186cb0832106c212821d11420aac5728541117603dc14c818112fa2ae41f18871059a282c3f283b300fa19b426584e517b230cc06341818196190c0c08c42884b19d420dc0cb095634bc1098b0e8833032c25f88e88197032c02344138e7a054a065c0cb0bfe1bd42e38d8f028e247448688e9117624ac23a8552829f16d433d814e82e705cc4864407856234b46cc44058e7a07542024047808e254a19dc885111220cc4aa84e70a722b5c2408b56866f1b0c0038449096a0cc46d5847a82af00bc37a85c7080a31847748ad512aa0f8c81188830fce155c29781eb028e1b0c27287070a52149c03b8387096a16fc19b833b080e06d40ab8421086e12b418d4407923a016413944058d862c021a6c34d0af10f8e36186d90dae09441f0c4ad15b10f7e2ac8328878b0c74526418d978e06321d5c23719650a5e34e8297084a080438b87c881130f742b7877b01120a5c10043a9855e2f0c32c84fc874f078c1158db103710ca623d832906be175c84140b7885215b405b850886431ab42a5835f06410e4e2d885d486eb049468743738e82104c1ba41ef83de0dca1bac74113fd01de29480768383024400140ab815607021b9c12f16290a862d6832d1f1106361c3818d05410bf6004825a85ef0dac5be41ff870e06340ff42e78d922c32102c0bb040901860b2815f00c2009c1dd83c505cd0b6e36382f684830b6c12042f1811e2a52133c387147a07fa0cec5510eb105de2d785aa82671cfc36381f705e22bbc39b86870aa1020614381dd046e2214441888b0f8e1f443b98b130402099c7a182ff02ee0bf40998081033a1efa0c2c4870a0608dc0c28a4d07c23a744304347928e00cc48c42e1949a217c3708a5b0a2e264a0f6c911121e216c46e410f8d9216b40f6810f00ea1aca116c5351e0231820f6c5ad06ba08b40f181ed07c908b636485ad0d66043e358837306ea1aa4225835d112e2b8c1a3810f045a003c1c984ad05c10e4e1ae88970b5a13b423e8521074d0dd6358844b0d520d7444b8ae3068e043c231837308ce08b441c8447070e003c6e387650756026c140843306ea167c65b825a86eb0b84606839312a50b8612d82e1045d0dce71b835d112e2b8c092812b021e0e1c431434786ba0e1c0828ae2865718fc31d8f9708321ad2161c5b30b21031e2da87530d861d54255838708ee031c25a42a1870e11cc23b835912f2006a0ffc38709e5073e4348833192e0b5a0d2ce6d0aa103b643087e7146a1bbc2758bef0c36020a03ec6eb109e25cc14c81ff0f62081c351869703be130c260869100fa101c07641378dc220c443b8885179215b437b86fb026e0f7c150417983c62b120a8c2310f2204f6121813c828b1f1422641438a9e15ba09ac47b006a0542076ccad10e21f9437086350b521e2c3cc84450a4502fe29f8477017e11e206ac109195d02fe1fa85310126271a03cc07911d1012e2558ad705ea1b0c0258a6480ff059c5f28c03026901e64a0807f05ea255435c80d5071e234c03c804703ea1b0c37a80bf0d5a111c1c3837502ce424c7898b38817f011c03f82f512aa1ae406a838f11a61b0c0f58c330dea01e425581f50fd63cdc07681790a6a050c0a288fb017e11dc1b9891d0b460b3424988f313f2195a0bcc2f5008e12ac03c89550d7203541c788d300fe1b0c0f58c330fd63cdc076817911e903b64aa90cd18e603b20bcc1eb03ea1bd4510836718e6051423b89790b460bb401380c5217d050e79b86c30fd607ac61982f512aa1ae414c84ab03ea1bd429a80ed06ce051423b8473076225e42d18359059a0bb400d8ab9004e0f8c0af86430285051627285210a1632b442e82c310e103b63708059219a00a448e857d088213943908cac81ab064c02340bf8a1645a42b284470762400a03fc07905ea255437a8c43186221c450589410d7201fc03882f512aa31cc22f407f9282451c03cc04709562b5c023894105ea255435c838f11a61bd40fa808d00f202fc48e86e1114225240bc80d505321b8443b8885195a1be403f84f70859035640a85070a8d02fe17a895501aa1ae41c788d3011a247414c84e50d55023625586c30a1645a4223843f1ada372c866407f8c321d72023c90d005b02fc17a8955005a03b42da80d5028a01fc0d284530d862b64508804709022474046893681db069422980bf05ea255405188fb123a127c21e80ed10263ba46398eed08fd0516229802d0b5a028c48e80bf05ea25542d780d5076612240e7402d8d8602fc03f84850059023627884530bfe23ec1a38b49076500b60a281a50dea114c05f82f5011a255421d86bb126e23ec2448347005a24741e78b350a8220142e8882b0c2a37e20e7c0ed110500b60a2807f08a6028c2cb802c828b01fc22981450d2a24742ff80bf05ea255435d807f04962dfc24081e30dea114c05f82f5011a255436184f10a823624598414580fe092c229916703c606940a2916c81db01fc5098a35039d01fe03f81a515b2069403f80bf05ea255422986f50b2e247447d88bb087a13c401d849f0c8a2e4c43b8b61195a234c6c788e880ff02fc5c2807f01d90c5e2a086bb14161f9452d85a9098601763cc805c80ff069422980bf05ea255436180a30196106c2d688d3062e0ea45c28fc10bee04ac1ed8bb1067e0cac4af866d00fe)) (q (ReplayFast.packedGroup 6 0xab439e89550a5602d4247816880a700bc12586c322b223f436e84630ab6036479f405180a200bc00180531dc2092c8ae88fd13ea03640c4405380a21b0c3c3805280a30144032875480a7254c032854f005e3ba44aa800311a607d403985630b2a24742758053114a236c2478e59102a04da029c95300e624740178ee912aa000c46980650a9e158c247888b0ee6221440a84411cb2224c02988da80a3092c5568033123a12044a980650a9e01cc275800311a61b9c47482890ae100be03b804700ee019401785ad1552045c258402f80ee0194310802f123a01cc23a890d09ce120c12581e3165a20c45c98731164100be019824b00a20e6c017405180ee092c03286c300a2040c3aa86da805f05e40174077965a3a7c1c38863055501ce49580658b8e00b44868059832612ac36186dd04960bd400180668097036c39240038d8607ac06580030066111c4aa804b18660ec43f885150a16144c72d90cd12a6428c0af88e9125621743708281059a0a146ab88071175012e00180cb03d600bc02c824b049e01dc29f804b10ba396c857404b800607ac06586c3088e1acc032807300ee012c11780e5219a16dc47a407780b2092c001802f12a601cc032804b15aa07ac06584470066255405682cd05d6009c03b80690eca15942a7807b066e10548668b2911e901de017895315aa00cc4aa8c8109ca142c2a7807680e7019402c824f0496000c017895315aa07ac06586c3088e1acc0198955015a02342d985ad0b62433403982cd05d61a6c01388bb10e2320468488e880e716c42d990cd0ae615a4039406580b23a1c00181eb01961b0c22386b3095a01942d6840e80cb01f400180cb00ca07ac36184471f721aca03ec003005e254c01980590196092c2568209002a01946e3856515aa07ac36184470d6615f4272813910e2282c0698955059a3c82032c0590496032c2568003088e082400a831b1d0e07ac05690cd10ba0bac0138f63190211c46f140598196000c0f586c3088e1acc524804b00b216b41e14059800600bc4a9854f15aa07ac06586c3088e1acc0198955015a01642dc85b7219a019416682eb004e320403dc4e500ef2a1c09c406583d63f542b940598096000c0f580cb0d86111c2a1404b800600bc01980cb0d86094452882d90dba1b642558754800707ac361804b05de3234001404d802a0244199400380960bbc06581eb009a000c02c873d130e104c5e380b1083e02ac15883a1004d01660658003070e013402582ef1b1e0bd436184ff00b2290403e405985de07ac0ba822f036604bc562816a8007013402582ef1b1e0bd406581eb0d8601dc27f806500b201ec03e89c30356024c001407d813e0b2a03dcd91009501965f285bd02ce27ba026c04b05de363c026806500f62f94809809114823c4c03f407b8196012c36181eb00ca0bd41c389b303dd0196032804b01961b0c0f584b5070e01341778d8f05ea2904114853f017e11ec36a833102a61cd42008a1880cb012c17781eb0d860164117816f17ea15ac04881ab0005016661a804a809b0bbc17a80cb0e7a261c20984050162286440e8b048097032c0f586c30096254c0a3807d096a019402c834d0b6e01ec0898765009a1c4c140827d03163282026c0650096254c0a380cb00b2013403e81350562063456c41358096254c065805900ca051c02683e08227032c36181eb096a0e1c2be847b1ec612b417482710daa1c4c137822880f7012c4a98065019601641a6814d0b8e24ac5e3817109ca255448e825d00f6012c2e380f7891e24aa03dc53908821bac1d988890f76130426188330ade15b403d85c907ae328a02cc06500fa012c4a985c7123a255437580cb03d6318409a80b101ee13943838bc702be304414082cd00b23e0444187e704e503de065804b12a61b0c0f5807d00ca04d461980f7096a0e1c08985e50e2625e4138847a8227032c089804b12a601f403280f70d8607ac09a80b10daa00440dc8d8f028e1b0c27c8406826b032c36181eb096a051c2df8157066e0acc89a41138d86365c025895300fa019481380f781961b0c0f584b5070e363c0a38d2f095a044c0c6801501ee0c6c2df40f78562196c0af819909de075a032c0cb0d8607ac03e84b50b5a0bcc02589530d8607ac065807d070e20a425a85b10b5a29b46c781470b8e24744aa86eb18c222ec07b8cbb04a213e436e888500ca11ac3e3871311d226841af8235026903de06586c303d601f425a85ad204d01f60258953019607ac003807700fa06042d981cd0a0e409c36180f6839b043c1db41818196001c0c085b9076e032c02589530302034c2dc834d13a60bac7b0418180fa1b0c05080f784a2156a063cbbd204501f6095811d00fa028633a893680fb012c2e380cb03d61b0c4a980e50d66155c07080d9025601dc0038e6900fa141c232852f070a1c1432e8363086e0f44210407d819607ac36181cd0b5e12d40b3832a80f328d45f7404b8096363c37a8755148e0c42025c91d00fa012c49b80cb097e1bd4255821312aa1b0c08785ad16fe2aa419689d7029a17dc096812b04420f6c1ab807908ee1394474821d014222ea03cc765018e25e403c85da818f303c82e827e80f320e4824827e8097032c25f84ab00f22b5c025902680f3032c25f807900fa12ac3618aa1116901f62e080cb097e) (q (ReplayFast.packedGroup 6 0x351404c412d84921e4208dc4a90a39045e2d98e7680c3059c03041158e7e0b6a089c5b302c5041e395807c80db01b403d410387520d92077c0a506090396552807e81bf137c48e40db89c62472069c6ed0e3d000e00182fc8197000c0f640bf8006109a035c00300d500fe001803e816b000c0d840ad80060d02055c003067902a6001821e8147000c0d140a180063b8a04fc0031dc9024e0018962811b000c12d408780061d4a03fc003114501f6001892c80f7000c475407780061d5a039c003096501c6001875080cb000c25b40538006243a028c003117901360018960809718d43ae40478a6e1db2021ca6f04861e6a019c5fd11c900c61c38db6804315448924005804a0bbc0f586c7006600c4010822f02de06cc096827b05060d2404880048063009417781eb0d8e00cc1178031024a04742b981ab0692013400240318006087c012c2ef03d61b1c117802517ea05d44e181b3181e012c021812f0b5a36e42ef832f0061010e00181eb05de1b1c117802517ea05d40d98c0f009608a4118895306ca04941248bdf0bc22544021835d00e1010e00181a3008d00960f582ef0d8e08bc01280e1036609d42b940258d8e07ac1778229045e00940cb866707ee010c40e812500a62b8a021c003006607ac17786c7050606ac0218091000a00a40188025032e199c1fb9077050a08a4118895308f60142012c1eb05de0a0c04882850d8e08a4118822f12a60094092824917be0b2c03280d500e3000c0cd4065800600cc028405980062542012c00303d60bbc1418091050a1b1c1148231045e254c019802500b206ac02180050d6a43d40298029137a0ff42bb857b0bb615f4028c05112a101660f582ef0d8e08a440e85ad00a6176a012c2ef03d61b1c0198023004a010c09786850b5a037c4de4053841a06b2028c1bb10c228d40ad40498b620cbc2ef4047949a218451a8033079e22ec37d829911d1010e13d81c1050500ae0018d0b033a2fb2001c003008e01dc0158940805f0ae4016c54b0e1d00ae03e8f7d0056000c017804704b2110448e80b500e100ae361802f00060954039895500560b34565402b8d8600bc0018047080624ac03e80531569000e017802d0e8a2554015807d0716000c469807b0d760e0a016caab005d00ae0168043014602d4223802a808700b402180590145010e01680331dd20144017804312a6255400188d31166153c024888308bd0146017802d0086254c019895500a6000c4698475197622ec0248882805b00b40398954805b00bc3618065142e2f5401687150ac20142032c953005a24744a0807d0006234c72c8065117500b6016802f0d8624ac03f85a5115d01fe016802f00fe12fc484407f923a0bd44aa800311a6171c00f88130a0201f2016c02d0b8e24ac039891d005e00b44a9874b0d8601fc49b8a3902c200b42e38453123a10f400188d3128205cc10e88bb12924484402407f80fa125c21e80530006234c4a088bb00760874367407d80fa011e01786c3140e011a03ec8fb005e093c2bf407b805e093c29d812500222bd4184822480e7457c0174065803e204a029c00311a61bcc3768380805f01f4032800311a6014c051891d0de617fc04f81dd00e600bc4aa8ee918c202347f2808709ce22143d2859904c500be03e8053014600bc6b1873d00f500be039802f01462474001811480a701f4486805300fa0194258821300ca12c4016895316f201fa029c053123a00cc2c6807e811b2374143808c80a701f4039809300fa243403e805312a6019425c85ff013e01cc050873d18c21dac4aa800311a600bc2c68260814301f404f8d630006234c0ee80650c4200bc572807300a6254c25c85ff0de611d40508891159a09842aa81fd107e20144aa828b01de1f940a784c115f6239a050c07308ea1daa04fc02f117501f601788bb00fa0944017807300ca000c46986c311d22abc046895500662c7c188408d8dda0b4440340878006234c376807311ca3f6452e407d801e01f48138575014101f603e807f8006234c4aa8065005e40ca03ec02f00ca00cc03e858f0e7a0c4203ec07f0e7a01f203fc02f0d860cb436b863715b216b408d83e480fb00cc0178065062101460018f1a805f0144017808d1dd2000c56a895500fe027c3378885102a01f40398065010e247447d848b1b2a2502043c257010e1574038409f8a7a01ca046c07f04ae0144039806500662474474808d12a6153c27580530aba3c8c03c882f16cd023603f86c30e4d01fe017902700fb00bc361807f00fa114c12583a7005a254c48e8073005e01940018d630e7a318477489550676032203fc02f00ca1b0c10c808680fb1b0c10c890c80a301f4125802f00a20194046807f232a1cf4023408d83c6092c01780510d8616bc42083a680ff01cc051891d12aa14e4001890d12821ae422780c880fb078c1258003005e0144051807300ca1b0c03d85ff0c4201f403f8d630e7a25547748c61019222145c98a1d148204844c7852505f202a404686b3165600d421184591219024e273890c811b1ab416e8107006e0cac32c83390c8101fe36180a31c4e0db48ac407d800611a203dc06512a60c9c029c065005a000c46988dd0f5a21ec4198073017218840a140518d860864039802f00a2014c156873d00062554774853d0192221440a82570aba) (ReplayFast.packedGroup 6 0x105c01180c5023501160168bc30a4e09fa016c059008a152c01681e304d22b145e3912b0ed1011601685e50b96011407e402d805a04d407480fd83c6085a074c02d028603a45e3852708e211b46bc912b001e327a074c02d0e2635e409a8175009a1b1c0f184c51ef20e1c095822b042203a40c5816d0ad239ea016c2ad178e050c01680fd03c601dc69d42ad828600b407e80a083ff082463481ee81fb147c25482ad03fe11dc23e8e6f06b22c92016c14300b201fc07e80f7005a0b0c0d58bc708e211b4895800f18b2293407b885f0fb210d432b42c381fa028215ec6b702a633f47e983f28207040c4aa40fd8286147c25481ff055a03f405442ad8a0a1f5a127c16304a2093c239414382862f1c2a5805922560d4a14dc85f1416054a149c0b5051e0692148c8e9050315044d788d284a73e441d941e78d92079a0a1c713016a094c0a1402d80ee00b210bc217049202a213fc0b501c72f0c15785050cba0d7c19080e308f503f607e8fcc8367078402641759a2a05d41778bf50366303a120c16904a108fe0b48208826b152c2828a5f02860f7c09a80451012420c389835f01c508ee12188da80ff08c403f813d04760a3c019423b83c6265a019c2430066238a03fc07b047e01fc11d8e9f009908ee11f807f1ede042c8d38559008a315c5e141fd82c607f43b2820903de0fa475841fd82c611dc23d857b07d207f20f9c66500362f1c23b809b0e25049e26a8374820728bc0818127055210c2093ca2f02061adc29e871f051a07cc1f38127129107c61a784d6824f06ac38981630bca19640348127082e05ac12081f083e728bc0d5816303de1adc38f828d07ce01a42f2894883ab209428441038356058c38a86b700ee1c3c3858285032e14d438f869d02060f9c5ae82e903aa0d140f941978e161c3c0cb81fd179a07ba101c06508ed076e0b4863e82ef05dc01441919f6a34840138167033a07f20b9c173043e34840c841d98c7205a400d41bf88ba059a0c8c27f02ce05cc0cd81fc829705a40fe413b857a1032093c0690411040622086eb091a1adc1d986351aa232644fb40e5801e0392075c18102c623fa072c4a9027103560fa823b01c900a60148058814301dc387402981aa00a41c6849901420d742ee80eb21ce259401a810f08961f5c45d80f7149a218442f87c51416080c34e81db137e25541168cba81ab0d74050896502950286014838d0932112c16186a70d5e16c41ef897910121c2c38980a101aa014411a807b060e35d206ac2310ace2d72050c029071a0b0c24c85b112f22024389828506ba1784075844b07be00d43eb80f700b2295c45d4029821e112c0ec81bf005223fc24c80f712aa1d9406a86a70d5e040402c89551f220d940508a4d10be282c8118535076607ba080c365014208c402c828310be08a450582cd2205035608781d9005212643b281bf089623fc4aa80f706ca0d7454b82a505360fb42af8cbb12a622144418a6f146a1bdc141807d09d60822014c44b0522387402c844b05220c7c01a82c30d5e16c4014813b0202148406a818b032e190c14081d912a622ec0938f388203043c0ec81bf00b20d7418e8101149a03540c8413b84620a4435786a7027213940ec822b027632bc321829310c20aae24a828285270d9451a823d0dee22fa148c1d9037e043c1ae84810952016408080d503220a0e8608a4c83232554050885f141608b422f410189ca0164038864320ee35140c88283149a04045ae428392aa0284430885f146a282c5ce8ef508bd0766225835d09a62594357855908f60b7c83b41bf858e076422081be83b3043c4a041bf80b2052c08788bb058e02840028949024e219c430842a8297430402c412783ba234a060c6e906b610bc1fd83ad0346049c0a585d90c4e1ab42d988470512221c060412783d60a0c03781ed004e045c09381d9037d0a2e2d68e95127e176213ac19304e90a260f681ee84ff06240cc801a84f709f435881ee837314d40f740039562000c0dc427582ce07f2091c6c9024a048a139ce690e1a067c4d042718b623062094c35b06a20ad409484d884df16b47c4425984b211ea131c07714d9095e0e6825681ff0e1c23280d981b203fc046822a84c30e4c00441378a7204da12dc1630eca11ec23b825986ba019212bc19f00350956386870b033e287a080c231020109460fe8f9d0411093e6348bab1ff607ba125c5730ad207ba0d2c76f114103b639f80ec80571b140e4802a81db1b140d2873680f3110443080ed0c9201e2112c8711ab5022e29e808a844313f47cf41438a0a050a099c2ef026504be3a0812e843f00546b04219897214b2109c4b90795083625c83d28413138448e41fd89b624720f7c4dd123907b6866891c83af104448e41cd8a3624720e0c4d1123901a6034891c80df01bc48e41b1899e24720d5c5151239068e1de891c833f146448e419d8a9a24720cdc54912390666288891c8327143c48e41898a1a24720c0c50b123905ce1e3891c82e30ee448e416b879224720b4c3c11239059e4d4891c82c7111c48e41618dea0d9437d415f8dd6067a041c6e50105056e37585a882af16e44e9415389fa19ba0a7c2910525032e1b280ca829b1b9436f4039894200e20a3c62119f5033e25480ce8287152c1944139821e103a09ac2af060504be15c845a8133)))) (q (q (ReplayFast.packedGroup 6 0xc74526886110be1f143ec82c711a6215476a88a106d6049465a408980a200240228b5d005a22ec16380ad0111001e0038ab10b720b1c76a836b02de0232044c31d149a21843e2886b0ee621a4419885f09fa1adc4718925119a24d429b844103ba2c4c378844301a21d6c05c817d011102b6004804516ba0c74526885f0d6e014401688bb058e110404bc8d307fe2522046c12b04c90146026802d001202d436281eb05de14cc046402d92aa02bc0048045005a058c10e804b00f60144469811900f9012e10e81630dd60ebc1c386b10d522d7418e80b1149a129442f8a0b0e3e0b342c5402d801200b4028807b015e234c14382d10dda0114403807c805b00240228b5d0d6e02bc05a838b063a2934430885f14161f6402586eb015a33f41d98f9b005a069c04b88c303ba3b542208c990ffe1e2c2cc87f3156d025e0d387190dd61f9c35b89af1daa110464c87cf01c2313c080404b801201145ae831d149a21ac3b988691066217c50588610fa21f1435b80af08a61bd40d580b7099a012c34e892b0dda230c4668297075602e404b404b801201145ae831d149a218405786b710be282c3e881ab016e02d4434883300961c7c7cd80cd0bfa3f62066cac5156205ac0f840b79fa21bb405b404b83560e2c022800908a61bd427e8221016e1c7c38d8153059a00b4338804b118614cc25240b78a6a07141f98fd103de0b4485440af92aa0024022825d015e0ebc10e80590163058c3758387019a10e45ae831d149a218442f87e714161f6452d86350cae25d4070875e815f25540578058811b023411440af815e00240228b5d0d6e02d41c5831d149a218442f8a0b19fa0ecc06c80b1149a217c3ec8a0b10c21f9c12e80b7034e1c643ec8a0b0fce1bac35b84410cae296c3c587f301c235442f18efb0f9e313a070c323101d02de0d38719117228fc33886eb088202dc08040d98dd6282c1d981a70e321f643f389251166110432b87cf14b61e2c3f980d90722313c49340d9834e097449481e906f202de1da880e815f011405a80b100122d7435b84530dea0c740578a4d10c2217c434886b0f8a282c419877301b203140f580b7059a1c7c1468ef912e20a5c39c8295012d02de05881ab001202dc4d082b306b211ec3b28dc7049502de0d580a08097012c40088231b4202da06cc009117502c603b80b0818b011449540af8356002405082b113420d6411640978ade0f740ea402d805a2382022c0090a3e01146bc81331016346c39f81f71782006c332809b012e02bc56083870d621ab45e086c706d2118406c85dc815f11ec1ab85d3156226fa056c21d0a821332022c045095202b40bb800f027102b602c80af015a00240b1821d0556217c505829112a902be056838702c6147c02284a9046600244aa82ab10be282c10e86eb0a822ef402686a90d5a04ac115808d02460bac40e40ad8a3e0114254821d00121fd405680af11a601ec4aa805103ba1bb414382d100a200d43b2823504021f0c5058cfd03721c7a057c009008a02b428f84a90fae08cc10e8955001202bc148888514de2d7421540af8fea00243b2851f01e207bc5628535019222145378495099102b628f84a90fea1f5c239835901ee1d940af404580b201140b180b5015a058c35886a900120a8407f865302d9011602280af015b255400480ad1752217c505821d052102be00480ad1752217c5058955016a02bc2d7851f008a06a400481fd0b960874064853503de024467340af815a011405a8009015e3d3c0628be91109031627e821d0286440a057c51f001216b47f38357227e11ec0708765018a1c3a022c0b504de147c004804502da194c2e582b113420acc1af8335015e11ea0b6c0ad02da2214537828282db094c4aa404594da147c02285cb0e2603140348808815f02c428f85890b0e15ec38989a10eca11bc1b38f650776009c17680ae82bf26840f581f3113e1c4a07bc76501ee026c1588dc7031903de2f2864f002a0632078c51f02c611cc3fa876503fd038e0b1819681c3058c04d809103fe11ea062c16303de07fc758404582c6147c4d081fd13b62e7c3fc8208805b24c416888ca801300b40048bc30a4e038c022807f836602a2004c009018a00b407b82af00b201fc526885f1416255435b8290801303140168bc301c203dc1ac852701c60abc142805900fe058c23d825102d2068c00481e701e223bc47388e111ca1ee452640f181ee1adc526885f01e2282c0af893d0bfa0d1a0afc2d11fa2054a078c85f10d6282c3b982ff0e723ab47c1815281c30314049802d1786149c1ea82af050a016435b807f00ca099c06680e1149a217c50587d902da185407888db11de230c3f683f319fa0b542208a5b06de25da078c85f0fb2282c43087e701261adc078818b0766057c204865682db217c505820d11de05b467e420d90be1f6450580cd01261adc078816d031723644808931059e14dc76a836f06e225da0b6c2cd103a0af2078c85f10d6282c3b98cfd1d5a0bfa070c52702c603a41208476818b078c0168bc30a4e0b0415f804506b212a406780f1018a099c23e86ad0cb2083c115812b01c20caa0afc2d305a225d43fd815e828723a409ac95505a2234a07eccfd12a903a60b1824f08ed03165e1852705820afc1ac84a9019e10bc13381630fa6001c38283fb041a) (ReplayFast.packedGroup 6 0x11c08340898086017400089090c0a180c44a804711e1010e004805d14be0b1c38a80010dc6018c03b8089149a010c0d2408990c221a450988330103013c495407f9426013e273804e80ef078c124820a809f013c22c405d80ba0022032c04d022a03b43428d1c80bb01fc0c1402d8d6e241446e88c7005a2292028c72f02cd002e0cf814a80130164004800b00ee0fc40268009001601dc1f888e900a200b449b800b00ca1adc4aa8b7111a6153c34982cd0d9207ac117812503410026004805880a3002c495403d82a22d72004c00900160004474890d0d6e02244aa854f0191002612e86b7001601dc4aa831d00c60144375843d001239a446784e516ba293457e886110be21a43f38a0b10660ecc45d8cfd12561c6401e8c9702b601741ec400980c6014421e800b12aa1bac18e825d00ee0204272800901422d7452688bb15fa217c01e831681430abc386400981022f4c1fc800880a3002c03b80511cd209cc0e6880880a3002c03b8081039a067c4d0870d00130004028801b032a000400440818002014400582af0141016e00080a280ab00ec2e7404b83d60b9a014cf910166278a005c0590016016c0148b5d027a011e7b7810b234e026c60b8809072d010e11882e3027900a602c8955043a000402580290086237446382d11c8500a602583e700b600a4329800b0002064c023808d050a2f0c10e88e9121a234c09a88bb19da020443080d316e21f143e8840a8097016c014800b0002012c05b866d121a183c6764029805223a2021c055052100a602d802907ce0004021890c808b0fbc0ab4043843a234c09a8ced10be282c1408b71220619b425e85ad0d92089c347812b008900a6031805b12921ba42438ced10be282c3ec80290a820ecc32b8cbb0cda0bda014c9490dd2016c228821d0016064c014852f1f22250481191030b4214d41668043008e0ac44d0842f06b603040b883fa805300a4057408d885e0d6c04640b78b5e194c2d38bc50c4902ce4428a6f037502be023835501e9016e4aa805900b6087405988e9000202bc5b888d28167019402640af910a29bc057890c80cb01942da866d0165016e02d805881672a2c054405b80b623a2058c2d719f902360b483fa80c70004486405b80ca00044868f0f090e018c5ae8a4d10be282c04683b300b60132046c487149a217c3ec8a0b043a3264046804c815f01ac67640ad8c1633b2046c6150bc6016c33c82d301f902260db888480d7090c474406580c60004028c05912aa23a44a4890d126e02a445d86e9090e166c0988b5d149a330c430886b14261f143b98a7d00760d0c4ea80f900a207e44c587bd0165018e031804c80130abc0048ce280c73a7c054400b8016016202dc5b50326016c032819d0336169c0318027056601a40f581b48017255400588e880cb19fc33e8065033a009a02dc1930b6a01942d3805a80cb19fc33e802700de037c0b486291cd5018e4c181d880b7064c02d816902d6268400d800300d2193a005c00b0002018c710818280c7000448688fb0016090c344885f1416018c05a83b30095018e33681830ca616bc3bc405b93ce09d2025c5af0ca605cc0c98047032205a44d0404783261c4a005c00b016a23ec02c8001121a1274474813512aa087427e81a50c6616b425e871d110a29bc5268237025a22ea022c167170d002e02c8955001602d400081a50c6601144868b5d0a82018c1b58e94808b18cc0d28001016a06fc137404390121c14034827a805309bc0b381eb03261144404870500d209f45c6819b133a037a005c059016a000415781a50c662a7c085815513fa2122004d0ad011e2122001c1670511000602c88e90002000c1ae810f008e00040018029021e001e0fd894080070024022800b0006041c5ae831d149a217c3ec806511f5000e004800b117603140018387186e217c3ec80068007010c00085ad001636e40018009117601145ae831d149a21843e28fe706ae432410a404380161b140258001008a16b432f8bc700863f9a001c00100b60d740878003008f194c2d7806a80070004004808900061aa435880fe8007022406280010016016c01482c70006139402340038002043c1ae800900161c4c23d82b31b8e36ac3638002811300040058a6d0e0a05d202dc05b011a00245ae800b00b60224062408d9a9a23da044c4a3149a217c3ec8065858e39644a0405b80161b14000870100970e1c08f81a4808701946b6400b801201145ae86b70002010c45588ef00b6230c0ee800b0112236c025835d021e0e341a2831d07e60a1452685cb0535022602180450d6e002445588ef00b6230c00587ed11c22d7400084a3149a217c50587d9011214e438d866d0976396447240898d6e010c02d88c3008a2384477800916ba128c526885f141606ac022807701c614d47f2405b808a098c000405183be1d8a021c0450002255403b8a6d11a60b444958103005b010c442400180b20134004804516ba1adc028802d11760b1c2f180890c2a016c4718925119a1bcc0ee831d149a1104430885f0f8a1ffc3ec8b1301a23b54192800080b700b4044867b001201145ae86b700a222ec163831d149a218442f87c50fce1f6404688c311c20fcc3f681dd0882001c76a87cf0ffe0e1c1b5859d136609dc0de83ad1122131c26080d709d2016a046c92b1176)) (q (ReplayFast.packedGroup 6 0x7ec45d823d0262125445d89410042158417d8023149a1704430885f10d2284c51a801f0fb21e544698025121a00ec05e807b058e2554584851714fa13940318603069600343f780570f4602ea031c6b70632097c29a8003023a42f2012c8bb092a2934430801f11a6008c0108063004a2552045c4a902ed00960d7802480c71254526885f141622ec430801f0046250417d8063011602c433b8622811700840b1818111fe18ca010c021001500c63638db70001008600388bb047a008c01086c705ca09340e388bb058e24ac18e84eb149a218451a80bd1ee624340188000804322ec11e895500461adc17d892b063a280c05980af10be234c505854f00ce01f40528097011602840b38021121a139412d40c7843e006a015c861003e00ac46540c5823a050203cc53700f1030e5408160818313c404340bf81e6081a05eca1319e5014e6768a0d00a502b621e84f1090e145c67680ad00b621840a790ba80eb0b4467e406986b60d44153906b00ea01a480a81ec817305fc22640b780c221845378f2d02fe0512059c01f14a9027e045809e804f226c013842d0ef613d401f402b918e022c01540af90be282c29c84eb145e025c05040a7803e21841e2407585b22622014c0751b1900260048028800b0024330400180020012012c0010049029600480c6814300240e7409f8002032a04ec0010a7d026600481d0812f002431a4089800217aa043c00910b502160008c02810700248814081800233a203fc001054901f60048cba80f7002414f407180023a0a037c001028d019e0048f8080cb002452d406380121152030c00910e50176004897c80b700241bb40558012278a029c0090e35013e0008086809700040384049800223b2023c001059100fe00486f6805f002437c402b8002235a011c01100990086004885f14160bec0e784e5047e41aa008c93700220b1c00580211256008c5f7887714de0f12011c92b058e19342e1831d005d008600080a90016004436288bb058e1adc01080b5007e1104023826b0b6a19ec0e480bd005617c42a88023014a0df408d821310c9011e000800511a6025c112403f80021b14163864318860e5413585b50cf6072405e8933005617c42a880a506fa046c109401192aa10ac00580a911762184537801f00221adc46988e9010a0b340254011801622ec0088860806f002450584410a820ecc52d86350cf100be0418a4c804f282c01386a50765009e3ec8a0b0922110467e83b30a8a069c33c402180b2243449b802111762d7400588e905320024051803b10e6173452b4021809a22ec11e84a111762934430800b0023007c0548d1711a5002e000895280130d94000c05900020084004877701510026000800b002204bc6d982c70012086404e8f3480130084000800b00221d0400480a88023002c00080270eee0dcc45d82c70e2a1b8c008892b01aa0c740dd886110d2284c419804f1219009e05480218002002c0088985004100460008b6b0d8e1d0417287350022288c0008741049a0b945b586c70e6a43ac4ca8c7b014e02641148d750626039c31f83eb143d0046185800080172554023802f000224ac00582b90472091c082810d007e00440b382570d9a218c2e5894108ea3c3c34589488023011c000800b04da22841228f35006a00bc49583a50d9a2432005c047005e00dc024800b0d1e009c008400b809200dc017892b1176280c42f8a0b008e1adc0058949097a1ba42a7871a809300dc017892b1176280c42f8a0b008e1adc02a81ab00ba13f4074806700c212f45f14037805e24ac45d8a0310be282c4308a13008e1adc00082fb0dd614e47e58a2f0e3618d44868055129212f433884a505ad009e000881b03d6014c034806f1012027c12b81c1036205640ae802703da0dec138401180020aa440d81eb00a601a441c8809141d002e00585af0ca60004126806300220c04084825700b50046329800104aa16bc00880370b96095c0e6819f223a04247a58361009218e48058f97083e370c06d40378002287c15d830d03b605a401b8dd3027d018e25d82c50cfa0a2a030c1ab02c607bc3b2825880bb06ac000825b1035016e09d85ca80ab16bc3298001152e05ea023c0470151014e00082d91981002e00082a905b2206c0f58be5182233040b2806100de01a40f68167004e260c00d85bb0c72107c0054047809a000412682e3016900be24a80010eee0134017895480831bac17d854119fa18d416682d71b1a0e3a017c02f00824302017c937005e01044868f0f1176011c0298948808f0004023803f049a02a2029ca3b0001011e374859b00a9010601780010e9a0ae40c186c91e6a08e412381870082030c8568d5d001e0444388907f0b061614573837f074500be0008777005e0132021c187015100be000851f016a12a41198ea903950026017800180b60164021800911762d740008a4d10c2284c1638fcb00c5000649580630012010c45d873f0002114446981dd144e0a1465f40018012011c02e8001008622ec163807d00a6139c03d80bf1939017602380010c42018c00080090086011c5ae868d149a2184509886910660204163404780ca0022021c05900b6010c03f805d149a04f4023863280ff000400482c70e2a1b8c04480a110d220cc03f88608143002402e804314be249c2f4800914be) (q (ReplayFast.packedGroup 6 0x255431084fb002a293406187b510c20a143218a130036179c009402d809a00b40034015802a01aa014c005003e059c0958028802b001400a82f1005d0076364801d1519000e8d3800280632594001402f81f6000a016c28f000500ae7b780028053340c00140279eae000a011cd57000500865158002803f218c001401d848e000a00dc21b0005005e0f28002802b0a8c0014011820a000a006c10b00050016001800504620054163801b027a004400b810b1ede469c038809b008e063c062800d04c2000a008c01b0022001200bc0050036005c00e86090475007600180050036005409e81e10bfa0f3200dc003152600560028015027a000c00d80770c66000c00280150036469c7b7809b008e063c00e808f0462042c16e80712186013c09680130b5e18344d68149067e0e7c25e82cd131e03bc090839d00aa2eac5df88851106164c06d800b172628d403788d31c1a00b200ec003051e006e0018005002a3a7c0194015800a0c3c00180150c66000c4aa800504621adc02691a7021604b414282b518560d6c3068013059a190c0418883146a00bc00540178486238a008c243009100160058003000a005c00880770349003e321800e803302ac0014017802202d200ac1e31d5100460028019003a043c00882c70376218451a83bf1fd50046002801d021e00640dd886110be28d45058feb0022001400e810f003206ec42f8a0b002a218451a89550d6e3fac4698fe50a6a13942d6801b002e037c36480808037001400e810f003206ec4308a352211005e001864300fe176c1ad8351021a04140eb801a802b001400e810f0032007c22081bb10c2217c51a8a0b0022243401f864301ea0cfc00b806d1c1a005200fc005003a000c2d686c9003e059c09581051d8e306c089401f82f2000a00cc003000a007c08780210032190c0558a4d10c228d41df803e8043000c002801f03c6000c123805110c5007e0218004803b001400480a88033000c0028247030e02a409480f4802f29344308a13146a115c7f88f67118d005624388c680230224278891300ea231a004ce9f00050016005800900220014163800d91a623a4006890c802318cc008804d01160392008c00b1256001416384eb001203741e2400f887a35aa006c4f1146e259a004c0051526000a002c9551282000c002804d001a050c61d8008801b01342d780030c0a04b4450400580162554002800d11a601340078941015a2432007c003048e078c62e84d900320d7c14980cf011612a40078c62800b000c006804d048e00440028017002a0adc0cc80fb22ce17e451281bb02ce217c505801d02d6094200ec1b900f90016001804d001a1364319818900221adc0028f91003a190c1f6801f0a6a014c486401f8006037c04780a301f60a14030401d885e0d6c0c483fb02e2068c1c48d49002718040014011800603ac149400d85f61adc18e8a4d14de0044006892a8023000c18e8a4d10be282c025804d048e004c26c801d0b5e31d400881690c720c547428f9718820fd478c80de803b153c03e40138006091c0f18015056e02548d381d2802300642d78c7502d238a2006c00d09d604da006c1f50007016445d800b0022004c010801d00062d74011800d021e255447d801f092202cc469401d80062d74011800d021e0044009800316ba1adc00685e311f61244526808710c2217c27b8a35004e00da008c2c712aa0044009829900062d7435b890d22aa33b40c2806110c2217c53787c501320072008c013053200340018b5d004616b40878163034a12ec74a841d127e0a2c873864300c212041cc8092801b016400580110026003416388bb004324348aa80c08023002c006800311762d74011801f11a6001c00880a6803f07ac001800105de1b1c1638c3300620e1c13c8be520261a0404280910426031a006c05912aa002c0018b5d001a22ec7748003128223a44868f0f22aa0a6402d8ced0a2e02da00ec0b91e59003600680068027000c474400d80062d74011800d0023022c319400d80b22554005800d1dd2255418e800b00062d74526885f141622ec03382cd10c228d401180111256000c588853d1f2223a406480a50b5e01740f581ad16c900464aa800b1dd224ac0018b5d00460c74526885f1416019c166853d11d20324052808703d60e1c04e84e50932080a006c8bb00062d7418e8a4d1256007404f400583121954046400380b2000c00281c30019000e00588bb047a255445d801f001a004434780030042043c05184410376217c03280128043007c0d2401383d60082001c01f0d1e00a405181bb10d21e5442f8a0b10c21f14509800d0022170400285610d6e0bec4508f0f121a017c53e803b0a2e00e427282d900560b844c88013012e1e843f78535103a08141a58319000500ae14e80be8053007c0068011004b043c0d2401f801a049c00840058016007c45d800d004a08f418e82c7002229342e08004804b007c17288bb001a009401480d4804b0c7400f88bb058e00340088a4d021e0094430400590c228d4002886910660c7449588fb0a9e05345f78aff00f234fa012c0bd1219007e45d823d003e22ea010ca0b001a1adc020401f925600344aa8011063a2934430801f0042003c35b82fb015e06942d6810f005601cc0348a668043345c25d88cb0cda18c2006c00b1282) (ReplayFast.packedGroup 3 0xb2002c0008003001200642d6800d000e04f45268861142628d400782c70009003e278800f007d00160048003000200a400281a5002e1b2400f816700220112006c90d0002002400180248013000c0544007800a0074000400380120006005800700060b1c026800500420034016890d22aa10f427880150001000e005804d005a001c48691550026006c43b8cdf050a000a00dcb9319ba00d40154015800a16bc615803d0446009a009c04d000e18cc00280150026062400d4013800a004c00dc0230005004e002835b0062045c00986ad0b6207b41f68208802b0134003800d005a243400280171256)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458785 : (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) p2458785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h11 h12 h43 h52 h56 h58 h64 h91 h120 h122 h125
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),Z3689,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9)⟩,(R Z1292 u58 58),(R u7 Z1967 7),(R u52 Z2651 52)⟩,⟨⟨(R u6 Z644 6),Z3881,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1479 u125 125),Z2223,Z2846⟩,⟨⟨Z876,Z4112,Z876,Z876⟩,(R Z1612 u64 64),Z2345,(R (R Z3184 u58 58) u64 64)⟩,⟨(R u6 Z1077 6),Z1784,Z2473,Z3376⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3739,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u91 Z1353 91),Z2005,Z2712⟩,⟨⟨Z682,(R (R Z4044 u56 56) u120 120),Z682,Z682⟩,Z1502,(R u12 Z2239 12),(R u57 Z2927 57)⟩,⟨⟨(R u91 Z929 91),Z4138,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u1 Z1650 1),Z2368,(R Z3235 u64 64)⟩,⟨(R u7 Z1120 7),(R Z1846 u116 116),(R u57 Z2499 57),Z3470⟩⟩,⟨⟨⟨Z454,Z3799,Z454,Z454⟩,Z1393,(R u57 (R u43 Z2076 43) 57),(R Z2752 u125 125)⟩,⟨⟨Z775,Z4062,Z775,Z775⟩,Z1526,Z2297,(R u121 Z3027 121)⟩,⟨⟨(R Z999 u116 116),(R (R Z4154 u56 56) u120 120),(R Z999 u116 116),(R Z999 u116 116)⟩,Z1698,(R u43 Z2394 43),Z3294⟩,⟨Z1164,Z1886,Z2541,Z3550⟩⟩,⟨⟨⟨Z609,Z3859,Z609,Z609⟩,Z1434,Z2145,(R Z2800 u120 120)⟩,⟨⟨(R u65 Z830 65),Z4094,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u91 Z1565 91),(R Z2327 u125 125),(R u57 Z3106 57)⟩,⟨Z1041,(R Z1741 u66 66),Z2435,Z3320⟩,⟨(R u57 Z1234 57),(R u6 Z1924 6),(R (R Z2593 u116 116) u122 122),Z3618⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3710,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1301,(R u7 Z1977 7),(R u52 Z2661 52)⟩,⟨⟨(R u6 Z651 6),Z3885,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1485,(R u43 (R u12 Z2227 12) 43),(R Z2853 u120 120)⟩,⟨⟨Z884,Z4117,Z884,Z884⟩,Z1622,Z2354,Z3204⟩,⟨(R u70 Z1091 70),(R (R Z1798 u67 67) u107 107),Z2480,Z3384⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3750,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u91 (R Z1371 u75 75) 91),(R (R Z2034 u8 8) u56 56),Z2729⟩,⟨⟨(R u71 Z726 71),Z4049,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1511,Z2260,(R u121 Z2937 121)⟩,⟨⟨Z937,Z4142,Z937,Z937⟩,Z1661,Z2374,Z3244⟩,⟨Z1132,(R Z1850 u116 116),(R u57 Z2506 57),Z3491⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u76 76),Z3816,(R (R Z469 u66 66) u76 76),(R (R Z469 u66 66) u76 76)⟩,(R u91 Z1403 91),(R u121 Z2098 121),Z2761⟩,⟨⟨(R (R Z790 u72 72) u76 76),Z4081,(R (R Z790 u72 72) u76 76),(R (R Z790 u72 72) u76 76)⟩,Z1531,Z2304,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z1003 u116 116),(R (R Z4158 u56 56) u120 120),(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1710,Z2410,Z3302⟩,⟨(R (R Z1187 u8 8) u56 56),Z1895,Z2551,Z3568⟩⟩,⟨⟨⟨Z616,Z3863,Z616,Z616⟩,Z1451,Z2152,Z2804⟩,⟨⟨Z840,(R (R Z4098 u56 56) u120 120),Z840,Z840⟩,Z1570,Z2331,(R u57 Z3116 57)⟩,⟨(R Z1051 u69 69),(R Z1745 u66 66),Z2442,Z3328⟩,⟨(R u121 Z1252 121),(R u70 Z1938 70),Z2620,Z3632⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z3716,(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,Z1309,(R u71 Z1993 71),(R (R u52 Z2668 52) u56 56)⟩,⟨⟨(R u70 Z667 70),Z4035,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1490,(R u43 Z2231 43),(R Z2857 u120 120)⟩,⟨⟨(R Z894 u66 66),Z4121,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1635,Z2359,(R Z3208 u125 125)⟩,⟨(R u70 Z1099 70),(R u52 Z1805 52),Z2485,Z3390⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3760,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1375,(R (R Z2060 u72 72) u120 120),Z2736⟩,⟨⟨Z739,Z4054,Z739,Z739⟩,Z1516,(R (R Z2271 u76 76) u107 107),(R u121 Z2944 121)⟩,⟨⟨Z951,Z4146,Z951,Z951⟩,(R u65 Z1676 65),Z2379,Z3254⟩,⟨(R u71 Z1146 71),Z1860,(R u121 Z2522 121),Z3519⟩⟩,⟨⟨⟨(R u12 (R u11 Z530 11) 12),Z3830,(R u12 (R u11 Z530 11) 12),(R u12 (R u11 Z530 11) 12)⟩,(R u91 Z1410 91),(R Z2112 u107 107),(R Z2776 u56 56)⟩,⟨⟨(R u1 Z802 1),Z4085,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1538,Z2311,Z3085⟩,⟨⟨Z1019,(R (R Z4162 u56 56) u120 120),Z1019,Z1019⟩,Z1722,Z2418,(R Z3311 u120 120)⟩,⟨Z1200,(R Z1903 u69 69),(R Z2566 u58 58),Z3591⟩⟩,⟨⟨⟨Z625,Z3873,Z625,Z625⟩,Z1459,Z2161,Z2820⟩,⟨⟨Z854,Z4102,Z854,Z854⟩,Z1575,Z2335,(R u57 Z3123 57)⟩,⟨Z1057,(R u43 Z1751 43),(R Z2460 u64 64),Z3337⟩,⟨(R u121 Z1260 121),(R u70 Z1946 70),(R Z2641 u116 116),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3724,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1319 u122 122),(R u71 Z2000 71),Z2704⟩,⟨⟨(R u70 Z674 70),Z4040,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1494,Z2235,(R u57 Z2923 57)⟩,⟨⟨Z898,Z4134,Z898,Z898⟩,Z1640,Z2363,Z3231⟩,⟨Z1105,Z1830,(R u57 Z2490 57),Z3443⟩⟩,⟨⟨⟨(R u12 Z434 12),Z3774,(R u12 Z434 12),(R u12 Z434 12)⟩,(R u12 Z1389 12),Z2064,(R Z2747 u125 125)⟩,⟨⟨(R u12 Z758 12),Z4058,(R u12 Z758 12),(R u12 Z758 12)⟩,Z1520,Z2276,(R u57 Z3010 57)⟩,⟨⟨Z978,Z4150,Z978,Z978⟩,(R u65 Z1684 65),Z2385,(R Z3261 u125 125)⟩,⟨(R u71 Z1153 71),Z1880,(R u121 Z2529 121),Z3531⟩⟩,⟨⟨⟨Z580,Z3840,Z580,Z580⟩,Z1419,(R Z2140 u58 58),Z2787⟩,⟨⟨(R u65 Z821 65),Z4089,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u91 Z1561 91),Z2320,(R (R Z3100 u116 116) u122 122)⟩,⟨⟨Z1032,Z4166,Z1032,Z1032⟩,Z1730,(R Z2430 u107 107),(R Z3316 u120 120)⟩,⟨(R (R Z1215 u72 72) u120 120),(R u6 Z1912 6),(R (R Z2588 u116 116) u122 122),Z3610⟩⟩,⟨⟨⟨Z633,Z3877,Z633,Z633⟩,Z1468,(R Z2167 u122 122),(R Z2829 u56 56)⟩,⟨⟨Z863,Z4108,Z863,Z863⟩,Z1584,Z2340,(R (R Z3180 u58 58) u64 64)⟩,⟨(R u6 Z1071 6),(R Z1769 u3 3),Z2466,Z3359⟩,⟨Z1274,(R u70 Z1951 70),(R Z2645 u116 116),Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3696,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1293 u58 58),(R u7 Z1968 7),(R u52 Z2655 52)⟩,⟨⟨(R u6 Z647 6),Z3882,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1480 u125 125),(R u43 Z2224 43),Z2847⟩,⟨⟨Z878,Z4114,Z878,Z878⟩,(R Z1613 u64 64),Z2346,Z3198⟩,⟨Z1079,(R (R Z1794 u67 67) u107 107),Z2474,Z3378⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3742,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u91 Z1355 91),Z2011,Z2721⟩,⟨⟨(R u71 Z714 71),Z4045,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1508,Z2240,(R u57 Z2928 57)⟩,⟨⟨Z931,Z4139,Z931,Z931⟩,(R u1 Z1653 1),Z2369,(R Z3236 u64 64)⟩,⟨(R u7 Z1124 7),Z1847,(R u57 Z2502 57),Z3475⟩⟩,⟨⟨⟨Z457,Z3803,Z457,Z457⟩,(R u12 Z1394 12),(R u57 (R u43 Z2078 43) 57),Z2753⟩,⟨⟨Z781,Z4077,Z781,Z781⟩,Z1528,Z2299,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z1000 u116 116),Z4155,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1701,Z2396,Z3296⟩,⟨Z1168,Z1889,(R u52 Z2542 52),Z3563⟩⟩,⟨⟨⟨Z610,Z3860,Z610,Z610⟩,Z1440,Z2147,(R Z2801 u120 120)⟩,⟨⟨(R u65 Z832 65),Z4095,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u91 Z1566 91),(R Z2328 u125 125),(R u57 Z3110 57)⟩,⟨Z1043,(R Z1742 u66 66),Z2436,Z3321⟩,⟨(R u121 (R u91 Z1246 91) 121),(R u6 Z1925 6),Z2594,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u12 Z161 12),Z3712,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1303,(R u7 Z1978 7),(R u52 Z2662 52)⟩,⟨⟨(R u6 Z653 6),Z3886,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1486,(R u43 Z2228 43),(R Z2854 u120 120)⟩,⟨⟨Z886,Z4118,Z886,Z886⟩,Z1626,Z2356,(R (R Z3205 u122 122) u125 125)⟩,⟨(R u70 Z1093 70),Z1799,Z2482,Z3385⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3756,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u91 (R Z1372 u75 75) 91),Z2039,Z2730⟩,⟨⟨(R u71 Z727 71),Z4050,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1512,Z2261,(R u121 Z2938 121)⟩,⟨⟨(R u91 Z939 91),(R (R Z4143 u56 56) u120 120),(R u91 Z939 91),(R u91 Z939 91)⟩,(R u65 Z1670 65),Z2376,Z3245⟩,⟨(R u71 Z1139 71),(R Z1851 u116 116),Z2511,Z3495⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u76 76),Z3817,(R (R Z471 u66 66) u76 76),(R (R Z471 u66 66) u76 76)⟩,(R u91 Z1405 91),(R u121 Z2100 121),Z2762⟩,⟨⟨(R (R Z791 u72 72) u76 76),Z4082,(R (R Z791 u72 72) u76 76),(R (R Z791 u72 72) u76 76)⟩,Z1533,Z2306,Z3052⟩,⟨⟨Z1004,Z4159,Z1004,Z1004⟩,(R Z1716 u2 2),Z2411,Z3303⟩,⟨Z1190,(R Z1900 u69 69),(R u52 Z2553 52),Z3569⟩⟩,⟨⟨⟨Z618,Z3864,Z618,Z618⟩,Z1453,Z2154,(R Z2805 u120 120)⟩,⟨⟨Z845,Z4099,Z845,Z845⟩,(R u91 Z1571 91),Z2332,(R u57 Z3117 57)⟩,⟨(R Z1053 u69 69),Z1746,Z2444,Z3331⟩,⟨(R u121 (R u91 Z1255 91) 121),(R u70 Z1940 70),Z2633,Z3635⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3718,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1312,(R u71 Z1994 71),(R (R u52 Z2673 52) u56 56)⟩,⟨⟨(R u70 Z668 70),Z4036,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1491,(R u43 (R u12 Z2232 12) 43),(R u57 Z2919 57)⟩,⟨⟨(R Z895 u66 66),Z4122,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1636,Z2360,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u70 Z1100 70),Z1821,Z2486,Z3434⟩⟩,⟨⟨⟨(R Z417 u75 75),Z3762,(R Z417 u75 75),(R Z417 u75 75)⟩,Z1386,(R (R Z2061 u72 72) u120 120),Z2738⟩,⟨⟨(R u12 Z751 12),Z4055,(R u12 Z751 12),(R u12 Z751 12)⟩,Z1517,(R (R Z2272 u76 76) u107 107),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u52 Z964 52),Z4147,(R u52 Z964 52),(R u52 Z964 52)⟩,(R u65 Z1679 65),Z2381,(R Z3258 u125 125)⟩,⟨(R u71 Z1148 71),Z1866,(R u121 Z2523 121),Z3521⟩⟩,⟨⟨⟨(R u12 (R u11 Z532 11) 12),Z3833,(R u12 (R u11 Z532 11) 12),(R u12 (R u11 Z532 11) 12)⟩,Z1412,Z2117,Z2784⟩,⟨⟨(R u1 Z804 1),(R (R Z4086 u56 56) u120 120),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1543,Z2313,Z3088⟩,⟨⟨Z1022,(R (R Z4163 u56 56) u120 120),Z1022,Z1022⟩,Z1724,Z2422,(R Z3312 u120 120)⟩,⟨(R (R Z1212 u72 72) u120 120),(R Z1904 u69 69),Z2573,Z3593⟩⟩,⟨⟨⟨(R Z627 u69 69),Z3874,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1460,(R Z2164 u122 122),Z2821⟩,⟨⟨Z856,Z4105,Z856,Z856⟩,Z1576,Z2336,(R u57 Z3124 57)⟩,⟨(R u6 Z1063 6),(R u43 Z1754 43),(R Z2461 u64 64),Z3339⟩,⟨(R u121 Z1261 121),(R u70 Z1947 70),(R Z2642 u116 116),Z3645⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3733,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R Z1320 u122 122),(R u71 Z2002 71),Z2706⟩,⟨⟨(R u70 Z676 70),Z4041,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1497,(R u12 Z2236 12),(R u57 Z2924 57)⟩,⟨⟨Z925,Z4135,Z925,Z925⟩,(R u1 Z1644 1),Z2365,(R Z3232 u64 64)⟩,⟨Z1110,Z1834,(R u57 Z2493 57),Z3445⟩⟩,⟨⟨⟨(R u12 Z437 12),Z3778,(R u12 Z437 12),(R u12 Z437 12)⟩,Z1390,(R u57 (R u43 Z2067 43) 57),(R Z2748 u125 125)⟩,⟨⟨(R (R Z763 u8 8) u15 15),(R (R Z4059 u56 56) u120 120),(R (R Z763 u8 8) u15 15),(R (R Z763 u8 8) u15 15)⟩,Z1522,Z2280,(R u57 (R u43 Z3011 43) 57)⟩,⟨⟨Z980,Z4151,Z980,Z980⟩,(R u65 Z1685 65),(R u43 Z2387 43),(R Z3263 u125 125)⟩,⟨(R u71 Z1155 71),Z1881,(R u121 Z2531 121),Z3542⟩⟩,⟨⟨⟨Z590,Z3841,Z590,Z590⟩,(R Z1427 u76 76),(R Z2141 u58 58),Z2788⟩,⟨⟨(R u65 Z824 65),Z4090,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1562,(R Z2323 u125 125),(R Z3101 u122 122)⟩,⟨⟨Z1034,Z4167,Z1034,Z1034⟩,Z1731,(R Z2431 u107 107),Z3317⟩,⟨Z1216,(R u6 Z1918 6),(R (R Z2589 u116 116) u122 122),Z3613⟩⟩,⟨⟨⟨(R u6 Z635 6),Z3878,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1476 u125 125),(R Z2168 u122 122),Z2843⟩,⟨⟨(R Z868 u2 2),(R (R Z4109 u56 56) u120 120),(R Z868 u2 2),(R Z868 u2 2)⟩,Z1587,Z2341,(R (R Z3181 u58 58) u64 64)⟩,⟨(R u6 Z1073 6),Z1773,Z2467,Z3372⟩,⟨Z1275,Z1952,Z2646,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3707,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1294 u58 58),(R u7 Z1971 7),(R u52 Z2656 52)⟩,⟨⟨(R u6 Z648 6),Z3883,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1481,(R u43 Z2225 43),Z2849⟩,⟨⟨Z880,Z4115,Z880,Z880⟩,Z1616,Z2348,Z3199⟩,⟨(R u70 Z1086 70),(R (R Z1796 u67 67) u107 107),Z2476,Z3380⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3746,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u91 (R Z1369 u75 75) 91),Z2016,Z2722⟩,⟨⟨(R u71 Z720 71),Z4046,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1509,(R u12 Z2241 12),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u91 Z933 91),Z4140,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u1 Z1656 1),Z2371,Z3242⟩,⟨(R u7 Z1126 7),(R Z1848 u116 116),(R u57 Z2503 57),Z3483⟩⟩,⟨⟨⟨Z466,Z3805,Z466,Z466⟩,(R u12 Z1395 12),(R u57 Z2081 57),Z2758⟩,⟨⟨(R (R Z786 u72 72) u76 76),Z4078,(R (R Z786 u72 72) u76 76),(R (R Z786 u72 72) u76 76)⟩,Z1529,Z2301,(R u121 Z3036 121)⟩,⟨⟨(R Z1001 u116 116),Z4156,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1704,(R u43 Z2399 43),Z3297⟩,⟨Z1174,Z1890,Z2547,Z3564⟩⟩,⟨⟨⟨Z612,Z3861,Z612,Z612⟩,Z1445,Z2148,(R Z2802 u120 120)⟩,⟨⟨(R u65 Z834 65),Z4096,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u91 Z1567 91),Z2329,(R u57 Z3111 57)⟩,⟨Z1045,(R Z1743 u66 66),Z2437,Z3323⟩,⟨(R u121 Z1249 121),Z1926,(R u52 Z2600 52),Z3620⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3713,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1306,(R u71 Z1988 71),(R u52 Z2663 52)⟩,⟨⟨(R u70 Z661 70),Z4032,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1487,(R u43 Z2229 43),(R Z2855 u120 120)⟩,⟨⟨Z889,(R (R Z4119 u56 56) u120 120),Z889,Z889⟩,Z1628,Z2357,(R (R Z3206 u122 122) u125 125)⟩,⟨(R u70 Z1095 70),Z1800,Z2483,Z3386⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3758,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u91 (R Z1373 u75 75) 91),Z2042,Z2732⟩,⟨⟨(R u71 Z732 71),Z4051,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1513,Z2263,(R u121 Z2942 121)⟩,⟨⟨(R u91 Z942 91),Z4144,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u65 Z1673 65),Z2377,Z3246⟩,⟨(R u71 Z1142 71),Z1852,(R u121 Z2516 121),Z3512⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u76 76),Z3823,(R (R Z473 u66 66) u76 76),(R (R Z473 u66 66) u76 76)⟩,(R u91 Z1406 91),(R u121 Z2107 121),Z2770⟩,⟨⟨Z792,Z4083,Z792,Z792⟩,Z1534,Z2307,(R (R Z3075 u58 58) u64 64)⟩,⟨⟨Z1011,Z4160,Z1011,Z1011⟩,(R Z1718 u2 2),Z2412,Z3306⟩,⟨Z1191,(R Z1901 u69 69),(R u52 Z2554 52),Z3570⟩⟩,⟨⟨⟨Z619,Z3866,Z619,Z619⟩,Z1454,Z2156,Z2806⟩,⟨⟨Z846,Z4100,Z846,Z846⟩,(R u91 Z1572 91),Z2333,(R u57 Z3118 57)⟩,⟨(R Z1054 u69 69),Z1747,(R Z2456 u64 64),Z3333⟩,⟨(R u121 (R u91 Z1257 91) 121),(R u70 Z1941 70),Z2636,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3719,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1317 u122 122),(R u71 Z1997 71),Z2700⟩,⟨⟨(R u70 Z670 70),Z4037,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1492,(R u43 (R u12 Z2233 12) 43),(R u57 Z2920 57)⟩,⟨⟨(R Z896 u66 66),Z4132,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1637,Z2361,Z3211⟩,⟨(R u70 Z1102 70),Z1826,Z2487,Z3437⟩⟩,⟨⟨⟨Z421,Z3763,Z421,Z421⟩,(R u12 Z1387 12),(R (R Z2062 u72 72) u120 120),Z2739⟩,⟨⟨(R u12 Z752 12),Z4056,(R u12 Z752 12),(R u12 Z752 12)⟩,Z1518,(R (R Z2273 u76 76) u107 107),(R u57 Z3000 57)⟩,⟨⟨(R u52 Z967 52),Z4148,(R u52 Z967 52),(R u52 Z967 52)⟩,(R u65 Z1681 65),Z2382,(R Z3259 u125 125)⟩,⟨(R u71 Z1150 71),Z1869,(R u121 Z2525 121),Z3522⟩⟩,⟨⟨⟨(R u12 (R u11 Z533 11) 12),Z3835,(R u12 (R u11 Z533 11) 12),(R u12 (R u11 Z533 11) 12)⟩,Z1414,Z2124,Z2785⟩,⟨⟨(R u1 Z811 1),Z4087,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1549,Z2315,Z3097⟩,⟨⟨(R Z1025 u5 5),(R (R Z4164 u56 56) u120 120),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1725,Z2424,(R Z3314 u120 120)⟩,⟨(R (R Z1213 u72 72) u120 120),Z1905,Z2577,Z3596⟩⟩,⟨⟨⟨(R Z628 u69 69),Z3875,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1462,Z2165,Z2823⟩,⟨⟨Z858,Z4106,Z858,Z858⟩,(R u91 Z1578 91),Z2337,Z3158⟩,⟨(R u6 Z1067 6),(R u43 Z1760 43),Z2462,Z3341⟩,⟨Z1269,(R u70 Z1949 70),(R Z2643 u116 116),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u7 Z297 7),Z3735,(R u7 Z297 7),(R u7 Z297 7)⟩,(R Z1321 u122 122),(R u71 Z2003 71),Z2707⟩,⟨⟨(R u70 Z677 70),Z4042,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1499,Z2237,(R u57 Z2925 57)⟩,⟨⟨(R u91 Z926 91),(R (R Z4136 u56 56) u120 120),(R u91 Z926 91),(R u91 Z926 91)⟩,(R u1 Z1647 1),Z2366,(R Z3233 u64 64)⟩,⟨(R u7 Z1113 7),Z1838,(R u57 Z2496 57),Z3446⟩⟩,⟨⟨⟨Z440,Z3787,Z440,Z440⟩,(R u12 Z1391 12),(R u57 Z2070 57),(R Z2750 u125 125)⟩,⟨⟨Z768,Z4060,Z768,Z768⟩,Z1523,Z2283,(R u57 (R u43 Z3013 43) 57)⟩,⟨⟨Z991,Z4152,Z991,Z991⟩,Z1687,(R u43 Z2388 43),Z3291⟩,⟨(R u71 Z1156 71),Z1883,(R u121 Z2532 121),Z3547⟩⟩,⟨⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z3854,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,Z1428,(R Z2142 u58 58),Z2796⟩,⟨⟨(R u65 Z826 65),Z4091,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1563,(R Z2325 u125 125),(R (R Z3102 u116 116) u122 122)⟩,⟨Z1035,Z1733,(R Z2433 u107 107),Z3318⟩,⟨(R u57 Z1223 57),(R u6 Z1920 6),(R (R Z2591 u116 116) u122 122),Z3615⟩⟩,⟨⟨⟨(R u6 Z638 6),Z3879,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1477 u125 125),(R Z2169 u122 122),Z2844⟩,⟨⟨Z873,Z4110,Z873,Z873⟩,(R Z1609 u64 64),Z2342,(R Z3182 u64 64)⟩,⟨(R u6 Z1074 6),Z1775,Z2469,Z3373⟩,⟨Z1286,Z1958,(R u52 Z2649 52),Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z3708,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1295 u58 58),(R u7 Z1974 7),(R u52 Z2657 52)⟩,⟨⟨(R u6 Z650 6),Z3884,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1482,(R u43 Z2226 43),Z2850⟩,⟨⟨Z882,Z4116,Z882,Z882⟩,Z1617,Z2351,Z3200⟩,⟨(R u70 Z1089 70),(R (R Z1797 u67 67) u107 107),Z2478,Z3382⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3749,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u91 Z1370 91),Z2022,Z2726⟩,⟨⟨(R u71 Z721 71),Z4047,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1510,(R u12 Z2242 12),(R u121 Z2936 121)⟩,⟨⟨(R u91 Z935 91),Z4141,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u1 Z1659 1),Z2372,Z3243⟩,⟨(R u7 Z1130 7),(R Z1849 u116 116),(R u57 Z2505 57),Z3486⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u76 76),Z3806,(R (R Z468 u66 66) u76 76),(R (R Z468 u66 66) u76 76)⟩,(R u91 Z1402 91),(R u121 Z2096 121),Z2760⟩,⟨⟨(R (R Z787 u72 72) u76 76),Z4079,(R (R Z787 u72 72) u76 76),(R (R Z787 u72 72) u76 76)⟩,Z1530,Z2302,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z1002 u116 116),Z4157,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1707,(R Z2406 u15 15),Z3300⟩,⟨(R (R Z1186 u8 8) u56 56),Z1892,Z2548,Z3566⟩⟩,⟨⟨⟨Z613,Z3862,Z613,Z613⟩,Z1450,Z2150,(R Z2803 u120 120)⟩,⟨⟨(R u65 Z835 65),Z4097,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1569,Z2330,(R u57 Z3112 57)⟩,⟨Z1048,(R Z1744 u66 66),Z2439,Z3327⟩,⟨(R u121 Z1251 121),(R u70 Z1935 70),Z2606,Z3629⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z3715,(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,Z1307,(R u71 Z1991 71),(R u52 Z2667 52)⟩,⟨⟨(R u70 Z664 70),Z4034,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1488,(R u43 (R u12 Z2230 12) 43),(R Z2856 u120 120)⟩,⟨⟨(R Z892 u66 66),Z4120,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1634,Z2358,(R (R Z3207 u122 122) u125 125)⟩,⟨(R u70 Z1097 70),(R u52 Z1802 52),Z2484,Z3388⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3759,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u91 (R Z1374 u75 75) 91),Z2048,Z2733⟩,⟨⟨(R Z735 u75 75),Z4052,(R Z735 u75 75),(R Z735 u75 75)⟩,Z1514,Z2266,(R u121 Z2943 121)⟩,⟨⟨(R Z947 u67 67),Z4145,(R Z947 u67 67),(R Z947 u67 67)⟩,(R u65 Z1675 65),Z2378,Z3247⟩,⟨(R u71 Z1144 71),Z1858,(R u121 Z2519 121),Z3517⟩⟩,⟨⟨⟨(R u12 (R u11 Z528 11) 12),Z3824,(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,(R u91 Z1408 91),(R u121 Z2109 121),Z2771⟩,⟨⟨(R u1 Z798 1),Z4084,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1536,Z2309,Z3084⟩,⟨⟨Z1013,Z4161,Z1013,Z1013⟩,Z1721,Z2416,Z3309⟩,⟨Z1194,(R Z1902 u69 69),(R u52 Z2557 52),Z3589⟩⟩,⟨⟨⟨Z622,Z3868,Z622,Z622⟩,Z1457,Z2158,Z2817⟩,⟨⟨Z847,Z4101,Z847,Z847⟩,(R u91 Z1573 91),Z2334,(R u57 Z3122 57)⟩,⟨(R Z1056 u69 69),(R u43 Z1748 43),(R Z2458 u64 64),Z3335⟩,⟨(R u121 (R u91 Z1258 91) 121),(R u70 Z1944 70),Z2639,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3722,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1318 u122 122),(R u71 Z1999 71),Z2703⟩,⟨⟨(R u70 Z673 70),Z4039,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1493,Z2234,(R u57 Z2922 57)⟩,⟨⟨(R Z897 u66 66),Z4133,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1639,Z2362,Z3227⟩,⟨(R u70 Z1103 70),Z1827,Z2488,Z3441⟩⟩,⟨⟨⟨(R u12 Z433 12),Z3773,(R u12 Z433 12),(R u12 Z433 12)⟩,Z1388,(R (R Z2063 u72 72) u120 120),Z2745⟩,⟨⟨Z755,Z4057,Z755,Z755⟩,Z1519,(R (R Z2274 u76 76) u107 107),(R u57 (R u43 Z3002 43) 57)⟩,⟨⟨Z972,(R (R Z4149 u56 56) u120 120),Z972,Z972⟩,(R u65 Z1682 65),(R u43 Z2383 43),(R Z3260 u125 125)⟩,⟨(R u71 Z1152 71),(R Z1875 u5 5),(R u121 Z2528 121),Z3524⟩⟩,⟨⟨⟨(R u12 Z553 12),Z3837,(R u12 Z553 12),(R u12 Z553 12)⟩,Z1416,(R Z2138 u58 58),Z2786⟩,⟨⟨Z814,Z4088,Z814,Z814⟩,(R (R Z1555 u15 15) u27 27),Z2317,(R (R Z3099 u116 116) u122 122)⟩,⟨⟨(R Z1027 u5 5),Z4165,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1727,(R Z2429 u107 107),(R Z3315 u120 120)⟩,⟨(R (R Z1214 u72 72) u120 120),(R u6 Z1909 6),Z2586,Z3602⟩⟩,⟨⟨⟨(R Z631 u69 69),Z3876,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1466,(R Z2166 u122 122),Z2824⟩,⟨⟨Z860,Z4107,Z860,Z860⟩,(R u91 Z1579 91),Z2339,(R (R Z3179 u58 58) u64 64)⟩,⟨(R u6 Z1069 6),(R u43 Z1763 43),Z2464,Z3352⟩,⟨Z1272,(R u70 Z1950 70),(R Z2644 u116 116),Z3654⟩⟩⟩,⟨⟨⟨⟨(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15),Z3737,(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15),(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15)⟩,(R u91 Z1350 91),(R u71 Z2004 71),Z2710⟩,⟨⟨(R u70 Z679 70),Z4043,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1500,(R u12 Z2238 12),(R u57 Z2926 57)⟩,⟨⟨Z928,Z4137,Z928,Z928⟩,(R u1 Z1649 1),Z2367,(R Z3234 u64 64)⟩,⟨(R u7 Z1118 7),Z1840,(R u57 Z2497 57),Z3469⟩⟩,⟨⟨⟨Z453,Z3789,Z453,Z453⟩,(R u12 Z1392 12),(R u57 Z2072 57),(R Z2751 u125 125)⟩,⟨⟨Z769,Z4061,Z769,Z769⟩,Z1525,Z2289,(R u121 Z3026 121)⟩,⟨⟨Z998,Z4153,Z998,Z998⟩,Z1693,Z2390,Z3293⟩,⟨Z1158,Z1884,Z2537,Z3548⟩⟩,⟨⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z3858,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,Z1431,(R Z2143 u58 58),Z2797⟩,⟨⟨(R u65 Z828 65),Z4093,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1564,(R Z2326 u125 125),(R (R Z3104 u116 116) u122 122)⟩,⟨Z1039,Z1736,(R Z2434 u107 107),Z3319⟩,⟨(R u57 Z1225 57),(R u6 Z1921 6),(R Z2592 u122 122),Z3616⟩⟩,⟨⟨⟨(R u6 Z642 6),Z3880,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1478 u125 125),(R u43 Z2191 43),Z2845⟩,⟨⟨Z875,Z4111,Z875,Z875⟩,(R Z1610 u64 64),Z2343,(R Z3183 u58 58)⟩,⟨(R u6 Z1076 6),Z1778,Z2471,Z3375⟩,⟨(R Z1291 u58 58),(R u7 Z1965 7),(R u52 Z2650 52),Z3677⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458785 ok2458785)
